import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s41476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089087) (lf 945846088681275428) (lf 57349)) (node (lf 1315079681447624741) (lf 783715955963707422) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 7527109338470707314718) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1126020867820241098) (lf 891789699415851020) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 1812062219) (lf 3473693) (lf 111062620389426) (lf 1812062219)) (node (lf 61026184060943) (lf 927837191689322542) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634004080183119200394) (lf 11007172644) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925349) (lf 135249460641806) (lf 1925349) (lf 1925349))) (node (node (lf 82209907429036952849055752) (lf 3162451) (lf 909824988646293554) (lf 82209907429036952849055752)) (node (lf 9002857885867424759972) (lf 963882481382768716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465225) (lf 7231799291609604079624) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368015970476) (lf 111060741341206) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10330573028833030774792) (lf 3539327) (lf 1126010965705211978) (lf 10330573028833030774792)) (node (lf 1126004373065261234) (lf 7600842268271616311320) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804250415315) (lf 1125974681821446152) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672183) (lf 1098976173398310938) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 4630585349) (lf 1056889) (lf 111061815083046) (lf 4630585349)) (node (lf 95668787273890) (lf 1080953531370700830) (lf 95668787273890) (lf 95668787273890)) (node (lf 8412670170696942895236) (lf 9150566932148176764958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832853149) (lf 9224434963340837355532) (lf 14832853149) (lf 14832853149))) (node (node (lf 80999653353768227677749252) (lf 3457325) (lf 111063962566726) (lf 80999653353768227677749252)) (node (lf 7583703087) (lf 954870335466537012) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082885) (lf 1319022) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369543845) (lf 7748542316153569624078) (lf 15369543845) (lf 15369543845))) (node (node (lf 1466515) (lf 3375457) (lf 8707755023276515573828) (lf 1466515)) (node (lf 101717107859607) (lf 963886881576763476) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948553) (lf 7305649318299359805448) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279994892218925104) (lf 7748515298953851863062) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50031738740763) (lf 1080953530431176720) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 9371657643955939688476) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061571222) (lf 7305586270103599759372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 115455700910106) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 9076680881059448520742) (lf 4764803079)) (node (lf 92919941079177) (lf 954870334661230632) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 8043708259921224646714) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523604047) (lf 801718802353176590) (lf 8523604047) (lf 8523604047))) (node (node (lf 7527046286980775231620) (lf 3408183) (lf 129756465823826) (lf 7527046286980775231620)) (node (lf 16174686377) (lf 981884785264377910) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132676) (lf 1126015366369067090) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121032745) (lf 1107963581578461198) (lf 8121032745) (lf 8121032745))) (node (node (lf 954862087519273106) (lf 3539313) (lf 1098986069003452484) (lf 954862087519273106)) (node (lf 1515577) (lf 1135026963804553306) (lf 1515577) (lf 1515577)) (node (lf 48933972369477) (lf 111059801817096) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 1107967979624923158) (lf 2007157) (lf 2007157))) (node (node (lf 990895282853224588) (lf 954852741401444376) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341879) (lf 8855274910680699322396) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 91268860657676) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140467) (lf 9076545771971115532324) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 79791760605869319544422404) (lf 3277079) (lf 9076743931454231822374) (lf 79791760605869319544422404)) (node (lf 11068532865973856010252) (lf 927836092177694764) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 972891882211819656) (lf 1125988426656464904) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 761945) (lf 7453232281387094294542) (lf 761945) (lf 761945))) (node (node (lf 113811198713999) (lf 3424585) (lf 16778215534) (lf 113811198713999)) (node (lf 31339638579237) (lf 1144016570873266234) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929432590) (lf 5534662808028219293704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639371844329504812) (lf 9076536757075279380502) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 100615985504407) (lf 3277179) (lf 1062958371093446726) (lf 100615985504407)) (node (lf 12416622745) (lf 6862900443329807499280) (lf 12416622745) (lf 12416622745)) (node (lf 16443482325) (lf 882780300735184904) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618513108) (lf 1098969576328445978) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 999903581619609742) (lf 900809546141335580) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1056831) (lf 6715371534432717832222) (lf 1056831) (lf 1056831)) (node (lf 52232909905947) (lf 134149814779916) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732019293) (lf 801730900605157412) (lf 68727732019293) (lf 68727732019293))))) (node (node (node (node (lf 1204357) (lf 115457138711704186097745982) (lf 9224317882944665042980) (lf 1204357)) (node (lf 99517413531813) (lf 878304192522305566) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 8043618172535514284062) (lf 1728707) (lf 1728707)) (node (lf 6241869901) (lf 8707773006888699510796) (lf 6241869901) (lf 6241869901))) (node (node (lf 13624254603) (lf 3440927) (lf 11946278962) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 1080959579020197934) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388921925) (lf 11946434610) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990891) (lf 7748434229762512535566) (lf 1990891) (lf 1990891))) (node (node (lf 114908697059465) (lf 3293523) (lf 945853785665323058) (lf 114908697059465)) (node (lf 31339772698647) (lf 1117004868713644108) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965261) (lf 675614717875765256) (lf 7583965261) (lf 7583965261)) (node (lf 7584210991) (lf 10067230742) (lf 7584210991) (lf 7584210991))) (node (node (lf 119307280507017) (lf 756694357259911184) (lf 1062964968163213394) (lf 119307280507017)) (node (lf 1548349) (lf 8043618169236979400728) (lf 1548349) (lf 1548349)) (node (lf 135804250415255) (lf 1098953083654619144) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 945863679390810138) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 9463472261) (lf 2105593) (lf 11140972582) (lf 9463472261)) (node (lf 26940786663461) (lf 1144003926154002462) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834057990151) (lf 7896026211044618059816) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980353229) (lf 6051207674188580175886) (lf 16980353229) (lf 16980353229))) (node (node (lf 95117487743115) (lf 3326257) (lf 13288456262) (lf 95117487743115)) (node (lf 3288670225) (lf 1080962877555081268) (lf 3288670225) (lf 3288670225)) (node (lf 130305886871749) (lf 16510099574) (lf 130305886871749) (lf 130305886871749)) (node (lf 860231) (lf 8707809036785230168078) (lf 860231) (lf 860231))) (node (node (lf 14161436819) (lf 3490145) (lf 909834883848290372) (lf 14161436819)) (node (lf 100617327796375) (lf 1135023665269669972) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 9076536749378697986056) (lf 1728595) (lf 1728595)) (node (lf 140753663295664) (lf 891795196571336726) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10404369013426501156891) (lf 734172511369134104) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16980091061) (lf 8043555121041219354652) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 738667307118837772) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284696) (lf 7382827034) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 2617434119) (lf 3211529) (lf 891803993067012134) (lf 2617434119)) (node (lf 6789194545579406164104) (lf 1080956280485314600) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485861384) (lf 8855419042361449857082) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14967070927) (lf 78072305106958) (lf 14967070927) (lf 14967070927))) (node (node (lf 43432789811215) (lf 3375425) (lf 137453047332946) (lf 43432789811215)) (node (lf 32439284441139) (lf 1144014371850010678) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854107422429315212) (lf 137449758998638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129453998121) (lf 82470351618070) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1237015) (lf 3342709) (lf 909835983359918150) (lf 1237015)) (node (lf 8120639543) (lf 1144046257687216240) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230532) (lf 9127706632) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727329169461) (lf 9224480004834669281302) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 52228882915351) (lf 1116982327987077144) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325111) (lf 8043681221830785957916) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 747674510937079820) (lf 16711885013) (lf 16711885013)) (node (lf 139105067032763) (lf 111061680865316) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 110511187435657) (lf 3408153) (lf 1098969576328986662) (lf 110511187435657)) (node (lf 103915460010125) (lf 981879287706239020) (lf 103915460010125) (lf 103915460010125)) (node (lf 50032947060747) (lf 10805690382) (lf 50032947060747) (lf 50032947060747)) (node (lf 106390194915959185433296928) (lf 747675610851360782) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 783713206245908618) (lf 3195211) (lf 7305793456577180106802) (lf 783713206245908618)) (node (lf 11363464596172608782372) (lf 954873083104755784) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609439695047) (lf 78074452492296) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057873069) (lf 7231871356900223533078) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171532435) (lf 3391869) (lf 9224480031222948347974) (lf 118208171532435)) (node (lf 16711622809) (lf 5829873772398985314328) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587207) (lf 891787500392595464) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298262528114529304756) (lf 13153894426) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 270365) (lf 927831143905607708) (lf 270365) (lf 270365)) (node (lf 1056825) (lf 6862963501421172195358) (lf 1056825) (lf 1056825)) (node (lf 67626072694811) (lf 7453286323483111211020) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672121417788) (lf 882795693897973796) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1335435) (lf 140204310257855) (lf 1125990074984235044) (lf 1335435)) (node (lf 8412526040113556504708) (lf 918841536971112478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459212463857270853) (lf 9371783745845017919518) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369941) (lf 945832894944395276) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957888523) (lf 3227941) (lf 111063828348996) (lf 24740957888523)) (node (lf 104465417232550) (lf 819754099167117364) (lf 104465417232550) (lf 104465417232550)) (node (lf 59928551710733) (lf 14094180434) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990819) (lf 7748515294555805351950) (lf 1990819) (lf 1990819))) (node (node (lf 114910844559501) (lf 3473749) (lf 1107983372787712050) (lf 114910844559501)) (node (lf 65424633258023) (lf 954876381639639118) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965201) (lf 9224047651573859532808) (lf 7583965201) (lf 7583965201)) (node (lf 8523735119) (lf 7305712376390724501526) (lf 8523735119) (lf 8523735119))) (node (node (lf 7969822190145161576584) (lf 819744752043212816) (lf 1108015258624950376) (lf 7969822190145161576584)) (node (lf 8389107771) (lf 7526983236581629083676) (lf 8389107771) (lf 8389107771)) (node (lf 118211661586583) (lf 7305550241306580729868) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661371592886) (lf 909835981346619418) (lf 1144050661371592886) (lf 1144050661371592886)))) (node (node (node (lf 1155205) (lf 3227907) (lf 7231925408891845099558) (lf 1155205)) (node (lf 57727112241161) (lf 819747502097350696) (lf 57727112241161) (lf 57727112241161)) (node (lf 117661570228418) (lf 9298140892434703007788) (lf 117661570228418) (lf 117661570228418)) (node (lf 1826911) (lf 7453160223793056235534) (lf 1826911) (lf 1826911))) (node (node (lf 95118293082253) (lf 3277107) (lf 115462277578826) (lf 95118293082253)) (node (lf 11879702701) (lf 837769597188259894) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871693) (lf 891820487016497220) (lf 130305886871693) (lf 130305886871693)) (node (lf 909351) (lf 78072708399118) (lf 909351) (lf 909351))) (node (node (lf 12147990675) (lf 3244397) (lf 945863681269973060) (lf 12147990675)) (node (lf 135802505322663) (lf 1080981569252753494) (lf 135802505322663) (lf 135802505322663)) (node (lf 185823505580115) (lf 7453232278088559411208) (lf 185823505580115) (lf 185823505580115)) (node (lf 16443662547) (lf 909809595483504662) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537051025421) (lf 783715955561054232) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 6862999529118679597084) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973401625) (lf 945832893064888332) (lf 5973401625) (lf 5973401625)) (node (lf 1153058410180837560) (lf 135247849963546) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 13745036271623) (lf 3244303) (lf 909818391173873702) (lf 13745036271623)) (node (lf 828759099802173576) (lf 783720904101576748) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912455614601) (lf 8855355999663247949896) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114587351) (lf 6567779558648170446862) (lf 17114587351) (lf 17114587351))) (node (node (lf 81604190059559036492267526) (lf 3506497) (lf 16509747304) (lf 81604190059559036492267526)) (node (lf 102816619602099) (lf 927843788759089210) (lf 102816619602099) (lf 102816619602099)) (node (lf 43435743043599) (lf 6567671468958578475016) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250187) (lf 90170020102166) (lf 16846250187) (lf 16846250187))) (node (node (lf 30238650327047) (lf 3424633) (lf 945864780378947654) (lf 30238650327047)) (node (lf 3825541145) (lf 1144052856904466556) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 7231925392399170682888) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 1062939679260966938) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86441664369572614550798358) (lf 878288799225069596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 8043708243428550230044) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 97865930522636) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134010) (lf 11006754852) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 900803498022609028) (lf 3522841) (lf 9003074048749571244070) (lf 900803498022609028)) (node (lf 846773498580074636) (lf 1135001675037114412) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486237360156401674) (lf 141297311350806) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1826977) (lf 107761669537806) (lf 1826977) (lf 1826977))) (node (node (lf 927837191354310794) (lf 3342667) (lf 882803390882021426) (lf 927837191354310794)) (node (lf 12416622771) (lf 981894680869027912) (lf 12416622771) (lf 12416622771)) (node (lf 999913480378728646) (lf 639585920856735752) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104396091565) (lf 747680008495218710) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386017198226) (lf 3506557) (lf 111058057232458) (lf 963870386017198226)) (node (lf 67624059232283) (lf 6420178589958019465240) (lf 67624059232283) (lf 67624059232283)) (node (lf 47834326425623) (lf 9002920909869565952008) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511255) (lf 851994) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319069) (lf 981874339434151964) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 6715425577628246376478) (lf 1564849) (lf 1564849)) (node (lf 138003542139083) (lf 9076599801972504543244) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245757) (lf 891802893152731172) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 873787397950750852) (lf 1153061709118423230) (lf 9224471005331995918372) (lf 873787397950750852)) (node (lf 3691323431) (lf 963859941058854942) (lf 3691323431) (lf 3691323431)) (node (lf 117111747322053) (lf 8043708244528061857822) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 1107962482066784268) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217707533) (lf 3424553) (lf 13154238532) (lf 42334217707533)) (node (lf 1450033) (lf 918833290969448500) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 1056872) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676933) (lf 9076680867865308987406) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674638256168252850316) (lf 3424599) (lf 1107983372787761202) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 1117005968225271886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027448465) (lf 6125057697579801018376) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946281) (lf 801723204426416150) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50029725442059) (lf 927831143100301328) (lf 9224471044914414518380) (lf 50029725442059)) (node (lf 8389107757) (lf 8043492070646436053020) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068439) (lf 639588120282644492) (lf 135804653068439) (lf 135804653068439)) (node (lf 113643749955258445950943320) (lf 1107994367903711258) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1613957) (lf 3318163) (lf 801732000519438374) (lf 1613957)) (node (lf 89464347826477860678582280) (lf 918826693899681832) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259987013) (lf 8043618185729653817398) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376087583) (lf 9076473702282449567758) (lf 6376087583) (lf 6376087583))) (node (node (lf 6346382602072256233604) (lf 3391797) (lf 134153975529546) (lf 6346382602072256233604)) (node (lf 11879686313) (lf 927841589735833654) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629957) (lf 945866983227408458) (lf 130306960629957) (lf 130306960629957)) (node (lf 8121098345) (lf 1062927584767868942) (lf 8121098345) (lf 8121098345))) (node (node (lf 14295670937) (lf 3441009) (lf 107759522349124) (lf 14295670937)) (node (lf 9076653869361651925158) (lf 1144031964036055126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929188018558074372242) (lf 9076545756577952743432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 9076743922658138800150) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020239958028) (lf 878304192119652376) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341791) (lf 7379535384781250838556) (lf 4228341791) (lf 4228341791)) (node (lf 8120901705) (lf 7305649320498383061004) (lf 8120901705) (lf 8120901705)) (node (lf 68727731871803) (lf 7231871364596804927524) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 40134926016521) (lf 3457297) (lf 9224281855247157641254) (lf 40134926016521)) (node (lf 59926672416805) (lf 900814494413422636) (lf 59926672416805) (lf 59926672416805)) (node (lf 972891882211819716) (lf 88520082333708) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114587295) (lf 91268994875406) (lf 17114587295) (lf 17114587295))) (node (node (lf 96216999387275) (lf 3227973) (lf 135255768875116) (lf 96216999387275)) (node (lf 8929043885775664726162) (lf 981891933633462330) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61029271330831) (lf 630578721601978376) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727060930605) (lf 7748371183765775745046) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256632915856673923078) (lf 3539321) (lf 1062958370959196230) (lf 10256632915856673923078)) (node (lf 12416639145) (lf 5829873768000938803216) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 9076599799773481287688) (lf 14564368581) (lf 14564368581)) (node (lf 136905641205973) (lf 909818389160312858) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 122606218043535) (lf 810737553593761820) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 8855419025868775440412) (lf 17114325167) (lf 17114325167)) (node (lf 51133398278171) (lf 115458116829196) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372076526007534436538) (lf 7231925407792333471780) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 1138699) (lf 3326235) (lf 1125991174495911974) (lf 1138699)) (node (lf 1062952877763625100) (lf 837765199141748782) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 129207314800843) (lf 97867339808794) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777873) (lf 9530310670) (lf 1777873) (lf 1777873))) (node (node (lf 82208726765350394861289480) (lf 3490125) (lf 9076689894855773044786) (lf 82208726765350394861289480)) (node (lf 16443187381) (lf 1135017070347386952) (lf 16443187381) (lf 16443187381)) (node (lf 999913480378695822) (lf 6051207670890045292552) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127393965) (lf 9224119716864478986262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330428900450345598984) (lf 3408255) (lf 1062960570116702282) (lf 10330428900450345598984)) (node (lf 67623924949019) (lf 8043492068447412797464) (lf 67623924949019) (lf 67623924949019)) (node (lf 103366625961301253300994070) (lf 1062924286098735112) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 16509747226) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368227) (lf 1134996726765027356) (lf 1368227) (lf 1368227)) (node (lf 1548449) (lf 6863008537417445982238) (lf 1548449) (lf 1548449)) (node (lf 138003407855819) (lf 882782500161093644) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131196) (lf 909817291662245924) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 90117) (lf 69827243729007) (lf 8707809048879858073636) (lf 90117)) (node (lf 1315075283132653572) (lf 810737553727979550) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1614019) (lf 7600896314765679738910) (lf 1614019) (lf 1614019)) (node (lf 1126021967331868874) (lf 9076689873965052117004) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 5033287691) (lf 3490077) (lf 115460666966066) (lf 5033287691)) (node (lf 61026049777679) (lf 954858789453594670) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634058123378647646346) (lf 801730896981164065) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990885) (lf 137448483930126) (lf 1990885) (lf 1990885))) (node (node (lf 79724190736521) (lf 3195219) (lf 9224281861844227407922) (lf 79724190736521)) (node (lf 1499191) (lf 963882483530252364) (lf 1499191) (lf 1499191)) (node (lf 7583965263) (lf 7305586267904576503816) (lf 7583965263) (lf 7583965263)) (node (lf 9298226494919463764140) (lf 115458787917846) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893321) (lf 734170311808974864) (lf 1062964968028962898) (lf 10268893321)) (node (lf 137451705696443) (lf 6715425574329711493144) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748119) (lf 1062924286232985608) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775308983) (lf 1107983372787269658) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 2483134469) (lf 1056881) (lf 115459861659686) (lf 2483134469)) (node (lf 100066833784994) (lf 1116982328389730334) (lf 100066833784994) (lf 100066833784994)) (node (lf 8412670172895966150788) (lf 9298140884738121613342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832804045) (lf 1098955282677874700) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000833945388945089052676) (lf 3506477) (lf 115462009143366) (lf 81000833945388945089052676)) (node (lf 3288703017) (lf 963869287243235380) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323595) (lf 1056878) (lf 130306155323595) (lf 130306155323595)) (node (lf 1099008066820014244) (lf 8707773007988211138574) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1728659) (lf 3408225) (lf 891820485741428804) (lf 1728659)) (node (lf 135802102669479) (lf 981901277938794580) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027399313) (lf 7453223270889304653832) (lf 14027399313) (lf 14027399313)) (node (lf 132507057660081) (lf 882787997316579350) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738707979) (lf 1116982327450206224) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 6862945485923151052828) (lf 16980091067) (lf 16980091067)) (node (lf 9076770979996205891734) (lf 7748308127873434304524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775554745) (lf 115456103563290) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 9224254833649393369126) (lf 1543626759)) (node (lf 97318121824393) (lf 963862690173468712) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 8855364999165921312826) (lf 57729259970569) (lf 57729259970569)) (node (lf 6375989279) (lf 891790796242763790) (lf 6375989279) (lf 6375989279))) (node (node (lf 7527046286980976582788) (lf 3506487) (lf 14093762642) (lf 7527046286980976582788)) (node (lf 16174686353) (lf 1080963977066709046) (lf 16174686353) (lf 16174686353)) (node (lf 8117504253868195217548) (lf 137449758998632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047028777) (lf 747680004065935382) (lf 7047028777) (lf 7047028777))) (node (node (lf 954862087250788484) (lf 3178869) (lf 1126007667170328644) (lf 954862087250788484)) (node (lf 3825655861) (lf 1144034163059310682) (lf 3825655861) (lf 3825655861)) (node (lf 51132995625029) (lf 115457848393736) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 9224434968838395494422) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302559) (lf 963859940656201752) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9150422815860589019164) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 7231871351402665394188) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140459) (lf 97867541135396) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 110510650499205) (lf 3293463) (lf 9224317884044176670758) (lf 110510650499205)) (node (lf 97318390243469) (lf 954857689941966892) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211803272) (lf 10805673996) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 761937) (lf 7748380186566983991310) (lf 761937) (lf 761937))) (node (node (lf 113810124955787) (lf 3457353) (lf 135256305746036) (lf 113810124955787)) (node (lf 33538661834789) (lf 918844286085726280) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858300615) (lf 639585915622244360) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441399271468) (lf 9224110709665224228886) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 118208171548823) (lf 3309947) (lf 1098987168515080262) (lf 118208171548823)) (node (lf 16711622837) (lf 8043492064049366286352) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 882780301137838088) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618513076) (lf 1107976775717404698) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140627843072142) (lf 900827138327379996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499769) (lf 6862945487022662680606) (lf 499769) (lf 499769)) (node (lf 52232909840411) (lf 135249326424076) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672658419804) (lf 801730901007810596) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1335429) (lf 115457138711701987074490430) (lf 1062939679261524004) (lf 1335429)) (node (lf 6641602578041397330052) (lf 900809546275553310) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 8855274911780210950174) (lf 1613893) (lf 1613893)) (node (lf 8389369947) (lf 9002920912068589207564) (lf 8389369947) (lf 8389369947))) (node (node (lf 13624270987) (lf 3490079) (lf 135251876560946) (lf 13624270987)) (node (lf 97318524477583) (lf 1116988376039227438) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458688581) (lf 17248436274) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925315) (lf 801718805977251854) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559503) (lf 3342675) (lf 9076743938051301589042) (lf 114910844559503)) (node (lf 34638307680295) (lf 1135019267223158860) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436448785) (lf 675614718278418440) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574799) (lf 134150485868566) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119309428007063) (lf 774708755769425936) (lf 1108000964973805650) (lf 119309428007063)) (node (lf 4094124085) (lf 6346391615862070296604) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631495) (lf 6051171644292049518604) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822294) (lf 1062957271447273498) (lf 1144050661371822294) (lf 1144050661371822294)))) (node (node (node (lf 1122437) (lf 2105585) (lf 134151559610406) (lf 1122437)) (node (lf 31338833174565) (lf 774711505823563816) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211393167559) (lf 8043618178033072422952) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832738461) (lf 6124994650483552600078) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049483) (lf 3162419) (lf 134153707094086) (lf 95118293049483)) (node (lf 7583703081) (lf 1116991674574110772) (lf 7583703081) (lf 7583703081)) (node (lf 112713566560397) (lf 16778215457) (lf 112713566560397) (lf 112713566560397)) (node (lf 860199) (lf 945833994456023054) (lf 860199) (lf 860199))) (node (node (lf 10537345171) (lf 3514795) (lf 8707773037675025088580) (lf 10537345171)) (node (lf 135801968418983) (lf 1135023667417153620) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033618231379) (lf 6567788562548890320904) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011597390000) (lf 891795196973989910) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10404369013426366930954) (lf 734173610880778264) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 9297933718055750565916) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 9395453964) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315284664) (lf 134148204068890) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4764917767) (lf 3178765) (lf 9002902911963730853926) (lf 4764917767)) (node (lf 828759099802173604) (lf 1116985077504344104) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455614661) (lf 9150566947541339553850) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587355) (lf 78072707760142) (lf 17114587355) (lf 17114587355))) (node (node (lf 43433863553039) (lf 3408193) (lf 15838576744) (lf 43433863553039)) (node (lf 168228903354419) (lf 900822190994817082) (lf 168228903354419) (lf 168228903354419)) (node (lf 8707854109071898083468) (lf 6051162634893771505672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500509225) (lf 82470754271254) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 30238650343447) (lf 3252619) (lf 8707773038774536716358) (lf 30238650343447)) (node (lf 3825639465) (lf 1135043456478969976) (lf 3825639465) (lf 3825639465)) (node (lf 14564368595) (lf 134149546344456) (lf 14564368595) (lf 14564368595)) (node (lf 1675405039931916340) (lf 11006148634) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 34636696870927) (lf 1134996726496591896) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 7822338307344378200092) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 8707610877302113878028) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791611) (lf 115459727441956) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 110512261177481) (lf 3424537) (lf 1107976775717945382) (lf 110512261177481)) (node (lf 130304812884133) (lf 981891932693938220) (lf 130304812884133) (lf 130304812884133)) (node (lf 1486237360290627659) (lf 78073983516686) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1827037) (lf 9076545759876487626766) (lf 1827037) (lf 1827037))) (node (node (lf 927828394321764490) (lf 3244363) (lf 7748515314347014651954) (lf 927828394321764490)) (node (lf 93091568025198314593337380) (lf 954873085252239432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 113813078204559) (lf 6567680476157833232392) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639725) (lf 7305658333195195957270) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 3416479) (lf 945866979402203210) (lf 118209782210711)) (node (lf 9150418326558640242840) (lf 6862891440528599253016) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 48934106587159) (lf 909801898499457032) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040562678857908) (lf 13288128538) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 270361) (lf 954852741669879836) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 8043555122140730982430) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072629275) (lf 801717706465624076) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792886373586534460) (lf 8707745998485074772004) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1597579) (lf 1153061709118619870) (lf 1062939679395774500) (lf 1597579)) (node (lf 1368103) (lf 927831144039825438) (lf 1368103) (lf 1368103)) (node (lf 1459208065542299652) (lf 7896107270340352737310) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6241820701) (lf 9076743917160580661260) (lf 6241820701) (lf 6241820701))) (node (node (lf 15944059559941) (lf 3260709) (lf 115461874925636) (lf 15944059559941)) (node (lf 96768768655502) (lf 837768497676632116) (lf 96768768655502) (lf 96768768655502)) (node (lf 59928820162629) (lf 14093918290) (lf 59928820162629) (lf 59928820162629)) (node (lf 1597603) (lf 882783599270068238) (lf 1597603) (lf 1597603))) (node (node (lf 114910844559497) (lf 3539285) (lf 1125997771565629490) (lf 114910844559497)) (node (lf 65424633258007) (lf 963883580894396494) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027448525) (lf 801715503818293256) (lf 14027448525) (lf 14027448525)) (node (lf 8523735087) (lf 7453286328980669349910) (lf 8523735087) (lf 8523735087))) (node (node (lf 32437673631771) (lf 837759150552727568) (lf 134148204118120) (lf 32437673631771)) (node (lf 4094074909) (lf 7600770212876601507868) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164759) (lf 7748272099076415275020) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280234678) (lf 945864778902454298) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 7305712385186817523750) (lf 11074117765)) (node (lf 26940786647049) (lf 837761900606865448) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 8043618181331607306286) (lf 1646665) (lf 1646665)) (node (lf 6376087639) (lf 7748308128972945932302) (lf 6376087639) (lf 6376087639))) (node (node (lf 112710479126669) (lf 3309875) (lf 13556842570) (lf 112710479126669)) (node (lf 11879702697) (lf 900819991971561526) (lf 11879702697) (lf 11879702697)) (node (lf 130306155323589) (lf 1062957271447273505) (lf 130306155323589) (lf 130306155323589)) (node (lf 974919) (lf 1098956382189453326) (lf 974919) (lf 974919))) (node (node (lf 14295474323) (lf 3309933) (lf 9076743947946906239044) (lf 14295474323)) (node (lf 135802505322647) (lf 1117010366271782998) (lf 135802505322647) (lf 135802505322647)) (node (lf 185823505596499) (lf 747672311913824264) (lf 185823505596499) (lf 185823505596499)) (node (lf 16443662515) (lf 9002920917566147346454) (lf 16443662515) (lf 16443662515))) (node (node (lf 51129237069837) (lf 810737553325326360) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 8043591149838238384156) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 76973196132364) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 1126034055449444378) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13745036271621) (lf 3375377) (lf 8707773021182350671910) (lf 13745036271621)) (node (lf 828759099802157192) (lf 810742501865848876) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119310502125705) (lf 9298077857433082495048) (lf 119310502125705) (lf 119310502125705)) (node (lf 14967038111) (lf 738668411193950222) (lf 14967038111) (lf 14967038111))) (node (node (lf 81605370651179753903570950) (lf 3522881) (lf 16778215528) (lf 81605370651179753903570950)) (node (lf 133602945179827) (lf 954865386523361338) (lf 133602945179827) (lf 133602945179827)) (node (lf 52232104534031) (lf 7231754255613330292744) (lf 52232104534031) (lf 52232104534031)) (node (lf 137454793089226) (lf 6567779563046216957974) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 47830836371463) (lf 3449251) (lf 945864780781600838) (lf 47830836371463)) (node (lf 8120639529) (lf 5829855753602429288464) (lf 8120639529) (lf 8120639529)) (node (lf 14295916741) (lf 7305712368694143107080) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028069) (lf 1125990074983677978) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86441664369572614550798350) (lf 756694358065217564) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 8043735265026314502172) (lf 12819292319) (lf 12819292319)) (node (lf 9150562459341049888920) (lf 107761535320076) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034555501002938) (lf 134151425392676) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 900812294115631236) (lf 3244315) (lf 9076861025044543668262) (lf 900812294115631236)) (node (lf 1062952877965025444) (lf 1144008874291871788) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1486237360290619402) (lf 1062938032812687382) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1810649) (lf 108861181181966) (lf 1810649) (lf 1810649))) (node (node (lf 1187857) (lf 3375437) (lf 7453376416366379712562) (lf 1187857)) (node (lf 12148170917) (lf 1080973872671359048) (lf 12148170917) (lf 12148170917)) (node (lf 8191291231262545068174) (lf 8707502788712033533960) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 747680008897871894) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386419859607) (lf 3539325) (lf 1098989367538286666) (lf 963870386419859607)) (node (lf 34638576115739) (lf 6641539518842936737816) (lf 34638576115739) (lf 34638576115739)) (node (lf 65426781003799) (lf 945830695518486536) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 15838576666) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319065) (lf 981891931620196380) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 6862999530218191224862) (lf 1564833) (lf 1564833)) (node (lf 122610245066955) (lf 7453367388276404027404) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067180221) (lf 8707755005684329529380) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1089541) (lf 1153061708849987774) (lf 97867675353126) (lf 1089541)) (node (lf 3691372583) (lf 963877533244899358) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167502018) (lf 8043735266125826129950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832853205) (lf 1125976880844701708) (lf 14832853205) (lf 14832853205))) (node (node (lf 24740957888517) (lf 3457321) (lf 134153572876356) (lf 24740957888517)) (node (lf 3288719405) (lf 918841538447507508) (lf 3288719405) (lf 3288719405)) (node (lf 59929625468941) (lf 2105448) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906676901) (lf 891790798524825614) (lf 15906676901) (lf 15906676901))) (node (node (lf 7674638256168252850312) (lf 3359067) (lf 1125997771565678642) (lf 7674638256168252850312)) (node (lf 93696104730989123407757334) (lf 1135020366734786638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027432137) (lf 90169080578056) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991999184976) (lf 9002812831175090257942) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 50031738724379) (lf 954852740864573456) (lf 1126035154961088622) (lf 50031738724379)) (node (lf 8389107741) (lf 8855148809891132719132) (lf 8389107741) (lf 8389107741)) (node (lf 135804116066455) (lf 9076437672385918910476) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 1126008766681628698) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 9002812839971183280166) (lf 13221798021)) (node (lf 89464347826477860678565896) (lf 918841537642201128) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 40136939708425) (lf 7896107283534492270646) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376054863) (lf 738668406630465550) (lf 6376054863) (lf 6376054863))) (node (node (lf 7526974222789667537028) (lf 3424565) (lf 135253487173706) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 927848737836482614) (lf 11879686289) (lf 11879686289)) (node (lf 121509793800333) (lf 111061479784522) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161865) (lf 9003074035555431710734) (lf 7584161865) (lf 7584161865))) (node (node (lf 14295670941) (lf 3457393) (lf 1107993268392362052) (lf 14295670941)) (node (lf 9076653869361651925142) (lf 1144031966183538774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929206032956583854226) (lf 97865662087176) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 1062931982680129558) (lf 16846315731) (lf 16846315731))) (node (node (lf 12684861581) (lf 900809545872900120) (lf 12684861581) (lf 12684861581)) (node (lf 8523341883) (lf 7527109337371195686940) (lf 8523341883) (lf 8523341883)) (node (lf 5973286937) (lf 7453223273088327909388) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 747687705076613156) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 40134926082057) (lf 3490065) (lf 945847188192903206) (lf 40134926082057)) (node (lf 59927477723173) (lf 900827139401121836) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 137449759055994) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 778333) (lf 6567788565847425204238) (lf 778333) (lf 778333))) (node (node (lf 113809185431691) (lf 3260741) (lf 137454792163436) (lf 113809185431691)) (node (lf 8929061900174174208146) (lf 1080966176089964602) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644900102929465414) (lf 8707493781512778776584) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 738672809240461334) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777031044749778950) (lf 3187075) (lf 108859033976902) (lf 10256777031044749778950)) (node (lf 12416639129) (lf 6862891436130552741904) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 7305793433487435923464) (lf 16443449557) (lf 16443449557)) (node (lf 136905641074869) (lf 945847186716147738) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 855771900802154638) (lf 819744752848519196) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114325151) (lf 9150566931048665137180) (lf 17114325151) (lf 17114325151)) (node (lf 51133398212635) (lf 9396092940) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 7305712384087305895972) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006739467) (lf 3375389) (lf 9224480013630762303526) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 900815593925050414) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410416439435) (lf 108860308766746) (lf 120410416439435) (lf 120410416439435)) (node (lf 1777825) (lf 129751902421006) (lf 1777825) (lf 1777825))) (node (node (lf 82209907356971112272592904) (lf 3539277) (lf 7748542335944778924082) (lf 82209907356971112272592904)) (node (lf 12685058213) (lf 1144024267454660680) (lf 12685058213) (lf 12685058213)) (node (lf 999912930287337614) (lf 6124994647185017716744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298240007368016167116) (lf 97866601611286) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330573015638421454856) (lf 3441023) (lf 9003074068540780544074) (lf 10330573015638421454856)) (node (lf 11585104751533025091634) (lf 6715371531134182948888) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 103367511432038939215151126) (lf 74774173515784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672243) (lf 16778215450) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1466531) (lf 1144003926019784732) (lf 1466531) (lf 1466531)) (node (lf 1515697) (lf 7379517371482252951582) (lf 1515697) (lf 1515697)) (node (lf 999920078253867210) (lf 7748524300655548481548) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9445872513900345000124) (lf 8707773020082839044132) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 141837671120900) (lf 115457138711704186634747998) (lf 945846089083928612) (lf 141837671120900)) (node (lf 1315079681179164676) (lf 819744752982736926) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1630403) (lf 7822257243650597011486) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 7748542315054057996300) (lf 1810525) (lf 1810525))) (node (node (lf 5033385995) (lf 3522845) (lf 11946229810) (lf 5033385995)) (node (lf 61027123585039) (lf 963865988708352046) (lf 61027123585039) (lf 61027123585039)) (node (lf 8634058124478159274122) (lf 801730902282879012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1876163) (lf 7305712371992677990414) (lf 1876163) (lf 1876163))) (node (node (lf 97316511015053) (lf 3227987) (lf 945853785262669874) (lf 97316511015053)) (node (lf 31339772796967) (lf 981896879892283468) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465169) (lf 7453160220494521352200) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007367613317292) (lf 10067181590) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12416393367) (lf 734172510832263184) (lf 115456103743570) (lf 12416393367)) (node (lf 137451571470514) (lf 7896017195049270280216) (lf 137451571470514) (lf 137451571470514)) (node (lf 135804250415303) (lf 9003074032256896827400) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421719) (lf 1125997771565187098) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630618117) (lf 2105599) (lf 11140923430) (lf 4630618117)) (node (lf 100067236438178) (lf 1134996726899245086) (lf 100067236438178) (lf 100067236438178)) (node (lf 1630279) (lf 9371927861033094037534) (lf 1630279) (lf 1630279)) (node (lf 16980353237) (lf 1107962482066833420) (lf 16980353237) (lf 16980353237))) (node (node (lf 81000834017446539126980612) (lf 3522861) (lf 13288407110) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 981883685752750132) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 2105454) (lf 114912724082829) (lf 114912724082829)) (node (lf 909417) (lf 909805197436993550) (lf 909417) (lf 909417))) (node (node (lf 12013723795) (lf 3440993) (lf 9076689904751377694788) (lf 12013723795)) (node (lf 135802102669463) (lf 1080980469741125716) (lf 135802102669463) (lf 135802102669463)) (node (lf 16174948497) (lf 738665112659066888) (lf 16174948497) (lf 16174948497)) (node (lf 140753663525072) (lf 882787997719232534) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 10404224882845128286218) (lf 1134996725959720976) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058221) (lf 8043537106642709839900) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061472918) (lf 8707538819708075819020) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775325369) (lf 1098993765584617498) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 7748524314949199642662) (lf 2617368583)) (node (lf 101716168335497) (lf 981877088682983464) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 8043735281518988918842) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523603999) (lf 909805195020681230) (lf 8523603999) (lf 8523603999))) (node (node (lf 1171471) (lf 3391803) (lf 134154512400466) (lf 1171471)) (node (lf 8855234388183685070992) (lf 1116992774085738550) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8707800064226900869260) (lf 129753177505900) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642313) (lf 10066542614) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 954862087519223940) (lf 3277173) (lf 9224480030123436720196) (lf 954862087519223940)) (node (lf 3825655849) (lf 1117024659922944112) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158341) (lf 9127657480) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 1107967979624972310) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 17044242358287) (lf 981874339165716504) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341871) (lf 9297996768450533867548) (lf 8523341871) (lf 8523341871)) (node (lf 14564384921) (lf 7305658327697637818380) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140443) (lf 107763145932836) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 110512261111941) (lf 3326231) (lf 1062940778773151782) (lf 110512261111941)) (node (lf 130304007577765) (lf 954870334929666092) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 76974471888908) (lf 1663051) (lf 1663051)) (node (lf 1056857) (lf 747675610448707598) (lf 1056857) (lf 1056857))) (node (node (lf 113811198697611) (lf 3539273) (lf 137455329034356) (lf 113811198697611)) (node (lf 64324987412517) (lf 918844288233209928) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858300559) (lf 6051171642093026263048) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091627) (lf 91269531746326) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118209782161559) (lf 3342715) (lf 1107994367904038982) (lf 118209782161559)) (node (lf 12416524441) (lf 8043618164838932889616) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 891787499989942280) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618382004) (lf 1125991174495322138) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1318945) (lf 918823944650850332) (lf 1318945) (lf 1318945)) (node (lf 499761) (lf 7895963155152276619294) (lf 499761) (lf 499761)) (node (lf 67626072694859) (lf 137448349712396) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419772) (lf 9224173767756588924964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1597573) (lf 140204578889951) (lf 90167336304676) (lf 1597573)) (node (lf 8412490009117514285188) (lf 900827138461597726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 9150422816960100646942) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869853) (lf 9076707888363561631756) (lf 6241869853) (lf 6241869853))) (node (node (lf 111060205011083) (lf 3522847) (lf 137450899849266) (lf 111060205011083)) (node (lf 105015105872015) (lf 1135002774548742190) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710789) (lf 13288611910) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925283) (lf 801718806379905038) (lf 1925283) (lf 1925283))) (node (node (lf 97316510998665) (lf 3391829) (lf 9224317890641246437426) (lf 97316510998665)) (node (lf 34638307680279) (lf 1135019269370642508) (lf 34638307680279) (lf 34638307680279)) (node (lf 7583965257) (lf 9002686722688942260232) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574767) (lf 135249997512726) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12416393353) (lf 783715955024183312) (lf 129749754937448) (lf 12416393353)) (node (lf 4094124077) (lf 6862900449926877265948) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068499) (lf 6124958620587021942796) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371822262) (lf 1107993268392067098) (lf 1144050661371822262) (lf 1144050661371822262)))) (node (node (node (lf 11074084997) (lf 3162371) (lf 135251071254566) (lf 11074084997)) (node (lf 22542605918217) (lf 783718705078321192) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263121064130) (lf 8043618180232095678508) (lf 113263121064130) (lf 113263121064130)) (node (lf 16980353181) (lf 82472901722126) (lf 16980353181) (lf 16980353181))) (node (node (lf 112710479093899) (lf 3195187) (lf 135253218738246) (lf 112710479093899)) (node (lf 7583703057) (lf 1135006073083625524) (lf 7583703057) (lf 7583703057)) (node (lf 130306960629963) (lf 16778272890) (lf 130306960629963) (lf 130306960629963)) (node (lf 974959) (lf 9076743918260092289038) (lf 974959) (lf 974959))) (node (node (lf 12147957907) (lf 3539297) (lf 909834884250943556) (lf 12147957907)) (node (lf 135801968418967) (lf 1144030864524427348) (lf 135801968418967) (lf 135801968418967)) (node (lf 1522266157846528083) (lf 7231871349203642138632) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577896691) (lf 9076689879462610255894) (lf 16577896691) (lf 16577896691))) (node (node (lf 10404369013426501148682) (lf 756694357796782104) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091053) (lf 6862972507520915324956) (lf 16980091053) (lf 16980091053)) (node (lf 5973401673) (lf 801717702841548812) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 135247849914394) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 9076689888258703278118) (lf 4765048839)) (node (lf 792726454291169416) (lf 1134999476013858856) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119310502125765) (lf 9298140900131284402234) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967070879) (lf 6125057700878335901710) (lf 14967070879) (lf 14967070879))) (node (node (lf 43432789794823) (lf 3440961) (lf 901224) (lf 43432789794823)) (node (lf 168229171789875) (lf 900827140340645946) (lf 168229171789875) (lf 168229171789875)) (node (lf 1695823) (lf 6124949611188743929864) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 1107967979624284182) (lf 16846266603) (lf 16846266603))) (node (node (lf 47830836387863) (lf 3375481) (lf 909835983762571334) (lf 47830836387863)) (node (lf 3825639449) (lf 1144050655733727352) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 135249057988616) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675407238955171892) (lf 909817289648668698) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 52228882915343) (lf 1144003925751349272) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 8043699236229295472668) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 747674511339733004) (lf 16711885001) (lf 16711885001)) (node (lf 140204578660539) (lf 11006705700) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 110512261243017) (lf 3473689) (lf 1125991174495862822) (lf 110512261243017)) (node (lf 130303739076749) (lf 1080958479508570156) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175256455500821782538) (lf 10067386390) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1827033) (lf 9224119712466432475150) (lf 1827033) (lf 1827033))) (node (node (lf 927837190414786698) (lf 3260747) (lf 882803390479368242) (lf 927837190414786698)) (node (lf 11363716799950966136882) (lf 963880282359513160) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609439694991) (lf 7305550239107557474312) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091621) (lf 7453232285785140805654) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 819742003801809042) (lf 3441021) (lf 8707809069770579001418) (lf 819742003801809042)) (node (lf 1531963) (lf 8043483061248158040088) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 8707773004689676255240) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023543) (lf 13556596762) (lf 2023543) (lf 2023543))) (node (node (lf 270353) (lf 954870333855924252) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 6862972508620426952734) (lf 1564861) (lf 1564861)) (node (lf 104576584825608357357895706) (lf 8707664920497642422284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 882795694300626980) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1335443) (lf 1153061709118619838) (lf 1107975676206366756) (lf 1335443)) (node (lf 30239724216359) (lf 954852741804097566) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459212463588810756) (lf 8043681222930297585694) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8389369933) (lf 1062926485121990668) (lf 8389369933) (lf 8389369933))) (node (node (lf 24740957921293) (lf 3309861) (lf 13154189380) (lf 24740957921293)) (node (lf 104465417232526) (lf 900818892459933748) (lf 104465417232526) (lf 104465417232526)) (node (lf 44535388872717) (lf 852001) (lf 44535388872717) (lf 44535388872717)) (node (lf 1089999767986520226) (lf 8707745986390446866446) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 6493974569610265067656) (lf 3359063) (lf 1062947375977168946) (lf 6493974569610265067656)) (node (lf 65424633159703) (lf 981897979403911246) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448521) (lf 891787497707880456) (lf 14027448521) (lf 14027448521)) (node (lf 69826438094895) (lf 7748434234160559046678) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 50029859676187) (lf 900809545336029200) (lf 135247849963624) (lf 50029859676187)) (node (lf 8389107765) (lf 7822131141761518780444) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 639588119879991308) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 108858631045146) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 7748434242956652068902) (lf 13221601413)) (node (lf 57727112224777) (lf 900812295390167080) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 7896026217641687826484) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376087631) (lf 675618016410648590) (lf 6376087631) (lf 6376087631))) (node (node (lf 112711552868493) (lf 3326259) (lf 129755928952906) (lf 112711552868493)) (node (lf 11879702673) (lf 900827140072210486) (lf 11879702673) (lf 11879702673)) (node (lf 114912724033677) (lf 1126007669787672644) (lf 114912724033677) (lf 114912724033677)) (node (lf 974887) (lf 1107963581578412046) (lf 974887) (lf 974887))) (node (node (lf 12147990681) (lf 3285391) (lf 9224317900536851087428) (lf 12147990681)) (node (lf 135801968320663) (lf 1135024764781297750) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410953392339) (lf 747672312316477448) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846348531) (lf 945838392099880982) (lf 16846348531) (lf 16846348531))) (node (node (lf 10478164998020239958042) (lf 819744752580083736) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341815) (lf 6863008536317934354460) (lf 4228341815) (lf 4228341815)) (node (lf 8120901717) (lf 90169349013516) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979483) (lf 91270471270436) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 22541666230281) (lf 3408145) (lf 909818391576526886) (lf 22541666230281)) (node (lf 1417261) (lf 819749701120606252) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 8043735291414593568844) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114587343) (lf 8707601871202370748430) (lf 17114587343) (lf 17114587343))) (node (node (lf 81605370723237347941498886) (lf 3547567) (lf 15838593132) (lf 81605370723237347941498886)) (node (lf 6863008549520194945170) (lf 963872585778118714) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 61028197556239) (lf 7305541231908302716936) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 7305649325995941199894) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3473785) (lf 9076743949046417866822) (lf 47832447049751)) (node (lf 8120639513) (lf 6420151563962208682000) (lf 8120639513) (lf 8120639513)) (node (lf 16443416787) (lf 801715507442368520) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 11140382746) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614550765582) (lf 774708756574732316) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325175) (lf 9298113862040845713436) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 108861046964236) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 135250937036836) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 900812294652502148) (lf 3277083) (lf 1098969576329035814) (lf 900812294652502148)) (node (lf 1062946280693858444) (lf 810743601377476654) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120410416455883) (lf 88520753266710) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810641) (lf 111060204470286) (lf 1810641) (lf 1810641))) (node (node (lf 9346855575561) (lf 3440973) (lf 891810589734125618) (lf 9346855575561)) (node (lf 16443154611) (lf 1117002669690388552) (lf 16443154611) (lf 16443154611)) (node (lf 936862535504150670) (lf 639585921259388936) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104127590605) (lf 9002758787979561713686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870386419851410) (lf 3359103) (lf 1107996566927245386) (lf 963870386419851410)) (node (lf 67624193450035) (lf 6862900447727854010392) (lf 67624193450035) (lf 67624193450035)) (node (lf 52232641372183) (lf 8707809033486695284744) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528440148023) (lf 901146) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319057) (lf 1080953531236483100) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 7896017198347805163550) (lf 1548473) (lf 1548473)) (node (lf 138003676356819) (lf 882782499758440460) (lf 138003676356819) (lf 138003676356819)) (node (lf 139104664527069) (lf 891802893555384356) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 872488965) (lf 1056895) (lf 107763280150566) (lf 872488965)) (node (lf 3691307015) (lf 981874339568369694) (lf 3691307015) (lf 3691307015)) (node (lf 7822338331541218279556) (lf 8043744273325080887326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853197) (lf 1062926485256241164) (lf 14832853197) (lf 14832853197))) (node (node (lf 42333143932933) (lf 3522857) (lf 135253084520516) (lf 42333143932933)) (node (lf 3288719401) (lf 927840490224205876) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114947084) (lf 15839010924) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547845) (lf 891790798927478798) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638256168252833928) (lf 3391835) (lf 9076897060438632464434) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 1144027565989544014) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948557) (lf 6567779555349635563528) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991998988336) (lf 9076599807470062682134) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 32437673615371) (lf 963859940119330832) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107381) (lf 9150296715071022415900) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 6124994649384040972300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 111058056986650) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 7748515307749944885286) (lf 1006706695)) (node (lf 97318121824421) (lf 927833893154439208) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745223) (lf 8043681238323460374586) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523604055) (lf 747675606019424270) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046280383705464964) (lf 3506485) (lf 137452510462026) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 954863187500105782) (lf 16174686381) (lf 16174686381)) (node (lf 130305886822541) (lf 111058056986657) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161833) (lf 9224434964440348983310) (lf 7584161833) (lf 7584161833))) (node (node (lf 810733705035399300) (lf 3482023) (lf 1126007667170279492) (lf 810733705035399300)) (node (lf 9076626847213796245654) (lf 1080983768276009050) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8929206034056095482002) (lf 107761266884616) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 82470754910230) (lf 16846315699) (lf 16846315699))) (node (node (lf 14832345229) (lf 918823944382414872) (lf 14832345229) (lf 14832345229)) (node (lf 4228309039) (lf 7822257242551085383708) (lf 4228309039) (lf 4228309039)) (node (lf 8120901657) (lf 8707601870102859120652) (lf 8120901657) (lf 8120901657)) (node (lf 1702428837122097210) (lf 747687705479266340) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 79791760533807327459983364) (lf 3522833) (lf 8707809049979369701414) (lf 79791760533807327459983364)) (node (lf 59926403915789) (lf 918828892922937388) (lf 59926403915789) (lf 59926403915789)) (node (lf 936859236700815496) (lf 630578723279699976) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 778329) (lf 7231871352502177021966) (lf 778329) (lf 778329))) (node (node (lf 96217938927759) (lf 3293509) (lf 16375513198) (lf 96217938927759)) (node (lf 8929061901273685835922) (lf 1116994973108994106) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100948774286038799349235726) (lf 630578722004631560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 738672809643114518) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777044238889312262) (lf 3219847) (lf 1098987168515031110) (lf 10256777044238889312262)) (node (lf 16711622839) (lf 8043483056850111528976) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 7453367386077380771848) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 91266444738586) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 999887088878010510) (lf 837759151358033948) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 516153) (lf 9298140883638609985564) (lf 516153) (lf 516153)) (node (lf 67626206978075) (lf 129751768203276) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084845) (lf 7453286336677250744356) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1812045835) (lf 3391773) (lf 107764085456946) (lf 1812045835)) (node (lf 1433647) (lf 900827139535339566) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226456770) (lf 10805379098) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1712289) (lf 9530359822) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849072140) (lf 3359055) (lf 909824988243640370) (lf 82209907429036952849072140)) (node (lf 16443220149) (lf 927853684363739212) (lf 16443220149) (lf 16443220149)) (node (lf 1712209) (lf 82472499068936) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 107762206408726) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330573028833030774806) (lf 3473791) (lf 1098989367538335818) (lf 10330573028833030774806)) (node (lf 94905178124558541550665754) (lf 7822176175558769311768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215052822) (lf 1098953083654569992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775538359) (lf 891810587452260378) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1351717) (lf 756694358199435294) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 8043600158137004769310) (lf 1515681) (lf 1515681)) (node (lf 1126021967399051474) (lf 891789699013197836) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872513899808129212) (lf 909817292064899108) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 1138821) (lf 115457138711704186634616894) (lf 9076743930354720194596) (lf 1138821)) (node (lf 1315079681447600132) (lf 837759151492251678) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1663171) (lf 7896044219945569435678) (lf 1663171) (lf 1663171)) (node (lf 6241869909) (lf 909804097522712588) (lf 6241869909) (lf 6241869909))) (node (node (lf 9597722763) (lf 3359007) (lf 129754318340146) (lf 9597722763)) (node (lf 11142328850567662002190) (lf 981880387217866798) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1679437) (lf 11946696754) (lf 1679437) (lf 1679437)) (node (lf 1876131) (lf 7453286324582622838798) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059469) (lf 3277139) (lf 8707809056576439468082) (lf 114908697059469)) (node (lf 31339772796951) (lf 1080976071694614604) (lf 31339772796951) (lf 31339772796951)) (node (lf 5436448841) (lf 7748308125674411048968) (lf 5436448841) (lf 5436448841)) (node (lf 8523751535) (lf 129752439291926) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563877015) (lf 734173610343907344) (lf 1108000964973756498) (lf 14563877015)) (node (lf 137451705688242) (lf 7896026202248525037592) (lf 137451705688242) (lf 137451705688242)) (node (lf 119311441649815) (lf 9224434961141814099976) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421687) (lf 909834881834975258) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630814725) (lf 2105597) (lf 129753513033766) (lf 4630814725)) (node (lf 1384489) (lf 1135014319085289502) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 9372026940224896368670) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832803997) (lf 9224470992137856385036) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017453136196747268) (lf 3359023) (lf 129755660517446) (lf 81000834017453136196747268)) (node (lf 7583703085) (lf 981891933230809140) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849541) (lf 16375881844) (lf 121509793849541) (lf 121509793849541)) (node (lf 974953) (lf 945833994053369870) (lf 974953) (lf 974953))) (node (node (lf 14161207443) (lf 3473761) (lf 7748542345840383574084) (lf 14161207443)) (node (lf 105015642841255) (lf 1117009266760155220) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855378520966094717072) (lf 738665113061720072) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140753663525040) (lf 9076680872263355498518) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10404368998033204142090) (lf 1144003925214478352) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685058205) (lf 6862963500321660567580) (lf 12685058205) (lf 12685058205)) (node (lf 9076798001593970114710) (lf 9076473701182937939980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641107641) (lf 129749620686874) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 891803992664358950) (lf 4764852231)) (node (lf 101716168319113) (lf 981891932425502760) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877768) (lf 8043744288718243676218) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967070935) (lf 945833992576516110) (lf 14967070935) (lf 14967070935))) (node (node (lf 25840603766799) (lf 3350935) (lf 135254024044626) (lf 25840603766799)) (node (lf 1466419) (lf 1135007172595253302) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 1126029660020228204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642281) (lf 801723200399687702) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 954862087519273092) (lf 3309941) (lf 7748542346939895201862) (lf 954862087519273092)) (node (lf 3825655833) (lf 1135039058432458864) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230546) (lf 129751499767816) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528305913909) (lf 9076897045045469675542) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 34636696870935) (lf 1080953530968047640) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341855) (lf 9371783744745506291740) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 7748380185467472363532) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140411) (lf 108862657576996) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 92919001391241) (lf 3375385) (lf 91266847932454) (lf 92919001391241)) (node (lf 130304007577741) (lf 963864889196724268) (lf 130304007577741) (lf 130304007577741)) (node (lf 50033081294923) (lf 747675612126429198) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056849) (lf 8707610878401625505806) (lf 1056849) (lf 1056849))) (node (node (lf 113811198828687) (lf 3162443) (lf 137455463252086) (lf 113811198828687)) (node (lf 64325255864357) (lf 927851485340483656) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858267791) (lf 6124958618387998687240) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873101) (lf 6567788570245471715350) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100615985488019) (lf 3375485) (lf 1126008766681956422) (lf 100615985488019)) (node (lf 16711622825) (lf 7822320286348798918672) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 8707754990291166740488) (lf 1761367) (lf 1761367)) (node (lf 9150688575524852891828) (lf 11945787418) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 270367) (lf 918841536836894748) (lf 270367) (lf 270367)) (node (lf 466993) (lf 8043537107742221467678) (lf 466993) (lf 466993)) (node (lf 50033349713947) (lf 7305712370893166362636) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 7305793448880598712356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1204363) (lf 140204578889919) (lf 1107975676206317604) (lf 1204363)) (node (lf 8412526037914533249156) (lf 918823944785068062) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336097181701) (lf 9297996769550045495326) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241820749) (lf 8707809035685718540300) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3178789) (lf 108864805060676) (lf 1155085)) (node (lf 855780697969049742) (lf 1144009973803499566) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 42336231399437) (lf 13557309514) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990851) (lf 7453367389375915655182) (lf 1990851) (lf 1990851))) (node (node (lf 114908697043081) (lf 3424597) (lf 97863917699122) (lf 114908697043081)) (node (lf 30239992635415) (lf 1144026466477916236) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436416017) (lf 9076473698983914684424) (lf 5436416017) (lf 5436416017)) (node (lf 62129856700463) (lf 137449020801046) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14563877001) (lf 810737552788455440) (lf 1099008059235991656) (lf 14563877001)) (node (lf 4094124061) (lf 7379409283991684235292) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164807) (lf 78074720927756) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028513516011702) (lf 1126007667169984538) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 137450094542886) (lf 13221568645)) (node (lf 57727112241189) (lf 810740302842593320) (lf 57727112241189) (lf 57727112241189)) (node (lf 117661167575234) (lf 7527172396562072010796) (lf 117661167575234) (lf 117661167575234)) (node (lf 9298154428528259072156) (lf 7305586271203111387150) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 112709673787525) (lf 3227955) (lf 137452242026566) (lf 112709673787525)) (node (lf 91882494582086001678942224) (lf 1144013272338382900) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121509793849485) (lf 891820483057057825) (lf 121509793849485) (lf 121509793849485)) (node (lf 909383) (lf 1062927584633618446) (lf 909383) (lf 909383))) (node (node (lf 14295441555) (lf 3178861) (lf 9224281871739832057924) (lf 14295441555)) (node (lf 105015642742935) (lf 981902377450422358) (lf 105015642742935) (lf 105015642742935)) (node (lf 185823237144659) (lf 7305658325498614562824) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846332147) (lf 909809595080851478) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286173) (lf 774708756306296856) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 8043564128240474112028) (lf 16980091037) (lf 16980091037)) (node (lf 8120901719) (lf 882782497342177292) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315055288) (lf 134148204118042) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1122313) (lf 3211535) (lf 7748542329347709157414) (lf 1122313)) (node (lf 828755251310133384) (lf 1144006675268616232) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 9371927876426256826426) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967038159) (lf 90169483231246) (lf 14967038159) (lf 14967038159))) (node (node (lf 43433863667727) (lf 3473729) (lf 16375513192) (lf 43433863667727)) (node (lf 168229171806259) (lf 918836589504331834) (lf 168229171806259) (lf 168229171806259)) (node (lf 61028197556295) (lf 76974940848136) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 6125057705276382412822) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447000599) (lf 3408249) (lf 9224281872839343685702) (lf 47832447000599)) (node (lf 8120639541) (lf 1144052854756982908) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 137448081276936) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028083) (lf 945846087204503578) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 52231030431771) (lf 734173611149213724) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 9298077833243826683932) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 9076545758776975998988) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134042) (lf 129753378816036) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 756688309946753156) (lf 3490073) (lf 1062940778907402278) (lf 756688309946753156)) (node (lf 130304812884109) (lf 1116987276527599660) (lf 130304812884109) (lf 130304812884109)) (node (lf 1486230763086635018) (lf 88520753217558) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1827025) (lf 97866064740366) (lf 1827025) (lf 1827025))) (node (node (lf 927837191354318991) (lf 3293515) (lf 8707746006181656166450) (lf 927837191354318991)) (node (lf 11363716799950966136868) (lf 963880284506996808) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609439662223) (lf 7748272096877392019464) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091597) (lf 7748380190965030502422) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963857191877664914) (lf 3473789) (lf 1062960569982451786) (lf 963857191877664914)) (node (lf 33539064487963) (lf 6198817661073102192664) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426781003847) (lf 909801898902110216) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523817079) (lf 14093533210) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319071) (lf 963859940924637212) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 8043564129339985739806) (lf 1564857) (lf 1564857)) (node (lf 138003542139091) (lf 801717706868277260) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 7453376408669798318116) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1597587) (lf 9445881521099733975230) (lf 1125990074984284196) (lf 1597587)) (node (lf 30239321546759) (lf 954870333990141982) (lf 30239321546759) (lf 30239321546759)) (node (lf 1459212463857246212) (lf 8043699237328807100446) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6241755165) (lf 76973196771340) (lf 6241755165) (lf 6241755165))) (node (node (lf 42333143965709) (lf 3326245) (lf 129755526299716) (lf 42333143965709)) (node (lf 104465350049934) (lf 900827139937992756) (lf 104465350049934) (lf 104465350049934)) (node (lf 59929625468997) (lf 1319016) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443613413) (lf 882783599672721422) (lf 16443613413) (lf 16443613413))) (node (node (lf 7674566190327676371080) (lf 3408215) (lf 1098976173398802482) (lf 7674566190327676371080)) (node (lf 93694038668630720082395158) (lf 1080977171206242382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948559) (lf 74773770223624) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 801723204023762966) (lf 1974385) (lf 1974385))) (node (node (lf 32437539397643) (lf 918823943845543952) (lf 1108019656671527016) (lf 32437539397643)) (node (lf 4094009373) (lf 7895918118056491204636) (lf 4094009373) (lf 4094009373)) (node (lf 122609976533143) (lf 8707502790911056789516) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440393833) (lf 108859033698330) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1351813) (lf 3293443) (lf 801732000116785190) (lf 1351813)) (node (lf 89464347826474012186542088) (lf 900827139132686376) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 48933166964805) (lf 8043618184630142189620) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604059) (lf 675618016813301774) (lf 8523604059) (lf 8523604059))) (node (node (lf 112711552966797) (lf 3375413) (lf 13556891722) (lf 112711552966797)) (node (lf 16174686383) (lf 918834390481076278) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323533) (lf 108859033698337) (lf 130306155323533) (lf 130306155323533)) (node (lf 581671) (lf 1125977980356329486) (lf 581671) (lf 581671))) (node (node (lf 14295474329) (lf 3375473) (lf 1062957271447568452) (lf 14295474329)) (node (lf 7010591510958326464662) (lf 1135024766928781398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8043744303020015894674) (lf 9002758780282980319240) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 945838392502534166) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663781805736280076) (lf 837759151089598488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341807) (lf 8043600157037493141532) (lf 4228341807) (lf 4228341807)) (node (lf 5973385241) (lf 7231862344203410636812) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979451) (lf 6567788577942053109796) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 40133852274697) (lf 3440913) (lf 9076707902657212792870) (lf 40133852274697)) (node (lf 26941055082509) (lf 837764099630121004) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 9298113888429124780108) (lf 119310502109321) (lf 119310502109321)) (node (lf 14966972575) (lf 738668411596603406) (lf 14966972575) (lf 14966972575))) (node (node (lf 81605370723245044522893318) (lf 3178821) (lf 134156257230956) (lf 81605370723245044522893318)) (node (lf 8929061901273753084066) (lf 981886984287633466) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 61028197523471) (lf 7748263089678137262088) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 7453223278585886048278) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47832446984199) (lf 3506553) (lf 9224317901636362715206) (lf 47832446984199)) (node (lf 12416639157) (lf 7600743184681767469072) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 801715507845021704) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028021) (lf 801731996492808218) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 105014031999119) (lf 783715955829489692) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 8043744272225569259548) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978131) (lf 111060070252556) (lf 67626206978131) (lf 67626206978131)) (node (lf 9298289549712696230074) (lf 137449960325156) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 900812294652559497) (lf 3293467) (lf 1107976775717994534) (lf 900812294652559497)) (node (lf 1062952877965025420) (lf 819750800632234030) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 113813212455051) (lf 1107967980363235350) (lf 113813212455051) (lf 113813212455051)) (node (lf 1810593) (lf 115458251046926) (lf 1810593) (lf 1810593))) (node (node (lf 44533509398537) (lf 3457357) (lf 891810590136778802) (lf 44533509398537)) (node (lf 12416622757) (lf 1135017068199903304) (lf 12416622757) (lf 12416622757)) (node (lf 999913480378728590) (lf 675614712641273864) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104127590573) (lf 9076545764274534137878) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3383707) (lf 1126010965705162826) (lf 1253401)) (node (lf 67624193450011) (lf 7600770210677578252312) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426780905495) (lf 945830695921139720) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 16375513114) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 1116982328255512604) (lf 1351843) (lf 1351843)) (node (lf 1548465) (lf 8043591150937750011934) (lf 1548465) (lf 1548465)) (node (lf 138003676356811) (lf 8707745985290935238668) (lf 138003676356811) (lf 138003676356811)) (node (lf 139104664527037) (lf 7748542328248197529636) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 2483101701) (lf 1056893) (lf 108862791794726) (lf 2483101701)) (node (lf 100617059377319) (lf 981891931754414110) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 8855419026968287068190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353243) (lf 9003074034455920082956) (lf 16980353243) (lf 16980353243))) (node (node (lf 42334217805837) (lf 3391789) (lf 137452107808836) (lf 42334217805837)) (node (lf 3288719377) (lf 954862087988478004) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114897932) (lf 901153) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443547813) (lf 9076689875064563744782) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237139) (lf 3318163) (lf 891820485338775620) (lf 1237139)) (node (lf 135802102669491) (lf 963886879429279828) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027432081) (lf 7231862342004387381256) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 7305793441184017317910) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50029859659787) (lf 981874338628845584) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107373) (lf 9297870667660967264284) (lf 12685107373) (lf 12685107373)) (node (lf 8191327264458147414166) (lf 82472767504396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955257345633878072) (lf 1098989367538040858) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 882796793409601574) (lf 1543577607)) (node (lf 101716168335525) (lf 954855490918711336) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 8043699252721969889338) (lf 57729259986953) (lf 57729259986953)) (node (lf 6376054815) (lf 9529671694) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582794) (lf 3359031) (lf 14093713490) (lf 7527046286980976582794)) (node (lf 11879653521) (lf 963870386754863158) (lf 11879653521) (lf 11879653521)) (node (lf 130306960629901) (lf 1108000964973576225) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121032777) (lf 1098956382189502478) (lf 8121032777) (lf 8121032777))) (node (node (lf 954848893111255172) (lf 3506545) (lf 9224434994127162933316) (lf 954848893111255172)) (node (lf 9076653868811560468630) (lf 1117012565295038554) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 108860778528776) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 1098960780235964438) (lf 16309182643) (lf 16309182643))) (node (node (lf 14832607389) (lf 927831143637172248) (lf 14832607389) (lf 14832607389)) (node (lf 4228309023) (lf 8043618171436002656284) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 738667312084975628) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936633724986) (lf 9002758795676143108132) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 79791760605864921497911300) (lf 3211543) (lf 945847188595556390) (lf 79791760605864921497911300)) (node (lf 11068532865974057410572) (lf 918841537910636588) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 972888033719779464) (lf 747672313591545864) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 778321) (lf 7305658328797149446158) (lf 778321) (lf 778321))) (node (node (lf 113810124972175) (lf 3342661) (lf 16509747310) (lf 113810124972175)) (node (lf 1482805) (lf 1135009371618508858) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 9076428662987640897544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441600868396) (lf 9002749780780306956310) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 10256777044239291965446) (lf 3244411) (lf 1126008766681907270) (lf 10256777044239291965446)) (node (lf 12416622761) (lf 6198817656675055681552) (lf 12416622761) (lf 12416622761)) (node (lf 14832804037) (lf 7748515291257270468616) (lf 14832804037) (lf 14832804037)) (node (lf 139104664330421) (lf 91266847391770) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 999903581619609750) (lf 878304192388087836) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 516145) (lf 9371927859933582409756) (lf 516145) (lf 516145)) (node (lf 67626341195859) (lf 9396142092) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732084829) (lf 7748434241857140441124) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 5033271307) (lf 3440925) (lf 108863597101106) (lf 5033271307)) (node (lf 61026184060967) (lf 918829992434565166) (lf 61026184060967) (lf 61026184060967)) (node (lf 8043708269824413548682) (lf 10805428250) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9445732885817342951584) (lf 134149948997646) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82209907429036952849072136) (lf 3457359) (lf 8707773027779420438578) (lf 82209907429036952849072136)) (node (lf 16443154597) (lf 954875282128011340) (lf 16443154597) (lf 16443154597)) (node (lf 5436465229) (lf 6567716504954852261896) (lf 5436465229) (lf 5436465229)) (node (lf 8855504637150434525356) (lf 108861718052886) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84628054252200188107210760) (lf 3506559) (lf 1107996566927294538) (lf 84628054252200188107210760)) (node (lf 104466222637234) (lf 7895963151853741735960) (lf 104466222637234) (lf 104466222637234)) (node (lf 119311441748167) (lf 1107960283043528712) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672215) (lf 97863514603546) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29140078370853) (lf 774708756708950046) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 7379535385880762466334) (lf 1450145) (lf 1450145)) (node (lf 1126021967399051466) (lf 8707754992490189996044) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445872510601273245884) (lf 9224281854147646013476) (lf 9445872510601273245884) (lf 9445872510601273245884)))))))
set_option maxRecDepth 524288 in
private def p41476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50a22fc5250586046a22ec45d0cf2117a978c51b0c3a19fa38fc8230e3d4bbe2918118a5db1d7c31287faa5d7209c1b187570f594ba61cd87e8828f221c4334141828e00240a052e78d32107a972c69908454b8e2e0864f0a2a19fa24fc40d0a0e127a970c1e709fe033c949c669252607527c2c1a10f720b247c244458b66103422252df83d20e3c0cd81b4837307b404b861703714b760f48397012a06e28edc81f0c221d243f541a5800a476c0d252db8e62102409185550a7521661aa85bd0cd221640be52d9811211fa96bc039003149de0f683550b7a49dc07f4421883a108434c84c6927724ec20a52d5811213da969c35304754b46255808901754b3e46a88e4a59b24fc42dc92b10b54b2e156851101f94a6630c929925761faa964c405005e113c20f52c783d60d542de817d253e1e7a962c61907361fac0da92bb92e2220e495888297bf1cb434a4bc78d3a1a525d0d2bb17be2f1c0d08ba0a5774aec6088195189d4b0e2028694911b10642654845908a2232960c6c706a64afe8f28720a57b113c03952bb8336064c61252b986f2471a95bc2ff04e14ace227807090fb07a443e483f907e4aca43ec18110fa06d295ac02b00314ace4878546a5630e6c30c87e724e21e6a957c6a108414ab61cd8619255707a40dc489b927a226a947c1eb251d4aa61549278a54f0fac0bf88cd10d7254c43552a5919a0faa93cc1eb24f14a8e435895310ad22fe4bb88bea46b48d40db52a186aa1e6c0c0929f92ae21be495886ea53b022c00c529b82ca47da94cc39b03714a5e0918538a4e71d1493952958cd203f44208926a527221c49052918cd221664358953124921064208858926f24dc443c977110d49a6934890ea51f060443e81b8917722ec176528d8306047c0b8528b83ee1a7c107528982761d82943c41724d749ac102485d908a2172942c69f05fe00dc1085283882624ee935820290fb21f44b588688e0b210449d47018e0a1a0438048e392aa1dae49e88e28ecb1dac3418764a50300a400c493991c2254c49c489d908a227293fc039084549f60108412a4f7022400c5279820249de42b883f10d6060293ac2ad0a221c82939c3950fd549c64a7896992d625a2937c7430b6a18443cf926d8a8e24344a7526b912a237648f88dc917722ec934c95312d9499e4228870a4cb08241255263810611ba930c533120f00144838935106501860028061105a211e4ad8846a4bf209432a867ea4bb18840e0525b879a078292cc60d0c6649525d5d25907220e345d55259974e0e645e2525787d61e744a888cca497146c9255255a46a06e2494c66912521522928c66924a2201a929c669101649464ba8920a49307c431092488a6f14dc2fd51a187f60fbc8d04b71819603245b8524f8e5e1a52926c2b104ed492e20c845aa493192433f5241880614543248b81248219fc23a85c7084548864159220a48f106431184c28e5720ac3954b818c3618742114b7796ee031c5c048cb91960faa920c515248219fa29bc5370a721cec2ff4df58d5637d2922c403084148be91783eaa48707dc0fc824883bb07bc0ee5241889a13ca91fc73905b548f64ba887aa4771cd43c55239908a24b291bc21f066d254641f8950a46b19a443e896b1245227e4b5889e85d30ed4174523383e218ac05b81c09253248c486c96b1219210e42189290cd123e649588f8a4630d0c3bb83eb101648be464897592ee25d242fc95d10bd48b6124822583f208927ffd0090bce3ffa174c38b06860b241f5922d05d122e64b588b8a45b22e44b588caa45717343d752298a62489e0d6890510e7252c439522586f241f2911c69b04ed4886290872aa43f1b34381521d8d9a1bfa90dc2b9074a082413852198412094a90bc9531175485639a8694a4270824908c3a50601483e1af813c83b707bc0ed520d8b8e482e28d92098832118a903c6cd0d29481632685fa991718a43ff4c879916321c20052038da21a52900c3c906fd47fe2028018a3fb07dc17b823f041d478e20191e291d714cc475885ea3f7172c8fb51f98d321a520c8c1f30b9e06428fbc1f30321213e427895d11d147d623891f3912e24128f8c91f12c547be1cd91e8a3db101c00c51eb92962142405c81d101547a640f861907d606e446591e792d621f28f2c3eb127624f446746df903e208c36f51e38aa614ea41ac003035a21d441a88ed08e54786482895f9296257a8efc6ab2109477634f8694922b1ce434a490992ee245247ec97711f910c62028430907324243a68839128d24be4ad892e90c324d443051b7a36e11ca418c8310009476e8da8872a387021c8e14837800a20e441b51d992ba213a8ebc037003123ae4ae8902912f252c475483d907a225a8eac1fb06fd474e20380350956108a8e8c8d71201469600291a5040d473e16691c50a61473648f8908a39724d448351c9823e00628e3c533059e4716484891f1165470e01a8018a3830c4416751bb824646ea8dfc8ab111f256c44751bd85ca0b32425c95b109546ee01c8553028922c649a88b0a37311c48dbc00511d646d64a58830a367021c07651b1804e080a8d5d1ab082546be48f88eea35b123423851ab91ce235e4ad88d6a353021c08180eca34f049400c51a5911e256c41651a3810e00628d0c1f9051d467e28682ab0d921c7a8cec42b08b1) (ReplayFast.packedGroup 6 0x48bc404538d912e11c29c5c5d50a614e262088433085e4d1e2b39346a70f14bc9c2c4330ace10ba9c1c51309ed4e0609482dca6ff008401f8830a6fb123420b537b807e4de64189345112e4d6a9bbc2cf018722c441940bf8186001c05f53758ca2206a9b9c7d70fa20f5441253718fb21f3c1d187fea6df00a403a536d87521ffa9b5c35d0f594da618982cea6cf1a9c8c2433f889e10ba19ec33f07de0cf29b2c5d50a7614fc9b1d31b082d4d8601f883aa6bf048c2a7853aa6bb104c9add2e708dd4d661888cfea65b1ad49965357845e33629aac5ef0bea19fa9a9c035083d4d4635a86a7207d4d3e39d853ca69b041405c534b85f21d9a9a4c8d708254d1e29789051202225c46b846f25ce10429a2d31b08254d0e16f82caa6831474395533f8a2e1caa99ec47323e614c299dc3af0fad4bce2f392f2a6730c4c98e5337862a01240af5335886210bc2668433235611ba999c2b505211f56225842c8fa71f5434487d2a6631ab4779532f8d5a3ef2996c6b326594bb600f92eca65b1ab4824532b90be057a994d1cb0a654c9e44583eaa64b170c3d65323918a232a990c183263f00ac03a531d85ca0b2a98dc8d700094c6619c835b02dd4c5e1818227044534562218d14a62b090410553138f2e1d2a988c03d106d4c3e41b88b305954c361ac833aa5331a8494c530b8ba2050a984c2fb04214c1e3e08694a60b253c4b487e6897712ec211527d891a49f2981c56f0ae63b52980c235003e080a97fc30304494bf623992fb8ace4be62668430a5ef179c216842f099a159c979c47323e649ba977c4cd112e11ca976c03f106d4ba61d687fea5cf10cc266842ca5c31cbc3f787d6a59f00f407a801d1062213405252c785ca0b2c8dfd1bf040d4b160118202978f100c3978bc6a5830f0c97052bd908625fa958c6a108454a86350803b08454a6601d8210a4e714bc8e88416a3bb07dc39791dca4df179c29952598e3a49563828920a46f01a408d52318c3a17f28f7c3c1246121c62dd8870a3d30aac96051a783d249525bbc1e924b12dc628792fc8843100c2104977903e4ac242cc1eb10b125ae0f4929892bb2084950495b83d247a24a9c1e92589252e40f926e928b2dc45bb494383d247ba49ec1fb234d24d62db92ce926300ac979492d90424b1a222c507088924ae01792bc893f183c24f491f903e4ba246ac82124e5231e1ac92368f3f20843cf479d90421e723ccc8210f3106de0f481b6836b07a40da4807903a201a404c81d1011201640e880481f307b407c40fb83da03ea3cdc8210f351f9640f87e4820307b408040fd83da03f238dc8230e351c864118720830307ac0c0417b83d605ea0bec1eb02f905e60f5817882ff07ac0bf47e7903e1f9a3f5c81f0fd51f8e40f87e28fd3207c3f4471d90461c72452c8d51149221646a8884911724ac44542af918e0aba41dc8c7107522d646388b490f3231c43c4865918e219243bc91f10ed218e48f886291ff24f447f48f7927a23da450c93d114124664a98918921f254c48748e192a6238248ec96b123923164b588c4923725dc48d4927926a251243ac93510e924964a58930909b252c426484992ba2122491c95b128519a649686689243249c33448d1924a19a2467c9230cd122a6490866887d723441f5482d919e0faa157c8a9055d00164168004907720ec002482f905e00128e1c403238507460f381d083a7079c0e940ff83da03fa0eac1e703a948ae28692fa904b209497b4827904e4bb2414c82924554b960fa92f8a5bf07d497752d1806a4b42957c03b255d4b6620192e6a597101c96c523f83f648fa94bc39f2499476e1ca91daa4ff100c972527583da4b2a92ec60d25bd496e4119274a497100c93f524788124a5a5c0c403170148e62e3924aa46707c492e521383de496a8fec51b248d322e4138c8aa3e30d7c909482b806e47f208ec1f50239045e0fa8116822b07d408a411b83ea046a20fc403083d04660fa8118838307c40e04481880e12020f1c1ef03c5077e0f781de8e5320ac394472790561c9a392c82b0e491076201841c8847100c2114539881214e28cfc823233d106e201841a885f1014217442d880a10b229dc4090a7514f6204853c88fb101c23e4485880e1212110c1f9044111fe203847e8907101c24147ff904e1ffa3d8c8290f610b760fd82dc844707e4111481b904a206a3d7c8290f5d1eb641487ac8f5720a43d547a990521ea2106c1f70419083e0fb820e841707dc105421183ee084216cc1fb05b10b5e0fd82d685ab07ec16a42db83f60b6a0f0c1ef03c120664128818902f209440b4815904a2052409c82510251ff641387fc8ff7209c3fd47f9904e1fe222fc1f508bd23361d59232913308e41f588cd12a62262469c3eb0cd248e446948c991920faa80fc3eb11aa234a27dc087020602f227ac283203d0a5e27d866f09e90a4e14983f1052d21460408850914f25dc45348ef8f7e47c447748339066001206ac0f501a908061728200a34f00ac8d34961926a25828dac08518a717ac2394c518f7e47842994c31985a1edc6184c2f98a630bc36c8c5090a3071402180d7000a46d442852cf83d20d440c048718302111c9678870a5fb015c152809524f11d463a8875d0d294bee41182ab0d921c8297cc2bb02314bde325881aa5eb19442ce52f3831a)) (q (ReplayFast.packedGroup 6 0x14c48f087bcaa334f44a8bc649090554560c6806eaa270a4407452c584ba4b12a88c2530445543e2b99408aa1b32843528c96aa1715cc8e355098ae20c3c8e3550783ea07bca82c4eb01d5540e0fa81ef03e2002405d847501d554060da81d1110e21eaa7fc86b254953f640486ad100d53ee1cd87e6a9f31ccc16c4077848a52f403b54b18a3252c2a7bc35f06ae088aa7ac03304da0842a17c61b0c8e50ba13cc5e90a6509d613a83f704f151f602384d128fa20c2911c3fb07ea0d5c1079223041553ce03a806f0b82148c20054f1855a144438f54ef880a101c28b84f08b4f0d542de817f254603fa2d1c5a70cda168aa76c0c707860752a75c50b0c1e2342a74c48909162342a73c3590566087c12854e586aa1e6aa71c65903c553862f48530a9bf171c2df842ea9bb19ac33a84f6a9b7120c27184e9287a18842fe426584d609941c354d9822e52c49ea54d784c609a41c354d58a5e47468e88414a9a70f5432887891035534627384ef255e1004226842ea89f513c21848278752209aa67c087051a03a41e98224a953022c2758480a55f101421594a92782188c95754cda93a4e3c39454cb885a10c42e08462a9930adca36949d0859531ea4e87290a4a01caa62c6d12429530e1978224a98315c429754bf8d42083a9fbc02d27ee52f61ad8222a7ef01bc96f93f6a977206c3ec50f388c610ba743ce872976135426b90f2a977440426890f6a9730f6c32c81e0a96f187c3fe54b5a62a0d5ca1a54b38e8a3c6a743ce8d1d0a133c74354b1856a038408c54af8b9a172495754ad87b25232a55c7d30fb21cbc3ff54a9a492193c95785bf08014ac601d86a12562120c9e085c70c92186c28a8400a94f10b421894858c8e5212a52c6532771528e2f2933ca9434f5c3f3549f81ea017aa4ec5210e51525e0168241292d526e87a843b21d952663118400a92f08341d2820e8993166c0b844c5899219d42625315805a4c52a4ac78d0f26524e2e187b0a923195440c548f8876104aa46c6551035522e2f29482a9131924327853ca90f17e49a754858b824b8aa41c473290347cc299477d86ba4f3c3d8877d27c951fe46c947d912e498aa3dc4a7089a1002a3cc35928ed213e239884f01ad51de15c839f070d51d60fa81f3005a09040375473a3a214c2a38c1f503e600ac037546f8dfa1bfc1d486290ff551b628b82b70e5151ae2908724a8d3194c0ee54678b7e51963278400a8c717e4241493b804e24eaa30c08b0da2120aa2fc35d0f614dae3c1936aa8bb170c3d7545b824e164c39b8538a8b30d9c3d85457876a0d0c465489f913e097aa2ac619013e1b740db92bb0fd1514e1a787450f355146153871ca89b1944a26544f81de05ae329816b07a6077aa26c3d50f12205a8ebc1f723ad4f4625493d0a8970b0c08e54498b82173c0b85447837600c409e54458b3610c2a21c5d10f6151060c7845700e14d4e25e9352a87f1874311853aa87b030405d82bb02354e660a2813f06c247da9aac04323b2217c06b92fb02bd326e64d9398a5e3326c9aa52e399364bc2924cc9b25c5490664d92408cff326c9244401993619fa1c3cc9b08010e161c283ed070d50ee2ea84cd090950e65ee8c22a86f06545e2526b804e49ac20a54358482088a928c645078e4942a19c3c7101149ce2a29272a86319141e388d297d725d44044be9979a305c0c98c3e97172e2c5f5819b17d150be29a85faa85b07ec346869106fe1f42a15c10300e150a60db9275284f2104440542586aa16f43ce94238e3e1c144aa5421807608329f9c473099a4fcc218541f8722234aa0ec30f05952f76626819317b9506e2c8853ca3c7048c8f144fb805213eaa0cc5e70a61505e44b9415810a11caa09c027082550464a888d0a81f151420a540d91620b2a95cc5e92571502e49286e0a813200c6285407980e2fe40a78b74a80b1ed4608540381024d12057c0af0239500604484ab09014ffe02b9278a5ef021497b53fd83f21a529fdc76d100d4fe601c841ea7ef00b41208074a7db00b49f6523583d20e5c04f9234a7eb07444228668a7e7159c29953f1841209ca9f7c027082d4fb6120820ca507009c94153eba3a214ba9f4c21f05214f9e01391aaa7cb1a5c34a53e383f24852943c027250d4ca699488daa7c314d42b252b5880a4ad29efd3850a594f765248a4f0e1a28b29edca8f0e162a220b3c16703bd4f660fb869b0d294f5e4b488ce994b496c96692749937326c3528ca4a59f01ec96753d5848208829e9c6cf011212c424053d18d9e12029e7c35d0f5d4f360038119022e0afc03a53cb83820e9c0a153c98c4e4f1e1d081c0a78b186c2ff53c381ce4ee29e0c03b083d4efe1d58276a77b0adc39553bb85260a541598222a7730f5c0f053b786b60ce29dac0f101d64ece15a811ca5ff09f497f53b1805a08429d7c3d106754eb632a84f098e310cc2174c6f98e231bc20053ab87221f9c9d4c96911954e9e246841708e214fc2ea853aa74b0c0c11153a3879a0dfa18ec23f063a088a9d0c37f0fb14e7e1ce837ea73b0d9c414539b83be03c29ccc3a5056210029cbc03d26f14e563ec87d10c3e4db29c4c75f0fad1d362a2874c9b8712442468dc2a68f4e2446c889708de13349a38430a7270af439553918876345a99bc573266d4e3e28b842c82d3194c0b485a0a45f) (q (ReplayFast.packedGroup 6 0x1ffca1b8bab072a4fc45d8493587e607c40ca8b6b07fa07bc1fc83ff03e655d4ab68bb502e6052c6398c750e3231ba1efc1f113be27741fc86770c16181c5e28bbd0ea21ffa10fc1f503e2065c0ca8b5b16d607bc1ef83c70396071c1e183bf17422eb45da95552aea2f045e185110b4e015410f8ba2832f065c33e83ff126a555aa19c64528653086982879e926b07cc0cb8b89126a312c2de8355184207c45df81f516ca07bc60481e507f20ffc15685112ac2073c1c98397036230dc616927900aa4fc4615556183e62e240fa8b6503de30240e581c707860efc2d38c3318725286027805529ce30aa0e7c1cf0a220ab446983eb0366216c4379275038a05f20e7c2ad039d2f7615685bd06aa0e6c5ee81cf839e07241f5886f02f92f761cd86190a220ab42de835511a6071c42c49359842065c0f98b8903e207d45b281ef1812311c33d9579126a0d441a3834d185630e461b95552aea31245d085110c8a51640f98b8903e22efc0f78c0903ca1d043ad8757188a2f7430985b7294130860cb867d07fe208caab4935832e55fcabc8c2103e62e240f88bbf03ea2d940f78c09188e19ec1fe81e507d6232c43789692afa30ac02a8935188a55843d8557d832e55fcabc8c2103ea2d9462395552afa1444624557f83de30240f883c7077e2e84aba8c38aaf307c40cb8bbf03de30241fc867707260e6c61b957917b955f60f98b8903e22efc0f78c090cf607941f588cb10de25a4a2c9561188a184c2db88d3039205f2ab5c86f0b7655baab0c7410eaa2f7430c87e6984307d45b282ad2aaa31220cbcc4703ea07bc0f281f116f255840c9838f16c6065c32e86650cc216dc2d885bd18363074610827b2ada2e84ab8957b203e0ab4ab5557b8cf607bc1a8834d17ce2fdc3ad9458aae319ec1fe81ef130225cc403876d0f5a1d043aa9570aadb19c41f9889b8efe206a13dc1ef03e20ed41dd8bfd2aea2e820cbc1ef2ac2064c0fa8b63071e2de40f281f1032e2f9c02a82a906a255b45d09555183e208c2889563076a2ff4aba8c210d8e49e41a882a900aa07bc0f883f907fe023c04a8b8b030209ec43681fd11364b4aab1c3512ac555b65bc835103ea07bc0c98b63071e079440e83bb2ac5065e0f79561032607d45b18b79188e07940f883f90cee55b40cb83dd068e0d541a68bfd18422fdcaaa8c1f0a2255d45d095770eda1e0c60e863d100e25fc42195512af31d5c3ff55778cf60ff43d755758ce20fccab4c7811035065eab0819303de065c1db83b517de2ff410fc21f2acf0ffc1f98290832f55840c981f503de2d8c33e83ff032e0ab4ab44197aac2064cab681ef071e311c33d81e5203e25ccab38bf7032e3084a2c87410eae5544ab8c7e71845065eab0819303de559c5fb8b7903ea2d8c0f2956d071e4a9443583eb2ade555460f8883203e244c4b9819707f219dcab887ff0e821d7c60d86132ae5559e0f29561032655b41c792a510d62de4ab38180aae706040dc854900a2014c9a25571aac20e3c0c98c4703de07c41fc83ff2aa2308c48f87e70e8a1b645fb93f1171555be02b8180aadb07bc411956baaaa307aab3c1ef2ac2064c33e83ff2ace208cab4c72b183d559eab081ef03262de40fa8b6300ae305402782df071e19ec0f281f10cfa0fac44181b917d2559c9048c1aaacf07c40f9853f028155963ab87550281558e02a82a929fe0602ab0c1f107fe19f43958c9d17b1557e3b78806993b328464b8719193955763ad8bd28633232445f8318988f19c41f987b31032311aaadc8d1123215eaaacc1f503de2d841568c0a978707bc0f88c0d032a2f0aa1bc1ef03e250da5b5c1ef03e207cc5b5819516e92f6e5ed8193184155460c9861918452de60f781f103e62de40c98b6ca57b20841aa85bd28221e72623c67707f21ecc3fe81f503de07c433e8ba12a9e55345b29551188e0a941568c3127263122623c1f1177e19dc1fc87b30ffa313430c839b03de302432283c7103a079433e83ff188e407c4c0880b0eda4af4aabc72b18914af60f281f3171207d45b2867b07fa144446985bd0f5e312a623c1ef181219141e381f3171207d45b2881d0cf60ff40f2834706aa0d3461c8c4b186e555462485110f5e54e43b68783188a202c62385ab2579555633e83ff0e5555460f781f12aa22e82aa9c8411059554633b83f90f661ff4aa7954d0cfa0ffc395870718914c9e0a58347264e0752aa7c1ef03e21eec3db9438aa9b07bc0f887b5286f50dc6074c53895600d4a0084832952490420f48ef810a0de42f58c53100623baaa5d4df0801552635495478d5e4032970c61d25c1551621684310866159ca6a5417a82e2412aa1c6b10d6e1aac8ad50f3aa6643caaa0c6470b3d54fe0f581e70ae2056aa9ec5b50e861e6aa9dc5ad0c7619a29b7c11926de046aa9cc3630eb61ec2a9bc2bb02391576040883a8aaf155c2ae8400aa6b12a424152f3810a4bca427c4d50506213aa99c42f0a2a10c29f2c72d27c954c61d682b104e154be39a86cd0fb1489e13c85e9244d54b62418513090954ae366872f0fda1f5aa94c02f0839549e28b8728a91f0084a4755258a7e0512a91c27514b9548632c8816897700d425d551f895611fa9b8c6d126e151e61e4821128f24a2aa8ec44d2489519e289873b287e1cec9a794670a75546e01491a2a3c3) (ReplayFast.packedGroup 6 0x87c0d8819303de30540cb86d50cfa0ffc0e5871d0e522f620e5c65b018a07bc10f81b10326287450f81f516c6065c36a867103e219f41f984d9183213dc27c84650d9e10ac60e863d1742206440d87350fae1bd460b8097093906ce0f281b1071e232c0e3901f12e620b442081f503de087c0c98b63032e1b5433881f107e606cc07e865b012a025c5c58be90df22fe43f487b30eb9071e0fa81ef043e06c40c98b63071e065c36a81f10a1614445f48bd90de62e2c04a889e836720b44698841036603f20d8c1f317120f8c5ed85bd104219940d881f516ca07bc604821f03ca30e462482ad0a22073c0e581c707860efc2d38c3329422ed21f1c67b07fa1ec410f957f0cca0f8c0d881f516ca07cc5c481ef1812065c36a81e503e254ac5d88ba1103a30e462482ad039e407c33085b712e631143f58755189919961f181b103ea2d940f98b8903de302410f81970daa07940f883e9068e0d541a68bb517b630dcaba8ba10c8a19943ab875b17f2311430c85b70fd625ac4b88095012e210c6168be90a221bcc624466583e62e241aa8bdb068e2ed433d945e87c707cc5c4867b0e820f8c1a38355176a517c5ed43e383ea2d941f18c2d054a06c40f98b89043e07945b886650cc216f496e8bdb110655fc1f54b7183ea2d941f18c2d012a0a940f98b89043e19ec0f781f10cfa2dc461e8c2b0cc6185c309927917d2311461fc04f241130ae0fa8b6503e62e241f18c2d012a0a943a081b103de302410f867b03ca4b74947887f110601544358c2b02fa51640e38bdb10420faa1f3c67b07fa1ec21f1c741036207d45b281f3171207bc604821f032e19ec1fe8c4117f2207c30c83e307ce0ab462487b10de62f6c61f85bd0a16025c95591a710fe07245eec86b02f90f8e6208bf90c3207d45b281ef1812065c36a86710cfa2f7462486f3187e142c04b8cc9108223dc07e849d018a03241f14cc983ea2d940cb8c4117f22f7462486f3187e06c444081b897bb207c0fa8b6503e62e240f78c09043e19ec1fe81e517ba1ec45ed4c41836207d45b281970de21be46248c3f012e185c6208881255531060fa8b650a220ab40cb86d50ce219f442088f70e0a49d424e871d018a13541f1c46509ee31020d8c21f032e0f8c1f2839703620e4c1cd8c2d186e31343788c49199207d45b2851103e62e2433d92790b6e16f4622953917b533266168c3703ea2d940f98b8907fa0ffc0278055243230aa663c7eb0a164f5a661c2ad0a224afa65dc60b0fc532e6377954c993b144492a925a98ff087c64e81972a561d0436a81ef03e207cc5d88ba12aca07bc0f88b8d078e18e433d83fd286e55343058c7f0fc532760cb952b0e82087c36a867b07fa07bc0f8819b03422ec45d087bb0c6e0eec6258b9f07221f9463fc96712ea31f6403876d0f5d312e0f981f12ac9307e0f781f1043e065ca958bb117422e641dc8b790e8207941b8954f06f21d5c5d9834d119622e41764bd983de07c45ec8193183d30e633e83ff0e512f6e10f8bdb18952fe610f81ef03e250e25edc1ef03e22f6a5dac21f03de07c461c8bf9032a2ed241cc2e5107214ba63ac089090531ce0cb86cd0fae1f640fc86f58d9a1bd49834c6f808646da623c7370b1e14f244cc2a911313096156871c981f0ab4288925897e707ec2048694978b509c0804bb18ce20fcc40c49dfa90211c249ac3550b7a495a3aec81907bf0f7c3dc87b718490f7ea028c08832f065c10fcc7d0d4a31fa0cbc1f1032e087c0d081ef0336555464e8b9a843f07d40f7867d07fe087c5b089df0cfa0ffc395819716d60f7c5e185bd03ca07bc0f8821f171a183449a875d174218dc421893f03ea2d846058bb10e0e53c25d8c1ef043e065c1ef8bc30d72302a3aec19716d60f7c5e181ef03e2087c5c6860d0ce2079433e83ff07e61d74395881b18161db435c92bc92b7499c0c0475d832e0f7c5e181ef03e2087c5c6860d16d618cc2f185e10c6a301c60185bd03de281c504867107f219dc1f9881b10321db43c2888d0da21f5c34a87ff0e821d74a72926d18092236338867d09e2163c65c43df926a07bc10f819703e22ec444683df0c6618dc603956d174124d60f7821f0cfa0ffc4118934911b07bc10f81f1171a065c5b5867b07fa16dc2d885bb180a301c5ff956d17425554aac888d0f5e1ec4a9c87830eaa2fcc5fc9437072a0d341e0895a911b07bc0fa8b6103e22e3433e8677011e025c4468c00976307bc0fa8b610cfa0ffc4efc51112690f7e0cb81ef03e2087c5c6860d03ca210c467866912e2479c486926707bd24d63958c0a87bf065c0f781f1043e2e340cc860d16d6311c33d83fd07be1f0e3a087b087bf07bc0fa8b6103e22e341fc867729f6303c3ff87550eae30145f9834d072655bcab9421f832e07c41fc867703e60f7c3ff821f2aca2f0a10fc1f1032e0654aaa8bc10c7207bc10f8ba1103a07d45ad85110cee0fe41ef87ff0e821ff4a5586d116d60d542de86b903ca32ec3cf85db28210f7e0f88197032a55545e0821f188e1f4c6638cc90e32330a10fc1f1032e065433e83ff043e1cac5e0421f832e065433881f107e6206c40c876d126a2f0c10f860b178a1f0c1ef421f832e2dac2de835503ea07c40ca8b5b0a220ab4411821f0c7207941fc867707fe4af446988430d8e255c5d1879b0e82)))) (q (q (ReplayFast.packedGroup 6 0x6cc10f81b1033606540f78c0d189650dc1cd860d032e1b543f5896712ea07c4a958bb11742553431b867b07fa0dc41ee8c7c86e31d040d9821f0362066c0ca81ef181a312ca1b839b0c1a065c36a87eb12e607c4a958bb1174220741b881e5203e0f7c1e08bb487bf20740f781e507fe0fcc80f83c527d22fb21b8c1b1043e06cc0ca81ef033630340f98b7503ea2d840cb81f117c601541b8952b1762312c5d0954d28e231821b8c21f036206cc0cd81ef032a0f9c60641b38362087c33d83fd036631fc3d842d38b3610ba0d9c1ef03e22f0c0d08b9c836306c40d9821f03e22efc0fa8b5d055a30e45ec427b838a0734948817e836707bc0f881b107be06ca0e5c5bd06aa4a9a0e3c3ff07e60a520d9c1b303e206c45df821f03de2e641dc81f316da07941fc8677038e1ecc1b887fb0e822ec45d0881d183e2f6c2de8355254a254413d41c783e206c45df821f03de2e640ce81f316da07d45ae81c700aa014c0288ba5106e22540e5838d07162ea41018bb3041232020e5c1f303e206c45b681b303ea2d740e38055174a072c5ed835510422efc0f78b99009e0ee44f9819707fa07941ff83eb254a222c4a882d30d9a0f8c3e084d3a7b2094a1f1c1970d9a07c40d88bbf03de2e641dc81f316da087c1fe81e507e62e84a9787d90c8a1cf40ea932702920cec5db42d383e607c40d88b6d174a072c5ed83550b7a0fe433b87fb0e8209eea7286a70f3d072e0f981f10cf65594a2c41c78366072c0f881b1177e07bc5cc83b903ea2d740cb867b07fa079407f885b038e0b4c5ed87ad04f64baca958bb318b60e2c1f542d383e207d40d88b5d039603fc42d81b3177e07bc5cc83b903e62db40cb867b0ce20ff40f283f310420d542d383eb0292052c0a6838d07162edc5eb8ba917660cec2d086eb0dee0b4c5f941c783e207d40d88b5d039603fc429897510b62efc0f78b99077207cc5b6821f0eda071c5ed85a7029605340e48bb717ae201c3c48ba0838f06cc0f881b1177e07bc5cc83b913e227cc0cb81e504f60f8c1f5838d07162ea45d986eb0dee071c3bd869487c707c40d88bbf13e227cc10f819703de208c40e8c5b17b22e8436687c106ef1bb434a427b83e607c40d88b6d068e0d345db8bb32aea071a0d9c1cb03e206c45df821f03de2e640ce83b903ea2d745fc827b0cb618543088be917a606cc1bb8ba10fa60f8c32e80ff10a6134c4ba93fa8cbb07cc0f88b6d03ea2d7402b805300a22f249a284d9883232d2269c1b303e206c45df8bf90722207c0f78b99077207cc5b681970daa19ec1fe81e510aa216c4b483eb0fca0d543a087ad17b50f8e0f781f103620f7e5cc81f516ba0ffc1f980c5018e0a545d7437783e207bc10f8bf904f618545f481b1173207d45ae89f30ce20fcc1bb8bd107be031c5d7948d2ace206439a8c7287bf06c40f8837717a22fe413d861117a607bc10f861517d2196c5df8391103e072c5cc83b903e62db40fa8b5d03ca4c9c5db957517b60d5441683eb1082222c07f81d5009e015c0a68bc917ae10ac91c437783e206c45fc827b0c222f4c0f7821f0c2a2fa432d8bbf0722207c0e58b99077207cc5b681f516ba07940649327176e55d45ed8355105a210447f80ff01fa013c02b808f179247f491c8465084a137213dcbf904f606ce3d9867107e607bc0f8821f17f206c40d98bbe84f707c40d88bbf0722207c0e581ef17320ee40f98b6d043e065c36a867b07fa07943f4896712e225cc4ba901f068e0d541a68bb717b62eccaba8ba10c8a201c421876d0b6e55743d641cb83e206c45df81ef17320ee40f98b6d03ea2d744f889f3043e065c36a867b03ca199c331850b0a222fa45ec86f30dce1bbc5fc8bab03961fa44b9901f068e0d545db877d17b5072e10f867103de07c41f987b303671edc40c8ba08363087c0cb86d503de06c45bc819303960f7c0d983dd06ee09ec5ed85bd07c62fe4aa8891f12da21ac0c0821f0362064c0f781f516c62de40e583df03660edc5f783b509b22ff21f1c21f03622de40c981cb07be06cc13d8bdb0b7a07bc0f883b717de0ed45fe81f516c60e3c0cb86d50ce2079433e83e317b2144432e8b8b0df2305c04b86170cca24fc42d88f9108603f424e84d3018a119427b8c188ccb07d40f78b630a220ffc1f987210d8e4fa45f3465d8a22025412f88a310b6040426cc04f00aa539c5f343e383de07d45b181f10dde1bc460b80bf012e318a1efc1f503de087c0d8819316c6065c0f88823103e2f6461186ef0de2305c05f809718b1072e0fa81ef043e06c40c98b63032e19c40f883f3054a0ab45c58bd90dd21bc40e588191036073e39a87d6839707d40f7821f0362064c5b182ad17b2065c0f882a517161bcc60b86f12aa22fe41c786d507be247c4b88883037106ce0f7821f0362064c1c78b7903ca07c41fc86770366197433085b10b6e16f460e8c1b17b655b4abd8ba1203e55c43d9954f0eaa1fea0d9c1ef043e06c40c98b79032e1b540f881b3068e0d541a68bfd17b62fdcaba8ba1038e2fe4aa8954f123e259c4ba81cb0c7a30743c195768397201c3b69576838f065c33d83f90cee4bac3ab952f0ff506ce0fa81ef043e06c40c98b63071e2de433d81e503e219f441688cb07d623dc382886f2ad630540e381b30396234c30b861317d2060461f8c1a8397) (q (ReplayFast.packedGroup 6 0x20848f441cf876a073a0d8c345036106ce0f681b296d302246294b658a0254ea5b1c24127ed2d6e0f694ea96b31464a6c4a1f8d3e51e24f9c6a1255d27461c5945692d7112ca3d495da562120242cc82110b1256e1cd896a92a707ac4ae43e5855a0f920e3c2a1038d253e025953e923f0d6491148cb89525462463c1f72a45228e0079502913f00e4a20488d873251523f2c02928551f4e40f8952862f1d5c18b47c186ce07ba07bc5bd01ed1e162888c248efb1864a7d477b8d9e54d23b7c69d0072093e2b19244849b093c1fd824c8ebb16f4a7247218116541237bc12728351bd6044951e8dd31b44a3146e78c32247a196c3d1118d0496092832c83cb1a6c0f246b98b9254e233dc08b2a0d19de32a94ee8ce31a6ca7a466787b65482332c3db29c5198e2e694588cbb0da4a214603880652ba300c5c326d5178e292944a8bc31a649a945dd8e7e4e0226cc6a12781134e0fb928487ff0084221841487fb146408c43f9880a4ff21f9c3f107f60cda1f3c12505b10f9628880fd259a30921f1c6030cd618021efc33504490cb639c832d05b10dc62dc86c50f390c5e1d48363043f1fec33987b083e70ac414741ef8b921ec20f2c03304da08320e7c38b068620b20e3c70f0e3d06c61e285b1029e1ddc10a819782fe0c6c45f886681ef0d543ce40518ce207bc0f883f3032e087c07b8ba100a2206440d86cd039d01460f781f1043e03dc5d081b100a206840cd8197139e07d45ac89d117621b343e086f50d2a2e4437b8b8b017e026463141b3871a0a9480f40f78366087c0d88051033607bc0f981f103422da41aa85bd03ea2d6441081970daa07943dd8637077603dc5cf860b07221fa44b889731086407c2858511054a2e445cd86f3171503de02883bb036218dc3dd81b3043e066c0f781f303e206845b4835503ea2d6441081970daa19ec0f2867d01ee18243038b91172a1bbc37c8b9b17160ab41c68cc3203e1b144c08b8f1012201c20c870b0ee211645c9842b172d03de0cb821f036201440cd81a101ee0eec31b87bb036607bc0f981f116d216f441081e5115225d4aaf40f783e207d40f78b590a1614445c886ef173501460d988210362087c0cb81f503de07940f88b6b0b7a0d540e3952b01ee06543068b6117622e8431b83e7036207bc0f8821f032e071ca9580f7032a2ec45d0863703ea2d84306874103662dac2de882103ca0144285884312ae0c5a028c1b1043e03dc0ca81ef03e2065c0e3952b17622e8431b81f516c20664306874103662dac1aa85bd1042300402883df03de07d45b081e5181614441f1427b83021524486886880a307bc6008bff03ea2d842de867b0cfa013c0298051268a0dc4231894f083224342a48c0481ef065c0e3952b043e06c45b581f503de07c45ad8b8d033e09ec02b805300a22ee407b86090c0e17745dd934509b22ef207bc1b1043e07bc0f88b8d03ea2d6c5b58197038e54ac5d88ba1078e18e43a081b306aa16f441081e501ee0dc44ab89591086407c285851117762f0437986ef17550dc62de83178ede539207bc1f103ea2d6c10f81b116d609ec02a8ba303de2e340cb81c72a562ec45d083c70c7206cc2de88210daa079415682a5053e03dc5e08ba7175a22a442186f1117e25c4a1b88d5062d09ee0f781f1043e065c0e3952b17622e840d88b8d0c7207d45ad874103662dac1aa85bd10421b540f2837107fa2f0413d83e5054a2e9c37986f11776331ca1b427b83e207945b581f516b607bc5c6863907fa2f041e3827b0a160fe465c8bba87fb0ab4288827a86e3087c0cb81c72a5606c42ee85d925b633020e3c1f10362087c1b8819516d60ff43048607177a0ffc10f81b106e206540f881f516b630e45e081b316d6134c06280c7038e2eb21ffc1f107fe2eea269c1f503e22d6c28882ad24ed0ffe0fa81f116b619ec33e804f00ae48245dc43fd83ea07c40d8821f06e206545ad8c39178218e40d98b6b0b7a20840cb86d503ca1ae464e431783e206c410f819503ea2d6c0cf81b316d60d541fe83ff009e014c028825129ce20dc1098bb51166052c166831684f709ec334885d01fd0fe60fa81f116b61b540f286630a162eec37986ef175650dc80f89730fd10f7e3798b8b072e0254947437183de0dc45f181b30362087c0cb8b6b03de07d45b0805506aa16f436a895b12820f7c61c8c0a87bf1b1c92d43718cfa0ffc1ef81b103de07c45c6860d03ea2d840d9821f16d60d5441081970daa07941b88ba109a60fe428585110a0a30046058c030de61bbca368b8b286e2fb41cb87e9078a4ea21fcc21f036207bc0f88ba109a618dc5c6860d03662dac2de8821032e1b5433d867107fa07941fc867707e607cc4218971123e50dc3fd86cd2a5e1f6439e873b10b2052419d85a1280d134e1fc86770f661fecaa643e780ae143c1f1c95b0cd10dc60d881ef03e22e3430681b3043e2dac1aa85bd1042065c1b881ef141207d45b0867d07fe0f8c3948c0a87c719c41fe81e507fe0fcc288866912b6206c40c804f0d9a1cd4269437183de2824503821f0362065c33883fd07fe0fcc2f185e10c6a18cc6018c071036206444687850f121b343eb93d90dea092ca3081c7044906ce0d8821f0cf60ff40f781b3032a066c60687b10362087c0d98195033619f41ff837107bf1ca4aac43718e82) (ReplayFast.packedGroup 6 0x4bbc340800f192e326464a8281099a2e72140c5430a82010c040882f038a214406b8281050a15b429588d3092650aaa25cf3f214950c6340800f28613e5e3528f96a8831e3ca1dc3d5292150e624c92cea86f161421752cf84ba4b3aa18cbd92a9550ae9a2938524c1509e2c28c58973752a42758b9aa35b02142f391ac981f0214607541d8bf61f62a0dc48d23e950661e681dea4e715c493954119ee250363528f74a817047c785540782464172a02c6a925054e2e9c590b4a7fb15c4937412b820604ac3f253fb8c76556a9fbc0f7253e05fa9f8d0650d2e41a2797c11f1e5d10a6214926ea7d7048c8c153c58246400a9e0d3c10d361a5c7e953c19f9e1a7c86b53a5a39a30329c6d16f0d363fe29c5c697217145ce8b7869722e54e1e09190bea3eb02142f391f527031514a0c4fa182463e829b5c6a921654d6e3548e14a6a71aac6e3532b8cae077a7d5cfab0d2e3e9a71dc07b1c754c9e03e883aa61b1abc3548121221d4c1e6da80251f894bfe15f83fca5f3126403e9344a5df1a04007936310764bae243890b2716120a95fcfcd0d42425295ec6af0d52385a958c239113a250248dc91b0bd921de0d6887711654abe0bb81588417082c98a82fb070d4a0e35b86af20cd49de11283590441489e99588ac85ef0de49134247838a035a023c0470ab9082e12382f7041549b608f8f04a4b31abc3548c02a38f1abc3548fa8a27350ec9304fb7a7d64fba06bd1d910be035a764c11f1d91035e06b92ff02bd3cee08f8f3a9e7f1abc35490cc98eb10e46924c179fc208c47db4c058d5e1aa489c4c03823e3cf249dd06b0d4a41da46cc11f1a19228e2a28c028d7b151460b46bb8d764a0ca0986bd11b122460a891c68d771b0c35d91b10dc32244370489f9206471c42f819d02bd1a8e19a822289f70024007810f255e04ae09580ba84030484004800f0d02048c60281030d4631d424084fb01760804451864909ca095409581bd08021f94037889f0866089c93b923924ce24ec88f42018206047c0918009001e1a0463a848109f602ec45184e504aa04ac0de867f0fca01bc44f84330b9a4924113926d0d0231d42ea954904023cfc8d892589e7f22548e685330ae23cfa100c68312764ac41728201112a224c8e688b10d6614cc165857106061e3c79352b18d5243b249dc54512754a462ac9290a55f0024087851500e14a9e45a8964a523115ca944f3f8d523cfa942c04b0ae22f42603c43b0a8a301c20a52818a8a2e5e2f38085172d49de8a986a522a12366a0588d8a4db1abc3549184a23f447c3529122a2cf0ad41c3515fa2be1a948b346a3895612c43515267a2ba1a948b152598d5e450292bc3ff007e4c6a92ac3d703bd4946aa492399fe21a947fa49078096241ca605235a71a2362911c4bf0801486632493c4a413021471f51fda5de10c28fdc8dd235e4d6ca094bc9a70e10525dccbb90d6a2f228f7c48d26f147a615e82c30179473e24284810c8e48c28dcc3a504e546de18083a7027d07d61b187b083e307c40fa80b89d8306bc0d54eb5916646f2754c04b106d3a361ce83009247009c4914e6b86c204fa725c7dd0f7939160de813e924b081c3718891924a224210cc8b50431332609880c097db3acc3528bec998f12dc08780bc998700c425f8cc1837a030265cd2f9282932d621d9344993b3aa42a28eba99030e8c9004c7f87b21e3263ec3c9070d2ea62528ba898e70894986822098e311440384c63879230d2630c3ed07ee0fd419d95108aff1a0c2bf4c5b87de078a62cc453085d15fe2bf94df0a7106160c1818502ca088c629c2250566094a625c4852a5a519261ac3cb04492fc61228222970730d45f8814d17052fd632681dc970b391472584cf1c852dce5b98bf502962e125b9c155029e2dca624c1bd0289310674682e51d7d30fe73c8c3d8d4e3a0261cc2b5023530de102940d112530ce1ec8818985b09bc13383869857146427c4c258c9e13e25fbc12917ed308e75586a51d4d307e41e88b517fd307675f86a51d65306e1728bfe98333a2c3528e8c982f51cc20a4923911e235c4918205082a1b2c3a54c158b8a01d2602cc051801303e2f38470981b2254605c8b317ff2ffc1024c0791b6472ca604c058d5e1aa47584c0385ca009c29788391202223c46b82070dba4fba600ce9b0d4a3a725ffc227274a0b2a5fcc12117ef0cac16c4bf39cae1a9472943e786520f9a5f7c6b51d812fb675f85451d552fa65f386b10d5e397a5f3cbdb1cd12f8e09482d897b71adc74e4bd797ae1ac43558eb097732ee47354bd98c36188c2414bd79cd21a947324bd19786242c9374bc98d563ad25e1c08510752f062f3941497731a9c732452d977214b25dfc03102852ef62e2814297771a1c34292809773240446b93ee8dd317e4374946709092ed630d84009763237c5d84bb38bce02148dc4bb198e21052234c4690a61086610c82ca975f0b94a0e40c3818646f25d6c56706061e543c74ba9895e10025d3c2e5174b0de42f491ce97470adc1474b9f827a47ec0a24b998baa2e625cec4811737529c2424b99890e120a5cbc9070a612e5640e9430972707ac9934b918d4253425c7c81d23dd072e0f581ca971b07b46614b8b83da303a49ac1eb12692de60f6956296eb020ca3e4b7183ce49425b6c617246921c60f5887096d7))) (q (ReplayFast.packedGroup 6 0x42e27b0c6b122113a1604291ee9bcf13bc27384009b5b165427784309a271ac435591849973416c352905e98f3048c7d144698d4a4422100c43325ed04ae0958c78825b3eec3528fbc82570484095947d0d56080465c812d0a8a11a4459812b010a51f45d78f7e99730484096812b1a2601248128cb92805344e0968545004e04ac79f8837000a43dc4598d129973151401382e5124622ac480954d000904b67f786970256080409680851b5904b6013812b1fde1a5c100812d1bce3a142f38f3f009220cc41891cb112e32e48254e85a7e2390635290749bcf04ac7f786971b5b04b47d58f609a27344c49186ab05ca40ca689d0f5175e411a095c12b18f33fbc34d94d0825708040958c0d810a5042095c121004e547ca9f812b2a8a13341009417004e547ca9f812b290220f445a8c1b2a8a0804aa4803f00863fbc6898c791efe390427384ef268e1a9c2478f831b5a509c25fc4bf080104ae100953f2a3e552401f8043004e3cfc60693811202242c44788d7116a105c20a8c1b090e123c21981210012003c7428d530256379a606c2012a7e547caa48f3f1f2a5484a8f953f004e0b946068923239a22acaa6c52f02ae0b2aaa4c0271e7e20ec41b8b97290222544598c1b2a4112fe004800f020606f425f80baaa3f3fbc34b94aaa8f7055c0a9887790ee0b3a234c00311ba47342348416888311047f0523587e209ca7f9d235082d36e67f986a51b713fce7f9918ca82f179ca0b9380a8971a94865538b8bce4e2a9c6c5e7010a20ec9c5c90b11e232e6937856719713eae3558faaa1ef20eca404201840204b434d90f721954c5e95d86e6a5d7432c87ec6a521a936fe70e86a51c2908061008c1d804e53425f6c6a51b7d0806100812d25d62fb460e947b2719307610092eb17da048460e5051a2f21a948b74c1daa92520441e88b5183a4144a2582e5040a0b2c1138303044651e2828d0fd05ca2ebc10282cb262e414260ec12d27152fb6a9c8bf3024254e4340954d0d2e2fb414088b3183a30645d7951f1cb12fb6a9c85290a8a2fb2a8ac009048a5452aa6c12d2a723abc3528eb8aa7706bc0a052eb84024bacaa4953b1ed9552609685452715056e16f81af0a5605040bb815aa5d74baca68d42b1f994baea9f8121025a010c9758f730d2e3dd47bb8f670d620b94a688f54aa7f3fbc34b8545219e1a942a290dc9fdf3fbc87bc6a5025a43527f9c6ab20dd3fbe09690ca9b731ac48324b99a0261a948054201825a3cfc5cc90f7004e00940108fef1fe636e46908697040143de79f90a1024243da933d54d2a7d43de79f90f72a9204b4a9f869724ce3cfc91c8f3f0d020a0417288951166251ca68874b040a2ebc3609046aaa34564352916097332e6479f954f804e3f1a5cccf3f2142552479f8b991ed5552679f85452a92553634b90aaaa9304b4a9fcf3f214d412e82586ab22b91afe35f874aaa3f0b94a685101a2021a9487e5503aa3e4212a7ad5030d5653d29efd3df0d56500a9efd3df221d54eea339480a7bf1ac481b4def8d4a37ba208d3df082154e63409535801e52baa91cf3f21ef43dc87a52eb81021a04007946725d64d8a9a4c48d269113ee28984faaa4304847be44418d4a3f8a096c121088204b4a8fc6a52111512e3529100a8071a9481c50f78d4a43da35dc7e725764ab2220c121025a421212dc043280504b6096848d04b61a7c22086bb23ea323635290dc8d7704b4246825b281a110634f8f7123ea433a12dc12d091a512c12d84412692009ca154441a81a512a12dd44b025a3cfca8c8fc70bce123460788ed239614c42a1926f0ada15ac43a88e711ae021401386bb28262ecc646825d04b611040a991a7034d546679f8f6aa89704b4246944b1ee24d24a88c0271f99541e0d68155059d541643a81acaa073d74a7dc6b11f5153d63528f5ea693303c97b88e708664d22a3cd47920a245363589170825b04b48a4d4712165328e79f914d229104b60968ca19946091e86686b1204904b66508021004a091ca6086a51a9204b4a6cc6a51bbd53066a2812d1bb53286a77800f0d0252bca60854529b21a946508b991ee953667b88b991cf1098eaa194d884170f44147412d801251d412093d504460f4409682950416040ca8a94d6825b09040048263056a4c54096806ea9df3cfca75d4612895539e35286ab1b9953966e494e38d62385aa6cd465208d3e5e7cb8f94a9a31a041408c0ca983530412352679e7e499aa60c69f295552be33d8b9aa9574374a53c6a5219d528634f9266a903242c46f8bc8a27344e4469c8d3201951f681292ef8d4a40a25ccc04301024bba140c00f11ba47349f78b990a61091ea088281048e51c2a3dc6a51ff951e63559020a8e31a9485b5467808615728a6c6a52299091ea088281048e50ae3528fd0a2731a943558fbc848f0a04a31824719471a943559028848f1a0400782470d4a32866508b9b1cf9091e0138043010207149778837105e3034171824728561a9465142478102010c340800f2272091aa15c83110e6150c2a0856d0a5650ac0d384990926469aa32c6a50d564122a31cf3f28c31a94854545786f242baa2ac19f0a650a0685982811f99234e3588fba850b3cfc8ad4281a19a1ac4812944b0d02003c1408c97173639e2140c0272896010c0408837181a0b8417180430102) (q (ReplayFast.packedGroup 6 0x462a798c3132a993b2e3568f7498f331e4352916a98f34464353910e98231ab488540d781ae2ec60909502974b1a94889425b84b631e249dc6ad2185035e09180d721861a949c3474d89d610c212dc6a51f410866a2a933681af24ec06b825b0e9a086418985730d5a4ae4451812b17492e6e0408043038a2e6c4194ba5802e005434a90e10e5e437249dc25b04321d341898573257224ec36889658d5a438249dc25b04323b2c35690b68e9b086435682190d4e300a140c00f2ac5096e10c86ad04321a9c7d4421984b6086436982808e27047c7a2428184b6086449d825b04320a0479890e285030a0476580150256096c00b869504321cbc85d82c701ae009c00783851952439c86f94af023e2e741bc8e811e1a133427481c510a2204c0ee871318210a0612d82191f621a947d6421981ae009c0958017002a1a54396828104321ac486e428185023b2c00a812b002e1a5439a80d7004e1d342a282e5114655144b28ba50ace416421784eb023e10cc7368ef9082a519c46f474d85023b2c00a812b002e1a54396873501ae009c85c846ba1ca17a41bc800f281652bc77a8e7e8503005409580170d2a1cb406b802705023ebc10cc54505ca228c2b3842f08661054935821911bd0a0600a812b002e1a54396873501ae2ec42358fbb2406151417287dd0502251c3a65203802a04ac00b86950e5a3dda7ddcf591f3e3cc62a2896497633ecc2a289651ec91b4e35890de84b7096c361d0df0cfb1a94868446b8bca11aa12dd567282251f433e812b01ae009c76595450d861a9436a8bb10da6047c27484e309d6077400b801524da1c9412d4bb18da242ca4b2c0d7004e0b944518c1f0ace2ec2361d0b728061b44275939c8cfb1b0c2a294a70daa3b2c79886d3023e14fc344852901ae009c095840b0d4a3c1486985e906f23eec16f87690fb61ef44b288b528ce0b3c33e8e789f770de42f48c1f1216259413c87bf0ace1c44389843110a213ac73c4f318da255d2361c5450a7e3b2c344852901ae04ac85b94030da243842f483791e6243743de87db219a1da416f86c29e631b448708379023e035c013840b12ca22d4a3382cf1cfa19f6181867c8d870de40138c1f059a237c4b288ab0f7a223c10382050dba1b0c2094f2f8bd20de477ac08100860714a8288329d97179c235c48d01ae009c76584cd08d6239c47688d72396104c9c285329d9710b421884330ace4ca4a094ec9a8821e2a742c11f1de5319608f8f409887047c77b4c278d4a3eea5cdc86102bd19f6112822309d636b4146842d03be1c84035867c925f1ab47ea40d781ae534246cc62728791e1e3528dc888231a9481b40d7aac2559c208941101ae51f2383c6a5204919ee2f48c510e0e1c44621456d823e3bc206bc009025655cc29486d5081619ec33e9417099a138c27481490e4a077406b90cd0ada009401094c08adb04ac00b801504b7133473c81c510a209f438487130d5a089461390d106621e1c901949081af1a9409580092ae6035c0108d4881af002409595731a9200240959573001e00fc22192f91cfa02040e2825b24ae4dfc41780d7090e124c24b854110e615b429581a7035a06bc1c7943d18ca469a33ec00f085a532c33a866f0cfa146c5ce847f0da217f233dc67b001e13ac5cd842d29961b44371c6750cde146c2fe847e8823559cab094d11d0a104476486a51d951046ab0956729a23cbc2f391ad11ce235c24688ed2396104429f892f283600240958ef52ae63a1497b843324fa1b8c46c4ef5a9ea04acab0956729a23cbc2468e8500120214a0d91ad25ee4d1c473853f125e047c3718ef49e5f3a1479886a51e5d4dee16f8ba49d0b45249bd9411001204acab9848d0bce506c8d68e8511ce23b446b892f2396104429f92f70dc6352a9bdd4f5091a04ac00485e7283646b447388ed11ae24bc8e584110a7e4bdc371902a9ec701fc9bd4f5d9eba1a9c7b155778bd20de40d655758d4a42caab9d47527d955c63529176a0231a94808556f8d4a3fe2ab6c80b03aa55ae42289809d97047c76555678d56084c123539da1c2559c73e4f31823e3cc2371c2ff09a6083c12a86e30fb61da43b2872d2739559ea709467121555962b08768aac7473c2185561aaba4e1aa4bc6ad20c14fb6a4b93d504824fb4111820f05620f44a7b8386a6bb1234042935c82a306b40a882ce993753dc64d50578d5a415aaafc78b07aa0cdaa1dc78f0f1650ec218555d8d4a048c8614e85804200fc74255598f9e0f3c40d526389aa498aaabc36328b9555601e855ca66b12340429334aa9b3b341878f62aa930de47eb4ff38bce02142468ff2a2d745ac888553f8d4a3bcaa90c6a51e31547e341859b0f1d54561ec9490a99f0c845f8412b8256505ea0186a524d9500e08f8f08a7e31ac460153eb90321e4a9bbc6a51db946a635391a88257048c0955345861e4c3a7d7c6b11f5d488e35593eaa3df0c3c9bb41b3868a06ca8c1c021230546a6356900ca307110c01f9344a2d71ab488750f79c8241a2471c8e3088d11a62349104a1eb462435291829c231a94708412b82563fba802d0050d4a400282dc4b72445412e355916a9f5700240078103299e54547d58c2d051602e40dd83869fdf430c35290be907b20f445a8c1a9f57040c00791a901d213bc0ef4fa3a1961a5c8674f7f810a) (ReplayFast.packedGroup 6 0x225c1658c0f05be123c3388dc08dd70de4a7091c5238115b647792fb281111ce061825b08e6319435a856c88e71aac3538c4284b7505c23990b302560024ab98f7104b63512239d417018651c4004812b2ae61a9c235cf791a9a096e0109188840300f49c640c3840211cc235825b01860a0225fc6b11b190a0668990228187505c3679535002a005c9f2812b298a0a0473b80811f9643248628e77004e0de406142818d9e54d40a4828109d2077416380092ae64bf45ac90c91bb239dc1c28379038a2d8407a8d4288e70804a0b812b04b611cc0018025004e008425f927d188a3f2c004800f0dd6408c18782cf116646bc85890c91bb217ac1368671199211c2622cfcb001255cc6a14b89838a06b225fc4730042009c10080d7025600249e28d752ae64172239c25b040204ac235927d08e61bac25f8085209512fea0b8ffd204511ce095846b24fa096c10086eb171211ca061c043018511ce100825b08d611cc095927d1f9642c464990c9097e20dc75a8c44897f04ac93e90c90bd63244a0b8149008612fc73b8fab1bb2123c8fd8471116623b443a8150988b17ac06b883710624de44b18873223111ce095927d282e11cc81186eb17123ff2239c12b24fa505c0049573097e1bac2398b89810a42c2375c379219112fe01f8d4288e720dc45982cd05be19c48588dd9091e4de2235c20101ae43d212dc25b04030b1ca08812b08e612fc100846b004a008400a80170d2a1cd414084e909c6003ca9a83851ada4bf4667446b84020054095801708e61a5439a9411282e54d4375846b0a8a5204a338545025600249ce8e830d622e9c72c95731c9d11ae00a812b002e1a54396873508d51bae00a812b002e1a5439a8281282e54d425f92fd0dd61514a4094671b1e33a403e93608dd7005409580170d2a1cb439a8d4b21ca37841bc85e900fa4dfa100d41108e612fc00a812b002e1a5439a941707c61bac1008003004a009c6538545171242f47e48c451bad2e26163838525ee47d45c4848706f255249ae8de4994f009c00a812b002e1a54396812b219e1aac6c24201802a04ac00b86950e6a329c2a282012902361c7bf4ca7802a04ac00b86950e5a42e400a812b002e1a543968149010a4bdc9b384330092010c6dc94f5091e329c73f902b1f5637826dcc015002e1a543968d8580123f4cab9902a8dd7005409580170d2a1cb439a86eb000600846a58d41058e0e146a7837917111bae00a812b002e1a5439687351b0a1514a4082010dd6361e45a8ba7175e20f482c46eb802a04ac00b86950e6a1baa6c2cd4b231242e26b6d42700a248c42fe861f0df61c0c679c2bd299901462418051095a1002622d37b0ce12e262a285e7270248a4622890b025e22d45c4814b059d254e2de8952993b22d4a4044bf897e36e400a812b002e1a5439a872d097e505c06b80091ada54d46c38c9d19e6010cab98ebd1b0a3aea6b6c0d71ada435c5d390da9adb035c095800925d6021497b9367086601248e8943d2ae641c2679c0490086399a25fc0d71ada005409580170d2a1cb439a941701ae12fca9a8d87193a010c01f8cf29b0f020473d4d85974e395264ed41701ae20c441d88732902151464e9199038a55da25fc0d7097e035c8c490b49adb00846a344bf9b0a361c6b68545010a444a239d4110d1212fc0018025004e00848f786cf08e6328409580092ae65342239c12b24fa346c6a48ccf1a82353c13681e525ee0de423984d30ace198ca1d51ef804247bc6dcc02701ae04ac004943d2ae636e2975d17928aa3fea8f7c0d71b061a946bc5051916a4e2a25fc4bf0d9e4baa25fd417058e5044a0183e320a20e1402884bf22913ff602491ee9eff51e409580092ae61c1eab78ffc8dd742dc6a086eb00fa42f47e48dd704da42cc26984430d7a3dfa375c6a522ee0de42f4937e897f179c04292f723fa10cc02480430dd6529c22894f5091e51ec38394271cd237346d684bea8f7010c04285e70292536c1bc950528f611caa82ce7d1f56377aa7ad3e7181d536e86994c18d4a4382a53d189292f3524a20c6a51a891bae04285e723fa01248c4944129a24bdc21991d1010a04ac004957320da444c29f902b0d120bfc37584d2a0db41e4352906ca883346c97b843323a20214344812b1a9e352c88982ff09a614fc375c6eb0ed14146a0b80d728824142a2ac0092ae61ac4829544181ae179c04291fd010a179c9c58879116a05441bc90daa87b035c5cc537f807e4dfc4199261281721cc4589506a313179c0429188a8071b34975c0d725d54d9e2f391fca6bb0024007826d03ca01ac05e4cc9890e332297ec009001e12c4a6d520981064822889d1132a8947f641d926111e24bf28c4c03f24c24dfc2b391fc979315145e4505da3121ac482e533d921215f25d3c545174d4ca678492f98d4a3c12239c5e50a66314448288970e2211ca79bc6b11e6d49f600b80150e6a481a100c20123a1480e3588f088d7b17a435e51d18a8a47449c0516b8bce416288cc7bd091e256c0d551138bca133499e510b857646e2370c6e104053d867b0903498233044884504ba096413a82bd05720a93b9677283132059417e7d88fbb8d621ad486f4fb1a0521ab4816467d9f621ab433e4fb1a1be1a9c8664faf9f5e1ad4358918a9f5f525c82f4fad91be23c49ae4fa1a6ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3164a3384072902151436986d102b221448ee8fd490a302040218c5921c505662b5946702b25202369c0810086316479790e682b305642b5c40b0a52011c0a48c3f03f2101c3f0808b09d61d3436886cf085a170437185a108c619ac323951b099611fa23ec697249d0dbe76580a5994253ac1b78f2f08fa029436894c0814b15ac052847d03f2101c5ef869f285515ae1b7946729021514646847d86de519ca408545014a102c2948047029211f40fc8407082b433c20a94c510c1105634f8fcc814b102c2948047029211f405286d112be3cbca608860814b02941b7808102b210520adcbff0102010c417885f0a7e07140ad82df05922e9a298c443046a527a0acc0810086001444781590606088c11382050592056a0acc081008620cc458882f10be20c4439853f038a2e6c0ac82cb0a5605dc16f953b034d0dbe2058529008e052423e895e814b20f42058529008e052423e81f90426101c73c80810086519c41880052902213444790cf27ca056c298837306de006464c8c95219602246ed849904ba4b3c8d291b1014a0b8444c4531805600c46ed8d452872432a23ec8a50fc2022c275874d1b5a0abc368842d0b0a077c371846300c61c8220ac043105e217c002888f106247aca3388df1216071492b9363090e14c429784150baa15ac283847d099a2144069827d053e08841128227060646c4102815901320b8493c419d833a1b4a5d3d2af02852e5644192aa92bf399c73c48619cf23cbc869415b8086020441988b110c214fc0e2815a8433010c62c41a58d5a35220adcef5034a056c16641a3a1c64a0485d419d8ae6012410c8c5911664da40ce81a311d5253e358919a833b012499b819d18b105462f3808506f24e2c43c88b502a22f0a47dc049268923e6016820e91e71514172874b0a5e2eb416548bd8c9e1e4a45bc08923ad22960fc889f880e4a723f0c08b295d1f7e3f6921e8e3709040f246bd8d661aa470c452d8d661aa486841c98fda1bf2023c047039110d601394d4808f10d435786a9008e3ea221acdb91f2e011e7dd852d0042009c02384350d9a1b4409580090d521adc357917127fa241444b91ad1b06331483793ed202514b67dd804b0ae2011c21a86d117a24daa0cfc04b0ae20c4c62c852d0346067c91393688a5b012c2b8889f0a6510d621a86a9002a005c0958047242a1acc86844359b723af46dc90ad008e04ac00b801524290c362df878e860f083c108823f29ad0abe198828d04490a262f28288808f0abc02391c685ef0b0439542af9b72011c7cb4289a8e64df211bc6af21c1011e02390e10d5e08da12cd571230108de0238db922bd011e023930d1f75011e02381c9a4b23eea0d4c56f2811011e11b8fbb06f217a42b88533121622d4166804b04c224144af887325720c341838fab18a21ef41ca804705de22dc45e897511064ab40d481c90d5e202a023c6af008d08de7dd823724b217a41bc86b3174e009c2b8804b0a664ae4628926112062414480890b06060c1c186807d10be21cc4af888f11ae22d44a787bd059a1abc1ca8223044e46c414487e10dba09649f794131286150421a8b9503510a261ca881d12b606a40e4880b12f225a48ed87eb0c2a14b211bc2891f7608dc3578e8485131adc7dd423786f217a4a84823684c3009499342378d5e40a2023c5e90ae214cc482895f10e64ae418683791f5631443de80470006009417b81ab03924ab491e880a808f17a42b88533120a257c1bc87bd0fbe392c48588b5059a0e54628881d00961aa4481885f129e4ae418683072a121af493992611786011c603843500fa127447988fb11f2229c44e885d114a407c49f8289046e03ec130871b055d3eee6dc90a90d4a36e48524fab8626542a7bfc6b10d6a45927aec5e721793b963528f289d9742b475ec6ad21513aee2f4914e9b7314a46dc4eb58fda1bea10cc049043220da740d4672715399e3528e7c9b7304846dc4e598a8a444a72ac2bf0235370632888129b73030ca814ba5974a446a6c6c3f11049361e29184629b0b4a9c3df4d759aea401a5acd1870d4a462a061c0c316b135d635390008187030c35393869adb1ad46b642198ae60862431c3590671096e1ed881a8433218c8e682188187096c35a825b01861b4a6b6c6b12029352e9978fc099931ab483c4ca980ea01c464ec2bf049531662b983131066498443088b102be06849b44c038b0e3162389d011202d11ae352900e84b71c4c0a480c301ae04ac601825b08d6409c8168ee50ae6327495c902b192240ba235c0c3107a11ac18985732572259406b812b19521ab486e4ca99922329e35690d488d720f401380d7025643648718c9121ce0de42f4846b21761b3ca9a8ef51d0111ae09580d721b220f48718c911952009c042936725ee11ac21994f5091e51ea12dc25b0186324a64ec0270a8a327499c4c91802e00546484c93a3523f52648c6cd249d20f60138545107a5202632c3cf06fd31163f695592a55310e3f6876884b7030c7dd871304b6035c5ac83130ae6300c35390cb0d9e54d4812812b001255cc6a28e7900422e6a601cecb16b12d863568fa896b3030c36147138e261a9c3568c028e27030c63286a50e2511ce0e2935484b7096c0618fba84b7096c061905708e6096c06180d71eba409c81683130ae649bc8e689051166) (ReplayFast.packedGroup 6 0x1ff2817c7af28ba172429c47fd84460acc112454d8ff252dc2a687fca05b17142e5853897f31ce45fc4f9b8b824672730c2bf0239397e7308e69099e397a0bcc1e702960d1ca7f81789f2716fc31284009f230f4c0b881dc9d7705c40ef42ed86860b24176491d923a3e4475d9146923b24748ab85eb1f2524762f385e51f3517b62338609119e24742f64447884e111a270c42709c140ae0158f8e847308e4814c89d12b1405e0fd81f9066d26e64db89b9003140561d58270a0270f448b35011857609c2803ca0b141a0062800c96d242e0bba7ffc6a1041928265038a0900313fde05892e49d0b02cc7424fc1a4e21e7a7ddc51f016618ac26341a78bce069a7d4c221066d392e2928e4a9c0307fc7a64cc185724efa64fc6af193d325664f86a5192915362a68e0097070d6c5c148a186b64a6a12fc2a71142097a0f8c08903e210045d48cc098fb0f0c0e9431f86ae31f2178c31f05e20b627c7c13d0286189c0e047338e660b6a5c1c5c525352dce5b98b829f13186c3258400971302045c44f4f9e9e3e1e7c385e70bd244ba7c3d1350bd6449a7a7cf8f1f1217947c34f4d9f463d4c7a785e51e993e8e7ff85eb0bd23fda7b2d54b09f13d7e01d94be9eb741e47af85eb20a93d667ac90631eb617ac8274f599eca17a42f28f589ecb45ac7b24c9997b232627cbc61d08ea17fa475c57311d6057a7bfc5a30b4217042164f2f81d24cac0764e8187163a025f1c73f17c53af629287289d5318b40e04e858c560702740c34b1191399e32b80df03b9392e16181189c031cc429d4db987a20adc1c34d838b9a1ea2663c72f0ed21d842e683630f5d331637f86fb075a18943fd4c998b7e312a64bc61b0b7e191c2004c918a3210b25fbcbf72489323e36c8b0698d301fc247847098b3148437d4c51837a18ba61ec3d306713076a96925f0909303e2e883690f5d301e93791f3181d2ffe32887d897ef108ca42853a97bf151421a4bd18c9e13da5d6ca95153a109c5514ba787520c025cdd245083e16fca4c4b9383f2417a5c7c1f928f92e36255841e97174264141901c96e32a2452886d915192d8e0fc801892b717a477a490b8506422206ad1eb01a9241e17f928a80071aac0014905877e2e4a481c64325810c1e31e8b8e806700cc18346e38a2a1b8a469c8231715232e4118b8c916f20745b848af83f22f7a44cc40729891ba636886e8912300a4663484f87f62d8a38dc81f12b515ae35b8f7e882b1a5c64842618da242da0e3c6a928c9068e39b8bf6833f140c0e3415b8d9e232a0a9c02f2565012e1b08300800753ec000c0010d52000c0ad804b0002054c010819f21664ff44828897235a351438d90ca833f00946ed415b80021aa40008153004e551a0a9c04b00024a14859404b80021aa400181f9080e011c025801b004a00640448dda814b020473c404b8002067c05281fd0006012c03c808b120e15140fc8407082a4342052d5110002000c023804b000e01e40458ea9120e3f3473c88951166056a025c001000607e4203804b0ae2011c00c80a51216237c13c853321a6175436884830056121ca478d44814b09840188dda800700043549283000315ac00080a5003600840d180250da6213c3528d49014a006c010800102a615ac012804703f2068c369812d1122213c3528899038a009c001824128ea4fb49ea822304fa0c0c9aa88e9120646b49c093c0913331a4674824127da079434f8ebf283639ea448c0a5003600840a98001034615ac012804703f21b4c427812d0006350473a8c8f04824f540e2822304fa0c0c1e893550d4e22b485d82cb06460b7ca6b9314909f325c8598d4504824fb40f2869f2196506c86746d3a9b2376a2b5cc1d0149068e0a98405014a006c023800103f200640108027004a000c45280891b6a333c6c7824127aa0714111827d06060f449aa88ad05960b7c14a82b1262904b620291a2800304b49778000825b1aac000d025034604b40fb8153080a029400d80470032022404380a5000600048598e790bce071442790cc8347029401294e50346029401286ab29c904b60528027025a029401386ab11a5098e3528cdc83471a946e64153814a008469f80a502a6098c0d1856b2142006c12081e528ea429ca0d94a127d915ae05280251bfa08663528e008347553c0524153814a00940a980891ba9054e02380a50036054c0fc91ec82a702940138025008e51942038dfd116e3fc20a8cd2f0d563592052c0a529d6054c8a4808526921b4c0a8856b0346067486c82191cf5068e4488c3d008631640d14891a1a2086473c456b8da615ac430c6a510a31a9c86f415182a24522369c15322924d240a888510da63a0473d46d38e6a07e420286cd27ca4f6443086a50da52186867883d1f9921460a9914902a24d242b586a50da643520a8c15129b51b4e39a81f9080a1b349f293d921ba20f47e8456b82a645240fc8405008e4e3497b803f08663514a8d8ddb091e46ac607419d8e5e1b3434b83f882a751e40a98fb128f206740a9d47d02a60de4042804911f62f0c5cb82df11e214fc2a291ad0d56434c8678fa321961cd4621436f8cda17ea0acc39f06fd055e3f687ce82a7179c042815317a220c4a05883282a7179c0428153035a21cc4578905059e055c937415382a62242052cca1014a0dbc2b580810086)) (q (ReplayFast.packedGroup 6 0x2c008868d03f6066c0ca837f13262824970809303be05840cc409d8cea19cc33589f113f2274c4c289d713ea21642888cbb12de2104382871d24561c3c4f089e908c613dc02780c501fd0246343868d03ee188c312809d042e023c0488275074a124e37d82bd04e1085e2498561092906660fc81f7033606647d18f59156228cc10b91a491470dfc4dc44938c4e188c0fb86d509261d2e2978274892b07dc0fd81390c36125404e86270c4a188c346801117b2005400586870e961c0c1d2921123e20fbc1a0836306ae228c6ec8dc3138a272c956888312e21b9c3d987b9070226e26ecc1fb167e2d2c956888312e21b9c3d987b907022b726e1c6050d221a340fd85bd1b8629346ec8de986fe1f5a6eccb4103f207ec0fb838115be3d347ac838f045a4a3a6e1c66b0c0a07ec1cd92ad251e21fc441886b12e205f437381490f660e040ef8b771582052c50e4b778f6607e40fb87b91e9a3d641168a32914718140fd89f113f226a44e989f710b2228c4b687e907220dfc4ee48a38b7a19d4339886b0302013c02d846313c121660fd87b30f720e044ee474b8c4e188c6ee852f801600440fb80bb2216030224ac69126bd027633a866b20b90246048862314ba124c34686870c4a1c0c7f581f70d1a00445ec86870c4a188c3818493012229747db862713aa027430d8a690a7e0b7c30281f903f6414c87f912b092a081c44a8893239a22c4493856122f6153c09c8baf22da26bc3a588590c6614ba249c627012227543128a710736207c30d8a690c462974005801101821a345ec86750cd607ec0fb856120ba153c09c89af10fa228c2498dba914707e46e1848d1be9124e7058df31c0a37a445184930b622dda43ec49909224242048c00b0022189c31180c10c3618943468bd90a7e0b7c33a866b0c0a07dc2b0905d0a9e04e443e92311bb2024404f825d171e3f2c7e48fc50d6e4d1c7e34dd983ee36d41cb81fb171e375c6ec8dd31ba237842469287114626f4115822d0b624a3a43ec68d0d0e1c0c0058011018221f44f290039bba3fee85a8feb891e425a7dbcfeb091e3fea43ec1f70d1a1a1c381800b0022030416f839724b2377404f8b05137a21f48018ffb0bce179498b81b490fb027c1cb8b8f216a425c86092870bce08ac1168fb70b6221f292ccb0b24af027c6ee524f8f72436a924c6db24831cac5a3523d8cea1b7436c872b160d48c64fc86dd13c948661e6939e8d83005400581f903f607dc339866d29be1b042e185c10b8a161c2c28a6f14b226bc19e8a552432471c03882bf0496487e1af89308d83537c0fc81f7085e173422985cf14de0934515922724621b0490f5231885e173c4d785cd14de0d5421894df14c616a4336801503f207ec0fb8357246205240b783d306721db491e898b00aa05fc43789572a7a1d745388741174d48f606f81e0a4631a440fc81fb2abe0cf2913c0150016050a90fc5cf135e17345378a670d220054a24878f14aa1dd40a78f40a43307e40fd81f7049a28ac365805b242b34cc6bf83111aa91e761a986c70f3947e615680fe97ef048c01c855317ed444e21895330c921002054c0a900dd40ae0078007030604f405583ab2055019619a859b080a07e421782250446006403290f30cda17348898c330f2147d608f818302dd09161218245070d399e6be8d2505ca3552648c539243214f250fc037143d30ae1fa835f1f1d24f632b80df0a32399c0f083ed07de0fc41e9811b02324a3496a85190236046408f8c2b080a475c0c1802b023e1014648893d037a04f409f8561060147ce64c8483016604fa55dcab915760062648c1830056161c2008451192231c28f7c6d10fc12fde5fb853895cb2b8c5728694a3db0b7416c8c63073a0e1a2c8c6830dee16442bf4bf7aa1a2fda64dd50d1935404ea869012973754345cd505daa1a41727c9d50d1f2536e6a868db8a0c754348314c99aa1a326260ed50d1839312ea868c4a9f1354347c44c97aa1a325a18fd50d063d3d96a868f64a09f54348274033aa1a00ca82dd50d20b52e76a868b9c9bcf54346f351ddaa1a50c2374d50d0dd12ea6a868ba8985b54346164557aa1a155a5b4d50d16d12e46a868b90a3a35434a6b4265aa1a09928e3d50d29e54716a869484943f543450f49f3aa1a27ca8d8d50d28ed25aea86896a92bb54344ae51a3aa1a4bc28ced50d25c5466ea869248976b54349204759aa1a497a200d50d08010e1ea8683868aff543421886492a6614e42bf8bb483df0cd4111878f06ce1d640f7415baa1a12a434c927f0836001c226844b02b61dec200861f0df61c0c8c5c2bd2939277e2f289dea31302d4a9b518788061a7445751818d9a4f8a8b5c6a12841459e017889ea2bf133c8da515789521b3c37d41f1806207c28a7c73f0aaa0bd43b447df8d2e1f7a8a3c5eb1de944be015889e81ab035441851278e521bfa88dc6cd080647e288cc0232349444e39a878ea1eb101c20485fa80bf20bc02f4bc189aa2f02869c81b26e130ee25492d898271adc5c74bfb8e6a32d2424c849187605345fd4849829e052c609482f909220ba65ac6cd27b101060208cb4a0df47348d793f2a0c7417425d951d080141762ac855f080124560fd89148c07180c33181f51ebd41661e78382a0af193c2d050558b924c2a827c7fd044a0f5c1c3504b8656) (q (ReplayFast.packedGroup 6 0x6ca12fc691012200542ea853b0d1a07ec0fb836106020e740cc87d703f219d433980110cd601447ac8f4d0daa0fdc1f6800b10b223d441f819504be282449287ac907f252c41f48f5833623d44a5c5451edd21665948ad324ba1ee498b41f590b219cc0fa492583be058c0b093ea90b300540fd81f70122002c09f83610602066442c892513ee27e43a189ea924b02440cc839d10fe1a3434885d50fae005429d838907ee024c33a81e903364974441888114e22d2c59488211ef61eec5a78f6f0a562cd4a268ac706920ed41f582a7248122063dc8f7a90ff2b7c56e874315a5216600a81fb03ee0244005813f06c20c041ce85d50d1a1a440cc87d70c5e0fdc1f680930ce619ac42c8ba9110223d452b8adf124a2b843da887e924b19ac40c48f583363dda440c68d0d2217543eb81f713aa27e44ee87b910ff466480c825d1c4d216600a85d50d1a1a443eb853b001604fc0fc81f71e9a3d6441f825f13f227743dc90e484bf005400581f9002207dc0ca819b1412077c0c1816302c2092412f483f9f3e3e942f28fb284bf2b7c56e8ad315aa2ac4519852b069208bc4a541998122005400581fb03ee0ea431681991cd60c020ccc61f0d1a004431484830d22024400a853b0c5a0ea4049860500161d043ab87f50fde0be409f819904be0fc4005801101821a1c21181f903f607dc1c28f4d1eb23d3c42c8799107e27743a581a113c2273c24983d307ae274c4ed821513ad20fe1cb819b159e2b74569809f0b6a20fc955485990b227523a5c9eb081a279212fc6910122005430f853b001618a43f7860501260ea431687410eae1fd417c81fb03ee04fc0cc868d0022120c1c081f91eb23d341c38299018219ac12f89d513ee27ac4ee8799104216d41c681a10e96273c0ef816102c6276c4f7878f06920ed42958775197e4a9212fc25f10b3298c5378a570b6a497441fc74b10fd097e12f819b0f3336ac12e8f728e97254435a86ab0f31097e1cb8acf15ba2b4c04f85b5255621fc44089510e9628cc1608adb0db6097a3a5c353045e1e7a0ccc1fb14d22cfc5918b0513e20e5c2da809f03d24aac43f888312a2243c2a4840d15e21d2c1c0819915ad1d2e41083b307e2124c52282a306a60faa249c06d248506660fc81f7070e0a640cc8353148a01b41264199904207e40fd83eb0f360ed43b683391581027604a809714b9024e0fb809d012618a431687f50e9502761d28091002a002c0fd81f724220fec1b08e4504e1024e1d28091033217540498c51042d024e1d286730cd607dc04991b920b609c2049c09d092602441d286910d0e1d841b1800b002a18ac09f848703321d04049825505be19d4339866b07e20a6415d82b1057220fc82d84bb095e21645bb892500e647dc3d782d3197613c447a4cbb83f64ab44408883108225c43be87b30f720e045198adb1596144402c810096ef07ec4d292ad110625c43be87b30f720e044c949258122024c0fd83a50d220664249809d05760ac415c883f0cd619cc82d8859095e0a641f881e9090e00542ea853b0e82095449292ad1102220c42089710efa1ecc3dc838115b614445bb8100924b1a1c04884bb0e820b7c33a860516522d1c4118511092a2cd47cd88f5951a2d1c0fb8b1b2366032c3878e571d2e009c49248598d0e12ec0f487410c0a1c6c5948b47134a2a344118511092a2cd447a8859163646cc065870f1d7123d652689a5168e002c57b807300b21b246bc483f85720ac415d81e90e82181400581f704ea1b5425c871b16522d1c4d28a4d1046144424a8b35107e216457b807300b21b2466c48598cea3e6a41fca8d134a2d1c0088b1b01da032c3878d98813b124c31581990baa1d041d286730cd607dc41f86d520b612e4256921b202209c41f882990562027241fc62b092627d44fc881f012227ac0fb83a50d221a1c3b083630016005409f81990baa1d04339860504ea46e425d80b507e20ac415c898510b2275c4e981ed0a2212544f7883f13c2275c4c286750ce61a440fc868d0f5e3e6c3c1877f13d246cc4ed87cf01960854736483f93a626144fa800b03f210cc02c86c900e634cc450821513b5124e0fb82bd0de646e20ccc199092618ac30e89f089270e9404886870e82024c3028015001600442118217037a14bc05d813f13d6279436a8493107e27820ccc3a501221a1c3a080930c0a00540058011035e04fc0cc8b41165218745c08b0b042e14bc05d86d509262bdc41fc5b3081a127c2a4890f11e9124e33a867300d2118a10bc6870d1a07dc2498274833306bc049866b03ee1c6c95686d5110209d48dc88410a5e0fc415d82b1057a18744cf8a87167a49d406280c703c22872049c3a50cd61814343868d03f607dc047921b04ea404413886d507e20a641fd82b1057a0c043a087f50df618ac30e84b9095a02740498b3d1682267c543839b0a221fac4b7837f0e0a4b8438e870d10322d0a049c3a5011e486c0fb901104ea1b5413883f105320ac415e81fb07f60c043a087f50d1a1a1c37d862b0c3a12e4256809d0122002c00a813f0d2250fc12a82df01261f4c5268b29151a06645638215042d1256319852b0b5620fc46842178d220054a1f81f90d1a07ec1bf92e11eb1066654689a503f200440fd83f302ca058459a80e9144a14ac0638e4681271a4400a943f0cd6) (ReplayFast.packedGroup 6 0x2006346868701260664381800b002206cc06080910c5e108c36e88010be2400a400c6dd05be02440cc81b30016004404980c10d1a1a1c381862f0baa0db424e880103f6436c41f89dd013e37b46c282cc907f07ec12f8379210d1276348868d0fa2127436e90db107e495c4fd483f8dba1edc92b89dc893b07dc5678b0f0f6e436c6f2825d1fad0db60fd836d0709116e36e87d286db0e743468687012606643818091036618bc02887410cea07ec3d987cd06fe0fc41e683cb06da29c44ea8a7313fe29443be896712ea50cc386883e86db07ec1ce8199012206cc317837f07960fc41d992010be21ecc00580150d0e04fc34680930e06004406084230cea0db422d8ffb13ca2c2c55b8a7f03d20e5c373809d103e0a6c4b98997203e04741a280671471116e918809f171e2adc10d8a7e86db07ec1ce8199012206cc317837f07e217c42f787b30d0e01441b6868d01261c0c005801101821d0416f86750c0a116c91883972556220c4b8849d0efa2c2a24ec6db0dba490222dc1f903f6097c6f68dcb1c12383c35b82cd20a237fa0d9c6910332024402887410126181434681fb074e18ac31081bd026a06cc1bf8385079e1f3a0d9c68d0022120c34387030016108c34887d703662b5c52b8acf16ee097c7fd8e090bd638820d9c691002a14ec34686870e06002c21181b314e2216422d41b38d1a1a1c381801109061a4400a853b0016108c24e845b03663fec9278b04893b0e44346801109061a4400a853b0d0e002c21181f914ba29a44d78a631eb23d3c3dc85b7081a1f9c52c896712da23f448785470a56299c35b86b1123a10ac530863509fe119c26d40518332024c04886050d22005434381f900221a340fd81f700a20e9c3158621037a04d418087030a76120c1f7834106c60d7c1bf87d7093a29c453489af14c6295c5378a2b1eb23d343dc85b707221d0c25dc22f1841127634686910fae004424180150a761a1c005842303f207dc25d845b10b212740d9896d1ff621ac57f8b05137a28e47ac8f4d0b6e08b40c048598d1a004424181f716162d047fd825d1e99116e3468011090637746f2845b16162d047a7882d891a375a22dc6dd08b512ee343800b08462b3c5bb887f1ff6387a24ec68d0022120c1c6882d03663fec3f4845b8f722c120d9c68d0022120c0fb825d0dba3d34582405183ee07ec0cc8093012219d4348801500161a1c008868d027e0d8418083f7073a01443eb861d01821c0c0d98a7116522c2c924849c8367002c00880930d1a07ec0fb8091002a04fc1b08301073a1a440cc80510fae187406081b307120fdc1f686750cd6181422d897111064ab40da809d10b2027c56789970326047425d8a0e90b319d43358a571316064c08e89ff0977060c0ef445b8d1a1a1c049819903f607dc048800b002a04fc1b08301073a1a4402887d70c3a1c0c3d981b307ee19d4373923d10b22972028c1b300a207ec0fb80910016005409f836106020e741c483f707da0664049868708b62e0425d924b09722d045348ad7103e32ec4cf8095105b37744928de488b706cc0f4805103f607dc048800b002a04fc1b08301073a0e241fb83ed0332024c339866b0c0a1a44008882d287e18745a08a6916462b5c40f8cbf011e416c05c92ab110a116c50e81931ede3dec7bb85450fba3e2a22dc6750ce619ac30281df03c2037c0c1816308622c54597845b16ca2bc265fc81f0cd607e40fb8cbb133e02541528de1197e064c50e81df030605841248ac1148a0ed41a28942997f36bc2a28db0997707a433a866b0c0a07e40fd811d0306019c19b81df148a2b0450e82a3076a0d140c98c5187d623d644181b4905b06cc0fd81f70122002c00a813f06c20c041ce819901260044060882d11ea2ddc4a5809f04ba2c2c7e987dd1fad252e4a58de496ef2b7c36e8ace929707ec6e883791b5524963ee8de091eb20b4346868701260664381800b03f607dc0488015027e0d8418083f70cea297453888598dae20fe3958a6c905b1a34343809303321c0c0058011018206cc0fd81f70122005409f836106020fdc33a882d14ba298c6ee8097131604740348a59081a425a416c68d0d0e024c0cc8703001600440608091036607ec0fb8015027e0d84180839d07ee0fb433981f9105a2b3c569809f1c3e37dc6f68dcb10fe15143d68e0f28b60cdc6d2830f156120b633a866b1bba025404f8997023a097c0c1819303be283a0d9c05103f607dc048800b002a04fc1b08301073a0e241fb83ed0332024c34380110d1a27544f889f913d6277430e8b81103e030438189e5246212740d9825e893b002c3438b810bde17c47fd8e1f1bee1514707425f83ee1e647a841b393ca002c00a813f03f6097c3a589e103663fec71083791bd9097e89f837921dd06ce23289e50c0a07e434681fb0926274c15181b3139e079c1dc825f030601a419b898513b6142c04c8345093a23dc416425f939e19d433981f9023a116c4c2872101320a3c6cb81f5818e275a0d9c6750ce619ac0ef81e1030652a422d405183f607dc048800b002a04fc1b08301073a0e241fb83ed0332024c33a86730cd6181434881f900221a342ea853b0c5e1f5c0fa86d51986014425c8f4f04be27544fc89eb13ba20fc40f87b903421fa44e7897303be060c0b08249023a276c4e98985076a)))) (q (q (ReplayFast.packedGroup 6 0xa260fd81f71fca55247a9426f801600440fb8275073e09ba115c6910d1a07dc3eb8f4c837b0fc41bf409181220a240de86d500a2002c34380110d1a07dc314861f0c4a08ac54c8483084609d4529825d093902461448051002a002c1b6809115310db60288289155a06f436a86750dae1b74554939314a50a263db81bd00a21a4434382e50f821f4c1b682890ed221641738de085131f4c1b687c10f6e0b8c17281bd0cea19ac302853f0c4e41742b0854f21364314013848d05123fcc585887d13c91f06028801500161f043db82e500a2005400580110d1a0db443f8bd9105921fe02886910d0e559485c487d90fe06d242cc051002a002c624482d890618840a247d380a2005400587c18c4a18b6316814486db014400a800b012318ac04842e78daa097424888c68457002c00881f70c5a030405d83ad045509be05d822b857609ca114d0310d6243c20dec0510cea19ac00a800b00221a340fd822b037a2f6431186250c4e186c2b0905d0a9e04f43e982e5210e420483e90830452179c7b342298d1a1a1c38186fb057a0b9c1728b8f03f627c45a08b050e8a123c59f8dd10f820da41378a45190e08a41b647d3a172426c862882d21ca1794582848f0fa520b6346868721ae1c0c34881fb0fae1f3c1cf8c648fa727c438d8b408f6f2e3c0fd91de837b08ac0288691002a002c343868d03f605140de81bf0c5618b410b87690e06421c17290d68457014400a800b0d0e0044346822b028a06f40df862b0c4218b410b8a990846120c381900284570144005868700221a3431186250c4e186c54c89d904561edc52987030182495a115caa513b22ab4348868d15261f5c11547b78d221a341b9c1fb06e51e660fb839f04e11e1e1b2800b0022030405d82b900ce490a31bc5b90c5f0d3c46a87451f81177e1d681f70de20af413944af87ee0dfa1b9c39f10fa31943e7436d8766250a12fc1f905620a4212bc6fb036f0af4394419984162a1a04dc01500160512048c62302890146348868d03f60664028809b0c3a18bc04841b38f0e3732049c22d045e3512048c09b0c3a06cc335887d036e0244257825704be1ee44f880930326229c50e4093813618740db825704be1ee40d989f101260db4028874106e61b543e94373811e07dc1b9425f84ae06cc04d861d06da21f404981b7012212bc04780150d2250fc33581f715ae277412f894b095a0dce3cc8f4a84bf2b5c00a800b002206544538a0884af06cc04d861d06da21f40498011002a1a44a1f800b1ef6097c302836d036e0e6402887410fce25cc0498f7b103e0b7c0fd81f7171e32ac8468fd706e6008c12b8858895f27ec5a18ae10457066c4404091836e026c30e887d01221edc3da8ad681230db40db8399103e024c00880150366026c30e887d0d2250fc0cc80910d0e01443b083630e82181400587e712ce25cc4ba8f7b0456097e56b89dd012a06544c98a0900221a3486485e7127a121485e422b83f207dc1dd8b8f19563f5c12b825f203e27c41158095148a32744cf425f877618dca7e41b78366026c30e887d033227e456f8b41033606dc5a787bb1ef506de0cc80911652026c30e8b41002a06cc43e8691287e2b7c4fc819b1ede14ac59a836d012602544d2808f0d0e01443b086750ce619ac3bf944d102e199c2d083f102da060c08e4093802a06cc04d861d10fa0db4348943f0332024434380510ec219cc3358605012627e45948adf16820e5c0cd81b71ede3dec43d85df0a561eec4438b35169e1dfc2d088170cce05241d981d11449024e04980150366026c30e887d0d2250fc4ee89f10f723dec6f284af03e33d748644093905a243c00a81b30136187443e836d0d2250fc0288741012619d4339866b0e361b5436c892515ae281c0ca825f03e2252e7b685e51edd249600580110f722cf450e819304be0a1c05c490f905a026c30e866b121e1ee43db88a71685243e04d861d10fa19ac56b87b515c2229e1ed8818905b0db41cc80510e82181435d436d813618740d980510e8206640498a71105a0db243fd2bb0ef921f60fd8384905b066404d861d0d22014434681fb0c5f4b843e7839d18c90db60fd836d070a295a1b6ca6913aa1ee43be89711106497204dc1b30332024c048867500161a1c34684230c5e1c0c1b6809b14ba29c44ea8a57105a025c4c5887d0dae0a1c536487d90fa07ec84390db06f23dca43ec5f110fa3fea416c0930332026c53881b313aa0e6c1b68a570016004406080510e8218144a587b30d752006213844481370db4346868701260664381800b002206cc06080910c5e108c04d89f916162b7c04f8ddd093a17c44a5449d905a374a1bacdb7091a36ea12fc1f70f3236a204dc36d0d1a1a1c04981990e06002c00881b3018201443a082df0c0a0e6440089e5159e097c24e87eb1bba436c4b9809b03d20e6440f81fb03ee2e3c7e7908704ae0dd442cd01f04560c1461b449d84be0db440081b313ca066400580110126030434686870e0619d436c8b07107e2b3c6f281fb03ee36d46e883790f31097e1b68801159e06cc4f28605033201443a0800b0022024c060868d0d0e1c0c24e83990cea1ecc3be896712e2229c441825f0db22c1c955883f813a265c143c2c30e55097e12f8193141e52e40628ddd013a265c06e8a7f05360edc5c786b1050d) (q (ReplayFast.packedGroup 6 0x26436e80bd0e0636f2127c24f114605e43d3801500161a1c008868d03ee0d8c1b483f507f6050c2b1875508c6146c29086fb04e602f47c74d4f95722a741648ad09a472b0455282c915ad1bae1178d2285db07ec0fb86ea849f002c343824f05d934761178d1c9a2f354421c8d529a2307e40fd92149a0f08bc69684391a5d31d66908c751a3d1bae6ec8d1c85db07ac45181790f461e9c3a08015001607ec1b3836306ba0da41a083f507de050c2aa87551bd20bb46c386eb15662a5457b8995103e0aa4683837f1595341e17482c91bb11bae6c38051002a002c09e8143085a1a4434685bb1c0247540e0808f0dd61f5c683899315a214149544d07971e33dc6e6822f1a2d33de1bc8d4e8dd70144200853f0d2200540fc868d192e3e24326817119861f446888d0f1a0e33dc3758cfa85db07ec5188a2f146a29344c485bb072a015c0c0886911720bb46f6c37f146537a600a800b02861554216866f0b3a05c475d8cc3109233f46c38a3d146a109c5214d8780aa016c4ca48a382f21e8c3d3801500160d9c1b1835d06d20fd41fd83ef028604f42aa85630eaa361c21688a31c1219bc292851f085a07dc34686870df609cc6f686910d1a07ec6f4868d0022120402885fa9c13361c348868d03f60474058837f1bda1f5c7c487d0914726d44d989ad002a002c00881fb085a26ec70082c91145381632887ce9c0307ec6fa8dff1bb137b60fd83811bda2a445178a9500b637346ec8b8f045e0c446bf4dd983f207ec6ec4ded83f637b45188a3514660b246ff8d511aa610e46aa4dffa93610fc22190e89beb07ec0fb8d1d1fb610fc7f04ded83f207ec0fb8ded14ae2ac456581ff00b634746f9cd29062234626f6c1f903f607dc6f68db100b60b2452c81ff182d37b60fc81fb1b9a07fc52a82c91bb334ac1178d549b9b07dc68d4dc383263b1a6ddca2d03fe294248ec427123936c6518805b156505460fc8c651b5e016c0a84daf9462053c5214da594c2109c53348498b46330c63288489987330c55f814b1431361600a816d085a1a1c005841f136a26ec4de89c1138626fc4d5840d084e055478f4cc3829a053c5024c659e3e3ca42218d029093168c0fc81f7109228d45768cab1daa08b46814b7793c227bc21389e889ff194c1fec29101e105e63d187a700160d9c1b1835d06d201bc03a852318ca1d5427f81790363158c22c417980a2002c03a806f0a461004027801507ea0fec1f78b65027a06bc0d88a2d14ee26c4546881f072a330c218865709de0ff45008b77077e0a8c0bc4cc3951a1a4434380110d1a193c32386530ca2165c3e78a8701e2280454787290f6a04647fb814b16e202cc3818f42836306bc2c5869100221a340fd81b10c9e191c32986510f9e12140788381023232fc5c78215197532fe0fb8cbe836306bc2c586910d1a07ec0fb84310c92195c32a84ef07fa13a43e78381036232fe5188c211c022b020d8c68d0d221f3c0fd81b11977293452289fd1f0a28ca0d8c1f9042a3d645a189c503622cba27fc051001601d403785230802013c1a08a91136628bc55684ff08b22d9453a8215197610c4551865503622aba65dca75155a1a440fc868d0c9e191c3288a9d0f9e2a9455787150f6a41e25b2c1f907f615461f7829089ff207c4d981eb152218c4027801503f21064227855115322d9430a81711546053c2d8817f10d632ac468821509fe142453a8a9d28da2aa2655ceeb1dee15bc7774c6586d2002c00a8363028531264d682151361308652a80b113b52dde52880b113ad2d96329816d0b45218e0fc81fb10c529be0e8956b100d232641182ab1191294e31f864516711d1e3a3834f0f3525b60fc8292921f1a4400a890e927b1a4400a854b0a7124961ad83d50671243e2e385c10a71235635b8f2c914f1a4400a85390c8e14ea2c5c691002a162c21886490a7922060fc8ef710ff1aac7a047c183f207dc02780550f8121f60fc81fb0eda1ddc3b88a9115560d7419c48558a16185407e87e912d2215242cc0510d2600540058011017620fe09b8536905b07dc0fc824d00a2002c008806706ca062412584010572144c05e47d383f207dc027822d0f830934517462d8016004434684a50902146405d4605802a002c0088ad7032a28220c7c0150016063c09f456183ee07e4126454f83ee11741b9854f1a3e348421c83748a9f07e40fb837304623ee4221837595ea1b1c57943739492292c3628a348513002c03881f7139226ec4d686cb1a4a01644c1422b9632109c57a40919f220782028c00b0d0e004434681f70122014431186250c4e2f64115828901821c0c2b0854f161629c404f8dbd06e60dd22b0c68d00a21894343862304560a24381800b0022189c0608bd9012207dc4f289d5246236f42af8fb68a9f1a3402886250d0e188c11582890e06002c008862701822f64048867503ee153c7e48fcf0922231c36c883f160d153e028862304560a2400580110c4e030404881f71b690dce2af805086db2b8438a8a78845701442a7822a85131a3402886250c361a441b9422b8d1a00440288bd90c4a186c048869103f607dc3eb822b15ae0a247e183791e9501460288015001618b434880510d0e1da404880150016004434681f71fa621640a281bf0c5618847a582170846120c29d87031f8a3f247e5941b1f9d) (ReplayFast.packedGroup 6 0xd74548815103f20fec1f78ce69aaf0da41b183671a3221c41ae8a9102a207e41fd83ef0a46339e148898f153a07e40088a7501da08540658ce69a33002c037852300e924761b4835d06ce05444de81f907f60fbc148891d171d343602d8d8714f614943878af299f326fc02d8ae6997726c402a898c9883419c11a8fbc937b26d46d880550a46264248ecc49042a016c02a8a7b0a46263245ecac3194a2642177c2ef1a5521c605b81f703f605440fc8e6705da0bbc1178d1a85df34dc1728d1882f3349c48e8d5682a305e405b87a902a20d8c1b38a2f016e002c1ae83690b86173403a82ee870319e43d4417982a20d8c1b38a2f06d226b405b800b03ee0d741a083f507f61e941c081790a32145428b851309fa01bc4c48a3514921f4c2dd82ad10e10e063d2836306ce28bc1ae8a31016e014400581fb06d20fd41f788bd137a01d429184011882203432586590ff60e0465d4c418f4a014445e836900160d9c4de80750a46100451e8363145e26b41ae8a31016e1a4400a80110d1a07ec0fb87930b2a1664329864708b227f42428a45029631042338a390832050a620cf331dae0b9478949bd917a1e940a8836306ce28bc05b8051002a002c343835d06d20fec1778143027a1dfc4de8401023a16542c680b308c2107c2b249bd949e07ec0fb8e67147a002c34385250a3e148c524841f085a28d43858c751a2e24761728d88917b0d9c51e87a502a20d8c51780b700a20054005868700221a340fd81f706ba0da41fd83ef00de399c0a182ef0efe247418c86530802147429084811472107c2168a350aca31d468b853505ca29142338d7086332624005806f147a26b45188015002205b44fe80eb0296032467042ef935a00540fd81f702e236bc67c8cff05ca34320a8c36706d226b40f58363145e0d7451880b706820fd41fd83ef05de317c0a8876d117a148c290898914920ab4411891d0efe36bc8ea8a3305920ed41c58318923b29244c48a3d03f200440fd81f7149e1c2c1488a2d01da032c6208e56917b26b462f8a3100161a1c0fd842d146a015c4c4851f083e37fc1648dec82a3054405b87a88f473c442b78f1485df054405b87a906d20d741b380b706c628bc0a8817900a2100402789ad03f200441fd83ef05de16543298461146a015c4c483fd02350bbe51e805108021a4400a80110d1a10c43c98a4308c220343258a35090a291429e891c82f3014420086910eb222f40bc4151809e0d9c1b489ad002a002c343835d0b8617342e481711b5e28d4217924502a210ec21f8f2282f326b45188051002a07ec0fb84010eb2195c3278a4f02da330c52187771e3a3b841728f46816f014400a836706ba0da43d387a3016e26f41778a31135a05e462f84010cae193c0b68cc314861ddc7864c5f8a321454434c9890fd7015c51a417986ce0da417789ad137a02dc0bc87a30f4e01441ae8869080213f428c87eb0a2a16ec51a4869935a28c400a86570c9e05b46618a430eee343a3f5c2ef06ce26241b489ad016e05e40fb834107ea0fec28b851314920ab443887d3947229244c4800b0d0e004434680bd14561bfc04c86db19b50bbe4de80b702f21e8c3d3874100a20054005836706c60d741b4834107f60fbc3e98c5f09fa19bc28c85150a2e1fac6c382ef10d22dcc0b681430aaa16746f381e09bb3361c0fb899115662b0c15485bb0d9234940ff8a5510e349e4047827090d30bb40fc81491b9a16945598ac3084a1b2443842ef8a3214546c382ed0d0e002c289841f0a2e19bc00a81f92a6605c44348b7305c6330c0f180e71b9a2afc5618a770b621c341774dcd86260c3c69c4c5f80a2005420086570c9e05b462f89b51356270c6a9c15516f1317e02884010c9e195c6618b7916e601546d8899108c213bc08d4b7383f207dc5b98d0896f307e40fb88a31a222dce67c822f19f5228e0fc81fb03ee093c4518ecf117308d477848a3845a228a3e9c051002a07e40fb8a91136622e420086570c9e05b45b98aa30eee3bdc77087d31a1d22e628c85150a2e361c54a88b9155126f605b81790f461e9c1b3835d06d20fbc6a989bd00a21a4400a81f908021d6432486570c9e2734564816d0a7a330c59c8b7908c232ac57d805b05da0c446874b798cae28a40fc83fb07de13bc148811b151e269c10a80c700aa339a4dec3ef06ba0d9c3d18179016e354c33785190a2a145c3f58d8710362bec5a48ac911731b24688486983f207dc6948d1918ea0c4455947eb816e144c28c84fd06d21fac4de42ef9b0e0604434886d11721c141778b791566467c5614b799b0e07e46888d07045e265453d8c5f077a2de26a9d48d149d305e29a876892e72b9c2918998914708c4188900e849f305c1168235206d02de00a800b03ee0d8c1b483f507f6228c1278983137e14143f589bd12e626bc13880b70279354602c89ba92e70da412788a3137e260c28287eb137a0d9c4d6836313660d744da81790f461e9c348868703f207dc0ff89730ed2482c21689bb00b237cc6fa497386d20d8c00a800b12e51fae1b48367135a0d8c4d9835d136a1d0400a800b0fd625ce3aa81428fd7260c15481ed03ee0d041fa83fb1396207c1ca861508c626bc13982710daa023c3f5896f12e6210480f80fd077a03148d089b088c7121c005868700221a340fb825503fe))) (q (ReplayFast.packedGroup 6 0x3e260a283a31d513e160708c389ee70d5c19c83ed0601241e01b89069ebf0afc08a4f5d86ca09427a9c0b7064a1e3a7a8c039083e4914289905c9e8f10b4217851313e53d0e19a83df277205d2799d44921e53c4ea61832f07ae05b268acd1508724e4268acd151f2906160c28143027e53dc7894f2d80ea01bc29184589e3f46dc0a14f13874e0c0276bc3f707f60c02736c6a50d5e4542735c65d0f1d07be341859303de516a723d3cb027d326664c853a9c8b171409f457f8d0615fc29e4759886254cc3ac45f98bf214ea71dc7310aaa14e25f2c3db17c9389e0b081e2996b0b041ac8386978b4b7404a8bc484ef09dc65a82709c43207c1dc93aa97a70d1410a831a8f3b143c5e944e18a02138211cc6c704721e7270fd22b00b21b249584e0b8c8a033c38a956c9c130d941244937833e033c1e189369bef19549d684f90116120a6fac057068e16ec0bf4df387da0fdc14a4deda49a0ac41f682949bd3113c2164c6f89aa020c637481787b2205a6ecc6fb2a621bfa6e6d4f1259a326a1f4c857108221ac49083e902fd36c63988555248d142640e870d0a12494a6d7c1e90c324f5c3734d8985825272494c5b3081a24a2471c3af1d090dc636288e306e1360e1a7879e8ddb1bb43954d518eaa1ec262ac3b903a51eb63aa87ac97a7031c5e6c29f01fd2d6e5ad8bd31796181c5e64bd38c12183c5e94b5b8c26185c3068c548e8f052c1a3817e8b6b16d43a3450583ce14140648b5a96db14ac319955a96b7190c94948e1832618fc5b6436986d217448fb444596b623842224c2982c22f9632c81de8c47188c5f0c51b08012dfe28f918896f717441b487ac96df2dbc5f08b7f02aa2dea5f0c14b029a30a25b7cbe516de053c5f04d0f8a121c72270c63b09c1339e3bf9324993714448fc4c3b9f8e429c12e8dd4986b05340bf4c278a1e0d349ff4b65890e1b742068701083a37da438c7370b1a14f23fdc2831d051ea61ce83cb070d1e96108820f05aa30d48d846e18046097424887190dc11dee01d822104463d7c7ff86f587a2326a27fd3d10d321dec5da8c3a87fb474c64b86f4847701f471d41518042009466540b786ba1a4405b823b02a219b432a864f0f261ea20a8c23b00a205441c0c5cd0a2a10020a8c36306ba0e045488369136a08ec0a88051002a002c1b3834107ea0fec03a9055080213f428c85171bb10e0611d8151016e0144005868706ce0d8c1ae836907fa100428c85150a2e144c1c08d19083e118427f8aa90f4a1b2454a47a583f234cc5b2821514e913fe1768051002a002c0fc81fb03ee0bbc187814316e615942c9817088c3361c6a88982860f07e46e682ec84770544028801503f20d741b48871060e08ec27f82ed08c210043d285c31b9a05c45b94461860e054427f82ed047621c405b81f903f607dc1b1835d06d219b4673846116e610b418782ef1a5e26cc5d6814b0ca6280a27fc23b10e2054405b805100160d9c1b1835d06d20fec03780750b9a360c200872919ce07e41fa83fb07de13fc14881190ff626cc54e8aa914ea1c3c10a8ef30296053c501865315451fee0fc829103f607dc6878c270ff635c610a8b8e8ff70144343868d03ee2a246dd8a810e1609cc05a8a8f0df620343fd4c2783f207dc6138691002a004434681f7042a250c544870b151e2034328864b090a2a1c29e8f4c9a1f30847de8fe3061e3b72610cc21045e464c172910e9843308483a423b90e202dc0fc81fb03ee0d8c1ae83fb07de2a4455c823b197e2b0c1488a770e1e41d47de8c2185ca40e211dc36906ba2ae41b1830710e2054400581f903ee0d9c1a083f507f60fbc610806f197e2b0c1488a77047608bc3878fd089ff0fec1f781f905221a4400884ff01e219643c94cbf87f61ca2610c35d06c62a4418380b703f607dc3558e66928307ec65f93591a1d227615582a314d908ee0fb8a91158629dc155819f127e2504441889d047607fc52a8271016a023c6108ab70726185c9554d5995022c5c3868b1c9a471a34008848503f62c546918e8699cf00540b6865302e132fe0fc81fb1b9a0c546ac494395720854540491d989226d2183c87102a202dc0288369009e0ff42008307123a260c02c846113752476438805107fa1004183804f02a202dc6c384618f5211843e0c59508610ff600a800b06c64152183c3fb10e2013c08d81f900220d9c1ae836907ea0fbc18389b507fa1964673430787f621c4027811b123a13fc0a882ab023a1f0405b80510d2200540fc80110d1a07ec0fb836706ba0d041fa83ef03d635c432c864d01ba0dfc242853d0fb21fec6ab8943197e2c545978a8716861c3c1834cbf9eb208b47a64943811e2b2453b8ac7197e0f144a14d7183f200441fd83ef07f9355e1c5839515bd24761fd8871009e046c0a880b706d224746ab805b0e522bca6abc3fb0e52271a673c691002a07e4008868d03f6194c32680dd06fe121429e89c518921f647ac47c1809e21c40a880b700a20d8c1b483fb13661f0402d898f152a046c2e6891d080124de49b81d489ff07e400883fb07de13fa48ec5cd0f5236b42304871923a0da41b38d190cf2054405b805100161a1c008868d06c621c454e8d57085a2a5467385250a3e2aa4240841f15321b246b08d651ad610345d68467153e4f845524ce786d20d8c1b38d1910e2) (q (ReplayFast.packedGroup 6 0x3bc2523c1f9080a030c00c47ef85660f449f447a5806e1e92263c7ed0fde131a520c4e909c600e482e8f51147725ac21146e583061b9251bc0eb24aa03b246bc01f2621105e42588d7014e105c0d7952492f725ec48c857c82e707840b949e38a1e233a3fac42701923a7a26dc4270a02136a3d5c42718c91bc6112824a8dcb001c038468f8a1e1a2e31e91b0862f0c5c34586110c262f3a345c3171796186462b43178c1e185430b8bd485d7141c2858b6684a30374a52412593c61c6c57c40af8f5609440578403001a0c5c2048017080a11648ef862505d61fdc0398143181e0da4092838485d71b94175461f83da210a175ccbf0f6109460578407080628dc0068685062e1bc41088409080a1eac22c91df0c4a1a3c52d82510802187c3fa87ef277a1cac7a7822105862a9c5238a6b00e607fc62042518f56477c057800d080a100c22c82eb0f56296c3a080af080e100c51b84090c4a1a3c8ef86f104a20c5c00686850422101484a8a3b0d1631d251dc6310806101451d86a91ab528ee2018405046a10fc5208a3b195e32c447b4a5b815e100c20487ab0c4a005c18b800d0cba050a312c7550c4a159251bc62923ad1a3e3d591df04a202bc202840308b2003434283170de208443478a370e520adc161822100e63352378c2bd0de21caa51bc68f146e07fc550840d153528de532840d14bd1a3e520840d14751a2e2018405087e110c7f342ef901a32fc3d742eb8fee01ca128c0af080a100c3d58459002e1a3c18b82db001a1a145668a9704a22ad416482eb0cba5164796820f146e088c1278e671a3a0bba175c0af080a100c3d58459062e2a5c5668251156a0b241c580170d1e0b6c3aa8aeb23be1d04202840308b22a5c55a834308121a3c00686850d16101c9458a370446093c53e872b0dde1bc43fa8ae514b610040ff86311fb2320c1758fdf1fba32142a0921729d129f651b800d056e0b0c53e8073042a34aa128c0af080a100c3d58459062e2a5c006835d279e1ec4128928b146e1ca415e82b70586296c110807303fe3f347da82311a351fde1618ebc84a30d7418b80af0d0a0b0439587f70de20cc412847ab815e005c18b800d20a90c5e05780170d1e003434283a906c60c5c3ab87ab0f6219cc336936d0de2477c106830123f20034342820d0d1e1a2c180949505a243d43ec51f98f021f1c16e51f186ee33528efc2c10e5146c640e9252815f02bc0fb81fb2362467e1d4919ea36302bc05b8015001641546a891b0a3af1bbc26051b783ce23da8d8c00b002a05141d780110e521c9437791e91d513fc65578a9d1406382c53a4fbf9b7607fc4ff8a7314c2382e1e18e0a90d307fc66a431982ee21a418c4fb98582092a69bc9ff29da262a3fbc72b0fee0e1a24fc501103a190424f4cd5988231d4221843b1fe1310668f8fe904623ee25f5cccb19b2334c1178439199a0fe466a4b7d903a48ba494c5b30b762df23d5c3630eae1eaa128c36704a24ec412548f78a0e183c494449f8c1e16cc49088f7093d1d4e21c8d008e9f3efc69b823520d11cb61418e2c86ef087c6208d34843f08b41178d7a815f02bc10f87350e520fdc1fd872d0f6219cc1bb87fe8e5b087c372c7ed0e49087e05786e50e5a1ca41fb83fb043d1b963a7875306ef1b941bb47538e560fdc3fc474f8ea62faa057c0af197e1eac3a78beb8d2a1b9439246ed903a0eec5f58e8085d307fc17440af8ea61bb41fd87aa80c7018c05751a78f9252da8cfc3630eae0c028ccc3c7100d462624085f70701461e33786790b3d45ee28e8400a2db1adc5c78694a27f12842004f9b8da250045c691d30a2a3e6a895cd3f0816346c5c781f91a8a093422e822f087228d2621c72f0d2e310a87fc6490c9a03c20abc72f0d9a055a2eecc630bb9353627187d498c70e7463187fd21fd06960d28d4ca21f12349f384709f4b048401c86a105e63e9416c4bc5854a2f12885c4a7094213a44b59437080143fea7b8386982f1cc43e48c168b6f07ec34a427b8b6e09ea877c5150a4603aa874c41325ce11b286dc4e50901415e2179057085943660c1816c834f07a40f381a68f4b20ac08f832905e61e9286bc8b126853e2e19f8f8b08590e0e01c855f02850b561c182d4a16306fc1c34f858a323e12313c6270ac940a617a94f89b071b2c2dc8d8320524b4a841c2f3247d41e6010949684c7098c66c50758446083c11086f504192fe61798bf8a0a70a34a614033905600ca1f3c2f307cd40de32385fea06310e4677cd151aaa00046844ceb880a475a019c03305f60e1a671ccef19c233ac0008ce2a0331abc6a4500388be046c800c51f0dfd3ffe043934c9fef101c93d496592ca439a7f9c5e90bd642c27f5ce970d4a3a4a7f2d0991fc71a9484a43fd88621f541fe49d1a30e1972475c31311d5231632693b88f531ce4178c2f117f20cac82582dd0f52089230dc58f0a7a14e421895330c92186ca6f840086fb0e2c16489d1118a0df27edc613012a0e5c8d341b5832a06d27e7c2a50c322f1218fc39d063d3f1e3e2923a9f83192428984008e931d2480091da9f6f193c5cd4fb381121ba27d2c3c90422083c1ac91b0994f329c86c4fa38d4255ca186c5c906193e7e3688bc69f371b442ab84190bee120a7cac6a71b9d3e461f683f7051d1e9e39787a70ab64d2a7c5c64f1ea1) (ReplayFast.packedGroup 6 0x54005813e8837002c00880bd016e00540fc81fb03ee1ecc1b4814500e61d5c17e824b062e0acc1bf841b1316266c4d28997130a027c5b2441b883611244ea8bab13ae27d44fc89cf0db20264063885488932f1404e8a5713fe064c6d9441b961629747e789e484af002c34381f903ee1d0412b824d009e01c41b28c0f1f72092c3b38299057204d420d844915fe29744cb89e50a1e184c5e244498a0e1124531899b13d6152630b8bc48893141c206860f0b661524489891110ba1dac22486950202027404c89d48d2b268436289a28b6f208c4108b4488372b8c52c8ae9132a282c4f08aed15e6184c31f85ab0db6234a12bc01502ea10bc005868703ee01cc12b8c0f0ece0d8409a91f70a5e16a413a82ef0836127c5598a0b1aa62bb224fc00b0d0e108c1b1874b0c2e141c2068a6315d6266a20dc01502ea283c5808d53156d0d8e0fb81f919aa0d8c11a822d207d0d8e0fc81f7144e3582177ca35147228fc4fe89891486292c4e98a2b0a0e18fc4108fda84af002c039801502ea1a1c2118257146a28e451f898916de26b420680571a01095e00a81750b6d0496008868d09f2545c14b4013801601cc00a81751b0a286c18c400d8026049415e9527024a310c00982bd0e5e1a5c3f6876106c60e941c382ef063e0f3412b8ebd0019095e009918b0249003639787ed0d9a310c00983a50d2e1d841b18125057a0e1c20d800d05de0f3c37986d505a222bc93282570d2a09dc51c8a3d147e28d4527808f093d0bbe36687ed0e5e0bba50bc3d907961f4220dc2270fda310c00983a5024a1bcc50b80110016085c2168073017604d4230801502da002c0fc801103ee004c09286f30d2e106c5b98d45144e401c559814b1375289e6838c749437330c20a4a178d2e1cbc006920694232d4c7314a0d8c9a484a1b7c7d70c961f4212bc1e703da2d7a092c7ed0d9a1a5c37d8c4300260e94397876106c604943d79557198e19b41b782570962206c1f892b68beb0f6c078425798861cbc34b87ed0ec20d8c009876f0cf219cc12b84c3079e30b212bc0130e5e1a5c3f6924704ad16de2308415060e330c4da441588c22dca1b7c72f0d2e1fb400986cd0fa200341b783f10b6e05621b7c72f18861a5c3f6876106c6004c36686fb024a555c3d786730cda1f440ab836f001a1e6434a436f8962491c2fd41258fda1b3434b86fb001a310c00983a50e5e1d843d08415024a0dbc82d827686df310c39786970fda1d841b180130d9a1bec3d08415024a0e941c3880f0fa2055c2fa864706dd105625184ad080217dc4068156824b1cbc34b87ed0ec21b3437d800d024a1f5c3e892e1082a192c3bf853693db27d45bb89e113ae27a438786c922b5279e0638eb093c72b0455e88cf8c0e125233ac1c30ace330c0aa89b48c3b27ec4eb8e0b13d1049600983f1001a1a5c366891502b100366218013074a1cbc34b87ed0ec21b342038405080610244678257001a159c1b783f102490dbe1b1872f070e0c7c1e781570f261ebc339836e84af1b343eb87d10c9617ec33a861d04ad233e5e5851b18b100366218013001a0f34092c2f502b1003639787ed18861a5c3b080130812005c202800d074a1b543a087b305ea0bfc1bf920107e20f3c1388157011e049446684b7027e2d543c98c0e824b102400b8405141a278c0f385c32a8205b409a8125119e2cac5a88b0d103a191447b48cf8e3627b446789e6941b285c5138a11141a233e2d9840d17911f8e40f85070c2a233c4b487e293c7286c5818b3716422bbc59d81e70c8a207c47b467783da16b44f142ef8fa2203c168c7290cf21eba009c72f0d2e1fb43b086cd0fbe1bf428e8b67080e102416882ef0cb20f6c00987d725c210043d0882480270b443ef8b67080e102417783db0cb21b3434b87ed0dfa19dc39787610026310c1b1839d070e0adc16180ed03c12bae02c8bc485df055c30e920485a31cbc34b87ed0ec21f7c36686fd0a3a2d9c202840916aa005c621836315d60bbc16887d70fa2192c1ea956885a30e741e482d11b7232d47d44aeb8a3a1b343f6872f02ea2bac3e8839d05a22be2575c3d50f022bac40d4b558b86168c0ab877f25e9168e30e864708010bbe39786970fda1d845b382ef081210142d185c32a821dfc0ab42ef85de2d545ab4bcb8b9a11625abcb670812101c3ef8b570c3a17ea5abc7df0d9a1a5c3f686fd0a3a310ca95839d15f12d5617a8c4285df1f7c36686970fda1bf428e872f0ec2310c1b1866d05de1e4c3d74b539c7a396c71580011cb925164a28b5716a6033c5aa4bc98c22152493487e296cf1f7c36686970fda1bf428e872f0ec21a540288b6702ae0bbc20087a118890bbe33682ee96cf1a5c39786cd0d2a01440fd87df0fda1bf46218b670fa20e7428e8af896cf1cbc36686970fbe1fb437e851d0ec2192c20087a11b1a1ca257cc1bd0e512bae36687ed0e5e2bac32587d105a20e749004aeb8cda055c40693ce959b016c6208d61045e34b22f8c6490be2138c20040f781ee16f455ad29f02f91776172825d237a008c8df41a383460cac2ee4aa786620c8c1c34aa1805204b2310c2f50e66155496d8141177e18849e34a9b80123edc2174a978012003c2418681084511ce040847294fb0e042174a6b91ba47345e44a658e6e14f252fd24b27f2145482e4a5baa7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb41f8833307a203c407c8a09143228a45098a03140218f438a864113fa0a743768c9f196d190605b81f903ee092a07cc0b703f207dc1258a5303ce07ec0fb919f0c822ce45708b1d155e293c547838b06960a7406787491d02407c1f5888711ca216c62a81d5032605344fd89cd24660da409b808f009e2cb407c89a700d2238c57d8801161d1d260fc8c670d6231aa320c1e7103a46644ba86410cbe0a8e53a8a2d10d20aac1518a890bbe294232fc0cf0e2a39f2320cad1153a28f4540829d1d01187612b87c903f607dc91d919f016e1a443c9876d03f21ecc80b81490c82197c0f38a530e921f0c40e83c7233225fc4ba888b03aa0314149861d1fe20ebc1c3829910d2382c5688e81147921a653c8e8114591f0e3b6801103ee2b8458e8aaf13f6293c1dc838b075e0d2c3e185df1b722a3c0788fbf019e393a3e1cb1d03ce07e45a488c9110e075406280cf05262a3a3a4d23b0d221e4c05b901703f207dc8fa824c8cbf07ec0fb923b04ae467c05b86910f261db400a800b00221ecc5048a191452273c5098a03077618f41d78807070e25d432f89fd196a0acc15f80f10cc628044c380cb1cf9197e14c881d077632547404641802a1a443c9923b016e405c0b7825703f607dc8cf800b035e0514285c5d1016e3542249c0b70f61095e91d80b70d221e4c3b68051002a1a343d987d10f9e0f2480b814902de174412b8fc10862124c32d87490a16197c3208af7166a289458d85ad084e25ec8cc465f939e27bc2858b7713c246642d6897a8cb707ec26d450b8cb6142a320c49300a21a3434887cf247600543c980b70fa20f2480b816f0ba2095c7e084310eda1ecc30c87490f86142e32f863d0c82142c57647c3a4761a3434887d10f9e1e4c1e48015016e405c0b785d104ae01447e084310e9218640f48493103a05243b687b30eae46644bc89690f861df23abca19142618145054749816e1a4434381fb0a360dfc1ce87b1179610643b4449380a21a3434887cf247600543c980b70fa20f2480b816f0ba2095c7e0843102921db40fd8b3914522d3c58e863f03ce207c1bf815907ee0e241ce83a114e62abc4fd86190c0a2bec28d8493149e0d2c0ff87570e922cb420c8bca8eaf1b5436c9341169118162d684270a0212be99e88a884af1a443c9868d0fa20f240fd84af04ad118e52983c714dd095e12b86870d1a48ec05b86910fa21f3c3c983c909161c0c00a901702de174402881f9063e0a443ab86050cc6192420083812a66146423147e38db61b745a3446380161a1c20f81f903ee092c039874b087a1c345878463155d10f621e8a7e8e9707e40fb8a4915e629b44348aa88cc735649ed87150e1e2d22285cb1314262c742d688b688c7293c5398b4f08c6269a21eca2d14ea29444c68463151910de75c8d9909323a5a20dc1fb03ee3a3212bc68d247602dc34887d10f260f2400a901702de174412b87b100161a1c2b1842284af1ecc91d868d0d221f443c983c9016e405c245841b04ae00540b785d103f60dfc343868d0e06002c00883a1018247d4879845d14b22bdc4f0809f0dba387212bc0b70d221a1c34681fb03ee2b945078a5d16160e6428587410cc63a3412b441ba4761a443c980b70d1a1f441e490170eda1ecc3a58741087a106c2858a0e8837122c0fd837f0e8210cc217800b0d0e107c346870303f200440fb83f70742092c06082eb083610dc8fa91f113f91d5e3a580151c751d2e346923b016e1a443e8879307920054347d017288605ba302c05100221a34395933f0cde12042fd44978b6616b458f443da47602dc34686910fa21e4c1e4848b002a405c0b7876d0879122e0fd8158887b1d04219842f00161a1c20f868d0d221f443d987df0916142c24b85ad166a299c36e9121087a44da285c1fb161e2c2ca19897912d21df44f284db87420dfa24bc4370c1e185417581371651122e00586870866107c4ff8a25143228a450786dd0b5a18f465987e2886f141c0f38a53116e29cc5a786dd0fc5106e219842f03ee10dc2d68c3b14cd0bae30a861713f1095e5078b0f14722a6452e81e714a60f1c1a582a316f9004e3b68013085e002c3438423002a1cbc29c8051001a1d043d9841b04ae203440787810ece1d841ab8fc70f8e405c0b791f5030e04d42008b5b09fa0bac574899515da2bd457881ed10421252175cd150e96066e302819b0326287212bc42f04ae142c3478b1f142a2bfc1758b2d0b5a18fc8cc8497116e25f43928517091623fc26d8b108d1f10342d98543141e2c044cb8b0f03ce1a3a285d1850872454a24bc507081a2c7c4cd8a15164a2cb42d681ed0c7e4664345897d092e1c143c2441b83f25014891425795c62ba44ca8a0b15da2bec30781ed0a1618fc2d591b0802710bc00a872f0a7201440fc800d02ea095c3c9878f101a203c3d084010026106c5598a0b15da055479e86ab1de5004e05b801502ea002c0fc81f71f72145c03983690025106e27e80b700161a1c211801103f607dc0068527115e106c13a80bb07560e1c15c80731ac635a48188d76883702dc0058687084607e400881f70e5e02f420d875700e201cc09a824b0ed20fdc754475783f207dc3ab48af83f207dc027824d06d2118462f89ac8eaf093463a83770fa5106e05b800b03f207dc2248369083601cc14c824a8893) (ReplayFast.packedGroup 6 0x20344079017157e1e3c182814b138617441b48401037209fc5c74309821203a213fca190772079c00881fb061209fc089831501d22a141bdc90b1cdd09fe0fd9089191207e4643829107122a141bd827f26450c56089800b03f2004414982b321de01ca182c1fb1df61a4412b83610026203c80b878f157e12ec56a8a1903f607dc3d982c91546467c59a8ec503262e3c4f7830503ce07ec0fb83a706020e1c09d874105322c7c3088e2084af12ec00981f903f61ecc19e8abf062a2ccc28587c504ae184c5c783111e19184e3d984bb062a2ccc009850b0f8a095c0fd81f91e3a1ad4773425795aa2cd41c881fb03f20cf455f8a190d221a1c0a589c316f61d043098257163e1da430881350fce27bc4b8819311e9184e0fd81f9067a06e455f450b83f607e419e8abf15aa2864597850b0d1e187a18ac1fb03f20cf455f836109762b5450c80130c260c543e28b2f0a161a3e0d08f30862b1e540fd81f9067a2afc56a86910d0e2cd43478aa30ec60b243a283148d1f2cd450c81fb03f20cf455f814b13861e5456a86910d0e04e43208b1f0ec227bc3a181931e623e02309c79506c212ec56a8a19002607ec30f87c50d1e184c3208dc313dd184e59a87950d221a1c0fd861315451a3e0fd81f9067a2afc56a8a1905922a8c32089ef03261872320c6910d0e07ec0fb83a725120c0230fc1fb03f20cf455f8ad514322cbc28581a10c3b3b0c1888ecc86c3286425d8ad507721a4400581f707de0fec1fa80b716660d844e1861d15460d5c1af8abf19861e3c52186410c3e0e3c1c689ef14ce09c4058806f16f119060fc829d05222a1230fc8211146072a30ec361138602dc599882107f60fbc50c84bb15aa0ee40fc81fb0716187419e83590eda290c1488a85053a24d436386cb16625274576461d85be0d844e180b7166612ec56a80130d221a1c0fd8abf19861e3c164850b0f8a2cd4309c76329650d8605b8b3309762b5400986910d0e07e40fd835b06c22afc3c78aa30592142c3e28b350ec61d1478d8315a0760c5488e450b95aa28640fc81fb165e06847c18ec7062a3d5a284c1fb273d12ee2858a1900260f3c3e68b2f0a121f1c59a860b0d221a1c0fc81fb03ee1ecc5c786130c3a2ccc30f8abf07e60cdc1ac831f06820d6c5218aa30ec6270c1ca8fd30b7a12ea30fcb8f0d2207ec181830f062a1e3c845461d971e07ec05b9017157e0c3c7b34613971e142c00987c7166a1a440fd87410c262afc661830f062a270c735908a8c2707e40fd833d07e61e0418f8b330e8a2a8a285d203171d14260fd819506fe0e844f7449795c21dc456e44638ee21dd456443bb969a1ddc56242a383f207ec78883152065095e3a087550eb604dc59a8aa313de0d0c1ca88bb0ef903e621785cf01f1004e0098b9283730c3c5c740f980a2444a009c691002a002c00881fb03ee1ecc3b687932476095c8cf80f900262864514863d103a06e450a85ab05461f2450483bb100e25fc82a864900a23f042008a0f09fa1464307861f130d0a8e348868d03f618720dcc0131452286431e80f904ae48ec34887930eda1a340fd861d0b9220740fd81f7233e280c0288015001600443d987c90c923f045048401141e0eec1c585170a32201c510898712f2260415681ed23ce407c0dc834d139e04dc4d5401381f2095c91d80b70d221e4c0288693002a004c1e8901702de17441518649080202bc29b80150a1605ba151c6910f26095c00983d10d1a07ec3ec812587460dfa057c1f909ca0a4a009d23b04ae02dc3488793002a004c1f687f10d1d004e348879303f64804009923b04ae03e43b680510d220054005868700221a343ec8649070210bc05784011f82145c28c841f01d20a5ca438625054603e434686910fb2192402884010a2e13f47e0923b0702095c05b87930eda00543d987b10fda04940a4816f06660e1c15c882d1d52118c59c8ae1169229cc5878b2d13f616ac41188e088c7118c24b8ad3032627aa24bc509116e16ac24b8aec8a13184c30789e48547294c0f38a33149e290c5168a35147e292451c83b90b5a183c28441258a32145c05b800b03f207ec0fb83f3115e092c13980730fa502be0fd81f7233e00540059054802703e412b923b015e03e491d80510d1a1a443c981f9016e07ec0928149066e0f243ec8649070210bc1d983f3044e095c52981e703ee467c3b6800b0d0e1ecc32086790a2614643d88d51083e01cc3f680130f8609cc40e91990e9625d438682a28c8348ec028868d0d221f6432481fb03ee467c00a800b1001049691d80f90d221e4c02880110d1a190409280e90a32216c3d084010dda19243ec485b81f20044320923b04ae0494074851903f607dc8cf86910f26014400a800b0ffe1bb4a9786491003415420046ed83f64802320c0f924761a443c980510d1a07ec21783810c921902092d23b04ae03e4057822714a6079c0fd81f7233e02dc3b680510016004434687b3052e1bb424181250f92462433c851900e61ec46a887c3103a0f1c8cc801312fe25d444582a329da1c344d047c380161a1c20f8b0f15f62cb43a4c40d06c51bb607c81fb0d221e4c34684750c8348043ec40af8a2e02ba07cc1fb04ae1a443c9868d01f2187664087d881f310c40fd81f72476095c8cf86910f261db400a800b00221ecc3e4861d0766)) (q (ReplayFast.packedGroup 6 0x2db4594856514be114c58d890315190746009801502ea07e40fd83d502de0d6c19c878102920a3c0a3866f09fa06e402880110d1a07dc3d987c50f9a074415185770a0a0bbc0d785fb090202bc31685170a2a14642bc82750b6e0c5c5128adf161623845384317835e0c5c00585b50c7e28545078a0b130e27fc04b8b648b6b07a43348daf108a2dc469b86dd191d14162bb86790cde13f48ce85130a3a147c229838f0b6e127c31781e70a0a16d4593861f163118be50a89870c2207b43ab45b583ce14142da8b250c3e2c5a282cae914f62b9c4ca8611078614122dac1e70d8a16d45418a810c3f184430245b583ce0f0c49b8b11133218440639292893f28945a58af716362d1c54683158d8a24da177c577002a05d40b7835b09fa0bbc5128b2913f22d2c58581e70c7e183c320882111a22ab44a885b485df15dc00a817502de0d6c18a82ef0c7e0e3c51189cf141e145c28a86411442282c50186d70d8a18ba177c315103e54cc33784fd00a2004434685fb090202bc28b85150a320bbc24f8a0f161229fc5838acf1532079c1e1834f0542507a24fc315103e187c6ab849f0dae1fa44b88c951085187e40f8aab153e280c54a8743236d127e40f8a21168a2bcc59281e70e8a23da177c6910d0e1d8400a817502de0d6c0fc81fb03ee190476b921123ea27944f08e09093e0bba2bbc5af0b562c9a1c7c63f0c76284a18ac6110c2a2bfa151c66f00a217ec33c866f00a21a4434380110d1a04e43b185650942297c24041d180261f343e2801502ea07e40fd83d502de0d6c19c878102920a3c0a381b90a52521ca2d81d105460c544e789f90c7e27dc2bd8909129a514c09c89d8862b005409b816e854716bc09b89f683a30524a9984fd05460e3c18a863f03260ee40e88889123215ec3309500862b07a427e8a23144a20842d786192ab618ec50985130a2e145428c8297141e28845058987018a1b5c362809719490a8e0f48a0715ba2b7c31f88210b5e1864aad428f802600540fc81fb0eda0a3c0ba892502dd0a3e3b681472a6606e40098691002a07e40fd833d062a14a49a785390f9a0a3c1bd8577026e187c1518f7d140a2ac40c989da8c3f0c4c5028ab113b6064c7b5428f8eda1de414745798d0e1a3428985170df50a3e0fd81f9067a00445028ab1051e2ae4a56851914ee26440748571818e38b2147ca05077207e42b88e2d019e0a3a2b8ca050c7e004406290ef03aa2acc44485ad084e24642bc43158eda07e40a395330dda06e2147c0c914ee26441ec82b5051d051e0dc8691002a07e418a8175028e19d4217861f0ba240b43c785710d6a1a3a376c6b50ae11a3e34885d10f1e07e400a902d085e15c4440800b0d0e172c9228691002a40b40fd86b722aa449400190f88ae332ac347904d0ae24182347c5730aee411230fc0510c3e004a33ac147002601442e7861f880220345c9457d91aa3bda229c1f900220a4414982b501d5051e0dc8315002a004c0288691001607ec0fb8147016e114c40684010f420c3478f4453816e0dec00a81750d22002c34381f903f607dc414902f0f5e10bc2e48cab248a15bc12684bb08a628d46ff8cfe8adf002c0fc81f71951114e0fc81f7049a12ec51889ad146a2504188884908763c9a0a3c1b9062a0dec00a81750d2207e40fb878f0c3e051c1268a3113fa292c4d685af0eea0d2477b845310ce05f2229c63f12121adc2be41478d220c543c781b906f600540ba81f9028e4cc477b41478d220c543c781b906f600540ba887f009e187c34883150f1e06e41bd801502ea004c0fd856f0d1e114c3d18311140a26d45628a310c7e16c41aa8c3500d6051c33a445380a2114c3ac468f802a4d3c48791a28adf0c5430f868f03720dec00a8175001607e40fd81f7085e01d403882bf04960d7c3768f110ade3c549a7893d23451bb618889b5158a2acc54882e5125a1b1475e8ac28d1f013c348878f03720dec00a817500261a1c0fc81fb03ee3b847698edb062228144da8ac5146218fc2d88355186a1e5c4338edf110e19d415f806b049610bc1af93030ec63b643e2934e8ceb28140fc8011132253b453b83d9295a0acc075828e8c3f1a4418a878f03720dec00a81750026002c0fd81f7044e12ec03780750c3e19d47708ed31db60c4456286c715860b0ca634675844e002c00a817506f612ec03a86910f1e08bc7a0868f08a6243c33a8f288d1f12ec11380510d22002c34387591e5a3ca45fb86758ade3cd230fc015062a05d40dc801300a207e430f8759080232ac325934e8c3f07e4229890f195512ee0fc8b730d1e12ea1bdc675198626aa18ac1b90026014400a81f903f60c541fd8341016e0d641ab835b02de0cf43b6880d08020054005872906f6142c1b080748a17187c285468f845a22e230fc093171d184e500814d1361142e0fb84bb0c260534511850b1441184e0fb89c9138e142e3638fcc897707e40fb8b731d9e08c476d437b93fa26b40a689ad1496005400580f706e60d862e38142862b004c1ea8051002a07e40fd8337067205bc4068187080106e60dc8b8f03f207dc1268a430126346c1188fcc861307e40fb8309046208d4726430983f207dc729822d1cc90c160fd837b171d09fe0088308837347d40dc425783f20c5414841b99432004c02886910f6612ec56a836104ae) (q (ReplayFast.packedGroup 6 0xafc4b9922d070e16b40278067071226fc3a3834729fd095e22981d103ee095c13f82bf0de109fe1c78a010196261a12bc1f900221a347178e2b1c6e109c267872d1c6229ec28d84808227051ca9981b50546004c407878102aa0f740dc800b03f2004434681f70632095c13f811300e6145428d84150902127c284828f05de0e3c714822f1c690e3e06780c913190bbe77684d11c550a3e0fc89991502250c0638e2a822706d41518147037254cc009878102aa203c1ee83191a32095c05b828f0cf21a4434381f90d1a07dc291851f0a32044c087838f070e1ec43f882fd0e821bec3b48275026e0ec417787cd03d213d424f8509175a116c2138da5128607fc767445b8d221a1c3468af115ee2b9452c819508b514260fc81f71dd63b541178f2889eb28d45248a3d1472208c17586048633002c34383690632148c28f8519083e12ec51a87ab14790c660fc80110d1a0c6487785150a360a4c240841509ea15d428480551976266438789a08a1307e467d8d030a1234122bac1f9123a251471544f583f207dc7798edd045a342a20ac1f9052627f44c48a49147a28b438780c91c6d0c660058687082a26b44c48a350632015c2898d091a06107c3a943dd83f2004434685170a3a1494290845309020f741b484f50632118467d8d031a0a342c284c4cf12850c6618c89ac89eb02dc28443dd816e07e40fb8fb9069d055600982a30f02203c05b81b5028e54cc0dc81f903ee0dec1b4804f04ae09fc1ee806d00ce3ee40aa8a011416261c51085ad09ea284c387842701963a7227ac823053e07b427e8015001607e4008868d0f66144c14b8a0f2a5a1f143e68a251412185436b83910fd225bc4b888410e0a210c07f8d0f0aea13d20aac4fd00221a340f3863f02aa29dc5618ab31322208c2d680c70f3a214c42088fd124215dc55c8513052e2adca9686150f8a2b1a2bbc70f09c10f7613f804f09fa002c1ee834f093e055453b8ac30aee01cc55985190b5a1b2455c84471272067a2bbc1f900221a340fb85230a2a146c4c88ab90902031c3878dcd1cbe142e1178e56893f28146b88a00869f002c292852100e50a8e0da81472a6606e4009869103f20d3c151849f101e1e3c149901706b20d6c3098d190aee05344fe850b0a2e14942908a1308c2261c5058427019633b22bbcd1900161a1c0fc89ad0a16145c28e85250a4226fc20f8461051226ec2138d071ac9127e151834f036a0a3c0a395330cf206e400981f903f60cf41bd849f06ca47dc03680670aee055455989910b56145c3fa8ab88b572acc5628ac30d8a43422bbc1f903f628145118a0b0a122884362857720d514260fc81f71f71127e0fd81f9067a0f7424f804f0a12281451183490b5e25b45008215053a08e48358a210d9614845054577861e4442284c155158a19bc005881b07e2531c56186c721a1127e33c866f23ee0fbc40d42a3836a051c33782a300250f76518815513f90d3e0da81470cde004c1a782a383a20f64151434f83f20a4c0da828f028e54cc0fc857d036a051c0098691101e1e3c80b835906b6346425d8a2d062f2e3c3968f08862b147c20f42a38d2207e40fd881b05220fcc3c741d1802203a428c80f0836b0a3c0a3953309fa06e40098691002a07e434681fb0f6605240ba816f07aa0d6c19c878103a214f418a87d70546142440f81b5143a2cfc55281e70c7e16bca29834f0e8a255c4bb884313e2184409b8b22836b13f40fc80110c66182c18b81b50b5e16ac28283dd21de148c43d82931346221ca768a8a836b079c3058633103e19a44688b6d110a25441ee9453153e04dc4ec839b03690f763058b2715560e5409b81b513ed0c5e5118a030b5e0e54a29874526090c5634680112a5a0f5427e80510d22002c34381f903ee1ecc3e3849f062a145c28a8519052e16dc20f8505018a03a43f7825f0522095c05e86ff07ee1ffc7548741062e18cc2bb83dd141e282c4c389ff13fa176604c85b580b22faa2bbc60d0c1227921eec1e711a24a4c4a883dd07721e6c56e4317943a2b5c5828a6911c227c218ac49f00221a34a9684fd0016114c07883150a4a14842ef80bd062e287458a8af1133e2c145348427019202646c84317802203c41c783171446283c5058a13130e208430481ed0c090c5e282831710422b7411581a118f50c561c780110d1a54b427e83150a4615dc2d78b3f14462b745458b1916122d140d084670e1e3e722bbc5b703f215dc50e8b15167a2a1c0e389368aef00440788317141e284c51089871402119c38780cb1d490c562db801101e20e3c2828577062a0c5c5078a0b14262884500860908ce1c3c65e8604862f079c18b8ad115fa06841dc860927e90c5e0f3831714f229fc0d085ec8aef00440788b3f14462a2c18b8b18893f1a34008952d09fa144c28d851d0a3e114c24f85058b5e16b457a449f8b6e0044078838f0a0a2cfc511849f1631141600880f1071e0c542828a0b142628844c38a010d8a109c0658e9a8a0b127c568899915022c5c57381a1018e1b14724449f862e29e44c681a101922e1218bc1e70786033c9498b850bb617647504315943a2c545788b3d062a2a1a177c9ed13a50a8e33c866f09fa1a44343868d0fae2d045a585090c6620842d787630546144c28d851d08a6127a151ca2503ce01443438b0b0c12) (ReplayFast.packedGroup 6 0x146c82d84b501da322c15987410e96208c1748989148628fc52281ed119d0ba641181f903ee0ba41cdc36319aa1b241cd84db887608b4823439b83f20bae69986b71ac90ba64ca8ab314b22b2c54a81ed05d1027634884150f1e02dc00983db0cde005434681fb013a52e475d82eb0736136c3eb439b8cde0144349801500221a341cd851f0a32120441f439b8cde01443498015001607e40088399017a07041fb8137052214dc27280ec873319bc0288693002a07e4008851301da0a441fb81c1094a20fa175c01329720f6c337869100221a340fd825f07560e1c15d815901da13943eb88cd10b2085a0b9d159087635e204ec691082a1e3c05b85ad0eda004c1ed95330cf2002c00881f70f6605cc30285db013a097c13a808f0176148c28c810713da19943d881e902921d0430f8b35168e2c2c58d8af710460bac2b4409d8f66004c20a85ad0d221e3c0b985db0c0a002c00880c10732145428c839b0b6a02742ecc09f132d16d6113800b00e61a1c20f86910d1a07dc2bb838f185e16d44cb438f8fc60e3a2bbc1f903ee372c6de822d19b50e6e113800b00e61a1c20f801101821a4434681f7130a27544f285d913c10e6600587b3002610542d686910f1e176c00880c10c0a54cc34681f709020e6c29187530aee26144ea89e913f230ec04c83991bae134434745778d1a00442408753001603040fb809f0eae1a3400884810ea6027c00580c103ee15dc61d86dd26b515de346801109021d4c00580c10f661bb44c5409f813a027c4c5439b8f66004c20a85ad0d221e3c2ed852707360424a5c439b8f66004c34884150f1e02dc2d681730bb654cc302800b0022030422d860b0cf21ec43a0861f0c321d041cd87e712de1c144b388fd044e1a1c005841f0a4e0f6ca9994b9018a042c06e838705fa1d2c33b8a6714c229642bb8a508cef027c36c922b15c5187e30c839b0d75176e30280b72a6619e400580110a26146c28f87b10e82176c05c830b0c16116c40f86190efa25c44b4888325ba1836533860d14c1176e1ed80110bb518161ed868700221a342bc86fb0dfa147c2edc25f0b5505ce2d6801307b61a1c34681fb0c3e05cc0ac86fc82e7004430f87cd0d2210543c785ad00260f6ca9987b302e6144c28d851f0bda16aa2b4c63b0c09116e0fb82750bb62c6a0b9c0150d2214f405b953309fa002c00881f704de03040b9845b132e2c1c5808b0b13ca2c1446388230db202743198c3b1c1e15a46d7445b816e002c00880c102e61a34a9680150d2214f4a99867708b60a5c062874313aa27e415287e301320e6442a445b816e002c00880c102e61a34a96852708b628f44e98a4508ce02746eb445b816e00540fc801103ee1584125806d056605c422d417387b654cc33785230a3218bc27a866502e6019c7af4677934226944c2899f13161b5c04f8dd7111a179c707461f8d2210543c785ad002654cc028800b0d0e004434687b30fae187c29185150a36462437d80bb0ea619dc376c68d0d0e1bec0fb82750dda27544f48c3b0fc602643a346ed8d1a1a1c37d81f704ea0274376875794e22c6c61d87e30e8d1bb634686870df61bb406294b88ea71a3434386fb03ee002c00880bb04ea265c5838afd1616279446386d9013a30ec3a3cdd7099e387230fc5ad0026002c00881f70f66187c28985190af202ec13a94b9018a1d144cb8b071616279446386d9013a37723a2c1f70016004405d82750cee1d144ea8bab13f20264347474583ee09d43a1c09d0dda29c43f18ddc8ddb07dc13a809d07361a3c53686d71bb91a3e15287e310a919de0fb8275134226944c2898b0dae495a33ac98b00ae26ba30fc691082a1e3c05b85ad0eda004c1ed866f0d0e1a3430f851f0df618bc3328173029219845248a43147228f451a89d3104618ec17581e90c0919860fc81f7057e019c124462faa6607dc0858109020e490c13a84f48c3f54cc00983db0b5a17b400885aa8c230404156829f1511183652c863b0ced182e0fb89d516ee30ea2f6c00b0d0e07e434682910526097c1598fff0dfa13d22edc1f7166a29c41518af68b5b004c1ed80110a2e149426f85ab81da52e22bac6911ea50df600885250a2e03b4005851d0d0e148420f868d090254cc34891e9057a1c8c160830b069e13d42b88a5915ca2b9c1be8a7a8ae307dc02c912b06c514263658d4489eb07dc5218a2b147a0a8c51a44df83f20adc148432587b607e400883fb064a0a4422dc0ed0cc91056009866f04b50f7600581f903ee0d941dec07104990e3e53686d714e10df604c80cb063312746cb430b83ee26744c58999132a0a8e2138c3a851f508c3cf41b9956e2c1c56781b91531095e55c8b1715a22a740dcc823036b0ed41be41558d9641aa0a3c84111fe1c1407e84df09221e12089c30b2aa5004e0a38679054602dc3d782a3016e06d40a395330372004c0fc880f0f0205541ee811304ae0a3c177c2b305210a3e28c85150a2613f434380110d1a1ecc0e882972a5a1f143e686fb051e28845078a250dae3c1a147c2ef06320a3c2b88a78851f18fc0f38e2d018e29ec53f8a8d0b5a0e4414743198ae22a22177c63f03ce265c4ca89a5132616b41c889a1051f185441186d727ae1fa212bc45303a2095c5098a81162e208c150828f0ae22662147cab915020ef40f381f701e6)))) (q (q (ReplayFast.packedGroup 6 0x8e41dd8b3282f31464177866302f20d9433041798a461a443c5953302f20ba40fc932d232905e6348878b0649027634880930f1654cc009800b0d0e0274291851f0a32107c0bc8d1905de198c0bf8325949e292c52183730ee24652177c1f907ae4cca0bfc1f903ee0ddc0fb854f201905e6337801503f207dc0bc82bf049a051c0b886f10212316a04ec69101261e2c3378013002a07dc04e817902e2051c0bf81e307de0fc4378423988c62ce43b98abe82f30f4c431414783f20f5c177409d8d22024c3c5953309fa004434687b31a32027428a851b090208e40bc8a4f131229245218a3d147218f415687710e1620148b2917f12fa13440a341798126346404e851504721a443c581f903ee05e45a48b311342271c3b88055077a34a41178d3882f3024c68c809d0a2a08e421986910f161b1c1c783bd139a05e419289be877b01546a2438f934e26744b98771064b1c2c8ca4239969a2d144d189c914962c6402a870b043d027668c8093013a08e4174c2ab168a1b2457a42ab8d8e1b2c57942398126346404e84611a8905e64e189cd0ee2272204ec6910f16293c5258989148626b41b98a350ee2015c6bf4093aa66004c028800b03f200441ed84150eda16b404e878105d22f94a5c8c29029215d411c8d19012613340bc80ed0522097c1fb81c1017a146c2528289149626b41b980f786aa03da144c1f903ee118410f8289099e34bc6b2822f1a410a260fc81f71ad61bac698421f83f207dc693821f1a6905e62668d192a6613f4028869100161a1c008868d03ee148c28f81070216037420f8481038240541d383af0dfe1d2c3b1862f05460aac1c784cd03f607dc2b48bad1a82133c0bc423983f207dc3f78c9d02ff002c0fc801103ee03b428a83bc812708e406284fd0022346422d817f01da024c52589891492317c15685a682ff039c1924093818a54cc27e800b0d0e07e400881f701da144c28a841f1b0e05fc4ca8cd5018a13f40fc801101da14546c3817f132a1a540498d3282ff0d4415480ff0b4e215c599886b0a0a05fa11cc00b03f207dc4e189c9138e26fc2d785150a3201c44c1824d055a26b4144846106a6024c11c44b398be1f4a22dc0f30a3225cc58c8a3d0763016c284438f80b6343457a86c728490a8e0fb89c313760a8c4d74325963226fc58b8a3d06a61b1c07b42e987620ba400983db00161a1c00881f708b60c9412f82750966107c28a85aa864b116c1d882e9013a16b420a801307b654cc00581f903ee0e3c289851b09660c9480b816100e2093427a8461292d18366d28a58871f0f6c005868703f2004420f851508aa0e3c14885aa871f07e40fb824d0d0e1a3437f800b084601443d983f7071e158c3ff45ed94921b6c515438f8d1a004424086870dfe1d4c1c7809f0dda15dc4c4445b85d2105404e801307b654cc008845b0a2a1174192901702c234643f785aa813f176404f89d48a5f3a8c74a848f1b2d116e1d882e9082a02742d6801307b600543d9845b290e4d3c5f294b918521f143e68575018a38ec0fc81f7001601c41269533002a1a1c34681fb027a484437e84c50e8a265c51c857115c5116e04e801307b619e40288015001607ec0fb845b0aca026c1ab901702c23c7a22dc09d00260f6c00a800b08b630a409e445b8e820ec417485ad082a02743c085b700260f6ca9984fd002a002c34381f90d1a07dc3d98357202e0584038824d0a5e0bf41c382c5027e0a4c073875f0dfa17b4185860b08b611847e786190efa25a4306452f83ee0ba400983db0762004412f82750fda15e42d543b185d2004c1ed800b002202e405d825f0a2646cca5c42e980260ba408394b885d31a1c20a809d0f020ba43e280130eda16b4297851f0d1a1bec3e6800b07b600540fb8275076230a47c7452f8d1a004428f851909021a1c37d95330016148c20f85b706060f6c33784fd00a200540fc81f706ae14bc80b845b04ea05240b0860b0ade07a430c824d09ea17ec294866506c638ec31a466595da2bd457385af27f518d60fb81f919aa38041bb80270c6a024c3a7463583ee4b1c3578c3a85d31a1c20a809d0f02148c005851f083e004c1ed8691002a1a340fd853d05d21f5c9cf867900a21a4400a800b0d0e1d8c2b2814487c30d642b742e9802a1a4429e8687082a0274291800b0a3e107c00983db0cf201440fd81f717ca52e4614857502160e1c3f885651e3d027600a809d05d21a440fd81f7082a1e3c8cf800b07c205122ecc635012a176231ac98501322792174c01305d252e2302c9910592264a0dcc63503da04040dc885308ce182448d4257933207b412b45db852e07ec58b8ac315b62aa41648e8685d31054009809d0f8a1f1c2d682e88ad335a46b387191ac90f8605b86791aa10ba6348878f016e0f6c1d783870216031414c81fb03ee467c3b695330cde13f4028801500222f947548ebb0292023c09b818305d2097c46682b904ce03b43ff85150e8215a4302861f03da03f44298841117e176c41183e115122f4c561461f80161a1c2118997132a1d244cd460580161a1c2118b0115da1d2458f45db80161a1c21189e30bb6233c582874915e1176e56981cf153d15a64c48a49148628d451c8a3f148a07b4411863311ed0ba6085829900221a440fd81f70f1e467ca9986790cde13f400580bd0a26) (q (ReplayFast.packedGroup 6 0x3b5c12545ab802a002c0fd837f07420e7409e45a7802a002c0fd81f70aea2e9c09e457580a20ebc09d838703822aac14c8105011e309c4d144b380260f6c348818b024a024c0288401033e05c400a85370f1e30a43b681490b52002c34381fb03ee3c7c3a087610f8a151c59f8b270c0e2ccc319852b0965151e1aa8ab50eb90e2600983db0d22062c092809300a210040cf8171002a14dc3c78c290eda05242d4800b0d0e07ec0fb89c30712171c78f89c10e821d843e289c50c6614ac30384b38af6151c486891687130f6c61480510802174c82e855b0a9e26ec4e4800b03f207ec0fb8075135a1b2c700836319aa15d44d98301083604ec9088ed707120ea41488729096515d60fd81f71cce0b9421d915c8a9f15bc2b044b3939226c44dd89a9135a271c4db84b303d214341db8b6a8a6f0f6c2e887811d7513d6009818b024a024c0288401033e05c43488015001607ec0fb8793247605842e484958f423c7a0b8c0150392061c0b8419f833e122e3588b8e833f0054346869100262f94092941903be0f4c3c987d101260144200800b03f607dc86f819f047217248cf8142888f07b40f5898286eb004415d82b101d90d866d3830f1be10d060498051024a1004392855b00190c9676b872885df0a0c5c741c983f207ec61e419f8eda17441928238824b004c348868d03f6193432c82ef0f9e0f34092418b833e0fd41f780930026014422e82ef0802062c0ef419f816e0fd4049801300a2117417784010682174c82e819e836311844c487eb1359067e00983f508ba0bbc0498051080224f4028801307ea117417783ef03be15d4348868d033e17eca5d419f802a004c1f783f508ba0bbc75d8357001602dc0cf81b10126014420083410ba63e3c29f835900ea10bc0ef857507f61a4434681fb03ee4f4c245881b26e61ca43ed81c908c20dd46928e6705da35f46b98d7f107221f4557434180260fbc00a83f508ba0bbc75d835701260144200800b06c10be6303851109290726005807503f607dc4d68a2f146a0dcc4c480571ccd06c634886870fda1d8a0cfc3fb01261cac1fa83ef00260144348868d033e1ffc0e4845d17ca1f5c2ba8824833f0fd41f78013002a067c1ac845d05de3aea0cfc2f9016e1d040fb83f507f609cc348800b0d0e1d9c27a8431036201d428482e9113a02dc1a085370a9e067c3cf8b3115e62c5c4e3895500b614043b584468a9f16bc2dc8aec8a6f10c45998af5139208ac02d8d64833f067c5738a9d14c233e40ff8d82833f0d043cf89550e0a1dac1fd83ef03f2140c0cf829114f62a144d8805b088d142605b8341135a28f45158a4b14920dcc28182a70b7a142414741b18126171c0d8450987f60fbc0fc870f052228b227ac6870126004c02886570f4e10021bac1f90a9e341c1ba44b3938e26bc36c89ca8917037c9b7437d8bda28e2177c6910d1a193432c87d8856f14248ca409d801601c4a9981f903ee13d42308ccd26ae332a049c09d056e024c39342b7856e0df20e4c3f507de50b2049c093013a004c28b852505461fb40e4865d0d221e2c19282390d85012e0fd81f7009507260098093013a145c29281c905471a4434687d1079a169a0e4c1f9013a149439185170cde004c00a801103920fbc14880ed0121072604e87f30fda07e439180932a6619e400986910f620e1c3c583d30472071c8684111854626fa04ec4b30126004c04e848b05de14643318523016e54cc33c869103f207dc3d787b10f2607243f883d3202e05841c3856f0576044415f821f09e912ce0498013013a122c17785190cc6147c29180b70d221a1c0fc868d03ee1f443e786fb141a18bc084821f86ee087c7de82312019122e0098093013a02dc33c8691001607e4008868d03ee1ebc3d8879307a6405c0b081c90b5614dc3e885a70cb6122c28a80bb013e15bc2da824d096626b229bc5ab0026024c33c809d016e1ec434887af0f260f4c6a887f1012619bc00980510d261a4400a80110d1a078422e87d921b614da2d5c013012619e404e80b70d221ebc3c983d3202e058400a800b03f607dc28985a7233e35440a145a78d2207e4008868d0fa21f3c506845d01da15a61fb829083931a1c34683bb03921a4434681fb0df21f441e6815888c707dc1f69234813f176404f8a5c88bb07ec9d1441580a21a4434681c10fe20e843e843bb8d0e1a3475a439993d2266404b8afc82f307e4231409d8126004c348878b013a0c9411c800b0d0e07e4008868d03ee05e41dd84150cc60f5c148825f07ee0e6428d8481017a1bfc22e84550ad2403c70c917505ce46422b4c6870d1a1bfc0058011017a15a438c89a1160e29b404c849c8ad307e435890728a0b2c643638b1688bb024ca99866f00a21a44343868d03f611745fb837f28390e6600980930d221e2c04e8325047205e41dd84150cc6051c1eb81f905220fdc12f82930d1a07ec293837f0fb20e64282850906e60aac5a6870b168914260fc86b120d51416008800b017227a44cc8ae716322c5c53080950d8a386220ac6910f160c9411c83bb2a6607e42898515082a118e0738292882b1a1c005841f04721a443c581f9082a41ac820904d08722bec579845b8e1a29ea20ac6ab04721a443c590d0877b29cc536870d14a10eeea999165071f1aa48ca432583f207ec1e993b68473) (ReplayFast.packedGroup 6 0x1c40b881f903ee1d042aa87550b3a1db41268015075e3aa45df800b00e20dac1ba846105da12844da89b7059226ca250c95315ea16ec2ba4375935a0dd4525434182fa004c32986910d0e1a3491383410ec61174151c2a30fa111761e685aa8683004c32980510b7e1004348800b0d0e1a340c587cf0fae0f6c2d5418b8b7e1172089c015028502e60058015027a00440058113017202ec028801503161be41a092e886eb16f42a3418b80261a4400a800b0d1a0d143e887d72972062c64b813e831707dc25b851306ea46e2089c17d0026194c0288691002a002c343868d04ce0d140898e470b7e10040c587d708bb14d4a1785650942107a0c5c0130ca60144005801503f607dc13381131c8e16fc200817d00e205c48cf83a926da0c0436a83ef03c2024c0c584f508c20ed617490191ac9062e008818a8227099c00580150682004c329811304aa0d0c133834502fa1a4434380110d1a1f443eb83db076a226c3b08c97285e111e28b851d09010ed626e877f2aad0d160fd9218855309341b54271816e524a0c5c51709be03b2089c2710225060602884010a26062a089c11302fa002c03881710026194c028801514aa29644c58675068e16ec287818104ce158451582a91c8e49e42df809f0802147435c84dc8303002c03881810ac228aa0c0c6d51316296428785bb068e19d40098051002a002c1548e4724f206042df809f10da1004382851d245629b21a1c01300a21a1c34687ed001a1f7c37e85bf22f509c6005801504e204f2089c17d001601c422381710d261a440fc81f70f6626d44dd89831352044c4d782750daa09c44d9834307260d1413b879907ea1fcc4db824913960ed44d6881f0dce0aa49d4434585320ae415882bd135a247470f89c684e307dc13a80130ca6014400881fb074a117413883f11dae0ac415e81e1001a54ac1dd80ed0ab63f02089c9bb1306143c4d4800b00e2111c04a8561135a11841a28c5d02250e5e187831127ed044e0fc81fb072e0a9404a8101199a044c66844f583f2002c03881f7049a07ec5188a35135a26241b98a4900ae496c6998d55127e0c3c4378df489bb07e4005807103ee093413a84b3146a26b4515898906e6274c02b809519b112ce005807108c208ae1748d448317002c0fb86870d261a4400a868d03f61bec1dd86ff0fe609dc76b813c82fb05f4009822b0316058c133434d8b26096a0bec34d02fa004c0c5816300a21a44346835103824f2499d435180a2005400593ca869b05f411580130316058c346801100a2466c32985c10802146c24080150016099ca1793ca84cf0054005813c82fb08ac009818b02c61a3400880512336194c2e084010a3612043488015001602ec05e83ab02fa11745df942f0fb105f600580110026194c02885c10802146c05e834d04ce02ec1d5817d0456062c0b1919b02e20f6c1c3836b03c2051c07642a185420ab44c6434d80160044009865300a21704200851b017a02ec1d5919b03ee0d420bec18b0d1a004402880132336194c2e084010a361204290800b03ee05f405d80bd07560d341a8c46306a209ca1a6c0b70026194c02886910d1a0eec616932519ce0f342c9941c82fb02dc00980510ca61704200851b0a4205f41dd87b082fb02dc009818b0d1a0044028919b0ca61704200851b09021a440be83f7069a11743ec85fb0b261eba1c4ca6114da1c2c539434d82fa0fc40098653113505f6009865302fa0a8e1ed889a82fb07dc13a80130ca601442e084010a3614848cd817d0546198c6ef809f075e0702115c0130ca601442e084010a3614848cd868700221a340fd81f7069a0eec37f8ed724220fbc11581e0869b004c32980510b82100428d919b001600440fb834d017a118c8dc835186ea07821a6c0130316058c346801100a2466c32985c10802146c2408691002a002c0fd81f7069a03b40eb817d1dae391c2d5942f27110d36009818b02c601448cd8653002a002c0fd81f703c252e41f683ef05460c040e083418ebe04fa17cc1f905f10c963588dca8317004c329818b07e2077a17cce150d56372a155c099093a15da115c17d01d9067ea3480128317004c3298051233600440be80ed03b905f60fc83d7052105c60b58012824b002c008851f01721312049c4e70859004e0498051024a100449e80130316049404980510802067c0b88691002a002c0fd81f702fa10bc21894df0b9e1734048878b23de037c2fd84470456208478f84b30e820d044e189c11306271417c89c684571a44009818b024a024c0288401033e05c40be842f0b9a1e2c2e794df096627220bec0130316049404980510802067c0b8876d029216a4348801509ea0f6ca5c85370f1e30a41c484b30b8e156c0be87c50456169c57a422b83f207dc07b856f049a08ac15583728457004434684df0e4a1ca416186ef1bee03b20bec01309ea0f6c348818b024a024c0288401033e05c400a85370f1e30a42d583890966156c2e394b90eda05242d481f90d1a07ec0fb87d70bf61194115835501ee05f4437856f049a255c1a68af7146a514c155832515290d360fd81f70d8a1b2c5248a4d0e52514c76b8a2e845703145998af5069a05f4433886d11fa2104115817901be2a2c4d1850f00ae2f32115caf5163208ac280863b09b90d360fc81fb03ee0d341a88aab1496))) (q (ReplayFast.packedGroup 6 0x1a4400a800b0d1a0b0c3eb427783ee09d406486f900a21a4434682bb0a3e1e641b78400842f004c02886910d1a146c8e28e05080107d60098015001616fc0a240c983ee09d400980510d221a3406485df057a085c3cc901507da0fd41d2836f04be07d429285e3080217142e0856e83eb1a3434887d10fae0dbc05c801300a2004407481f5090215e420084f90b0a206a0fac013285e026a064c1f704ea004c34986910d0e1a340fd86fb075a09dc1f880c90c8e19449d041b584fe284c4cc80c71501065675f8e971cae2f7c75540c98d221a4c0fb82750d1a1a1c37d83ad04ee0fec1dd801300a2005400581fb019206062008f9302fb171478f40c983ee07ec13a83bb0d221a4c34686870df60eb413b8ed705720fec14c83f101723764008817d01d21b5402884fd0cf205640e080c9032a0bb41a081f50302261c4c689a1131e079c1dc82ef10460da20c0c0b904fe1b54009805103da06041dc80c713ae29d45448a8107260d2c8cd88cb0d9229ea0c0c0b900261ecc5108a031426208c0c081b5114228120fac35103da07d45108a011406208c17783b706d30d2c1c591e50e390d464c38193130907d60c981f48683281c4c980c714f10bb61848ce8832b27f44c48a2d147229245178a3313a6031c1c581930c2e025ca1440c98cf202e400880e900260144005868d00e611448cd84810f6206544fe8989147a28cc4e980c903262e120cac68d0022120405c80e900260bb43e2881b0f12127c2ed8d23068206541a6c27f068b0bbc54041958d1a004424081950a0a0e646ca41958e1e2e140ca89d68683004407481f9054609fc5f442ed8d1a004c348801500161f64161d42f02890ade13f8eb10a1639a2151c1f903f607dc54e85051842403210fc1f903ee087a12dc01101d2002c0fd81f700e61ec40b893dd05d209441778a7514f6263402c8e6684a30c246784171801601cc0fc81f702e20ba41bb900c82e3004407489fd131228b41b989e6821719e40c184510b3d02e615180b90026042c0b8825b0d1a004400580510ca6099c28f8481002a51a4a1781631c8d05c6151810b04b6283405c81710026194c0288691002a002c34380110d1a07ec0fb82b70802148c28f8525021e107c240946904a252e4a1781630fa205ec8cf8bbe856f004c2e085c50cf2042c05c865303c20fbc1f8856f02350a8e08580b90026194c0288519080251a4144c58709f1099e20085c50232045c15f91c684b7042c00986530d221a340f094b9079a1f62115c91d171d078e1fa86f0833f01440e0417d83ee0eb4808410b82fa004c329810b07b60daa0bec01302161704329800b0b8a16fc028801502fa471c90f856e82fb02e406f80dd0026042c2e0865300161a1c33c8b9b0b8605c40bd82c30e5105ee348878d085a07e40fb866302f9042e05c80dd01be05c4009865300a21a4400a800b0d0e004434681fb03ee1004291851f0a4a042c08381090126107c240817b0cc6067c05b8271082a078c1c383cd03ae1f441b4919f0279078e00980510d221a1c34687f10fa21f3c1ce8c170bf5067e34881f903ee1e340bec24d02fe293c5188a4b06e61dcc15b417b8d1a004405c80df0026194c02884010a3e120400585230d0e107c06e80930212041c085852502e21a440fc81f707b6226c12d824d17ca058c2c985fb02f6099c1a287d707520e1c80886ff0ffe1d0428483b502fe33e44de8d0d18922e3a0bdc00b0172004c32980510802148c343851f083e1a440e083a706a20ebc3b1856482e70ba40b98362817305c4009865300a21a440be80b902c61714200817b033e024c2d28be50f19067e00980b902c6067a0bdc0130ca602e40b1817d001607e40fb80b706d201cc0ef83f1049503ee4c78ca5155102e600986530d221a340fd81f701720d0409d80fb233e0d1415140fb82fa07e4005807103ee0d0412681b101720e9c0b88691002207ec07d83ef07e20f6c180878d001a105423180bd268208ac51883731a2103ee005817d03f201c40fb8341049a02e41d381710026194c02886910d1a078c1a281c103be07843e8808f0292031414484010b5203ec259834d0e4903ee0d889ad146a26240bd850f254603ea144c00b0d0e49140fc807103ee09340d882ed051212cc51a892908b90a2600580110a3a177c05e41e380161a1c0be924503f201c40fb824d0362004c329805100221a341ba840108c2078c1da851d0a2e1284240828915cd078e32980510802024c12d859b03c51286009865300a210040be81f9001601c40fb824d036205c4008868d0a3a145c240842d144e34cc14484df128511860058687248a004c329805108020bb40fc81f7049a05c4008868d146a28fc494845d0a3a145c2408a39085a28f42068d5d1ab6133c6b142ed83f207dc12681fb05da355451a8373271e345a22ec1f903ee09344d68a3114960dcc1aa83971a650dd6009865306d7077c2c4881a869b002c00885df0dde02f21a0c0b906820ebc0be80130ca60144348801500161a1c008868d08ba3aa45df8f93069a0f6c3ec942f031612943f6846301790d3600986530682005405c83af1d522efc7c985bf08ba05f4028869100161a1c34681df06d61ffc0c585e10fb20d342b2436b8026194c1a0801501720ebc7548bbf1f2605f40f0809303be05242df845d0016) (q (ReplayFast.packedGroup 6 0x2c0fd81f7016e170ca2e84010b1a0af4312919f0289063674383051501042e0648059021625b4083800b0162004c34880150d1a07ec0fb825f07de118c1e583d9142e1fb43ec9211192e0512085c00b0192016405a8687083e0aec05c81f903ee063422f811b0216158428c842d037229ec544839b145906e6177821f036f28f406789fc831b032402c80b10172004c0288015001600440e880f10c9e10040acc5bf1c89042e00580b50d0e107c05882bb03f207dc22f811b0a3218b42168be7017629ec5408e5f0ac228b41288231144d02ee2168ce9017639cc21d8e7081772bcc3878ae680b302e4009800b00b219e42e185c50b8201c405d801104fa03a40fc81f7049a06dc07dc17101fa0bbc73c40bb802601642e085c50b8619e405d800b00e207e408581b101f634ca085c00b00e2158205dc0130176016207dc0fb05621ca407ec2e906e503ee53d8a8b0d9628b205dc5c10016171433686870cf22e6c2e1800b00e207e40fb824d001601c40fb81b11a8a346c69e822f225633cc1b9405983ea0eb42ef80c9011e02e400980510d2207e400881f70f66016415c824d04960d64139804f07de02dc1ee835f0daa1be4219919b01d64f4c0f981b501761e3432887c70f8a100427e84510bb609dc69182a107ca03ec38781b91402068453c40fb94262b440d08256817707e405d93750cc502ee5f78e6880b307d42ef80c9011e004c0288691001607e434681fb03ee03f402c83ef08c61b543f686f90f62484405d919b0c9e01cc174810b07960f4414983d90fb252540628de701f622f42ce8e670a6a093c30f82c9194a2b6a085c00b00e6087c1f787b105d202e40fc801103f607dc074825b069635143e383d505de0d041278a77059229d205dc0b90026002c0fc801103ee03ac168829300e601bc0858663056e0a8a02cc0fd03ea0eb42ef80c90172004c348800b0d1a07ec12f805905a201cc037810b017647149d040bb84be07d42ef80fd00b2032405c82d1001601cc037810b00260144348868d03f602ec200864702b21f6205dc00b0192097c0fa85df075a01cc037810b001601cc22884fd0d1a004424080bb0cc610cc037804f017203a404781f903f61ecc1bf8135031a060c1c383370532127c2ed81e7104609dc3088853108225d4a198ac9155e073c570427783f6263c4b986051d0d042e00980510d22005400580110ca21f14200851b0176042c09b853a80b302e400880e900260144005919b0c9e01cc200821f0a2609dc1a6830905de263402c8a7a869b002c343841f03f207dc6a282e9016e35441768a2113422c1c5798b49164a1914513881d0b66109422242ed8d92116c57d427780a2004c327840109fa087c8cd80b9002203a434687c51036226c625876d06960a5c17784251512263453d8a8b00b20d4c2dc837081fb07d41d685df0192023c0fb898901fa0ac413b827281fb292428882ad017227f43d98a2d018e03f44298975110e0bb43e387c51466291431c81a118f90bb69ee9433149d09de0fa85df1492262405c89fd0192023c009805103f2004436a87ed04ee28b412f829307de031407587b1194a466c1b942779492262402880c7194a0f943878a3d233609c41b941f58192023c05c8051001607e400881f70f660af420081f50a3a47a428b8521017603ac1d582730daa0a4c13b83ef07ba531c16891d513fa26245168a4d147228cc14f80c70722215213bc1f5001603240088051057a100428e80bb075609dc0fc80b90a2e03ac0fb91e904e60a4c36a808f0f66190412594c705a227f44c48a2d149a28e4517829f018e0e5442a42d183f200440758293043e0d34176427780a20af420081f70192004428e800b23d209cc34685170902004c34880b705a21ec43bf800d285e1f3a0fac051057a100406480b900261a440fc80110d1a07ec0fa846304ee085c28980eb03e60dd444d81590fa10dd628981f903ee0dbc15c83dd049509de06482bd03ea118c028840109fa023c05c8013001600440fb87b301760eac139829907f60ae4158827f1136190413b427f8d221a3432d87d084ef0dd400880e90d221a1c3b1827f07160e6413b8b0915321b1c1c943998b6e28845a289a115522d1c0f383c306a603f41ca955284ef1a44343876304ee2ab455586d70d8e3aba13bc3930d8e268c13b8b4a872707ec0fb8e8b1ca60b94759438b94ea2a24546898d04ee29fa13fc6910d0e1d8c028827f05460d34177919b14ea2a245468a7f151629ec17486150dae18da151c05102e2466c151437593fa26245168a4d1472292451780c704ef0e5436b885483eb1a1c346905b0df5044e00580130b8a16fc08940c9819207dc13a86f9042e004c00581f506ea2dfc60a827686eb07d406481f704ea1be410b82bd0172004c028869100161a1c008868d06ea144c16184750f9e1f5c1e7881b04be03a41b541f5a43607d21bac1f9002202e40758293019207dc13a86f9042e1bcc009836f016e170c3d8800d0eb607d210bc0130b82085a1b7c35102e10dae28984f906d316142004351801601cc00880e9069a0d2c5168a490e1e28f2161cb9b098507d60fb827501921be415e82c303e90d2e17482508587233406442bd80261a4434686471c0907d60fa80c903ee09d437c805103f6100425182bd0f320fc40ac42bd8026) (ReplayFast.packedGroup 6 0x7e40fb82b30aa209220f1c25d21a9067e4ff80c71315065604c831882fb03ec00580510026012c8cd81f7002a05f428c807106ca07e40f1824a82fb193c8cd84010b7e171403882bf2962487c37840fb80260654a4981f703f6002c00a80510026012c0ca817d0166466c02c80b90d0e004434681f303ea03a40cf83a7075e10f4381933f01f507d6059804b00b20144348868703f21a34a3682910dfe0fb43ff8a1683e701440f1c3f70381073e32784010b0a13c20bec64f0a3210042df817c832b01441fa81c08167004c025864f00a200540058513080216fc2e281cf2796073c00a80130096193c0288513080217142df800b03f607dc0598f1f017207e400883ef07f6544c0ca41cf80260144025864f0a26063420041958026193c028869127060dac23a84b121a506362df85c50891012e02c80b900260144348801500161a1c0fc80110d1a07ec0fb804b0526114c07583ed07de0f2c1ec8a17016a1f643ff818b0802325c0be418b8a4a40020b9c30505ca39fa058c1f71c9d01a60fd81f71ca20c146dd8a74809702e402580690fee06d2034c011017203c42458e7c809701a400880b901e2016402580b1032a063473e817303162a0455c82c9171e2a7410a835f1479065600880b901e207ec737418d80d2012c0588011017203c402c81fb03ee39f40b9818b14262ae41648e3f153a064c18083a713d1062e2db818b14422d145368ac31512079c32183bf06920e3414d83eb171e222c18781d483171c3c5288a01151629dc1c682a703ce190c1df834905920fac4828a75111626c40e981350326275a0b9cadb14f21c3c56840b1802202e40788013016e339c033c6631cf9012e0098271031601440098069016a02e40da810300b20054005868703f21a340fb804b057e0934125806706be02c43ff86ff11c604f2058c0b9002601640348051016a06d4081818b00960afc34381f903ee092c1af824d00ce10b4348868d0dfa1f5c0e38051020610b400a800b0162325c0a140b180a2147c08781c10319012e343842d021606d400880f100a21a4400a868d03f607dc07e80b10192012c76b816d263e4dbc8c3900303722fdc9b68a7b145a2dc40b9418b80a2004c03480b5017206d4081842d002203c402c86910d0e1a340fb83ed07ee0fd40c583a9074e1bf43eb87d111361bc407e818d0a3e168c2e2936e831b002c00881f7018243341778a511502135c61d418b80a2004c03480b5017206d4081810b00b2032413883f507ee07dc37880fd0161040e2e08523080102d600986910d1a191c5ff40b181620bbc86640b183f607dc53c8dbb05923f82034c011017203c402c801300161a1c34681fb03ee01a405880b50206198c37f83cf0f8e226c1bf83f707ea0e741d080c103164b7c37880fd1cf203241778b711b76402a0c5c00b0022030407881b5013e363a081c01101e2002c0fc81030182392c0da809f097d040e0288015001600440fd83a106fe07041f780bd0836149420085bf177902d6034801303f619bc32882bd0cc60e8c57c40b180d2004c02880b10ca20af433183a30dde1ffa058c069016202e40098051002a002c34381fb03ee02d420085bf0b8a1704161810306fe04561f78f1e820700541ce9446816b07ec0fb851f0a36147433183cf11360dfc1a883f703c502c605c80130d220054008868d0dd2120424285f70f9a02d4331851d0b4501a600880b901e2004c34880150d1a01a405886e9090a17dc3e680b50b46147c0da8e7c816b170c2e2878d02da3dfa058c069090e02c42168011017203c4009805100161a1c05a81b50a3e040c15e8401058616fc2e280b30891040e00880f1085a063405a81b503ee07e408a805103f60e8c3ff837f07de0fc420d80c90206178408c41159f7a1adc7fa410385ca45048b1917d004e2dd2064ca75153a033c50140b583f22f9a034c0b1002202e4078805900a2002c343868d090202d406487ff0dfe040c0608e4b00d1040e343868d00a21ffc37f81fb06fe0fc4008800b03823af405e40c983f6004405c80f101621a3424080b506fe0fbc20d83cf00161a1c20f8059002601443488015057a1f3ca17809b0382050c05e85c508021494087827102f502d602c8015001600441f683f707ea0e8c1ce83a10182377c04f81191c9604540a280590d0e1a34381800b0026014434881f703161f3c2d58ce700ce03f48c6917105ce4032058c059017202d41fb83a30742085c05840b580261704028801503f60dfc1f783f1079e106c05a80c9238a1064311856510e22e4a064c013002202e402c80510d22002c343868d090202c4a1781c10f9e02f43ff8523224d02d600880b901e201640288015001605140a181c1016a02f42919236816b10cc00880b901e2004c2b38691002a07dc0598217238a322c25e81b50a760652058c01101e2002c06092df00d306d404f8d9880b302e400980510d22005400580110d1a07ec0fb80c900b20aec05a80b10206466c2e085230802191c32882bd0fb2177c1d6826f06fe0eec1f783cb242203c408d80690279042e5028ab9019e29da081c0c900b202c400a800b0216040c2b7920f00e906360fd818c8207032402c80b1001602d4343841f0216043c0e78103002601442e287870802193c32882bd12da177c33180fd2199073e0098051002a))))) (q (q (q (ReplayFast.packedGroup 6 0x4948cd85190a2602f420f818b033e0bbc6ef81e31fa1062e058815502fa05cc52e852f09221264747417384ba39ea092c1010172027c13e80510802074402580590686004c0058011024a10cc081851b036a02f4058815502fa1c3c530897301322bf20aaceb91d4a0b9c6ef4125820202e404f827d00a210040e8804b00b20d0c2168155024a063436d818104fa06d4067851f141d049605c80590096027c0288401068604040aa827d024a06d4177851f15fa1b6c86a412581720164025809f00a210041a1810102aa09f40e881250a3e2bf436d8e7a824b02e404f827d00a210040e8804b00b20d0c080876f0e2e0c1400581f903f607dc2938125098a09341ee80710496060c09a81bb07e20dfc1f98d4e82ab10b413e81d103f227fc53080cf0e1e2f6c72f41018172027c13e80510802074402580590686004c0058687002204040b981551b12145c292841f085a06d405e80b103162974297843702fa0b9c73a418b83022bf40ca899882ab09f40e8805100161a1c0088a2114da2c1c0c5919b0a32107c05e89a102aa02646ef418b83f207dc58b80cf030210b4228824c82e709f40e893830a3a146c28f818b162d0406025805906860144200809f0172004c00a800b03f2004434681f70dd2312c08a8fc10201045613e81d100a2002c34380110d1a12048cd85190a2e107c05e8a2114da268458380c7013205f421b409f809601640098051002a00443468115013e1ba462585f708020d0c0b98447151105ce028840100221a346258a51001605cc5408fc10a3229fc4c680bd0db6026417c417380a2100400581f900221a340fb84cd0902040628d851f085a167c126818300e1027e05c811514020164528804b00261ecc0b9866f0c62193c32386511502055c54783c705ee2a2433182a70a0620244be88410e0a027ca2886db14fd027e0fc81f7049a013c03482bd0cde012c263808f0202263415f824b07de027a0b9c059022a294402580b900a210041a181d102e6148c28f85250a3229fc5448a81085a1b6c0c6c181031a458426a914a831b135c268917882e707440b993830a362a040c5c1b5085a06067398e7d099e39d20b9c98d14a2002c34381f9002207dc05e8a7f0132377c0aa841f08aa09320aac09903f21274192411583f207dc159829107de092a089c1e703d626aa082c26700e103de3e38a32816707e40fd81f709760c1c0a5824f139226ec189830f02a9027e0fd811480d30af41d180b48097004c00a800b0096027ca6980f707de0d6c059810501ee0fec1f7804b06b60d641fa809f00a21ffc03481f90522016405c801300a2002c34380110d1a07ec08980f12006471c08ac37f0169044e00a800b0c9e3e4c0a1406981ee0fd402887ff020a0fec0fc83ef0522012c1ad83590026534c04f80590172002c03781150dde01a43278113080101a600880e903ee06d433182d100d2395c75f82e5145d045607b83fb020a0164343868d224d041607b83fb03f20fbc148804b06b60d641fa809f0026180402c80b900a21a1c34681f71a32074408287ff0316045437f85210a2e06c40da82d119ca28bc0b98a2c822b1bbc28d851306dd041607b83ef0026012c1fa94d3285903de009804b29a607ec07b83f107ee0dfc0fc804b03f6004ca6980f707e20ce41f9859900a21624200816507ee180402c80b90d22002c343868d03ee1f443ec87ff0e46062c0c686ff00e2144c126845306dd03de025805900260144348801500161a1c34681fb03ee03dc1c383c9016a1f443ec87ff03020454082818d085a144c28b86fe831b471429086fe822b19e404f80590026014400a800b002207ec0fb85351e3e05140e088911141041633c91870666167207dc64503a903de025809f0026005400583ed202e059407b83af027903de02583ed0026405c0b2809f002a002c059c27f0279027e009869103f21a340fd81f71dae0d5c7b9831f06021e241d487d0809701640098051002a002c00881fb03ee012c8cd864f0166027c05e8519080216fc2e280f7177e3c7c76b835f26dd03de009804b0c9e01440058059002202cc04f80bd0a3210042e280c1002a03dc1d3944681ef027c02880130096466c327800b00b2004405980bd0a3210042e287e5020a038400a80b902da170c343841f0d221a3407d8387022a0d7ca9385ab0dfe03f4115939510361db42c2858101ee12ec0b88a0b02962aca07bca3113fa292c0a580f682e307e40fd81f700b62b346778d72822b012c0058059002202cc04f80bd0026193c0288519080217142e181f903ee0aa207dc09f00a2004c025864f0016016400880b3017a146420085c5002a16fc0fd81f7022903860fc80e10525027e0fd81f7013e03ec76b81f481f7004c02c804b016603ec04f800b00a2466c343841f0c9e1a4400a81f90d1a04f40a285c50aca100429a85170dfe05c43eb87d90ffe0f642b4417183f207ec1e5856906fd027e07d80510026012c059864f00b202e40b8804f013e10042df818e813f13f428c81d1013e377c0be8a5113ae26342a48a7e82fb0bbc6c7417181f602cc009804b0c9e014402c80b90ac205c40c684010a32145c1624171aa4e01448cd86870c9e07e434686ff04e205f407e8519013e05c43588dc882fb0144200811d0b8a137207dc1f903ee03ec0be824c83e7) (q (ReplayFast.packedGroup 6 0xc549d940678626410202dc00f21de4ed202cc253049a0d64112404b8c923e5a009c05b0136012c00980670b86016433683430b8219e42e280b11f0a15840d880928163002c070807081271584049405b8136012c00980670b861a1c02c866d068617040058679173617142d48051002a004434680b114a22a2c4d88a7b06aa016c53f84c1099611d404791f3131a143c15293fe80b7004c03385bf01622a0c30785c114f610342e289b10b862a2c1aa804b0e8209ec027805b0ac228b2058c04b0d22004c03385c30d0e16fc2e287670b8202c41af854e816302e400980670b8a17042e1866d00b2014400581f903f6471c05885850b0e1b0419e80bb01fa02cc4fe89ad1462052c78240b380ce351414d80130b8217142e180b9043e02cc02d80b4816707ec0fc833d135602cc4da40bb80ce0164336804b068619e439240b18026019c2e186870b8202e42e2811300961a442df876100b219b41a185a90cf21d0439285b701fa02c44fe8a2b146a292c4d68a4907860a6c1aa879f0a1a2564147901f27ba0e3407b40b1802a004403386790cda026c27886e90026170c2e08687009601641a1872501fa002c2e28051238e2e6c05c817f01620ef452c89af29a605b40b840b1853a004c03385c30b8203f400585c50cda01448e386870cf22e6c0fb80b506c602c489540b58026019c2e185b701721714089804b0d221a1c2df87610b8216a43a08a0b15e62bd44dd83c30e1a0d543cf8afb12b21f1c80f838d159502c60fc81f706c6136c66a409b8026019c2e1866d0b82002c2e280b900a202c405a809b238e06e454589b114f60ec4516409b802602e402c8067009619b41a185c30d0e1a442df8767013607e40fb835f193902d605880c512d902c600980b900b2019c025866d0686170c34386910b7e1d9c04d85c10cf2171400580510162471c1af856e816307e400881f7049a02c407893bd01fa10b45c786b7214902c60fc81f7049a117c07e8e788137170400585c503f200440fb80eb00e209340d8809b036a33a204dc1f903ee17042e1824d0cf2024e9de806981fa3512033c0b903f2019c06280690126026c292809f852606d204dc04b00b2026c3ef809300d2019c06280b900a2100405a809f050e06d204fc1f90191026e049804b0026014428e85a3080219440ab8724812701a403380c50162027c02580590172004c02881f900221a340fd81f70f66024c20086470ca20af46258157052628b45288a0115022a240da8663151e2274281943312fa1c1438e871f0db61b1c53f8a8b1f7602dc6a8919f0135024e034866f012501a603380c50162027c02580590026014400581f90022466c32784010686146428b8513017a01cc1498a2d14a229fc544898d0db602642bb40678162027c025805900260144033919b0c9e10041a185170016146403981f900d20a4c5168a8914f61b24128406980161a1c289841f0a2e1464039805109ca379c0348a2b14b215c44c54069801601cc00880bd03ee30ec05d8069149228d44c48a390fa610fc04c8ca480d3002c343841f0aee3fec03440bb80161a1c20f8073002202f41be806905561b6c4d0406980161a1c20f86910d1a2b942b8899680cf02e4009801100d2024c32880b500ce03c41e5845280cf07e41498066812702c404f804b00b202e40098051001607e400884010686024c28d851f00e603ac16882931459024e00880bb01e203ac877809308a6042408383d9020628ac1c4821e8207002c343841f0d1a00442408103147a2c5c57e86db1ff615da081c6870016107c0818a39160e2c3c087c70b043d040e0fb8c3b020617b436d849d15e612641b141039ff61d1a05dc68d0022120402881f9052629445408a7f15121b6c0c687d5085a114408180ba80d302c404f804b00b202e4028800b0d0e07e4008868d00d210041a18525069e148428e80eb083e120414980ba80d3012c00981fb0cde191c32880b500d2055c0de872a820302dca2e40c987962e8a05dc00b002202f45168a5114fe0aac4c640b18202032400980510162100432386510096055c00880b904fa03c473e87250cc502c600880b904fa040407880c90162027c0258059001619bc1a180bb0a3a146c28f842d00e60b445158a3d149205cc0c0870f1752366205dc00b0d0e07e4008868d0902045405e810f0a461494216841f01762f9a08ac0b102aa1a9473c4101819209f404f804b00b202e40098051002a002c34380112336193c200834303a2146428b8513017a107c73c818b01fa1ba408a84e30b3a1dfc73e82ed27b903260c782ef013e012c02c80b900a2002c00880c908020d0c08085190a2602f40cf81e31bbd04065c7818f05de06dc11790cc81932e3c0c782ef04fa012c02c80b90026193c3238651016a055c0db8215045a042c6a480c913fe033c53040c9836a078c6ef81ff0192043418f409f809602e400986930d221a1c008868d013e09f4080866f0c9e191c32880f102ae0bdc3318e7d036a0afc08d806b085a45b48544101813e09f405c801300a20044346840103a204040928c4b0baa06543848e7c832b005400886e90096004c2b3800b0d0e0bbc0c78b8f1eea430c022808124c2008c0138ddf1f3642620c7c2ef03ee3f42092c0b9013e09f4028840103a2012c02c83430026002c343801103ee) (ReplayFast.packedGroup 6 0x24c2151cdc51b8e0a3c7ca41299b7e376c1508205045e089c95e82e50d2e1a0c18182230252248c29f85450546491c6e34129a57a376c1508205045e089c18182231b8a1a0c455890102520c4c6e7828f1b8e29ac4a388f282534af46df8ddb05420814117822704461a9c34b8dcf1b3a04a46e24205840a14fc15442059b7e376c15092bd054a0b941028893124e225415386bf00821a0c29d8539088610cc2068dd50b1e10b43538cdf0baa46bc46e80410d0e4ad403c847b21d23832153cdbf1bb60a8495e82a5088610cc1728205112a30dc18186850d061a049ec8697058e0aa42a282a71bf60a8c21742a99b7e376c15092bd054a0b941028893124e1afa153c0410a8a37ec66b842f00560a9c0c28da2854b1a5c1728c37040a225446e940f24d614fc15286850d061a049ec82c71c22086429f80410d0614ec29c83030d0e088c112858f016a0acc3538da705522fc401592b51e3e01e40368837085a010c0728d9a855314fc1298c6129ee02949198140854f089411180410d0e2fc401592b51e3e01e40368837085a010c0728d92854b010434182a30a724d4a151c2a3061e0c4c6e28dc70b1e373a151c303054637ec6e38da3062204a470942a3854602d4a2d8dc50622380a151c2c71b3a3684188858f06c10a8634286830d0236fc9ec829d97da376a14dc18327aa090406c4299828604f4a6f862682530104264865d2a3d02e602086830a761a5c16d80b902510366003807500de036415a92de851f01042c7857e850f00a47fb412982521cfc29c8be30eca0d743c1902e850b20c441d889711be4e9a13fc035096a10720dcc1b905b109ee2e285a2842f0fc410b4245848a0882138c32b0ffa010434191ed29ee0b6205ec0410012003c25591d3017a09c496592c929be112c27584e911b21002138c04116d211e41fe426789da100212fc13100820024007842d0f8225ac2008b8108fd07fe3558ece8257258c3de404183fe1a940958041257d07fe02081ff0d423f42020c1210081085e15f8f2e83eb19cc2e287e508410106020950282631134a1b412f8d5640d2060d46903ba195c21840a586ca52f2024c049221a17ac87d40498bce17a48814041809201040ff869d1919012602081ff0d3a433a020c0c11ee203040ff8699219604c406082e5008207fc79f90a5219a0124a9c90b327164bdc60f844f003e5102024cf3f018207fc85281f505ca01040048e79014a010c1288049003e376c6a2844f067e04bc216864f1a9a12ac8ee841c83eb0304936412f83fe0024227833f085a193c0974131a70e0306060955c81e700f412840c185ca518c352940d023e07fc78480c1216e021497b8197089e3522060c04105ca518c07986a5023e3c2435390df281a0b1c0ff869d0d42002400795391a9a07d427482171cfa442c8ee813129ee48440218081083a03040248197089e3372097d38309ee107428c812f02a5085e0ff86830d0200240078d4d03ea13a488591dd09061074226842b0be219fc76489d1028103ce0ff869921f9010607986ab0081057e22792f681e74bbc02040d3810a179c837404980fa085a020d02504e24fc45d788b529f601048a686b1050a4e2c9c3404184e24fc45d788ad23b222cc187804929f607fc79f8681001e057c2b3825f01021ac40e28041106e4bb40118d651bfa500427d84ab099a4a4424180d30cfe03cc968404184e20b940ff833f008235ec00f8c3684bf1ac414295391d61057e13893f1175e22b442f830f009253ec0af81c50246097ca7d93f1009209c45d788ad10be0c3c0af88b3239a099c0ff8681001e14cc35885d50342120c2ee84ab1c2d09c60ff869d04e241a40ff869d0d62464a13bc03f178509c60ff869d0d563902133c1ff0d3a1a64133827720e1099e0ff869904ce1aac813426784e207fc34c90651e7607fc34c8f3f22b22ebc024830f115a22cc42f91cd1f4e09ec9768d79067e159c0af926f038a099a13dc1ff0d3209ea138c1ff0d32488c138427b810a0204133c26722dd09de0ff869d0d321aac8c7427183fe1a64a03426f87de094a136c6ad21a1099e0ff86991e7e4564a9c8eae84bf3cfc8a895391d4d096e809806e84af1a9c84e4251800a20dc4478c0a849f1a94792424b8d623c92118c6a5225907fe0ff86a5025642620cbc19725da2252115c19711ae2252033c30f00cd085e12e9118842b1ac484c41ff825642520fecfed0d4a3fa20fac42d0d02003c2188485238a12020f5c8cd0281079e5c58e7083cb166ca2291f5030606f632b80908373318c16e416787a6059a0dbcdab1ba20de46f241a7866a05d20cfc07f091e460a0cbc235003e08120cac1eb07d106361a38196831700f4298417f82fe1872020c1fd06ed00860108040830300c4831417f82923cc201dc03b253105c62278f8a82b702140d34065823e0192059c6a1016503ee1e380fa82af048484140638a36018a0aac1230c4105461e98e26824f00bc7d141258e7617e208dc1210f5104562e487ac820f009c0a8410385fe287a07bc6cf02b5032634c9156817b00d45c640bb805a55ca05cc3a3234d02d609385908167178425e826d03ca19c46c4921d007501ae291806b1ca902c6a648220807745ac01d927f09b2209c6c4870081371e9434183e68127100c96b405b8012003c07880eb00b6))) (q (ReplayFast.packedGroup 6 0x25b418c8ad114120db41be8ad721c242dc2f58f7486fb004c028864d0bfd0c6603a831903750d4e0098015297205bca26816c86331edc0098b8f06a60de485e8e830ff60c621bdc09d00ea1edc0098015038605bc0b681f1289a25b410581bb068a0de41a9cf6d1c7e0bbc18c4345971e004c7bd87fb03422a1a18cc4d51501082e00981fb070a2b4453c836d0217033c73e409d80ea004c0fd8385002a002c008809d029e042c4dc8ad11412082c56b81f115aa05344b68a79019e38b2105c0150022004c0fd8385029e002c5048ad1041629e40678e831c7e17ac73a420b802a004400981fb070a053c0058a0903322ac40a5811180263c0476285eb1e1d042e04e814f00ea1edc009801503f604442ea817b021606645c7830f157228140d08f6d1c7e3dec26887bb062a2b242c58c47102d06660fc81fb0331042e0bd80150d22175429e814f0f6e004c5c7830f04160de43dd8e3f0216513454782b785de3dd2105c17b0f6e2e3c18785d5029e004c00a81f903f642f47418f7b0216068419e8a13188e134418a417b8f6e004c76283791e1d044604e814f00ea0444716817b03e22c5450e896d019e2a1a0f8c01300a240da0bdc1fb1c5a004c0fc8431062a0a4c78484d70689044604e814f00ea1edc009805103f207ec0bd85ff0c8e2e3c08883f3041606d40dd87fb0506076e1bc8e3e83771edc0098f7506f243820dac613150906661f9820a82f702740a780130d2200540fc81fb0a7a2c544e28a1d02962b041f9944d04162d0c32f8a86829f1a4400a8bf528d214f204ec07500260f8c5c78095018251a40ed83d307ae04644e28ac1165e053c04e409580260f8c0fd8385012a056656b81198026045c4a58f7a822f3fcc00981f0812b004c1f187b7012a0de485e90c91e1e3a0c2f381c5143902565c7801307c61edc0fc81fb1ede3dec7628f6d1c7e17941878b15143a2b0406783f3033101d65c78075002600443468095239e005424280510bfa19340b787b70222045a03ac075002600443468095239e005424280510bfa19340b784310c9619b433784810d2207e40fd833d07e61e2c105837d0cc639f40da811909562f2a08bc01300221a348e7843103f20a4c04ec01303f60e14784872d150229e418a84d71c5901d600980110d1a02548e78015090a01442fe864d02de192c3db869103f201d404e81170526198c73e8b8f07c21e4c085811106223d1208bc0110d1a1204005809d00e212140288013012a17f43378075057e046425887248223330c187837b170d027e3db81f903f628447568e99000638e204ec56100eb004c008868d012a473c00a848500a217f4326816f0c9619b433784810d22002c0fc81fb00ea027408b845f06324dbc25583fb07e61e4c3d7817a813b06c40058075002600443468095239e005424280510bfa19340b784310baa07e40fd809d09fe044404f8ce282231edc00981f903f60ad46ad8d2d1a0254246af409d8d1a0044242864d0c9619bc0fc87250526198c0da8cf4812b1a340088485090217cc0ac919d00160144200851f00e22ea40fb82b704ea10b400a81f903f6391c29a8555012204440b780951f1e0fb41fb83f51f220cdc12481b5198606c4670409583ee09d4216813b0c16124c0fb82750a3e10b4185800b00e214740fc824d013a06c407e80950c1a35920acc68d002212142f984810026014400a800b03f207dc33c890f06a6077449e81590a96391c5df85c303763a1425880710a9a1904126872523420dba1bac51f06e90e2e00890fe87133a140ac437f84ea295a1bec459095248821bbcb39084e2bea1bac93d08010dce008868d0a2a0a821b8ca81150a109c53d43698d220054008868d193214f21b1ca8f150e1eec53c43618026014432485fe86bf01440058687248a108c2e08be086bb1adc18a435b87a2114a1a9c691002a40b42c18351812205ba1a7cd630d4a3582158ceff025a38b2148c78b28be1e4a139c2b105220fb4139434d8d32487401d434b8b3605d21a4c37905990d0e3678cc484cf139413343339bd20cfc274803909c610ac82e841c864b39d41419020863f408c1418e768633147c61c40dd81ba4ee218ad07f28ae3daa184c02f16c500d605e80351fed07d601785c10b7e07d2183c4b509b10c1622595290a261f5217cd16f1ff2097470342f78b2a0da2176cec102890ba621191c524890b9e22a8400823b28dc08e93b307e24e6a16ec4a7227d0b6e36784ad0946168c62542d98b0e1002168c1eb04210b1673d803d1a8d085610a901c8587451435a9042857b44f435590428497092c77442bb8d563a4a15bc4ad0946100215ad09f244a3da2155c2ab0046007468f42ab9b6e007c66942a99d321ad472e42a78d5644ea030c03d00c105ce6c781731c9d0a9611e823f070d0a8e17a873285432f642e38400853b010434193d505e64c5494b82da816b376c10c80b51bde09c4a73428fa64210b40208687256a1b9406d92fe8433376c10c86a51c4908663538dda840b0104343912e816b02d41028dbf0d0a1a0c34093d9004e0a7205ac0b5040b36fc6ed86990d4a37e205ac0b51b7e376c34b86a51c4504a63ac878a816b0a846ed82c705ca4af41028227046a08bc094931d1156248c29f854505463844353822304320104110828f016a0f4466f833b29ee) (q (ReplayFast.packedGroup 6 0x54065802100ea0144327806909c60b62034c00300ea193c005805100d2471c8cd802103f2031c28c8517013a06c42c981010215031e612807480d301d43278003002a031c0b681e107e20fbc028919b12da002c0fb922d00e2146403440c780ea01448cd80210006002c06386790a32145c271809d00e2164c088835924860fc44314111801601c40fc81b1279e042e07e82ea818f01d4327805100d30a24200402183f20a4c001807500a200540108b8f00d2031c065c1bd02dd031e32782d909e501a6010807517a2004c0fd80750006008403480c70f6e0c3c1b08691002a07e46488119138a2b04597833d029a032c32b8a1c819f2b540a68a088197014434884f305ee29f43c540c780ea0d8400981fb070a05ec0888ad680d301d4010865509ed0086010866f00ea0d840098015052e01a46238812804301d428b81fb004214640098385012e29e41a08ae115b61c3473e4097971e025635881ba80d3008400180750a32002c28a807106c21edc00981fb070a04640638ad7138a2bc44cf805719ed008600180750a32002c28a80710a2e19e4337801503f207dc0ee81e107de0fc41e98297049213240d887af00d1000e01094b90d2201d432b81dd02c605443c993b900061edc5c78e3f1ef20c4415b8a768043000c03a802112da38fc04a84e32a3102560098f7b171e07ec1c2805100221a340578095183a3dd41418362812b2e3c2e285cf085e1adc7b54021802607ec1c2807506c2025c56b896d000638fc08c8341012a1464010409792da01d41b080030f6e004c348801500161a1c0fd81f7171e025c01085190a2a144c20f82b5018e14ec7b68f4b03b6482401388fb02f61bdc1ae40c780ea0d8471f8119143a2a1c063899e812f2e3c03a8361012a06ec71f811905062a1a030c13715a5000e3db817700ea133400981fb070a2e3c04b8c9500060d84067811715ae0de465690bd1d064324904804501960084318864f0cae066c50e89f1038a04d40bd810b05ca04dc8fa8b2319ee08b400f955500c223c447b846c8197004c0fd838515ae002c34385150a262bc420f8b05056a103c2068b968043014420084f30b8a173c2174003812e2e3c3db807500260144005868700221a340fd809d015e120c24380cb06f23a0c8648081027210042e285cb0b9e10bc9228315056a000c010817b031233da09cc0131d0601d40fc8657052606ec17783451401032e03a8097013a02bc5c7801303f60e140fc8ad7052629e406585e90ff64382065c1f9063e430a057c649029d0276009805100221a3433785fd2a59025e03a87b7002607ec1c280510d220054005868703f207dc816809508021454289841f013a17fc05784e301962b2c5678a79012e079c2068ad30272063c727413985ca04e42aa90dc82730bbc3578e72812f01d405785130a32004c0fd838513262b3c5498a79026a2774316809702fa377a065cb8f002607ec1ae409d80ea01443488015205a0254200801303f60e14008868d2a5a14ec04e819b019e032c09c810b9526280c0d08aa4819f1edc00981fb070a07dcaa48fd71f9217ac56b40cb8d22005429d87b7002607ec1c282e501960de409b89dc8197004c2aa90e4812b1a4400a948880eb004c03a80cb019e05cc04a81f102160f8c1be88a71426064c09b89e883e302540b980cf00ea004c0f883e302322c520f8c1f71e961edc45381db02722a720edc2e50aaa3dda04ac0cb03f6004c04a8315019e1edc0ed8e3f09a23db20edc01306f242f42688e82812b05cc067858b0862194c2cb809482e7033c06587b7002605cc0f88379217a076c74141f182e6033c0658e3f1eda076e26a81ba82e7014400980cf0bfe2c5408c80510026033c2ff810b162a032c3db8691002a14ec29e8f7b0026005400580110f761ee458e8b1b289a209c55d82c91539042e58a80cf019601d40d08119013a284a067c0cf01961edc009896d150206ec17780f983b63a0a067c68d0022121424080cb00ea004c0fd80cf04f6053c218866d0c960c544b681bb0cc603e4005801108b213fca3540f986ee1c541b840cf8d1a004424080cb002607e40fd84a50a3a128c28d842d062a0a4c06781f704ea032c52881bb09ae05ca067c1f704ea032c0dd84d70e1e05cc53640cb80ea004c0fd838500221a340fb8ad1019e1204242896d14f203e4085814f094a128c065837e8217004c0fd838515a2033c008868d090a25b453c80150016192c326836d021628220a7c01300a21a4400a85fd205a1002065c25508620044346848103ee129428f84a30a36032c18540f9802207dc13d85c505b6129428f82751326295c065c0cb02e5033e4b6820b00a2004c2ff864b00ea07c407c8015002207ec1c2800b029e282456881f914f20db40678be684170054008801303f60e14005814f14122b4403a805103ee2b5c18c85c504161944a26840112da29e4067881310321dfc1f783f1064a119c567851d0a3e146c378836e864b07e41928ea48417004c0fd8385002a0044005814f141207e4149820a822b004c0fd838515ae1edc348801503f2202440587b50eda0c443b98adf1eb22b7408a853a8633004c0fd8385002a1a4429e8158829f004c0fd838506fa2b5c03a8119013b1a4400a814f02c614f203ac01303f60e1400a800b002201d404e837b06a6) (ReplayFast.packedGroup 6 0x19340ec853d15ae05fc7a485e91e71015600981fb070a008456a805700a22ac4001800b00222b843bb8431009600540fc81750af9004600980110cb220541ec80f08017015c01080030d22004400580510f261964408845301e10146001804d03b20182005c76d002607ec1c2805715a2008400180c50d22005400581f9002207dc03a8ae10f261e2c02683d300c205844dc805101ba1fbc26f8993146601bc56d80550e1634d4693822f1b99014600981fb070a000c02b807515c2008456a8ad10c760314028801114f203b41b683c5101625f447f84e11596148c2e6840080eb004c0088819186617d202bc0210006004c028869100ae2e4c76487932a2a1954a4883db03a210042e880c680d3195440940578096004c0fd838500422b5400187b7002a002c0fc801103ee01a407380df07a6018453c89932922058414f8ae1137220741e280570672218c05b8357146601bc56e8497152601540e582e31a51015e00981fb070a008456a800b00220054034806102c226e42d8800301ce29e41e9949115c20f1431e80df13260a7c32b804b018a0144348876d1d920e04565850f00ae03fc429819512ea2424403857b0a52175c2fe8ad680d3012c00981fb070a008456a8003018a00540058011141218fc034949115c20f1c07d888b12fe01d43b6848b101501d600a81f903f64c6419e4069802607ec1c2802115aa0054008800b141218fc0258003018a1a440fc83b307e20f541e881d514f20744445897f00d20cf40b780af0a7a2b5c0c3800300a2099c08c406995c22b5431f876d10161c34a938ada8097004c0fd83850042000c3db8691002a05245c7830f1562012c030804d06c232440ac406183f207ec19e869117ca0f4c3c580b7066d0136008835b01e1012e00981fb070a1edc5c7830f1562000c02880110d1a012c02684850bfa19341ad838a809b05240fc81fb00260e143db8b8f061e2ac419e80210006014434882671d9202dc2e8901707a6032a025c14903f207ec00983850f6e2e3c1878ab1067a008400180510d22005429c804b04ce1724764404b802a1a4429e85f300060144008868d09020dd451b4021802607ec1c2802114f2012c337864f0ca61944568845315c20fc4026870b0e522b6a026c01303f60e140108a790096193c329845307a22ac41f7865115c20054008800b14120f1c3238ad70cda1a340288c4b0c62000c06287b703f204547ad897f061e222c07d404b802607ec1c2802114f2000c0288c3315c2012c200804d15a20184292810915b607cc385821f1465018600981fb070a0134568802114f230cc570800300a2002c0088a3701d6075c0a3816309be471c519810f15b50136028804b080213f400981fb070a008453c8c3315c2207400180c5002a002c00882672336146428b851302f217fc565899315b62b3c5048ad703da0ab430483c70c8a01344db8069252a49d4429888703a6066c4ee85b300c101a6567868703f21a340fb808f013237641398a56809b07b42dd80570cd2217464d404b802607ec1c2802114f230cc57087b7002a002c0fc801103ee16a42e285c30b8226e456e8acb06aa013455883c1009601a40708179132601c4504946d00ae09340a580fd072e33ea034c01303f60e140058011002a17144dc802114f230cc570804d15620f0402586910b861e342df800300a21a3451b8f7f01ba14ec22985ff07da0e24240404d802607ec1c2802114f20f4403440218006031400981fb070a005400581f9002209f4010944d02d62b84504804d0b5217142e189b915ba0d5403a833d029203ec5ee888880eb0084001827d002205ac078804d00d20fb4009800b002a17142df864f01d20744028868d0b02073c2fe84831d0a04fa034c5bf0b8a005400581f903f601d4034833680eb16fc2e281fb002a002c0fc8589067201a61ab8142809b014400880f103a2193c200404b82921edc00981fb070a01440fc85a90b0e16242c185bf0b8617042fe835f15ba2b2c56b8773009601a40268f8d228a17a489940699f3245a42f49154809b0d1c21d8439072d012e0c6904108764132010c01303f60e14558821b171d000e00981fb070a005400581f90022000c034804b28d202444dc8a0900422ac40a5829300990086048801303f60e14034819914f207e419e807500a2012c8cd8acb0c9e0084005868700221a341b58483083e2b3c2fe853503ce1034569409180d205ec025802100ea1edc009805103f207ec5c7830f01220a4c0dd82830d6e29dc18a833d09c60bda048c7b7002603e2025c09703f201d402582930cae01a4001801303f60e14065804d862e29e2025c021000601d400981fb070a1a4400a800b0d0e00440488113013e027429483690a7217540258373083e033c56a8a09159e032c565863f0a0e000c00981fb070a002c0088015137216c403487b7171e3bfc7168ec51dfa31b40268081081e20dc41888b310e647040d586172ab5033e0fd8013013e304c18a40cb802a002c00880cf1371027603a809f0042027427c40c78d22005400581fb03ee0c343c780b70929027e00a8003012201a40108075002607ec1c280510d22002c34381f90022138c2178f6508020e04a8e85392876204c19e8239013e031c4dc8cc31e19031e0fc829300d2000c0bd81bb05de06d2034c00300ea)))) (q (q (ReplayFast.packedGroup 6 0x21402581d11cc63ff471941d1804e012c8a38f371ddd07360258fae83774bdc0128433041d05b60be8067037607342f3804b01860214389837925ee4e2c43c88b5035a0b3c0e18303044601b40b68254839b00042f38213010a009c41e81cd0eda0434787837925ee4e2c2198879116a443c10781ab035a0d2416782e305c20efc38d831b23c2230c2a18b94839b009c00085e70096030c042842512ca0de497b938b23fa10cc43c88b502b606b41678c3f019b0c0c0e18027010a0734066948b294607442b387790a861504244817518ee12ba0ddc04b1846012c1f181bb1e9a40241bc81e5021a030476c81c5070a30220f2c04b1ae906ee0dd822f021a009c0c78379009609420ddc5eb031f012c8644067809605f41f18f8703ca08a40ff8067031e0aec72e418fa71621e415e8379171200841254067855207fc042938b10f222d403382c306f206b416781c3060606ea033c0c1067a063c03381c517f907fe02591351d2243ac81e86b5226607fc0108f2083ff021418781d883cb012c0be8f8703fe055c116810d271621e47f5820b06f22e240f2420b8416450a0ffc04b226a3a44875837903fe043479081c51dea20d426a913083ff012c89a91332262135447741db83fe3b6a0bec1db02fa44e20edc17d049e08e408681db04ab11040f0c00103c1076e0fe817d82fa559c0ed8255049e05f411c80012ace099e0108a5a84ab08540bec24f04723f94013810d04aa306420282571e32010ca338b971f5a15140be42578bce1a946378f1684ab043400092f900023c22128ce771dea3c0a127c04b1fdd09366b68d4a847308bc0ab8c9318f2559c7d885e7010a101441e92f70866443c11c8249a1ba1ab487142398132329a005cf1300160e1a117c04b16b2012c3568fa083e707cc85b41fb8b9a07ea116d0f10d4a43b2025c04b0cf907ee14881fb0f61087e03f8de283970a2c0e582208437009410740699b8201a421842178d9e1f82107c48f235631a206cc02d27aa090406c801884171a9489e41fb87de20620fcc07b1b5507de05291f6815300b405441f580f602520f9c6ad0d4a45d206bd12d01ae45e20f8c7fd044609bc9dd41ed88960c1a0f5cd350d4a34ca0f4d351054e41020f3c0271f8507961278f2283c34ddc76d410f9a7a007c7e240a983c202ec12093d5021e088c1e8833b296a029405441e18482213c9ea93af0445077635a894e83b7104481c41d9838a0de42f5887683af083c660821083ab548478b412385ca048a0e9c6a102e10746a3f8412839f00dc16841cb8566085a02dc04100b507261b28c2a831700940c54115822a4c1a010c11f0041015602a84d283831a6c14e41bd8cf207d2030c12105e100a60308906801700a40054107820e0aaa0ddc11f21b102e605c914e836b048481441b182420a8a0d0c1e918a1048e02182508097048c025419b9cf2010c782419984da43320caccc920f5063e79286ad1e4d06360218f188313139c3ea418780025042067cdeb019e35520c2cddb019e35120b7c6ab02dd05fe2f3941080430084070417da22a026488b417b810e006203ec07d1bad05e641d88f1091e4d94634400d8a7e00320a3c25d0932051a0b9c6ab29c50036855800d214d0446201811082df1ad47a0416385be052a0b0cb970a7e108c2438bb282731aac09c41598e6a02720abc2572129051e0a3800481d745cc07541519cda430a0a7c0411535053603e80811b15052e29f852b05d9051e8d282df082d04e635a9196826b05c4227802f008210b400c812d88ee0cca08cc07d0102363a08bc03101f9045601380231ba5044e11a86e0822300bc00c410f80822eea009c7350aa6491c8f1858d0b0217bc8d1801304fd04361ef8335023e51141a586572785042e01f91fc80e3113c216833f0072047c0c18071030a165c28c905c8203021c08040f3807a020c8fe409585ca007c07940658ae600fc9304007880a0cd403280070129042617b943a81730bd42aa80b8820300c400c40e38062038a001c003056100d6001803481ff000c7cf40fd80063fda049c003012503e60018aa081db000c8e440eb80064b0a073c00322cd038e001812c81c3000c95a40df8006227a06ec0031131033e001951a8197000c9f240c780062f1a05bc0030ea102be00191fe813f000c8e140198006006204ec0032235026600186cd08f9025e350826528de4a6204ac003044a047ca22859b0696006407286571e8502467a384d8809b0cac39c840304e2088c8258171122a094c1fa94f706ce013416b407584e22452037caa7070e31fc112406185fe134c3b7806d00a9015e39c8fa502ad01562b181eb2541014698d83fe809b1e343e5905880971cdc30d40218b3651140f280e323e9005600182868027115c17340118c5602b40e0400b821a090c0374003971e0254001801303f60e1400a81f900422b5402580570862002c008881315c201440268ab102ea1ddc2be4051802607ec1c2800b0022204c570802115aa014424b8777016e072455840518016004c00888130042015c21881fb070a2b4400181f900a2075c02a856b20ed0156570836d0e16137c56d40518016004c008881303f60e1402b8ad100963d140ef83d706d9004600580570096004c0fd838500422b5400187b70d2200540fc805115620044570877700aa) (q (ReplayFast.packedGroup 6 0x55ca0880e300fa1ea4033817b065225942f488610da6069478290d1004601920a9c019029705bc7e840fb80321ea40be4019832a006407d81852a0504e61098049217903ee06f808b09d600e4062c02b02a500660ca81a700320e140d4941100fa0314a91407d810a01f2062c3e30272328ca75876d257a0de42f480c50426008c0bf9285112a22cc4b182cd059e1efc3de82e106060f04111831b044e230c46092c5111625a407d91db245104e61bc85e90272052c85490ad2812200ca878567189e063c77f414b831a052c01186bc82970de40bf88b3059a0b7c01c817306f217a4267915f2906528c4768875029504e685090b7027242ea0d4c237215d00661c283e3010e027c0188019056a3d3c56c41a7914a00e4602908e832b4944071819507c601a67a69411005a0e147e18fd71b6a3f447e48d1b00d24e2c00e82771da1065606f80391f89063e3338815065e05d206cc6ad01b10636359909c830b084c024914882ff02148d791cd106e10a48da40cb880e032a0bec52d1d9505ee11182250ffa094c14683f529ee0b520b9c6b3071d01d62028074823b13ac04580e7006a04720b7c7a9125d05ae27580e7006a016a031c7a901be1f843a684eb01161a2421681b90b820ca40b585a103961c84323806308fd059601f8160825b3534227842d025a0592058c0b1058253320b6ced1021a24ba073c1710082039a0b2c405089e053c184415fa8223d341f1838500d207847e24153885a1b8ca654069a8220de40868069189e200c7ea40d5807a03520a6c14d047636a206ac07b01a904e62f483790351041e7e280471f95006e00d817b020d04be2c983df025e23140d340cb8d9e032a097c59314c9035600e80d480ff01fc6da40cd8d3a1cc45fb4049981a0124066801f0cfa1194163802d0262044409c812f049d04e608f8335099104460fb80a5066a314c35140cd88ca0b1c01694968093303409b8111049e012c09c80c3003e033401e94110092038c5eb4139842a04de606824f08ca0b1c016867d022a044400f812f819a00fc9944115823e0b4c2cd83351e65044623282c7005a07ac127846528220b1c016867d021a04440008cfc82231194163802d069d03ce0bf80f2820b020c04a40f98866017a06dc3790ad9036687080a91bbd01de10f90e700ee378a067c02701064e5a04cd09b0132425a066c83b27165042038c1830dca10b428c93cc805f0a3c017844f00960cfc216864f20ae19e403840a980fe01de2f2848f04364e144ef402d805a5042036c2d30d460cd403684c880e31714339810480cf00bc227804b080a05c4217842d0082193c0de80190b42039406d822502ca054a016c02d2291013e3529128808b08c4894402d808a057c0164045809611a401681d3005a021402280a9005e113c0b8842f085a01040de84cd0222379c07282250606157c20e84870c5611bc0a290d711d901160258281009600b4017844f080a05c4217842d0d021a0c020869d0c9e537427b9383003217ec33c83050a3231c40468071026e24ac03b865d20ae02fc121806f073e0eb46f987d7044a0c0c0428e771e060764864402d805a0114066806701b24f7c05d869f0d36013c0974067808a033403380d8809f011c2f3804f080a4bdc35284330436033a033c04700cd0366016804b08d10336116802d819a093c0228fe50096030c07c802d00924bdc21985e7043605ca024d2f70866179c10d81b2805b1014016804b0186006407c800127aa090406c80e504460124218802502ca367a066c24f008a3f9402580c300cf03e408a8049a5ee10cc07c85e7009e101410794d903090116022804900ce1a6c05d93de80cf019c0248045019a31e49ef80bb27aa0904086869f04fa088c181812f18322f0447488ed08e6472c9c08f1a825f4454a0d9116819b012411640678092011402590eb1d124414033869b017604ba033c04b220e12340668f6100964f54120810d04fa088c78a830308e623a4931910880930114016804b080a01240b6813902de030c00c806702fa10145fd82df00024e2c45a83492ace06520bec04920bd05be0248214827305b40248139042a05bc0008021240505be0b68049027208540008266827305b4024804503d21014016804b018600640008fb10d6a1aac0b79191283604e417f902b09a505b602480a98096344c0258cb880cf19c40464049808a0904111824f00920c8419180a880934f54120822307a20c0c05d869b20a20b2c16f931523a237b2022c04527be05f402580450092019c042816d031e04340c68e511da6010c0f391fc831b0434042802723fa306412b818c831f011463c416d809601247ef8e89004e03340868f1518de4422066c04b18210116033817d010a012c061816d031e179c00080cd008a0de49c58879116a06b416781c306060d2c0ed804b018602142f38879035a070c181834b0002009c41d821d14b50116000804500423b8a022c001004e02149c5883b032a01143558eb6832b008477c40cd82fa019c0b6818f032a09345dc802706f200042f3804b0186021421292f7271610cc43c88b50aba056c0d680cd059d06560be816d03ba06520c7c18f00963f2a0c7c085004e07340c785eb06f20744a2282d30b3613342199335282a083c4768875116225840d591bd0e361ef20e8c379004e) (ReplayFast.packedGroup 6 0xd407f8de0801b01f485c90b3018e1a941304003812601e400180351b1e0254667400385ca024c03c8039009e007c04a800d1cf2065c33e810d0005013e03e8d408093002c047802329d6024c03c8013001a01f40248e7501fe39fa024c04901fe52aa024c0231a8242e4859803d01ea1dbc11a80f8801b0b9404980790072525c04a8e79046a30dc181800c802704b4016400d84461ff40e4825280170124005824f001a1b4c01880fd2822004c7388d3d021e08048484013806203f4a08883d000201640ce804f1c5a33f47808f07091a033a006c02d002a1b4a005c0130092423c73990a31baa002c69f803d0062009c07e90a10106041441888971ed62e5c8d6800c8017004c851800b1dfe00047b5400b802a42840c1805d2156002c17e944680bb01749c08f6a80bb0b9401393a48017060ca67800a8093004ca758405009201747388d3d00f6025446b8099112a0974980909480bb0174030806300b200047bb4063833a010e4af804309324b3ca4b404380f6008c6a382c50086432a030c05d1cee350c862819d2872430202ec83d1cee07d46a140599e16013e08a867c80933f94a7580131fde20f40c3802d0da200ac0478049265201b40c194cf1e26013c1fb87fd0486096c122404f8e5e0a541c3822505fa1fc49b983a102790126070802b1e16300c0c18071299e10cc78f853f0aca10d4335856706a1011629f8145028606bc0bb80a3081a0172021c82f0315004e009804b008637547d990a08087004c0258043214242b4092853f0aaa42ac1728023183e252498990a48087008c0258e73214201ec06e812503de155477f81232155004e0098019008a0124097804b00863cac0258ee480871cec025911f1802008c021817880931cec8f1809d0baa008c02595510922097423888e71096223c0538207035e0b7c8dd4013809600640978eff008a012c02480cd1baa39cc8558013012a34fa024c0450e76012c204908f1ce6009c0218005106e0a1444788b3214e460460d9266808b012c04180851c85006e01181468033012c765401180b2006400886cd29de0674022873d00ea0274024815700365344124854527de236c8e593812821006e00c94ef0022011436680750e7a02741fc80410092055c36a848f00350126a778019008a0044366807500c9011600c80110d9a53bc0ce86d523de5344022867d0e6a0124a81840b042604da024d101107a45f435280ea808b534400c94ef0022084c022867d02b204dc1164045803253bc8f7801100ce0564022401b81c602d2008d4ef049e004400d8049008e425a024c01b00d219f400c94ef23de084c3d49087009242d200dc67d00321cd40308011003253bc00d804723de01a402782130151013e06b8047009d006ea77867d021a004400c91ef080a1ea4016801b00ee018c24680e300fe3bec69d8f631ba101de03b867d29de01a410980110f5202a6024907c80ff53bc034807d8426012203bc01129de00648f7804480d300440838b9929de19f40868011003247bc20287a900d200b400d8077091a346c768803f01c601fc9bc4077802207f2034d4ef003247bc3834067803253bc032d1ef03e500460088059849e53ba008d4ef0312084c0088059008205c433e804d1b5a019402490852112421c69d82350dc206046e84065803253bc031d1ef2291016600c94ef002247bc04f80590cfa01340169081210a42246e89087022634ea02cc01929de00448f7818480230044a778c93009a3f0a008d4ef00b201040048011051600648f782c7005a06246498dad02620444200905d2822108c7e8862b02820b7ca7b825304460c0c16586a51166034c7fc405980220a2c146801929de47bc163802d23523f4404980e5085a10c4226846b031236b417b8111007241741c1813f29ee42c2008c01929de47bc163802d04420894008800f00b20afca2780e909de059a008cc9329de088400c91ef058e00b402c83f7044a062404f8e61289e13bc93b81311bce044400883010705004634e8557012600e452f8011027d00667f7801929de018c0328121008e3d3ca08802d023e3bf48488d3d021e021408540658032048400c800f29de13ac21686e30e9a159c10b8063008e0ad41c2811f03961cac0328f690cf64262032c047213d018e00c8121003253bc0208171042601a40328049023e50440ea80631a7501960348067003253bc0328041031200240f9811f1b5a0abc098881908022e04a08838503be17a40c0905d084612e4315862904ea2e846188dd705f21a940f140698032010400494ef00ee04c40c48dad08022e04032818100d101de033801929de01947e485e528223f0c7ea80db1fa1019e00c94ef00ca19f402682131fae09640248ba480cb0624275874d02d610b412f85c102d1018e0208009003e059200cc019049e054400cc01929de038c03180650f52019c06c807680cf1ea40f9406580320194a77806307c6038c013941100fa0e1403385e90cfa1db46d682af021a206406292f727163964054843310f206dc887815b035a06ac62783c70e3647843de85410a86258c8d791cd23f646d413c84890e221a2a062d08100023c02033d411211a0004787810d0cf90196a7780630032052c2058fd71fa2057c7e14063a9de006420580df011613ac062401980321ea407d806302a6))) (q (ReplayFast.packedGroup 6 0x4e009877b009a01ac3508029007e20ac093803900ca01540338051241a02fa033c13b015a4a82032c039253202ac019404585be0112031d56728fa012c0088bf90cf900260258011063a005c5fc809b006e0bcc0be804f0011018607780f1010e3982001c01300050176829808c80973cfc025405985160a341c3404b809601a200ec321065e0e1a004c01d00960022029c01d0013002414c405180124e6200ac009002901160048044808f002408b40418012038a01fc00919d500ce0048b9e80630024452402b801205d200fc00902890036047800c803b018c8fb401987de017200bc009036206d40818011081200ac08080028027002404f400f801202ba005c5e703750026650800910c2002cab0804721321a94004400baac214a400894ef00ce08fc009800b002e003c02686030262112c39a8065047a01bca0b8149008202ec02c8050801f003ca388008801f002400786a521c25584a77800917621a942f290dd0fba3dd406983790255003e87e8008801753bc005801880130024a7782470032003cab08047212a4344859800b8016007a004c00f21a2505c018803f0032091ca778067047a558402385290082002484a804d0026112c3018f7102c200743698181005e00cc2ca8811154e1e42018c0410032091c05d8d448033559cab08529002251f2007d5610a521db4007801120bd003e123806d2ac253bc0238067044e003c0188053227a45dc02680bd0866386c01080191d6d014e00790b329de5584023800b212900c602094ef0176558402380611b02002c6b5400f808202ec6a294ef00ce505c5d883132ac215cc0208009007e01c402680311ee24e2c2f3816125e6301c4328fab11d61334243815d0386064c029800f0266108a007d417029204840078bb716ba0cb4078806a80e35584023909480db2ec4ab09417062615cc95c8b60802f0134225877b047a08fcab08529282e0524009801680d34294025946080cf0104004907480cb0bdc09440518abe0bec02840138022505c0a4801280c706442e2842e80ab082411186f50441004e09380130ede173c0fb4051808200240e784228077195c329843080630134225844d008200245c08054802f04c4058804d002e2fec0908603007612e400d840100622044028403b809a180c00b8bfb00820024211803b198a09ac344806e8063006c17b805106621e4200fc0410012003c6a6804d0062007c5da910b13e613a454b895d0aae1a240fd943a80c302ec6b0405f834a008410c405d87da0f4c8274035aa8600d202dc7dd1899016605281f7032250da027c241063a013c111931503820c9c8e84055a226325c174405180061dec11e823f01223624301844b012e0994344834d052a12e40848c72809300dc34d882b04ca0124106404f848223e2026c04b01220042024c69b054a099498440438096004434d80ba806b00d482486a920cd00d60e386af208d00ae0da803502aa36c40158b82806b06c417a8121017215547c4403189d6007c06f402f806e0bec1348210802b005401640019e1200047ba400d804a003441b402980721564a8e402783da06043368595101a0a4200dc1891b5a006a011c0290045006601c84eb01be039c01a801900b6194c3a64019880600e404580ed0031008e269890700260ae47ae40199a9a0472006c0190019008600e8042803f353412f4019810207e2009c2ff00a900460088002801b046471f4003800600340d1852d000600340d18018801b0034001893b02421ea4863400d801a011c00187a90cf900360068003023614b2006cfe529d6000c02681990006013443040039e7e004c91c80130882004c7278013001a50440018385003e0de402583e31e9a00840868c92804350440608c09038a3b42006c00d0026012c01a8107022d006e0988400801b004c001800d005a007c5f9804b200a006c9838fd11e9655247a5895b02d900360098bf30006004c0a68d1b007a00341818f4b2a920b3c4598837003a36d200fc01300063f5a009d4eb0026540a00dc171089e00bc6a6833f05ee129c199401392be093c00d801f0096000c0108023004e030c009803d027201f48598443046a010c6eb8031148e504403c83790bd220cc115804f24c221d40b14043807a010a009c02d0025008e03e912c804301f4aba401b80963fbc00f8023003642648668f7500023c2401088508037008c0258fe30186005436980231fc620f402580c300f61a9435690cf21a200ac03680cb0336006c86540238096008c84c8d49219a009c061803d088608d408b8ddf008701ec024402380963f8c06180230d4a045c6ed4023907a010c35286ad219e032c868401f830a000c00f80b100464354058944b004710143678699095203dc06480b70685007e202813500a2008c00f805880a300d40288ddf006a1a946ed4059806a098a028c07b04ba525c01e80f5259e235c41891a5093622544598933109a47ac17082e304061b7c05082270466088c110830304fa0b3c06883b903260682027c03d00a1012607a805e802701f46b7400d83e20892001d50329a2000ca758009001e012c523800d212639c4009802d2122043c0798d3c8027003c0258009148e010406e8156801b0614005c0410012003c3688d4d173a13a40a782a11475000ea68800b009253ac0098003001a) (q (ReplayFast.packedGroup 4 0x126487e401780063f92007c04b002200dc18e801701360bcc0294005809600946508011007e01e401b803d01ea003c418800510760c0c426884729020114987401380960a6c008400f8446089c112827d01aa4b9c01040038006003c82f8035089e10b400c802d058e004a00cd10b0665003e02581270021000ea77804b19420044001803f001e0064046804b009a112c00886a100521dec01c82af1b5a006c08682a520ba06fc028401980963284008877b047a013422586a1005200fc01c8023003213bc5c880e520ba297c112862b00a2007c17d801c8047012c0078ca1009a112c00886a100521dec01f8003007210c401185a108024174950862b003e0bec02e82a48047012c6508431009a112c008877b0d4220ac00180390076165c00c806100b20a3417d804903ae00ca00cc0030432012c650804d086600443bd8227034a008461f400f80963284008877b044e013422584330d4200a4001803900622904218800f0b2a017c61f400fa0ba0b749504003801e000c650401380c64f7a007c6a10026008c00c800f0e6a009c01a400f8032015cab38013004643dc05986a1005e00e483687f90056022400780348057012c1c283e31eb2406c7aa902706f2016a00cd05f002753bc350802f0ef607b415281810032004c2cb832f0055) (ReplayFast.packedGroup 3 0x14ef194200140008003002a1b4a001c04b00220bcc02740018096001400b90790002376c85f8d450082011c7b88e79040242ca000c04b002e000c650800f0d4a540c43090c3000e0002002c0031fca012c0068ca1002200dc00180090026421485f8d45000a39e40188f71001642ca009c00d1942000c35386a50026437c6a48007033e3c22009c6a500963284008803700060024844800d2186352485b8005006239f2006c04b1942004401b80030012023c01f824101764f54a1a8043002600b41028df31bda0c0c48f9503262a404c16f8073059610cc45988dd002e009400684130336)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41476 : (runProg 6 (evenMask 217) (s41476,get4 s41476 0) p41476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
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
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h67 h74 h77 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s41476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3211,(R Z7546 u116 116),(R u1 Z3 1)⟩,⟨(R (R Z905 u17 17) u50 50),Z4198,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5259,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2346 u77 77),(R Z7005 u119 119),(R Z2346 u77 77),(R Z2346 u77 77)⟩⟩,⟨⟨(R u1 Z205 1),Z3455,(R (R Z7635 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z1158,Z4390,Z1158,Z1158⟩,⟨Z1920,(R (R Z6354 u21 21) u85 85),Z1920,Z1920⟩,⟨(R u113 Z2507 113),(R (R Z7116 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z379,Z3697,(R Z7708 u119 119),Z379⟩,⟨Z1355,Z4598,Z1355,Z1355⟩,⟨(R u48 Z2035 48),Z6769,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2784,(R (R Z7335 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨(R Z591 u10 10),Z3886,(R Z7814 u119 119),(R Z591 u10 10)⟩,⟨(R Z1514 u85 85),Z4971,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2218,(R Z6873 u116 116),Z2218,Z2218⟩,⟨Z3032,(R Z7441 u77 77),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u48 (R u32 Z3283 32) 48),(R (R Z7570 u21 21) u85 85),(R u1 Z39 1)⟩,⟨(R (R Z985 u67 67) u115 115),Z4238,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1762,Z5304,Z1762,Z1762⟩,⟨(R u112 Z2378 112),Z7030,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z268,Z3531,(R (R Z7652 u21 21) u85 85),Z268⟩,⟨(R u32 Z1210 32),Z4444,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1951,(R (R (R Z6478 u21 21) u85 85) u119 119),Z1951,Z1951⟩,⟨(R u113 Z2558 113),Z7145,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3758,Z7736,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1394,Z4652,Z1394,Z1394⟩,⟨(R u112 Z2073 112),Z6797,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2866,Z7355,Z2866,Z2866⟩⟩,⟨⟨Z634,Z4034,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5072,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2238,Z6923,Z2238,Z2238⟩,⟨Z3081,(R (R Z7468 u77 77) u116 116),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3335,Z7595,(R u1 Z92 1)⟩,⟨Z1018,Z4288,Z1018,Z1018⟩,⟨Z1830,Z5727,Z1830,Z1830⟩,⟨(R u48 Z2409 48),(R Z7071 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z298,Z3574,(R (R Z7668 u21 21) u85 85),Z298⟩,⟨(R u96 Z1245 96),Z4494,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1971,Z6650,Z1971,Z1971⟩,⟨(R u51 Z2637 51),(R Z7168 u119 119),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R u74 Z508 74),Z3832,(R Z7763 u119 119),(R u74 Z508 74)⟩,⟨Z1413,Z4702,Z1413,Z1413⟩,⟨Z2138,(R (R Z6821 u21 21) u85 85),Z2138,Z2138⟩,⟨Z2946,(R Z7386 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R Z721 u77 77),Z4094,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1579 32),Z5144,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2273 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3132,Z7499,Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z165,Z3427,Z7616,Z165⟩,⟨(R Z1120 u21 21),Z4338,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R Z1869 u116 116),Z6026,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2461 48),Z7099,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z336,Z3654,(R (R (R Z7684 u21 21) u85 85) u119 119),Z336⟩,⟨Z1309,Z4550,Z1309,Z1309⟩,⟨Z2002,Z6732,Z2002,Z2002⟩,⟨(R (R Z2757 u50 50) u53 53),Z7318,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z544,Z3870,(R Z7787 u119 119),Z544⟩,⟨(R u96 Z1451 96),Z4773,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2181 74),(R Z6842 u116 116),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2993,(R Z7420 u77 77),Z2993,Z2993⟩⟩,⟨⟨(R Z774 u77 77),Z4150,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1631 32),Z5196,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2308,(R (R Z6979 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3166,(R Z7516 u116 116),Z3166,Z3166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3235,Z7551,(R u65 Z21 65)⟩,⟨Z920,Z4212,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5263,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2350 48),Z7011,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3463,(R (R (R Z7639 u21 21) u85 85) u119 119),(R u65 Z227 65)⟩,⟨(R Z1174 u21 21),Z4406,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1925,(R (R Z6451 u21 21) u85 85),Z1925,Z1925⟩,⟨(R u113 Z2515 113),Z7121,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z386,Z3704,(R Z7714 u119 119),Z386⟩,⟨Z1368,Z4610,Z1368,Z1368⟩,⟨(R u48 Z2044 48),(R Z6773 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z2794 51),(R (R (R Z7339 u21 21) u85 85) u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z600,Z3986,(R Z7823 u119 119),Z600⟩,⟨Z1519,Z5007,Z1519,Z1519⟩,⟨Z2225,(R Z6878 u119 119),Z2225,Z2225⟩,⟨Z3044,(R Z7446 u77 77),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u112 (R u96 Z3309 96) 112),(R (R (R Z7574 u21 21) u85 85) u119 119),(R u65 Z62 65)⟩,⟨Z990,Z4250,Z990,Z990⟩,⟨Z1783,Z5357,Z1783,Z1783⟩,⟨(R u112 Z2388 112),Z7054,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z276,Z3551,(R (R (R Z7656 u21 21) u85 85) u119 119),Z276⟩,⟨(R u32 Z1218 32),Z4454,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1956,(R (R Z6486 u21 21) u85 85),Z1956,Z1956⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7153,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨(R u65 Z452 65),Z3762,(R Z7742 u116 116),(R u65 Z452 65)⟩,⟨Z1400,Z4666,Z1400,Z1400⟩,⟨Z2083,Z6804,Z2083,Z2083⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7364 u116 116),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨(R Z641 u9 9),Z4050,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1558 96),Z5097,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2242,(R Z6932 u77 77),Z2242,Z2242⟩,⟨(R Z3099 u116 116),(R (R (R Z7475 u77 77) u116 116) u119 119),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3352,(R Z7601 u119 119),(R u1 Z102 1)⟩,⟨Z1036,Z4298,Z1036,Z1036⟩,⟨Z1844,Z5743,Z1844,Z1844⟩,⟨(R u112 Z2429 112),(R (R Z7076 u77 77) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z309,Z3614,(R (R Z7672 u21 21) u85 85),Z309⟩,⟨Z1255,Z4510,Z1255,Z1255⟩,⟨Z1975,(R Z6698 u119 119),Z1975,Z1975⟩,⟨Z2647,(R (R Z7301 u77 77) u116 116),Z2647,Z2647⟩⟩,⟨⟨Z512,Z3849,(R Z7770 u116 116),Z512⟩,⟨(R u32 Z1420 32),Z4718,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u10 10),(R (R (R Z6825 u21 21) u85 85) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2965,Z7397,Z2965,Z2965⟩⟩,⟨⟨Z737,Z4110,Z737,Z737⟩,⟨(R u96 Z1599 96),Z5152,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),(R Z6965 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3141,(R (R Z7504 u21 21) u85 85),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z185,Z3433,(R Z7620 u116 116),Z185⟩,⟨Z1138,Z4350,Z1138,Z1138⟩,⟨Z1880,(R (R Z6122 u21 21) u85 85),Z1880,Z1880⟩,⟨(R u48 Z2471 48),(R Z7103 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3663,Z7688,(R Z347 u67 67)⟩,⟨(R Z1328 u10 10),Z4562,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2014,(R (R Z6736 u21 21) u85 85),Z2014,Z2014⟩,⟨Z2764,Z7322,Z2764,Z2764⟩⟩,⟨⟨Z551,Z3874,Z7796,Z551⟩,⟨(R u96 Z1458 96),Z4904,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2191,(R Z6852 u119 119),Z2191,Z2191⟩,⟨Z2997,(R (R (R Z7424 u21 21) u77 77) u85 85),Z2997,Z2997⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4158,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1638 32),Z5211,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2314,Z6984,Z2314,Z2314⟩,⟨Z3182,(R Z7525 u116 116),Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3256,(R Z7556 u116 116),(R u65 Z29 65)⟩,⟨Z934,Z4220,Z934,Z934⟩,⟨(R (R Z1733 u33 33) u50 50),Z5267,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2360 48),(R Z7018 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z255,Z3491,(R (R Z7644 u21 21) u85 85),Z255⟩,⟨(R (R Z1196 u85 85) u119 119),Z4422,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1934,(R (R Z6466 u21 21) u85 85),Z1934,Z1934⟩,⟨(R u113 Z2519 113),Z7130,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z395,Z3712,(R Z7721 u116 116),Z395⟩,⟨Z1375,Z4622,Z1375,Z1375⟩,⟨(R u48 Z2050 48),Z6778,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2804 51),Z7344,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z616,Z4002,(R Z7835 u116 116),Z616⟩,⟨(R u32 Z1523 32),Z5064,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2230,Z6892,Z2230,Z2230⟩,⟨(R Z3050 u115 115),(R Z7453 u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3321,Z7578,(R u74 (R u65 Z66 65) 74)⟩,⟨Z999,Z4266,Z999,Z999⟩,⟨(R (R Z1817 u67 67) u115 115),Z5501,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2401,Z7060,Z2401,Z2401⟩⟩,⟨⟨Z287,Z3559,(R (R Z7660 u21 21) u85 85),Z287⟩,⟨(R u96 Z1229 96),Z4470,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1960,Z6535,Z1960,Z1960⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z7159 u116 116) u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R u74 Z491 74),Z3813,(R Z7750 u119 119),(R u74 Z491 74)⟩,⟨Z1404,Z4678,Z1404,Z1404⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6810,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),(R Z7373 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z679,Z4066,Z679,Z679⟩,⟨Z1570,Z5116,Z1570,Z1570⟩,⟨(R u48 Z2249 48),(R Z6939 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3104 u116 116),(R (R Z7484 u77 77) u119 119),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩⟩,⟨⟨⟨Z146,Z3385,(R Z7606 u116 116),Z146⟩,⟨(R Z1040 u116 116),Z4314,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1851,Z5757,Z1851,Z1851⟩,⟨(R u112 Z2433 112),Z7084,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z321,Z3618,(R (R (R Z7676 u21 21) u85 85) u116 116),Z321⟩,⟨Z1281,Z4522,Z1281,Z1281⟩,⟨Z1990,Z6720,Z1990,Z1990⟩,⟨(R u113 Z2724 113),(R (R Z7308 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z529,Z3860,(R Z7776 u116 116),Z529⟩,⟨(R u32 Z1430 32),Z4732,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z6829,Z2170,Z2170⟩,⟨Z2978,(R Z7406 u77 77),Z2978,Z2978⟩⟩,⟨⟨Z747,Z4124,Z747,Z747⟩,⟨(R u96 Z1603 96),Z5167,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),(R (R Z6971 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3153,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3439,Z7624,(R Z189 u67 67)⟩,⟨(R Z1142 u85 85),Z4362,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6272 u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2476 112),(R (R Z7108 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3670,(R Z7693 u119 119),(R Z352 u67 67)⟩,⟨(R u74 Z1336 74),Z4570,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2024 u119 119),(R Z6742 u116 116),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2775,(R Z7326 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R Z562 u67 67),Z3878,(R (R Z7804 u116 116) u119 119),(R Z562 u67 67)⟩,⟨Z1476,Z4923,Z1476,Z1476⟩,⟨Z2204,Z6860,Z2204,Z2204⟩,⟨Z3005,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4170,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5235,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2329,Z6990,Z2329,Z2329⟩,⟨Z3191,(R Z7533 u116 116),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z3261 u119 119),Z7565,(R (R u65 Z34 65) u67 67)⟩,⟨(R u51 Z945 51),Z4230,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1749,Z5287,Z1749,Z1749⟩,⟨(R u48 Z2364 48),(R Z7025 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z263,Z3510,(R (R (R Z7648 u21 21) u85 85) u119 119),Z263⟩,⟨Z1201,Z4434,Z1201,Z1201⟩,⟨Z1943,(R (R (R Z6471 u21 21) u85 85) u116 116),Z1943,Z1943⟩,⟨(R u113 Z2554 113),Z7135,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z403,Z3719,(R Z7728 u119 119),Z403⟩,⟨Z1383,Z4638,Z1383,Z1383⟩,⟨(R u112 Z2065 112),Z6793,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2841,(R Z7349 u119 119),Z2841,Z2841⟩⟩,⟨⟨Z627,Z4018,Z7847,Z627⟩,⟨(R u32 Z1534 32),Z5068,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2234,(R Z6897 u119 119),Z2234,Z2234⟩,⟨Z3073,(R Z7459 u77 77),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3326,(R Z7584 u119 119),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1014,Z4278,Z1014,Z1014⟩,⟨Z1821,Z5658,Z1821,Z1821⟩,⟨(R u48 Z2405 48),Z7066,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z294,Z3564,(R (R Z7664 u21 21) u85 85),Z294⟩,⟨(R u96 Z1238 96),Z4482,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1967,Z6602,Z1967,Z1967⟩,⟨(R u51 Z2633 51),(R Z7163 u119 119),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R u74 Z501 74),Z3828,(R (R Z7755 u116 116) u119 119),(R u74 Z501 74)⟩,⟨Z1408,Z4690,Z1408,Z1408⟩,⟨Z2133,Z6816,Z2133,Z2133⟩,⟨(R u113 Z2934 113),Z7381,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z697 u10 10),Z4080,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1575 32),Z5138,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2259 48),Z6950,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3115,Z7491,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z160,Z3395,Z7611,Z160⟩,⟨Z1108,Z4330,Z1108,Z1108⟩,⟨(R Z1865 u116 116),Z5879,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2437 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z329,Z3635,(R (R Z7680 u21 21) u85 85),Z329⟩,⟨Z1304,Z4536,Z1304,Z1304⟩,⟨Z1997,(R Z6725 u116 116),Z1997,Z1997⟩,⟨Z2749,Z7313,Z2749,Z2749⟩⟩,⟨⟨(R Z533 u9 9),Z3864,(R Z7782 u116 116),(R Z533 u9 9)⟩,⟨(R u96 Z1444 96),Z4751,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),Z6837,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2986,(R Z7415 u77 77),Z2986,Z2986⟩⟩,⟨⟨Z768,Z4138,Z768,Z768⟩,⟨(R u96 Z1607 96),Z5183,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2302,(R (R Z6975 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3157,Z7512,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z194,Z3449,(R Z7629 u119 119),Z194⟩,⟨(R Z1146 u85 85),Z4378,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1911,(R Z6306 u77 77),Z1911,Z1911⟩,⟨(R u112 Z2481 112),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z374,Z3677,Z7703,Z374⟩,⟨(R u74 Z1349 74),Z4584,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2028 u119 119),Z6765,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2780,Z7331,Z2780,Z2780⟩⟩,⟨⟨(R Z586 u10 10),Z3882,(R Z7808 u119 119),(R Z586 u10 10)⟩,⟨Z1485,Z4932,Z1485,Z1485⟩,⟨Z2211,(R Z6869 u116 116),Z2211,Z2211⟩,⟨(R u51 Z3019 51),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4182,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1650 96),Z5247,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2338,(R Z6997 u119 119),Z2338,Z2338⟩,⟨Z3206,(R Z7540 u116 116),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3222,Z7547,(R u1 Z4 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z4202,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5260,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2347 u77 77),Z7007,(R Z2347 u77 77),(R Z2347 u77 77)⟩⟩,⟨⟨(R u1 Z207 1),Z3456,(R (R Z7636 u21 21) u85 85),(R u1 Z207 1)⟩,⟨Z1167,Z4394,Z1167,Z1167⟩,⟨Z1922,Z6357,Z1922,Z1922⟩,⟨(R u113 Z2508 113),(R (R Z7117 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z380,Z3699,Z7711,Z380⟩,⟨Z1360,Z4600,Z1360,Z1360⟩,⟨(R u48 Z2038 48),Z6770,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2785,(R (R Z7336 u21 21) u85 85),Z2785,Z2785⟩⟩,⟨⟨(R u74 Z593 74),Z3974,(R Z7818 u116 116),(R u74 Z593 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z4979,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2219,(R Z6874 u119 119),Z2219,Z2219⟩,⟨Z3035,(R Z7442 u77 77),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u48 (R u32 Z3284 32) 48),(R (R Z7571 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R (R Z986 u67 67) u115 115),Z4242,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1763,Z5305,Z1763,Z1763⟩,⟨(R u112 Z2385 112),(R Z7031 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z269,Z3533,(R (R Z7653 u21 21) u85 85),Z269⟩,⟨(R u32 Z1212 32),Z4446,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1953,(R (R (R Z6479 u21 21) u85 85) u119 119),Z1953,Z1953⟩,⟨(R Z2574 u116 116),Z7147,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3759,(R Z7737 u119 119),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1395,Z4654,Z1395,Z1395⟩,⟨(R u112 Z2074 112),Z6798,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2882,(R Z7356 u116 116),Z2882,Z2882⟩⟩,⟨⟨Z638,Z4038,Z638,Z638⟩,⟨(R u96 Z1549 96),Z5077,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2239,Z6925,Z2239,Z2239⟩,⟨Z3082,(R (R Z7470 u77 77) u119 119),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3337,Z7596,(R u1 Z99 1)⟩,⟨Z1021,Z4290,Z1021,Z1021⟩,⟨Z1834,Z5728,Z1834,Z1834⟩,⟨(R u48 Z2410 48),(R Z7073 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z299,Z3578,(R (R (R Z7669 u21 21) u85 85) u119 119),Z299⟩,⟨(R u96 Z1247 96),Z4498,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1972,(R Z6670 u116 116),Z1972,Z1972⟩,⟨(R u51 Z2638 51),(R Z7294 u77 77),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨(R u74 Z509 74),Z3842,(R Z7765 u119 119),(R u74 Z509 74)⟩,⟨(R u32 Z1414 32),Z4706,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2141,(R (R Z6822 u21 21) u85 85),Z2141,Z2141⟩,⟨Z2958,Z7391,Z2958,Z2958⟩⟩,⟨⟨Z724,Z4098,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5145,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),Z6961,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3133,(R (R Z7501 u21 21) u85 85),Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z180,Z3428,Z7617,Z180⟩,⟨Z1133,Z4342,Z1133,Z1133⟩,⟨(R Z1870 u116 116),(R (R Z6054 u21 21) u85 85),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2462 48),Z7100,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z341,Z3656,(R (R Z7685 u21 21) u85 85),Z341⟩,⟨Z1312,Z4554,Z1312,Z1312⟩,⟨Z2004,(R Z6733 u77 77),Z2004,Z2004⟩,⟨(R (R Z2759 u50 50) u53 53),Z7319,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z545,Z3871,(R Z7791 u119 119),Z545⟩,⟨(R u96 Z1452 96),Z4779,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2182 74),(R Z6844 u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2994,(R Z7421 u77 77),Z2994,Z2994⟩⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,⟨(R u32 Z1632 32),Z5197,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2310,(R (R Z6980 u21 21) u85 85),Z2310,Z2310⟩,⟨Z3179,(R Z7518 u119 119),Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3236,(R Z7552 u116 116),(R u65 Z22 65)⟩,⟨Z930,Z4214,Z930,Z930⟩,⟨Z1712,Z5264,Z1712,Z1712⟩,⟨(R u48 Z2351 48),Z7013,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,(R (R Z7641 u21 21) u85 85),(R u65 Z233 65)⟩,⟨Z1180,Z4410,Z1180,Z1180⟩,⟨Z1929,(R (R Z6452 u21 21) u85 85),Z1929,Z1929⟩,⟨(R u113 Z2516 113),(R Z7122 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z389,Z3706,Z7716,Z389⟩,⟨Z1371,Z4614,Z1371,Z1371⟩,⟨(R u48 Z2045 48),(R Z6775 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2795,(R (R Z7340 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z601,Z3990,(R Z7828 u119 119),Z601⟩,⟨(R u32 Z1520 32),Z5058,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2226,Z6887,Z2226,Z2226⟩,⟨(R Z3046 u115 115),(R Z7448 u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u112 (R u96 Z3310 96) 112),(R (R Z7575 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨Z991,Z4254,Z991,Z991⟩,⟨Z1796,Z5368,Z1796,Z1796⟩,⟨(R u112 Z2389 112),Z7055,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z281,Z3553,(R (R Z7657 u21 21) u85 85),Z281⟩,⟨(R u32 Z1219 32),Z4458,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1957,(R (R Z6489 u21 21) u85 85),Z1957,Z1957⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7154 u119 119),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨(R u74 Z486 74),Z3763,Z7743,(R u74 Z486 74)⟩,⟨Z1401,Z4668,Z1401,Z1401⟩,⟨Z2084,Z6807,Z2084,Z2084⟩,⟨(R Z2892 u116 116),(R Z7366 u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z643 u9 9),Z4054,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),Z5100,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3100 u116 116),(R (R Z7476 u77 77) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3372,Z7602,(R u1 Z103 1)⟩,⟨(R Z1037 u116 116),Z4302,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1845,Z5744,Z1845,Z1845⟩,⟨(R u112 Z2430 112),(R (R Z7078 u77 77) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z310,Z3615,(R (R (R Z7673 u21 21) u85 85) u116 116),Z310⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4514,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1976,Z6717,Z1976,Z1976⟩,⟨Z2648,(R (R Z7303 u77 77) u119 119),Z2648,Z2648⟩⟩,⟨⟨Z518,Z3854,Z7771,Z518⟩,⟨(R u32 Z1424 32),Z4722,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2166 74),(R (R Z6826 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7399 u21 21) u77 77) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z738,Z4114,Z738,Z738⟩,⟨(R u96 Z1600 96),Z5158,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),Z6966,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3146,(R (R Z7505 u21 21) u85 85),Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z186,Z3434,(R Z7621 u116 116),Z186⟩,⟨Z1139,Z4352,Z1139,Z1139⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6155 u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2472 112),Z7105,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3665,Z7690,(R Z348 u67 67)⟩,⟨Z1329,Z4564,Z1329,Z1329⟩,⟨Z2016,Z6737,Z2016,Z2016⟩,⟨Z2769,Z7323,Z2769,Z2769⟩⟩,⟨⟨Z557,Z3875,(R Z7797 u116 116),Z557⟩,⟨Z1463,Z4910,Z1463,Z1463⟩,⟨Z2193,(R Z6857 u116 116),Z2193,Z2193⟩,⟨Z2998,(R (R (R Z7425 u21 21) u77 77) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4162,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5217,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2315,(R Z6986 u116 116),Z2315,Z2315⟩,⟨Z3184,Z7526,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3258 u119 119),(R Z7557 u119 119),(R u65 Z30 65)⟩,⟨Z936,Z4222,Z936,Z936⟩,⟨(R (R Z1735 u33 33) u50 50),Z5271,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z7020,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z258,Z3493,(R (R Z7645 u21 21) u85 85),Z258⟩,⟨(R (R Z1197 u85 85) u119 119),Z4426,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1936,(R (R Z6467 u21 21) u85 85),Z1936,Z1936⟩,⟨(R u113 Z2520 113),(R Z7131 u116 116),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z398,Z3715,(R Z7722 u116 116),Z398⟩,⟨Z1376,Z4626,Z1376,Z1376⟩,⟨(R u112 Z2058 112),(R Z6782 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z2805 51),Z7345,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z621,Z4006,(R (R Z7837 u116 116) u119 119),Z621⟩,⟨(R u32 Z1531 32),Z5065,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2231,Z6894,Z2231,Z2231⟩,⟨(R Z3051 u115 115),(R Z7454 u77 77),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,Z7579,(R u65 Z67 65)⟩,⟨Z1001,Z4270,Z1001,Z1001⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u48 Z2402 48),Z7061,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z288,Z3560,(R (R (R Z7661 u21 21) u85 85) u116 116),Z288⟩,⟨(R u96 Z1232 96),Z4474,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1962,Z6549,Z1962,Z1962⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7160 u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R u74 Z492 74),Z3816,Z7752,(R u74 Z492 74)⟩,⟨Z1405,Z4682,Z1405,Z1405⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6812 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2928 113),Z7374,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z680,Z4070,Z680,Z680⟩,⟨Z1572,Z5122,Z1572,Z1572⟩,⟨(R u48 Z2253 48),(R (R Z6942 u77 77) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,(R Z7487 u77 77),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z152,Z3392,Z7607,Z152⟩,⟨(R Z1041 u116 116),Z4318,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1853,Z5759,Z1853,Z1853⟩,⟨(R u112 Z2434 112),(R Z7089 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z322,Z3619,(R (R (R Z7677 u21 21) u85 85) u116 116),Z322⟩,⟨Z1284,Z4526,Z1284,Z1284⟩,⟨Z1992,Z6721,Z1992,Z1992⟩,⟨(R (R Z2731 u85 85) u119 119),Z7309,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z530,Z3861,(R Z7778 u119 119),Z530⟩,⟨(R u32 Z1431 32),Z4734,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2171 74),Z6830,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2983,(R Z7410 u77 77),Z2983,Z2983⟩⟩,⟨⟨Z748,Z4126,Z748,Z748⟩,⟨(R u96 Z1604 96),Z5173,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2292,(R (R Z6972 u21 21) u85 85),Z2292,Z2292⟩,⟨Z3154,(R (R Z7509 u21 21) u85 85),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3445,Z7625,(R Z190 u67 67)⟩,⟨(R Z1143 u85 85),Z4366,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6274,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z353,Z3671,Z7697,Z353⟩,⟨(R u74 Z1341 74),Z4574,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2025,Z6743,Z2025,Z2025⟩,⟨Z2776,(R Z7328 u119 119),Z2776,Z2776⟩⟩,⟨⟨(R Z563 u67 67),Z3879,(R Z7805 u116 116),(R Z563 u67 67)⟩,⟨Z1478,Z4924,Z1478,Z1478⟩,⟨Z2205,(R Z6863 u116 116),Z2205,Z2205⟩,⟨Z3006,(R (R (R Z7429 u21 21) u77 77) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4172,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5236,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2332,Z6993,Z2332,Z2332⟩,⟨Z3193,Z7534,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3262 u119 119),(R (R Z7567 u21 21) u85 85),Z35⟩,⟨(R u51 Z954 51),Z4232,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1759,Z5293,Z1759,Z1759⟩,⟨(R u112 Z2375 112),(R Z7026 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z264,Z3512,(R (R Z7649 u21 21) u85 85),Z264⟩,⟨(R u32 Z1203 32),Z4436,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1944,(R (R (R Z6472 u21 21) u85 85) u116 116),Z1944,Z1944⟩,⟨(R u113 Z2555 113),(R Z7139 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z404,Z3733,(R Z7729 u119 119),Z404⟩,⟨Z1385,Z4642,Z1385,Z1385⟩,⟨(R u112 Z2067 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2861,Z7350,Z2861,Z2861⟩⟩,⟨⟨Z628,Z4022,(R Z7851 u119 119),Z628⟩,⟨(R u32 Z1535 32),Z5069,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2235,Z6899,Z2235,Z2235⟩,⟨Z3075,(R Z7460 u77 77),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,Z7585,(R u65 Z71 65)⟩,⟨Z1015,Z4280,Z1015,Z1015⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R u48 Z2406 48),(R Z7068 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z295,Z3566,(R (R Z7665 u21 21) u85 85),Z295⟩,⟨(R u96 Z1241 96),Z4484,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1968,(R Z6606 u116 116),Z1968,Z1968⟩,⟨(R u51 Z2634 51),Z7164,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨(R u74 Z504 74),Z3829,(R Z7757 u116 116),(R u74 Z504 74)⟩,⟨Z1409,Z4692,Z1409,Z1409⟩,⟨Z2134,(R (R Z6818 u21 21) u85 85),Z2134,Z2134⟩,⟨(R u113 Z2936 113),(R Z7383 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z714 74),Z4082,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1576 32),Z5139,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2260 48),Z6951,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,(R Z7495 u116 116),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z161,Z3397,(R Z7612 u116 116),Z161⟩,⟨Z1113,Z4332,Z1113,Z1113⟩,⟨Z1866,Z5951,Z1866,Z1866⟩,⟨(R u48 Z2456 48),Z7096,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z330,Z3637,(R (R Z7681 u21 21) u85 85),Z330⟩,⟨Z1305,Z4538,Z1305,Z1305⟩,⟨Z1998,Z6726,Z1998,Z1998⟩,⟨Z2750,(R Z7314 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R Z534 u9 9),Z3866,(R (R Z7783 u116 116) u119 119),(R Z534 u9 9)⟩,⟨(R u96 Z1445 96),Z4757,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z6839,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2988,(R Z7416 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R Z771 u77 77),Z4142,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1608 96),Z5184,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2304,(R (R (R Z6976 u21 21) u85 85) u116 116),Z2304,Z2304⟩,⟨Z3158,Z7513,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3451,Z7632,(R u1 Z195 1)⟩,⟨Z1147,Z4382,Z1147,Z1147⟩,⟨Z1912,(R Z6315 u77 77),Z1912,Z1912⟩,⟨(R u112 Z2483 112),(R (R Z7113 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z375,Z3679,Z7705,Z375⟩,⟨(R u74 Z1350 74),Z4586,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2029 u119 119),Z6766,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2781,(R (R Z7332 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨(R Z587 u10 10),Z3883,Z7809,(R Z587 u10 10)⟩,⟨(R Z1488 u21 21),Z4940,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2212,(R (R Z6870 u116 116) u119 119),Z2212,Z2212⟩,⟨Z3026,(R (R (R Z7433 u21 21) u77 77) u85 85),Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4186,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1652 96),Z5248,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2343 u77 77),Z7002,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3207,Z7541,Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3232,(R Z7548 u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z907 u17 17) u50 50),Z4206,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5261,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2348,Z7009,Z2348,Z2348⟩⟩,⟨⟨(R u1 Z212 1),Z3458,(R (R (R Z7637 u21 21) u85 85) u116 116),(R u1 Z212 1)⟩,⟨Z1168,Z4398,Z1168,Z1168⟩,⟨Z1923,Z6359,Z1923,Z1923⟩,⟨(R u113 Z2509 113),Z7119,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z382,Z3701,(R Z7712 u116 116),Z382⟩,⟨Z1362,Z4602,Z1362,Z1362⟩,⟨(R u48 Z2039 48),Z6771,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2786,(R (R (R Z7337 u21 21) u85 85) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R u74 Z594 74),Z3978,(R (R Z7819 u116 116) u119 119),(R u74 Z594 74)⟩,⟨(R (R Z1517 u77 77) u85 85),Z4985,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2223,Z6875,Z2223,Z2223⟩,⟨Z3037,(R Z7443 u77 77),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u112 (R u96 Z3300 96) 112),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u1 Z42 1)⟩,⟨(R (R Z988 u67 67) u115 115),Z4246,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R u112 Z2386 112),(R Z7032 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z270,Z3534,(R (R (R Z7654 u21 21) u85 85) u116 116),Z270⟩,⟨(R u32 Z1215 32),Z4450,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1954,(R (R (R Z6480 u21 21) u85 85) u119 119),Z1954,Z1954⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z7148 u119 119),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨(R u65 Z446 65),Z3760,Z7739,(R u65 Z446 65)⟩,⟨Z1396,Z4658,Z1396,Z1396⟩,⟨(R u112 Z2076 112),(R Z6800 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7358 u119 119),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R Z639 u9 9),Z4042,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1556 96),Z5083,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2240,Z6927,Z2240,Z2240⟩,⟨Z3088,(R Z7471 u77 77),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,Z7598,(R u1 Z100 1)⟩,⟨Z1023,Z4294,Z1023,Z1023⟩,⟨Z1840,Z5733,Z1840,Z1840⟩,⟨(R u48 Z2411 48),(R Z7074 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z300,Z3591,(R (R Z7670 u21 21) u85 85),Z300⟩,⟨Z1250,Z4502,Z1250,Z1250⟩,⟨Z1973,(R Z6674 u119 119),Z1973,Z1973⟩,⟨Z2645,(R (R (R Z7295 u21 21) u77 77) u85 85),Z2645,Z2645⟩⟩,⟨⟨(R u74 Z510 74),Z3847,Z7768,(R u74 Z510 74)⟩,⟨(R u32 Z1418 32),Z4710,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2144,(R (R (R Z6823 u21 21) u85 85) u116 116),Z2144,Z2144⟩,⟨Z2959,(R Z7393 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z735,Z4102,Z735,Z735⟩,⟨(R u32 Z1581 32),Z5146,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2275 112),Z6962,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3134,(R (R Z7502 u21 21) u85 85),Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z183,Z3430,(R Z7618 u116 116),Z183⟩,⟨Z1134,Z4344,Z1134,Z1134⟩,⟨Z1871,(R Z6087 u119 119),Z1871,Z1871⟩,⟨(R u48 Z2466 48),(R Z7101 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z342,Z3660,(R (R Z7686 u21 21) u85 85),Z342⟩,⟨Z1316,Z4556,Z1316,Z1316⟩,⟨Z2007,Z6734,Z2007,Z2007⟩,⟨Z2762,(R (R Z7320 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨Z548,Z3872,(R Z7792 u119 119),Z548⟩,⟨(R u96 Z1456 96),Z4854,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,(R Z6850 u116 116),Z2183,Z2183⟩,⟨Z2995,(R Z7422 u77 77),Z2995,Z2995⟩⟩,⟨⟨Z777,Z4154,Z777,Z777⟩,⟨(R u32 Z1633 32),Z5202,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2312,(R (R Z6981 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3180,Z7521,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3249,(R (R Z7553 u116 116) u119 119),(R u65 Z23 65)⟩,⟨Z932,Z4216,Z932,Z932⟩,⟨Z1723,Z5265,Z1723,Z1723⟩,⟨(R u48 Z2352 48),Z7014,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3467,(R (R Z7642 u21 21) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1191,Z4414,Z1191,Z1191⟩,⟨Z1930,(R (R Z6459 u21 21) u85 85),Z1930,Z1930⟩,⟨(R u113 Z2517 113),(R Z7124 u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z391,Z3708,Z7717,Z391⟩,⟨Z1372,Z4616,Z1372,Z1372⟩,⟨(R u48 Z2047 48),Z6776,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2796,(R (R Z7341 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z605 74),Z3994,(R (R Z7833 u116 116) u119 119),(R u74 Z605 74)⟩,⟨(R u32 Z1521 32),Z5062,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2227,Z6888,Z2227,Z2227⟩,⟨(R Z3047 u115 115),(R Z7451 u77 77),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R (R Z7576 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z992,Z4258,Z992,Z992⟩,⟨(R (R Z1814 u67 67) u115 115),Z5459,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2390 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z282,Z3555,(R (R Z7658 u21 21) u85 85),Z282⟩,⟨(R u32 Z1221 32),Z4462,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1958,(R (R Z6491 u21 21) u85 85),Z1958,Z1958⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7156,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨(R u74 Z488 74),Z3764,(R Z7744 u119 119),(R u74 Z488 74)⟩,⟨Z1402,Z4670,Z1402,Z1402⟩,⟨(R (R Z2105 u9 9) u33 33),Z6808,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2921 113),Z7368,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z644 u9 9),Z4058,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1560 96),Z5104,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2247 48),(R Z6935 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,(R (R Z7477 u77 77) u116 116),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,Z7603,(R u1 Z104 1)⟩,⟨(R Z1038 u116 116),Z4306,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1846,Z5745,Z1846,Z1846⟩,⟨(R u112 Z2431 112),Z7082,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z318,Z3616,(R (R (R (R Z7674 u21 21) u85 85) u116 116) u119 119),Z318⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4516,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1977,Z6718,Z1977,Z1977⟩,⟨(R u113 Z2712 113),(R Z7305 u77 77),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z519,Z3858,(R Z7772 u119 119),Z519⟩,⟨(R u32 Z1425 32),Z4726,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,(R (R Z6827 u21 21) u85 85),Z2168,Z2168⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7403 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z739,Z4118,Z739,Z739⟩,⟨(R u96 Z1601 96),Z5160,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),(R Z6967 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3147,(R (R (R Z7506 u21 21) u85 85) u116 116),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z187,Z3436,(R Z7622 u116 116),Z187⟩,⟨Z1140,Z4354,Z1140,Z1140⟩,⟨(R Z1893 u33 33),(R (R Z6247 u21 21) u85 85),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u112 Z2473 112),Z7106,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3666,(R Z7691 u116 116),(R Z349 u67 67)⟩,⟨(R Z1330 u10 10),Z4566,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2018,Z6739,Z2018,Z2018⟩,⟨Z2771,Z7324,Z2771,Z2771⟩⟩,⟨⟨(R Z559 u67 67),Z3876,Z7798,(R Z559 u67 67)⟩,⟨Z1466,Z4916,Z1466,Z1466⟩,⟨Z2202,Z6858,Z2202,Z2202⟩,⟨Z2999,(R (R (R Z7426 u21 21) u77 77) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4164,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5224,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2319,Z6987,Z2319,Z2319⟩,⟨Z3189,(R Z7527 u119 119),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3259 u119 119),(R Z7562 u119 119),(R u65 Z31 65)⟩,⟨Z941,Z4226,Z941,Z941⟩,⟨(R (R Z1736 u33 33) u50 50),Z5272,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),(R Z7022 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z261,Z3495,(R (R (R Z7646 u21 21) u85 85) u116 116),Z261⟩,⟨(R (R Z1198 u85 85) u119 119),Z4430,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1937,(R (R (R Z6469 u21 21) u85 85) u116 116),Z1937,Z1937⟩,⟨(R (R u113 Z2521 113) u115 115),Z7132,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨Z400,Z3716,(R Z7723 u119 119),Z400⟩,⟨Z1380,Z4630,Z1380,Z1380⟩,⟨(R u112 Z2061 112),(R Z6784 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2807,Z7346,Z2807,Z2807⟩⟩,⟨⟨Z622,Z4010,(R (R Z7838 u116 116) u119 119),Z622⟩,⟨(R u32 Z1532 32),Z5066,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2232,(R Z6895 u116 116),Z2232,Z2232⟩,⟨Z3052,(R (R Z7455 u77 77) u116 116),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,Z7581,(R u65 Z68 65)⟩,⟨Z1005,Z4274,Z1005,Z1005⟩,⟨Z1819,Z5592,Z1819,Z1819⟩,⟨(R u48 Z2403 48),(R Z7062 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z289,Z3561,(R (R Z7662 u21 21) u85 85),Z289⟩,⟨(R u96 Z1235 96),Z4476,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1963,Z6566,Z1963,Z1963⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7161 u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u74 Z497 74),Z3823,Z7753,(R u74 Z497 74)⟩,⟨Z1406,Z4686,Z1406,Z1406⟩,⟨Z2110,(R Z6814 u119 119),Z2110,Z2110⟩,⟨(R u113 Z2930 113),(R Z7377 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z694 u10 10),Z4074,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1573 32),Z5127,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2254 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3108,(R (R Z7489 u21 21) u85 85),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z158,Z3393,(R Z7608 u119 119),Z158⟩,⟨Z1095,Z4322,Z1095,Z1095⟩,⟨Z1857,Z5797,Z1857,Z1857⟩,⟨(R u112 Z2435 112),Z7090,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z323,Z3620,(R (R (R Z7678 u21 21) u85 85) u119 119),Z323⟩,⟨Z1301,Z4530,Z1301,Z1301⟩,⟨Z1993,Z6722,Z1993,Z1993⟩,⟨Z2734,Z7311,Z2734,Z2734⟩⟩,⟨⟨Z531,Z3862,Z7780,Z531⟩,⟨(R u32 Z1432 32),Z4737,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2172 74),(R Z6833 u116 116),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2984,(R (R (R Z7411 u21 21) u77 77) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z749,Z4130,Z749,Z749⟩,⟨(R u96 Z1605 96),Z5176,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,(R (R Z6973 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3155,(R (R Z7510 u21 21) u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3446,(R Z7627 u119 119),(R Z191 u67 67)⟩,⟨(R Z1144 u85 85),Z4370,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1899,(R Z6278 u119 119),Z1899,Z1899⟩,⟨(R u112 Z2478 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z354,Z3674,(R Z7699 u116 116),Z354⟩,⟨(R u74 Z1343 74),Z4578,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2026 u119 119),(R Z6744 u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2777,Z7329,Z2777,Z2777⟩⟩,⟨⟨(R Z564 u67 67),Z3880,(R Z7806 u116 116),(R Z564 u67 67)⟩,⟨Z1479,Z4926,Z1479,Z1479⟩,⟨Z2207,Z6864,Z2207,Z2207⟩,⟨Z3009,(R (R (R (R Z7430 u21 21) u77 77) u85 85) u119 119),Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4174,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5241,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2333,(R Z6995 u116 116),Z2333,Z2333⟩,⟨Z3201,(R Z7535 u119 119),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u48 (R u32 Z3274 32) 48),(R (R Z7568 u21 21) u85 85),(R u1 Z36 1)⟩,⟨(R u51 Z956 51),Z4234,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1760,Z5298,Z1760,Z1760⟩,⟨(R u112 Z2376 112),(R Z7027 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z265,Z3515,(R (R Z7650 u21 21) u85 85),Z265⟩,⟨(R u32 Z1206 32),Z4438,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1948,(R (R Z6474 u21 21) u85 85),Z1948,Z1948⟩,⟨(R u113 Z2556 113),(R Z7141 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z405,Z3735,Z7730,Z405⟩,⟨Z1388,Z4646,Z1388,Z1388⟩,⟨(R u112 Z2070 112),Z6795,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2864,Z7351,Z2864,Z2864⟩⟩,⟨⟨Z632,Z4026,Z632,Z632⟩,⟨(R u96 Z1546 96),Z5070,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2236,Z6919,Z2236,Z2236⟩,⟨Z3077,(R (R Z7464 u77 77) u119 119),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,Z7590,(R u1 Z89 1)⟩,⟨Z1016,Z4282,Z1016,Z1016⟩,⟨Z1826,Z5712,Z1826,Z1826⟩,⟨(R u48 Z2407 48),(R Z7069 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z296,Z3569,(R (R Z7666 u21 21) u85 85),Z296⟩,⟨(R u96 Z1242 96),Z4486,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1969,(R Z6613 u119 119),Z1969,Z1969⟩,⟨(R u51 Z2635 51),Z7166,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨(R u74 Z506 74),Z3830,(R Z7758 u116 116),(R u74 Z506 74)⟩,⟨Z1410,Z4694,Z1410,Z1410⟩,⟨Z2135,(R (R Z6819 u21 21) u85 85),Z2135,Z2135⟩,⟨(R u113 Z2937 113),(R (R Z7384 u116 116) u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z715 74),Z4086,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1577 32),Z5141,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2261 48),Z6954,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7497 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z163,Z3399,Z7613,Z163⟩,⟨Z1114,Z4334,Z1114,Z1114⟩,⟨(R Z1867 u116 116),Z5955,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u48 Z2457 48),Z7097,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z334,Z3639,(R (R (R Z7682 u21 21) u85 85) u119 119),Z334⟩,⟨Z1306,Z4542,Z1306,Z1306⟩,⟨Z1999,(R Z6727 u119 119),Z1999,Z1999⟩,⟨Z2754,(R Z7316 u119 119),Z2754,Z2754⟩⟩,⟨⟨(R Z536 u9 9),Z3868,(R Z7784 u116 116),(R Z536 u9 9)⟩,⟨(R u96 Z1446 96),Z4763,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,Z6840,Z2179,Z2179⟩,⟨Z2989,(R (R Z7417 u77 77) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R Z772 u77 77),Z4146,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1628 32),Z5185,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2305,(R (R Z6977 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3163,Z7514,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3452,(R (R Z7633 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1148,Z4384,Z1148,Z1148⟩,⟨Z1918,(R (R Z6326 u77 77) u116 116),Z1918,Z1918⟩,⟨(R u112 Z2485 112),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z377,Z3680,(R Z7706 u116 116),Z377⟩,⟨(R u74 Z1352 74),Z4590,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2030,(R (R Z6767 u21 21) u85 85),Z2030,Z2030⟩,⟨Z2782,(R (R Z7333 u21 21) u85 85),Z2782,Z2782⟩⟩,⟨⟨(R Z588 u10 10),Z3884,(R Z7812 u119 119),(R Z588 u10 10)⟩,⟨Z1489,Z4945,Z1489,Z1489⟩,⟨Z2214,(R Z6871 u116 116),Z2214,Z2214⟩,⟨Z3029,(R Z7435 u77 77),Z3029,Z3029⟩⟩,⟨⟨Z883,Z4190,Z883,Z883⟩,⟨(R u96 Z1653 96),Z5253,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2344 u77 77),(R Z7003 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3208,(R Z7542 u119 119),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3234,Z7550,(R u65 Z20 65)⟩,⟨(R (R Z908 u17 17) u50 50),Z4210,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2349 48),(R Z7010 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3460,(R (R Z7638 u21 21) u85 85),(R u65 Z221 65)⟩,⟨(R Z1172 u21 21),Z4402,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1924,(R (R Z6450 u21 21) u85 85),Z1924,Z1924⟩,⟨(R u113 Z2510 113),Z7120,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z383,Z3703,Z7713,Z383⟩,⟨Z1363,Z4606,Z1363,Z1363⟩,⟨(R u48 Z2041 48),Z6772,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u51 Z2792 51),(R (R Z7338 u21 21) u85 85),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u74 Z595 74),Z3982,(R Z7821 u116 116),(R u74 Z595 74)⟩,⟨(R (R Z1518 u77 77) u85 85),Z4996,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2224,Z6877,Z2224,Z2224⟩,⟨Z3038,(R Z7445 u77 77),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u112 (R u96 Z3306 96) 112),(R (R Z7573 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z989,Z4248,Z989,Z989⟩,⟨Z1770,Z5309,Z1770,Z1770⟩,⟨(R u112 Z2387 112),Z7035,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z272,Z3536,(R (R Z7655 u21 21) u85 85),Z272⟩,⟨(R u32 Z1216 32),Z4452,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1955,(R (R Z6482 u21 21) u85 85),Z1955,Z1955⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7152 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨(R u65 Z447 65),Z3761,Z7741,(R u65 Z447 65)⟩,⟨Z1397,Z4662,Z1397,Z1397⟩,⟨Z2079,(R Z6802 u119 119),Z2079,Z2079⟩,⟨(R (R Z2888 u116 116) u119 119),Z7360,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨(R Z640 u9 9),Z4046,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1557 96),Z5091,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2241,Z6930,Z2241,Z2241⟩,⟨Z3094,(R (R Z7474 u77 77) u116 116),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,(R Z7599 u116 116),(R u1 Z101 1)⟩,⟨Z1029,Z4296,Z1029,Z1029⟩,⟨Z1843,Z5738,Z1843,Z1843⟩,⟨(R u112 Z2428 112),(R Z7075 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z308,Z3613,(R (R Z7671 u21 21) u85 85),Z308⟩,⟨Z1254,Z4506,Z1254,Z1254⟩,⟨Z1974,Z6686,Z1974,Z1974⟩,⟨Z2646,(R Z7296 u77 77),Z2646,Z2646⟩⟩,⟨⟨(R u74 Z511 74),Z3848,Z7769,(R u74 Z511 74)⟩,⟨(R u32 Z1419 32),Z4714,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u10 10),(R (R Z6824 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2962,Z7395,Z2962,Z2962⟩⟩,⟨⟨Z736,Z4106,Z736,Z736⟩,⟨(R u32 Z1582 32),Z5147,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),Z6964,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3135,(R (R Z7503 u21 21) u85 85),Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z184,Z3432,(R (R Z7619 u116 116) u119 119),Z184⟩,⟨Z1137,Z4346,Z1137,Z1137⟩,⟨Z1873,Z6119,Z1873,Z1873⟩,⟨(R u48 Z2468 48),Z7102,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z346,Z3661,(R (R Z7687 u21 21) u85 85),Z346⟩,⟨Z1322,Z4558,Z1322,Z1322⟩,⟨Z2010,Z6735,Z2010,Z2010⟩,⟨Z2763,Z7321,Z2763,Z2763⟩⟩,⟨⟨Z550,Z3873,(R Z7793 u119 119),Z550⟩,⟨(R u96 Z1457 96),Z4861,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z6851,Z2189,Z2189⟩,⟨Z2996,(R (R (R Z7423 u21 21) u77 77) u85 85),Z2996,Z2996⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4156,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z5203,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2313,Z6983,Z2313,Z2313⟩,⟨Z3181,Z7522,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3250,(R Z7555 u116 116),(R u65 Z28 65)⟩,⟨Z933,Z4218,Z933,Z933⟩,⟨Z1725,Z5266,Z1725,Z1725⟩,⟨(R u48 Z2359 48),Z7017,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z247,Z3488,(R (R Z7643 u21 21) u85 85),Z247⟩,⟨(R Z1195 u85 85),Z4418,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1931,(R (R Z6462 u21 21) u85 85),Z1931,Z1931⟩,⟨(R u113 Z2518 113),Z7129,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z392,Z3710,(R (R Z7719 u116 116) u119 119),Z392⟩,⟨Z1374,Z4618,Z1374,Z1374⟩,⟨(R u48 Z2048 48),Z6777,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2797,(R (R Z7342 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z606 74),Z3998,(R Z7834 u116 116),(R u74 Z606 74)⟩,⟨(R u32 Z1522 32),Z5063,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2229,(R (R Z6889 u21 21) u85 85),Z2229,Z2229⟩,⟨(R Z3049 u115 115),(R Z7452 u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R (R Z7577 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z993,Z4262,Z993,Z993⟩,⟨(R (R Z1815 u67 67) u115 115),Z5464,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2399,Z7059,Z2399,Z2399⟩⟩,⟨⟨Z286,Z3557,(R (R Z7659 u21 21) u85 85),Z286⟩,⟨Z1224,Z4466,Z1224,Z1224⟩,⟨Z1959,Z6533,Z1959,Z1959⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7158 u116 116),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨(R u74 Z489 74),Z3810,Z7747,(R u74 Z489 74)⟩,⟨Z1403,Z4674,Z1403,Z1403⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6809,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),(R Z7371 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z671,Z4062,Z671,Z671⟩,⟨(R u96 Z1561 96),Z5110,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2248 48),(R Z6936 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3103 u116 116),(R (R Z7483 u77 77) u119 119),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩⟩,⟨⟨⟨Z141,Z3384,Z7605,Z141⟩,⟨(R Z1039 u116 116),Z4310,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1848,Z5746,Z1848,Z1848⟩,⟨(R u112 Z2432 112),(R (R Z7083 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z320,Z3617,(R (R (R Z7675 u21 21) u85 85) u116 116),Z320⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4518,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1989,(R (R Z6719 u21 21) u85 85),Z1989,Z1989⟩,⟨(R u113 Z2713 113),Z7307,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z522,Z3859,Z7775,Z522⟩,⟨(R u32 Z1426 32),Z4730,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2169 74),(R (R Z6828 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2973,(R Z7404 u77 77),Z2973,Z2973⟩⟩,⟨⟨Z740,Z4122,Z740,Z740⟩,⟨(R u96 Z1602 96),Z5163,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),Z6969,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3152,(R (R Z7507 u21 21) u85 85),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3437,(R Z7623 u119 119),(R Z188 u67 67)⟩,⟨Z1141,Z4358,Z1141,Z1141⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6270 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2474 112),(R (R Z7107 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3668,Z7692,(R Z351 u67 67)⟩,⟨(R Z1333 u10 10),Z4568,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2021,Z6741,Z2021,Z2021⟩,⟨Z2774,Z7325,Z2774,Z2774⟩⟩,⟨⟨(R Z560 u67 67),Z3877,(R Z7803 u116 116),(R Z560 u67 67)⟩,⟨Z1472,Z4921,Z1472,Z1472⟩,⟨Z2203,(R Z6859 u119 119),Z2203,Z2203⟩,⟨(R u51 Z3004 51),(R (R (R Z7427 u21 21) u77 77) u85 85),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4166,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5230,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2327,(R Z6988 u119 119),Z2327,Z2327⟩,⟨Z3190,Z7531,Z3190,Z3190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3260,(R Z7563 u119 119),(R u65 Z32 65)⟩,⟨Z944,Z4228,Z944,Z944⟩,⟨(R (R Z1737 u33 33) u50 50),Z5280,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R (R Z7023 u116 116) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z262,Z3496,(R (R Z7647 u21 21) u85 85),Z262⟩,⟨(R (R Z1200 u85 85) u119 119),Z4432,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1941,(R (R (R Z6470 u21 21) u85 85) u116 116),Z1941,Z1941⟩,⟨(R u113 Z2553 113),(R Z7133 u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z401,Z3718,(R Z7727 u119 119),Z401⟩,⟨Z1381,Z4634,Z1381,Z1381⟩,⟨(R u112 Z2064 112),(R (R Z6787 u77 77) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,(R Z7347 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z626,Z4014,(R Z7840 u116 116),Z626⟩,⟨(R u32 Z1533 32),Z5067,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2233,Z6896,Z2233,Z2233⟩,⟨Z3054,(R (R Z7457 u77 77) u119 119),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3325,(R Z7582 u116 116),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1013,Z4276,Z1013,Z1013⟩,⟨Z1820,Z5603,Z1820,Z1820⟩,⟨(R u48 Z2404 48),(R Z7064 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z293,Z3563,(R (R (R Z7663 u21 21) u85 85) u119 119),Z293⟩,⟨(R u96 Z1236 96),Z4478,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1966,(R Z6585 u119 119),Z1966,Z1966⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7162 u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u74 Z498 74),Z3826,(R Z7754 u116 116),(R u74 Z498 74)⟩,⟨Z1407,Z4688,Z1407,Z1407⟩,⟨Z2131,Z6815,Z2131,Z2131⟩,⟨(R u113 Z2933 113),(R Z7379 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z695,Z4078,Z695,Z695⟩,⟨(R u32 Z1574 32),Z5133,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2255 48),Z6949,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3109,Z7490,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z159,Z3394,Z7610,Z159⟩,⟨Z1107,Z4326,Z1107,Z1107⟩,⟨Z1859,Z5800,Z1859,Z1859⟩,⟨(R u112 Z2436 112),(R Z7091 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z326,Z3632,(R (R Z7679 u21 21) u85 85),Z326⟩,⟨Z1302,Z4534,Z1302,Z1302⟩,⟨Z1996,Z6724,Z1996,Z1996⟩,⟨Z2748,Z7312,Z2748,Z2748⟩⟩,⟨⟨Z532,Z3863,Z7781,Z532⟩,⟨(R u96 Z1440 96),Z4743,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,(R Z6835 u119 119),Z2176,Z2176⟩,⟨Z2985,(R Z7412 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z767,Z4134,Z767,Z767⟩,⟨(R u96 Z1606 96),Z5178,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2301,(R (R Z6974 u21 21) u85 85),Z2301,Z2301⟩,⟨Z3156,(R (R Z7511 u21 21) u85 85),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3447,(R Z7628 u119 119),(R Z192 u67 67)⟩,⟨(R Z1145 u85 85),Z4374,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1901,Z6287,Z1901,Z1901⟩,⟨(R u112 Z2480 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z372,Z3675,(R Z7701 u119 119),Z372⟩,⟨(R u74 Z1347 74),Z4582,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2027 u119 119),(R Z6764 u77 77),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2778,Z7330,Z2778,Z2778⟩⟩,⟨⟨Z565,Z3881,(R Z7807 u116 116),Z565⟩,⟨Z1482,Z4929,Z1482,Z1482⟩,⟨Z2209,(R Z6865 u119 119),Z2209,Z2209⟩,⟨Z3018,(R (R (R Z7431 u21 21) u77 77) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4178,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1649 96),Z5242,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2335,Z6996,Z2335,Z2335⟩,⟨Z3202,Z7539,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u48 (R u32 Z3280 32) 48),(R (R Z7569 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z967,Z4236,Z967,Z967⟩,⟨Z1761,Z5303,Z1761,Z1761⟩,⟨(R u112 Z2377 112),Z7028,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z267,Z3528,(R (R Z7651 u21 21) u85 85),Z267⟩,⟨(R u32 Z1209 32),Z4442,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1950,(R (R (R Z6477 u21 21) u85 85) u119 119),Z1950,Z1950⟩,⟨(R u113 Z2557 113),Z7143,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3756,(R Z7735 u116 116),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1390,Z4650,Z1390,Z1390⟩,⟨(R u112 Z2071 112),Z6796,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,Z7353,Z2865,Z2865⟩⟩,⟨⟨Z633,Z4030,Z633,Z633⟩,⟨(R u96 Z1547 96),Z5071,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2237,(R (R Z6920 u21 21) u85 85),Z2237,Z2237⟩,⟨Z3078,(R Z7465 u77 77),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3333,(R Z7591 u116 116),(R u1 Z90 1)⟩,⟨Z1017,Z4286,Z1017,Z1017⟩,⟨Z1828,Z5720,Z1828,Z1828⟩,⟨(R u48 Z2408 48),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z297,Z3572,(R (R (R Z7667 u21 21) u85 85) u116 116),Z297⟩,⟨(R u96 Z1244 96),Z4490,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1970,Z6645,Z1970,Z1970⟩,⟨(R u51 Z2636 51),(R Z7167 u119 119),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨(R u74 Z507 74),Z3831,Z7762,(R u74 Z507 74)⟩,⟨Z1412,Z4698,Z1412,Z1412⟩,⟨Z2136,(R (R Z6820 u21 21) u85 85),Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R Z7385 u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z716 74),Z4090,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1578 32),Z5143,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),(R Z6955 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7498,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z164,Z3424,(R Z7614 u119 119),Z164⟩,⟨(R Z1119 u21 21),Z4336,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1868 u116 116),Z5979,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2458 48),Z7098,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z335,Z3641,(R (R (R Z7683 u21 21) u85 85) u119 119),Z335⟩,⟨Z1307,Z4546,Z1307,Z1307⟩,⟨Z2001,Z6729,Z2001,Z2001⟩,⟨(R (R Z2756 u50 50) u53 53),Z7317,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z538 u9 9),Z3869,(R Z7786 u116 116),(R Z538 u9 9)⟩,⟨(R u96 Z1450 96),Z4768,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2180 74),Z6841,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2991,(R (R Z7419 u77 77) u119 119),Z2991,Z2991⟩⟩,⟨⟨(R Z773 u77 77),Z4148,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1629 32),Z5186,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2307,(R (R (R Z6978 u21 21) u85 85) u119 119),Z2307,Z2307⟩,⟨Z3164,Z7515,Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3454,(R (R Z7634 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z1155,Z4386,Z1155,Z1155⟩,⟨Z1919,(R (R Z6334 u77 77) u119 119),Z1919,Z1919⟩,⟨(R u112 Z2487 112),(R (R Z7115 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z378,Z3684,Z7707,Z378⟩,⟨(R u74 Z1353 74),Z4594,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2032 48),Z6768,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2783,(R (R Z7334 u21 21) u85 85),Z2783,Z2783⟩⟩,⟨⟨Z590,Z3885,(R Z7813 u119 119),Z590⟩,⟨(R (R Z1513 u77 77) u85 85),Z4946,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2217,(R Z6872 u116 116),Z2217,Z2217⟩,⟨Z3031,(R (R Z7438 u77 77) u116 116),Z3031,Z3031⟩⟩,⟨⟨Z894,Z4194,Z894,Z894⟩,⟨(R u96 Z1655 96),Z5258,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2345 u77 77),Z7004,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3210,Z7545,Z3210,Z3210⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41476 ok41476)
