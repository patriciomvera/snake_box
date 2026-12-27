import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s34145 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 6862963493724590800912) (lf 22541666230281) (lf 22541666230281)) (node (lf 133053122248883) (lf 141297176592404) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448523) (lf 1062926485121318924) (lf 14027448523) (lf 14027448523)) (node (lf 139104396091565) (lf 882790193923670042) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447000599) (lf 7527046286976412385308) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 111061479538726) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 81366410756110) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672215) (lf 9002893903664964468772) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 999903581619609754) (lf 8043735266125826129950) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 16980091037) (lf 16375881844) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 16375513102) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889919) (lf 9002812842170206535722) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 90673421238059478307651596) (lf 10804707336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 882798990016725000) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827033) (lf 134150351650836) (lf 1827033) (lf 1827033)) (node (lf 3490125) (lf 9002956971651933814852) (lf 3490125) (lf 3490125)))) (node (node (node (lf 95118293082253) (lf 7822338300747308433424) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973740197) (lf 10804838422) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448465) (lf 1062926485121449996) (lf 14027448465) (lf 14027448465)) (node (lf 16175177937) (lf 9224173762259030786074) (lf 16175177937) (lf 16175177937))) (node (node (lf 118759605141657) (lf 8043618171436002656284) (lf 118759605141657) (lf 118759605141657)) (node (lf 67624193450027) (lf 945849391041364010) (lf 67624193450027) (lf 67624193450027)) (node (lf 14967038163) (lf 945840589646282766) (lf 14967038163) (lf 14967038163)) (node (lf 16712130745) (lf 9224471005331995918372) (lf 16712130745) (lf 16712130745))) (node (node (lf 3489988645) (lf 7822230230848925761582) (lf 3489988645) (lf 3489988645)) (node (lf 12819226783) (lf 909804095508938760) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 7231862348601457147924) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 9002956957358282653738) (lf 3514795) (lf 3514795))) (node (node (lf 130304812884109) (lf 725160913262510092) (lf 130304812884109) (lf 130304812884109)) (node (lf 6040436811) (lf 13153894408) (lf 6040436811) (lf 6040436811)) (node (lf 1990891) (lf 129749620146198) (lf 1990891) (lf 1990891)) (node (lf 3359079) (lf 9224317903835385970762) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9346855575561) (lf 6862963498122637312024) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 765700457674129434) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1089990970954121427) (lf 8707664920497642422284) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727329169461) (lf 9003074042152501477402) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 981886983952629915) (lf 9297915704756752678942) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911211163) (lf 1098976176418750514) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 945849385739436046) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163867) (lf 1107983372787269670) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 22542605918217) (lf 9371846809433940754486) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105535) (lf 882786895388639240) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 7748398204264028389396) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 107764085456946) (lf 3490077) (lf 3490077))) (node (node (lf 104465417232554) (lf 1062926485121409036) (lf 104465417232554) (lf 104465417232554)) (node (lf 44535388872717) (lf 1108015258624950280) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081577) (lf 1062957271447273494) (lf 16712081577) (lf 16712081577)) (node (lf 3391869) (lf 135254024044626) (lf 3391869) (lf 3391869)))) (node (node (node (lf 46732801187861) (lf 6715326497336932417564) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465954169010) (lf 90170758316068) (lf 104465954169010) (lf 104465954169010)) (node (lf 102762974726248130400632852) (lf 9224281840953506480140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618513108) (lf 1125990074983694372) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8117414157133615939732) (lf 9371765731446508404766) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107771) (lf 1157540566511796298) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195859) (lf 1107993268392067086) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727329366109) (lf 1108000964973576230) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 128654538801323) (lf 9150566947541339553850) (lf 128654538801323) (lf 128654538801323)) (node (lf 5637734469) (lf 945840589646282760) (lf 5637734469) (lf 5637734469)) (node (lf 14967038159) (lf 107762072190996) (lf 14967038159) (lf 14967038159)) (node (lf 3391803) (lf 9003074055346641010738) (lf 3391803) (lf 3391803))) (node (node (lf 11879686289) (lf 111061479538702) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323533) (lf 1107962482066046988) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 15838576662) (lf 1941613) (lf 1941613)) (lf 8043465042451602014224)))) (node (node (node (node (lf 21991843299337) (lf 7379481334988652527632) (lf 21991843299337) (lf 21991843299337)) (node (lf 31339638579237) (lf 882794047583322132) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465225) (lf 8707556834106585333772) (lf 5436465225) (lf 5436465225)) (node (lf 130307497500845) (lf 10335076378) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47282624069655) (lf 6862972507520915324956) (lf 47282624069655) (lf 47282624069655)) (node (lf 12416524441) (lf 1318950) (lf 12416524441) (lf 12416524441)) (node (lf 9003002017000365523092) (lf 945837291111350286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310192311) (lf 9224281854147646013476) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270367) (lf 9298140884738121613342) (lf 270367) (lf 270367)) (node (lf 4228341791) (lf 16509837430) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356763) (lf 1126034055449444366) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105473) (lf 107763548586026) (lf 2105473) (lf 2105473))) (node (node (lf 130304007577771) (lf 97867339808776) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101460473106039078920) (lf 11408850952) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810649) (lf 9224470996535902896148) (lf 1810649) (lf 1810649)) (node (lf 3391829) (lf 9003074065242245660740) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112160656195725) (lf 7526974227183351070744) (lf 112160656195725) (lf 112160656195725)) (node (lf 103915996995733) (lf 107762944606230) (lf 103915996995733) (lf 103915996995733)) (node (lf 16174948553) (lf 1125976880844161036) (lf 16174948553) (lf 16174948553)) (node (lf 16846332147) (lf 107762474844186) (lf 16846332147) (lf 16846332147))) (node (node (lf 50029859676187) (lf 9371783744745506291740) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924949019) (lf 1098971778372239402) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 11006148622) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 945849385739436070) (lf 2056315) (lf 2056315))) (node (node (lf 98967590600869) (lf 9297978763947629002798) (lf 98967590600869) (lf 98967590600869)) (node (lf 516153) (lf 1107962482066030600) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 9002749779680795328532) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 9003074050948594499626) (lf 3440913) (lf 3440913))) (node (node (lf 8707709976289488486540) (lf 1157515273583230988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053962173398221003) (lf 945866977925742600) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1876165) (lf 137447141064726) (lf 1876165) (lf 1876165)) (node (lf 3441009) (lf 9224434997425697816650) (lf 3441009) (lf 3441009)))) (node (node (node (lf 82209907429036952849072136) (lf 7822203197156533583896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 945840589646340122) (lf 1499191) (lf 1499191)) (node (lf 133055538446547) (lf 9224173754562449391628) (lf 133055538446547) (lf 133055538446547)) (node (lf 68177573347380) (lf 137449289236506) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 15944730714125) (lf 6715398556030482104350) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260109995) (lf 909834887673495620) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 1107978974740693006) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 13153894438) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12416524453) (lf 9371873831031705026614) (lf 12416524453) (lf 12416524453)) (node (lf 2105533) (lf 1098959680723648520) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 9224137730163476873236) (lf 6376087631) (lf 6376087631)) (node (lf 3506473) (lf 7748542335944778924082) (lf 3506473) (lf 3506473))) (node (node (lf 3288719401) (lf 1157559254048997388) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939109294114897932) (lf 16778215432) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136355549839528) (lf 1126007667169984534) (lf 136355549839528) (lf 136355549839528)) (node (lf 3506557) (lf 9224480037820018114642) (lf 3506557) (lf 3506557)))) (node (node (node (lf 46182978256917) (lf 7600770212876601507868) (lf 46182978256917) (lf 46182978256917)) (node (lf 135252682399922) (lf 882795697723179044) (lf 135252682399922) (lf 135252682399922)) (node (lf 121510330785989) (lf 9076743917160580661260) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298262528114529304756) (lf 7748398213060121411620) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 17044242358287) (lf 7896044219945569435678) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094009373) (lf 1107996569813041226) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 1098989367538040846) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 1108015258624950310) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 26941055131685) (lf 9371909873022863589454) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377247941) (lf 909817289648668680) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 8707773011286746021908) (lf 14966972575) (lf 14966972575)) (node (lf 3473729) (lf 137450899849266) (lf 3473729) (lf 3473729))) (node (node (lf 16174686353) (lf 1318926) (lf 16174686353) (lf 16174686353)) (node (lf 130306960629901) (lf 6272559594774731063308) (lf 130306960629901) (lf 130306960629901)) (node (lf 68177238007884) (lf 16375513110) (lf 68177238007884) (lf 68177238007884)) (lf 6862891436130552741904)))) (node (node (node (node (lf 1155085) (lf 7896026197850478526480) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 1062938032678469652) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965261) (lf 7748371178268217606156) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 7231889373497756303386) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 31337759301653) (lf 6862999529118679597084) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064487979) (lf 135250735710246) (lf 33539064487979) (lf 33539064487979)) (node (lf 65427317907539) (lf 90162369576974) (lf 65427317907539) (lf 65427317907539)) (node (lf 1144050661371592886) (lf 9076743930354720194596) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319071) (lf 7822230227550390878248) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 16778272890) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 909808493555531796) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 7748542331546732412970) (lf 1056881) (lf 1056881))) (node (node (lf 103915460059277) (lf 141303082745864) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712329) (lf 909824986230177800) (lf 1712329) (lf 1712329)) (node (lf 1777873) (lf 765702099425329174) (lf 1777873) (lf 1777873)) (node (lf 3391835) (lf 137452107808836) (lf 3391835) (lf 3391835)))) (node (node (node (lf 25840603766799) (lf 6641539518842936737816) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 1318934) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 7748398199865981878284) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 8707773014585280905242) (lf 16577880275) (lf 16577880275))) (node (node (lf 49480036745243) (lf 8043735265026314502172) (lf 49480036745243) (lf 49480036745243)) (node (lf 103916399648939) (lf 1125993376136511530) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 115454224154638) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 1107978974740693030) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125356406571173) (lf 9372062977818008420398) (lf 125356406571173) (lf 125356406571173)) (node (lf 466993) (lf 115454223958024) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 909808493555662868) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 135251339690026) (lf 3408153) (lf 3408153))) (node (node (lf 26941189349391) (lf 882794047046451212) (lf 26941189349391) (lf 26941189349391)) (node (lf 128657491869899) (lf 1107996566926999560) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906676901) (lf 11408850966) (lf 15906676901) (lf 15906676901)) (node (lf 3539313) (lf 9076897073632771997770) (lf 3539313) (lf 3539313)))) (node (node (node (lf 114359947894924) (lf 8043618169236979400728) (lf 114359947894924) (lf 114359947894924)) (node (lf 34638307680279) (lf 1062934181702803482) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327135158341) (lf 107761535320076) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576181) (lf 765702099425345572) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 51129237069837) (lf 7822230222052832739358) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029098) (lf 13153894433) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9150562459341049888920) (lf 1062947375842476046) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034555501134010) (lf 945866977925742630) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 31888924573739) (lf 9372026953419035902006) (lf 31888924573739) (lf 31888924573739)) (node (lf 1450145) (lf 111055640641544) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 8707664924895688933396) (lf 8523604055) (lf 8523604055)) (node (lf 3506477) (lf 9076707909254282559538) (lf 3506477) (lf 3506477))) (node (node (lf 3288670225) (lf 88520618311694) (lf 3288670225) (lf 3288670225)) (node (lf 121509793849541) (lf 693631310173945868) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664285675688) (lf 1098989367538040854) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3506559) (lf 9076897092324469669996) (lf 3506559) (lf 3506559)))) (node (node (node (lf 117110136348821) (lf 8855148809891132719132) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 11007172644) (lf 3825639449) (lf 3825639449)) (node (lf 117112149942421) (lf 9076861010750892507148) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511255) (lf 7748434241857140441124) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52228882915343) (lf 9297996769550045495326) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107373) (lf 1098993768604794962) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 14093533198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131196) (lf 16778215462) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 24741897609229) (lf 88520619204628) (lf 24741897609229) (lf 24741897609229)) (node (lf 125358554284229) (lf 97859890626568) (lf 125358554284229) (lf 125358554284229)) (node (lf 778321) (lf 9224281845351552991252) (lf 778321) (lf 778321)) (node (lf 3375433) (lf 7748542345840383574084) (lf 3375433) (lf 3375433))) (node (node (lf 3892740147) (lf 141303619682318) (lf 3892740147) (lf 3892740147)) (node (lf 8707854109071898132620) (lf 8707529812508821061644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 1126034055449444374) (lf 132507057873101) (lf 132507057873101)) (lf 6346391609265000529936)))) (node (node (node (node (lf 42334217805837) (lf 9371765723749927010320) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299813) (lf 1107974028952256532) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965201) (lf 765688905285812236) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 7231925402294775332890) (lf 1974385) (lf 1974385))) (node (node (lf 119309428007061) (lf 9371765730346996776988) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576115755) (lf 882798996258062378) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856315822102) (lf 180238) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 13872528070710259286072) (lf 134151425392676) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1351717) (lf 9371765739143089799212) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 666609712007053320) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 693635709025861652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 9076707904856236048426) (lf 2105585) (lf 2105585))) (node (node (lf 130304007577741) (lf 134151224066056) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1107983372787269640) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 93461307244566) (lf 1712289) (lf 1712289)) (node (lf 3473761) (lf 8707809069770579001418) (lf 3473761) (lf 3473761)))) (node (node (node (lf 25290780835855) (lf 7895918115857467949080) (lf 25290780835855) (lf 25290780835855)) (node (lf 134702859460773) (lf 135250735710230) (lf 134702859460773) (lf 134702859460773)) (node (lf 6040485971) (lf 9224137725765430362124) (lf 6040485971) (lf 6040485971)) (node (lf 16309182643) (lf 9002956948562189631514) (lf 16309182643) (lf 16309182643))) (node (node (lf 120409073885339) (lf 9298140883638609985564) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001394393243) (lf 909824992068845618) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 137447141064718) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140467) (lf 945853783786012710) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 3691372583) (lf 8043618184630142189620) (lf 3691372583) (lf 3691372583)) (node (lf 1564861) (lf 738671705165299720) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 1098959680723795988) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 9224480015829785559082) (lf 3522841) (lf 3522841))) (node (node (lf 11142112670088899641358) (lf 945832893064945676) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928551710789) (lf 1098993765584617480) (lf 59928551710789) (lf 59928551710789)) (node (lf 974887) (lf 945853783786012694) (lf 974887) (lf 974887)) (node (lf 3473785) (lf 9003074072938827055186) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1220629) (lf 6198817663272125448220) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 1157559254988521498) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 8707773006888699510796) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641074869) (lf 1062939679260983332) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86322065875085) (lf 7600878300367170224158) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 1098986069875916868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398278171) (lf 945863679390810126) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372076526007534436538) (lf 1126010965704917030) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 102816082665643) (lf 8043699252721969889338) (lf 102816082665643) (lf 102816082665643)) (node (lf 1613893) (lf 135247849242632) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 9224173758960495902740) (lf 14967070935) (lf 14967070935)) (node (lf 3424565) (lf 9002956961756329164850) (lf 3424565) (lf 3424565))) (node (node (lf 11879702697) (lf 10804838414) (lf 11879702697) (lf 11879702697)) (node (lf 121509793849485) (lf 945832893064790028) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 14093533206) (lf 16846250187) (lf 16846250187)) (node (lf 6346364587667236257808) (lf 137455329034356) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 116560313417877) (lf 6641584557038233780252) (lf 116560313417877) (lf 116560313417877)) (node (lf 8120639513) (lf 93469293232166) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771093) (lf 137448349712396) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 7453367401470543560740) (lf 7986667575) (lf 7986667575))) (node (node (lf 86441664369572614550765582) (lf 7822338308443889827870) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685058205) (lf 1126015364221583442) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 15838576654) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634616894) (lf 7231925411090868355114) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 59926403964941) (lf 137449759055994) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761481) (lf 311304) (lf 1761481) (lf 1761481)) (node (lf 729121) (lf 9076743921558627172372) (lf 729121) (lf 729121)) (node (lf 3490121) (lf 9076707919149887209540) (lf 3490121) (lf 3490121))) (node (node (lf 133603213615283) (lf 725164212334313492) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523139599) (lf 9224038646573628030988) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307900154029) (lf 9076536759274302636058) (lf 130307900154029) (lf 130307900154029)) (lf 8043492064049366286352))))) (node (node (node (node (node (lf 40133852274697) (lf 7600833256674315042832) (lf 40133852274697) (lf 40133852274697)) (node (lf 133053390684339) (lf 765700457271476244) (lf 133053390684339) (lf 133053390684339)) (node (lf 14966972619) (lf 9395421196) (lf 14966972619) (lf 14966972619)) (node (lf 132507057627309) (lf 909811792090546202) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 7822194192156302082076) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622761) (lf 115459526115366) (lf 12416622761) (lf 12416622761)) (node (lf 8117540287063797563540) (lf 765693303332175886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204444672183) (lf 7748542328248197529636) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 999903581619609754) (lf 8043744273325080887326) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9298010295745849426076) (lf 17248977012) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245066907) (lf 16509747214) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099733975230) (lf 7453367404769078444074) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 90673421238059478307602444) (lf 88521021014024) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 909820588183601160) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827025) (lf 135249863294996) (lf 1827025) (lf 1827025)) (node (lf 3539277) (lf 9076743947946906239044) (lf 3539277) (lf 3539277)))) (node (node (node (lf 112711552868493) (lf 8043708236831480463376) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740181) (lf 8657354774) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 9395552268) (lf 14027432137) (lf 14027432137)) (node (lf 16175177905) (lf 7453367395972985421850) (lf 16175177905) (lf 16175177905))) (node (node (lf 972878685320454292) (lf 8855274910680699322396) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 67624193450011) (lf 1062942981353209898) (lf 67624193450011) (lf 67624193450011)) (node (lf 16577650899) (lf 10334978062) (lf 16577650899) (lf 16577650899)) (node (lf 16712114393) (lf 801734195516096550) (lf 16712114393) (lf 16712114393))) (node (node (lf 3490021413) (lf 7600878309163263246382) (lf 3490021413) (lf 3490021413)) (node (lf 17114325167) (lf 1062926485121237000) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 7748371182666264117268) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 9076743933653255077930) (lf 3547567) (lf 3547567))) (node (node (lf 6936768500368374268044) (lf 88520081457164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416455883) (lf 1098986069003108360) (lf 120410416455883) (lf 120410416455883)) (node (lf 16242262244) (lf 311318) (lf 16242262244) (lf 16242262244)) (node (lf 3424615) (lf 129755928952906) (lf 3424615) (lf 3424615)))) (node (node (node (lf 44531361882121) (lf 7895981166252251250712) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 801729254693158938) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119861130461395) (lf 97865930522636) (lf 119861130461395) (lf 119861130461395)) (node (lf 68177774944340) (lf 9076861018447473901594) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 119859250954395) (lf 6862963501421172195358) (lf 119859250954395) (lf 119859250954395)) (node (lf 138001528610987) (lf 1157559256599134258) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384921) (lf 1062942977795899406) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163835) (lf 1125997771565187110) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 26940786647049) (lf 9371864823832450269238) (lf 26940786647049) (lf 26940786647049)) (node (lf 1548473) (lf 909808493555515400) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 8707628896098669903892) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 9002893911361545863218) (lf 3490079) (lf 3490079))) (node (node (lf 12752126127) (lf 1062938032141598732) (lf 12752126127) (lf 12752126127)) (node (lf 51132458639373) (lf 1126029657402867720) (lf 51132458639373) (lf 51132458639373)) (node (lf 16174882985) (lf 13153894422) (lf 16174882985) (lf 16174882985)) (node (lf 3416479) (lf 137453047332946) (lf 3416479) (lf 3416479)))) (node (node (node (lf 28589181566997) (lf 6862900449926877265948) (lf 28589181566997) (lf 28589181566997)) (node (lf 1107989974287311026) (lf 90168610832420) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 102762974726248130400518164) (lf 8707809035685718540300) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040563618513076) (lf 6567806592340562624548) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8117414157133615939724) (lf 7379535385880762466334) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094074925) (lf 1062960573539254346) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905947) (lf 1126007667169984526) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672658419804) (lf 1126015363751493670) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 128655344107691) (lf 9298140900131284402234) (lf 128655344107691) (lf 128655344107691)) (node (lf 5637767237) (lf 10334978056) (lf 5637767237) (lf 5637767237)) (node (lf 17114587351) (lf 9076680871163843870740) (lf 17114587351) (lf 17114587351)) (node (lf 3375425) (lf 9076861031641613434930) (lf 3375425) (lf 3375425))) (node (node (lf 16174686381) (lf 115459526115342) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629957) (lf 1125976880843964428) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 1099008059235991574) (lf 68727060930637) (lf 68727060930637)) (lf 9297843639466133225488)))) (node (node (node (node (lf 39584029343753) (lf 7527055287578597376016) (lf 39584029343753) (lf 39584029343753)) (node (lf 64325255864371) (lf 909808493555621908) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965263) (lf 84671790792716) (lf 7583965263) (lf 7583965263)) (node (lf 139104127393965) (lf 1098962979258679322) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47282624118807) (lf 7527055294175667142684) (lf 47282624118807) (lf 47282624118807)) (node (lf 16711622825) (lf 2105382) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834291348) (lf 1062930883167813646) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144050661371822294) (lf 8707809048879858073636) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 270365) (lf 9371927861033094037534) (lf 270365) (lf 270365)) (node (lf 8523341883) (lf 17248993398) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 1126035154961088526) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 9002893906963499352106) (lf 1056895) (lf 1056895))) (node (node (lf 103915460059301) (lf 111061479538696) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399365) (lf 1098971775351734280) (lf 14027399365) (lf 14027399365)) (node (lf 1810641) (lf 9224480003735157653524) (lf 1810641) (lf 1810641)) (node (lf 3424597) (lf 9224434994127162933316) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112161729937549) (lf 7895909108658213191704) (lf 112161729937549) (lf 112161729937549)) (node (lf 99517816152213) (lf 111055640731670) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027399313) (lf 6567806579146423091212) (lf 14027399313) (lf 14027399313)) (node (lf 16443662547) (lf 9002893898167406329882) (lf 16443662547) (lf 16443662547))) (node (node (lf 50031738724379) (lf 8043681221830785957916) (lf 50031738724379) (lf 50031738724379)) (node (lf 67623924883483) (lf 1098971776224755754) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401673) (lf 1098968476816801806) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 1062942977795899430) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1026919682631073957) (lf 8043708253324154880046) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 516145) (lf 93461307047944) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 765693303332323348) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 9076861027243566923818) (lf 3457297) (lf 3457297))) (node (node (lf 8707709974640019669132) (lf 88520081588236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119860593524939) (lf 1062960569982205960) (lf 119860593524939) (lf 119860593524939)) (node (lf 1876133) (lf 882798990016725014) (lf 1876133) (lf 1876133)) (node (lf 3457393) (lf 134153975529546) (lf 3457393) (lf 3457393)))) (node (node (node (lf 82209907429036952849055752) (lf 6715425574329711493144) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339772796967) (lf 945844442769276954) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 7453367388276404027404) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 9076897047244492931098) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 33537051025429) (lf 8043564129339985739806) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001260109979) (lf 945863684692525124) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885001) (lf 882803388063301646) (lf 16711885001) (lf 16711885001)) (node (lf 138005018534075) (lf 1098986069003108390) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 101166882300068) (lf 9371900852629469298742) (lf 101166882300068) (lf 101166882300068)) (node (lf 1515697) (lf 1107966880112607240) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 7231925398996240449556) (lf 8523604059) (lf 8523604059)) (node (lf 3522857) (lf 8707773027779420438578) (lf 3522857) (lf 3522857))) (node (node (lf 7583703087) (lf 1107962482066202636) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082885) (lf 1108019656671526920) (lf 114912724082885) (lf 114912724082885)) (node (lf 131956697792680) (lf 945866977925742614) (lf 131956697792680) (lf 131956697792680)) (node (lf 3539325) (lf 134156257230956) (lf 3539325) (lf 3539325)))) (node (node (node (lf 99516339658901) (lf 7822131141761518780444) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 909817295487451172) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206611) (lf 9224317869750525509644) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040562678857908) (lf 93469494558756) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 34636696870935) (lf 8043618172535514284062) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107757) (lf 1126010968322555978) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 1107996566926999566) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 1126029657402867750) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 26941055131661) (lf 9372062995410194464846) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276964864197) (lf 11006148616) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587295) (lf 111060607123476) (lf 17114587295) (lf 17114587295)) (node (lf 3506497) (lf 9076897060438632464434) (lf 3506497) (lf 3506497))) (node (node (lf 1466419) (lf 1056782) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 7231790286609372577804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68177238007852) (lf 16509747222) (lf 68177238007852) (lf 68177238007852)) (lf 7600761199080276983824)))) (node (node (node (node (lf 24740957921293) (lf 8043600150440423374864) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140480991253) (lf 10805739540) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448785) (lf 8707601870102859120652) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007368015970476) (lf 7748398207562563272730) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84628054252200188107210772) (lf 8043591149838238384156) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064487963) (lf 135248588226598) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232641470487) (lf 107756703105038) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050111280234678) (lf 9224317882944665042980) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1319069) (lf 9371765736944066543656) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 1126034055449444385) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 945837291111366676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105599) (lf 8707773023381373927466) (lf 2105599) (lf 2105599))) (node (node (lf 130303739125901) (lf 270344) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777865) (lf 1062947375842476040) (lf 1777865) (lf 1777865)) (node (lf 2105561) (lf 909817289648668694) (lf 2105561) (lf 2105561)) (node (lf 3375457) (lf 9076897070334237114436) (lf 3375457) (lf 3375457)))) (node (node (node (lf 43432789811215) (lf 6862900447727854010392) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025317) (lf 2105366) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033618231379) (lf 93467883945996) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 111061009776666) (lf 16577880243) (lf 16577880243))) (node (node (lf 49481915793435) (lf 8043744272225569259548) (lf 49481915793435) (lf 49481915793435)) (node (lf 103916399648923) (lf 1125993373989027882) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901717) (lf 311310) (lf 8120901717) (lf 8120901717)) (node (lf 69277555056698) (lf 1125993373518610470) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 30239724216359) (lf 7896026217641687826484) (lf 30239724216359) (lf 30239724216359)) (node (lf 1056825) (lf 129749619949576) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 945837291111497748) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 137450362978346) (lf 3424537) (lf 3424537))) (node (node (lf 26941189316623) (lf 909804095509110796) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 1126010965704917000) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 1098971775351734294) (lf 16443547845) (lf 16443547845)) (node (lf 3408249) (lf 9224471026222716846154) (lf 3408249) (lf 3408249)))) (node (node (node (lf 936845490254913676) (lf 7822338305145354944536) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 30239992635415) (lf 1062938033081122842) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 9002893890470824935436) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706483601589) (lf 882795691481808932) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 85837127663781805736280084) (lf 7896017198347805163550) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 13154656324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 11945787406) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501002938) (lf 13556596774) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3087368235) (lf 9372062982216054931510) (lf 3087368235) (lf 3087368235)) (node (lf 2105521) (lf 115454224023560) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 97866467393556) (lf 6376054815) (lf 6376054815)) (node (lf 3522861) (lf 9224281861844227407922) (lf 3522861) (lf 3522861))) (node (node (lf 7583703081) (lf 10804707342) (lf 7583703081) (lf 7583703081)) (node (lf 130305886871749) (lf 765688905285615628) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 1107996566926999574) (lf 16846266603) (lf 16846266603)) (node (lf 3539327) (lf 9224471044914414518380) (lf 3539327) (lf 3539327)))) (node (node (node (lf 98966516727957) (lf 9150296715071022415900) (lf 98966516727957) (lf 98966516727957)) (node (lf 8120639541) (lf 1098968479837356068) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319253) (lf 9224434963340837355532) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827109511223) (lf 97867541135396) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52231030431771) (lf 9371783745845017919518) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107357) (lf 1108000967859552338) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 1098993765584617486) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 1108019656671526950) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59926403964965) (lf 93469293944874) (lf 59926403964965) (lf 59926403964965)) (node (lf 125358554316997) (lf 107756703236104) (lf 125358554316997) (lf 125358554316997)) (node (lf 761945) (lf 8707809040083765051412) (lf 761945) (lf 761945)) (node (lf 3408201) (lf 8707773037675025088580) (lf 3408201) (lf 3408201))) (node (node (lf 3892756531) (lf 135250735710222) (lf 3892756531) (lf 3892756531)) (node (lf 8707854107422429315212) (lf 81373255860236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 7453223280784909303834) (lf 132507057873069) (lf 132507057873069)) (lf 6715326490739862650896)))) (node (node (node (node (lf 41783321034765) (lf 8043618164838932889616) (lf 41783321034765) (lf 41783321034765)) (node (lf 64324987297813) (lf 1125988427461771284) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448525) (lf 801717702841647116) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132188794928) (lf 7748434236359582302234) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 101165808427156) (lf 7379535384781250838556) (lf 101165808427156) (lf 101165808427156)) (node (lf 34638576115739) (lf 882798994110578730) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384979) (lf 84664945688590) (lf 14564384979) (lf 14564384979)) (node (lf 13872528070710125068344) (lf 135250937036836) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 29140078370853) (lf 7527109346167288709164) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 76968364179464) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 84672327663636) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 9224281857446180896810) (lf 3416479) (lf 3416479))) (node (node (lf 103915460010125) (lf 141303619682312) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033081294923) (lf 909834881834975240) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 97859890626582) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490145) (lf 115462277578826) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42884040622095) (lf 8043492068447412797464) (lf 42884040622095) (lf 42884040622095)) (node (lf 134702322458773) (lf 137449758998550) (lf 134702322458773) (lf 134702322458773)) (node (lf 6040502355) (lf 7231925394598193938444) (lf 6040502355) (lf 6040502355)) (node (lf 2007157) (lf 9076743924857162055706) (lf 2007157) (lf 2007157))) (node (node (lf 120409073901723) (lf 9371927859933582409756) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276715) (lf 945853789087875122) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 801734195516096526) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140459) (lf 1062947375842476070) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 29689901285415) (lf 9298113875234985246772) (lf 29689901285415) (lf 29689901285415)) (node (lf 1564857) (lf 81366410756104) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 1125981278890672148) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 7453367409167124955186) (lf 3391773) (lf 3391773))) (node (node (lf 104465417232554) (lf 945844441829752844) (lf 104465417232554) (lf 104465417232554)) (node (lf 42336231399437) (lf 1126015363751493640) (lf 42336231399437) (lf 42336231399437)) (node (lf 24025940006) (lf 11945787414) (lf 24025940006) (lf 24025940006)) (node (lf 3506553) (lf 9076861049233799479378) (lf 3506553) (lf 3506553)))) (node (node (node (lf 29139004497941) (lf 6346391615862070296604) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1107974029354909722) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045637) (lf 111060070252556) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461525) (lf 11006165028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 103914386186389) (lf 7896026205547059920926) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124085) (lf 1107993271278157892) (lf 4094124085) (lf 4094124085)) (node (lf 51133398212635) (lf 1062957271447273486) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 1062964968028782630) (lf 2072701) (lf 2072701))) (node (node (lf 129205167038635) (lf 8043708259921224646714) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734412161093) (lf 84664945688584) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 7453367392674450538516) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 9076743938051301589042) (lf 3473717) (lf 3473717))) (node (node (lf 11879702673) (lf 93469293232142) (lf 11879702673) (lf 11879702673)) (node (lf 130305886871693) (lf 1062926485121253388) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 1098993765584617494) (lf 16846250155) (lf 16846250155)) (node (lf 6420151563962208682000) (lf 137455463252086) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 954862087519273109) (lf 6862945485923151052828) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639157) (lf 141298653020198) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 9076897039547911536652) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672243) (lf 7748515306650433257508) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 122608365592731) (lf 8043699237328807100446) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091061) (lf 1099008062255956076) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 1099008059235991566) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093889002893577273406) (lf 7453286339975785627690) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 33538124849165) (lf 88520081375240) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761487) (lf 134148203528200) (lf 1761487) (lf 1761487)) (node (lf 1056849) (lf 9224317874148572020756) (lf 1056849) (lf 1056849)) (node (lf 3539273) (lf 9224281871739832057924) (lf 3539273) (lf 3539273))) (node (node (lf 133603213631667) (lf 738678859507204116) (lf 133603213631667) (lf 133603213631667)) (node (lf 52232104534031) (lf 76968364261388) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104396091621) (lf 9224110711864247484442) (lf 139104396091621) (lf 139104396091621)) (lf 6420223621556246741008))))) (node (node (node (node (node (lf 40134926016521) (lf 8043555114444149587984) (lf 40134926016521) (lf 40134926016521)) (node (lf 133053390700723) (lf 1157518572655034388) (lf 133053390700723) (lf 133053390700723)) (node (lf 122059751022794) (lf 1125976880844029964) (lf 122059751022794) (lf 122059751022794)) (node (lf 139104127590605) (lf 945840589646381082) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29688827412503) (lf 8043555121041219354652) (lf 29688827412503) (lf 29688827412503)) (node (lf 12416622745) (lf 129749620146209) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406036) (lf 882786895388639246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775308983) (lf 111061680865316) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122058542678175) (lf 8855419026968287068190) (lf 122058542678175) (lf 122058542678175)) (node (lf 4228341815) (lf 16509747233) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 16778215438) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153061709118423230) (lf 7748515309948968140842) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 97318390292645) (lf 90170758299656) (lf 97318390292645) (lf 97318390292645)) (node (lf 1477229061658452036) (lf 945849385739436040) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 2105567) (lf 137448886583316) (lf 2105567) (lf 2105567)) (node (lf 3359055) (lf 9224317900536851087428) (lf 3359055) (lf 3359055)))) (node (node (node (lf 112711552966797) (lf 5829873772398985314328) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025331) (lf 93469293232150) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948557) (lf 1098955282677284876) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011597390000) (lf 7748515301152875118618) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 11408850977) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577716439) (lf 90162503909390) (lf 16577716439) (lf 16577716439)) (node (lf 16712114361) (lf 882798990016725030) (lf 16712114361) (lf 16712114361))) (node (node (lf 99517413531813) (lf 7896026214343152943150) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 9395339272) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 8707601874500905631764) (lf 6241869853) (lf 6241869853)) (node (lf 3375377) (lf 9224317886243199926314) (lf 3375377) (lf 3375377))) (node (node (lf 8707709976289488486564) (lf 725164211797442572) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314784459) (lf 1107993268392067080) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941733) (lf 134148203528214) (lf 1941733) (lf 1941733)) (node (lf 3375473) (lf 9003074068540780544074) (lf 3375473) (lf 3375473)))) (node (node (node (lf 82208726765350394861289480) (lf 8043555118842196099096) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9002857884217955877012) (lf 882794047985975322) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 133055269994707) (lf 9002812825677532119052) (lf 133055269994707) (lf 133055269994707)) (node (lf 68177774944308) (lf 134150754304026) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 119859250970779) (lf 7527046288075924013086) (lf 119859250970779) (lf 119859250970779)) (node (lf 138001528610971) (lf 1107983375673507890) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 11408850958) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 945863679390810150) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10920724719606218129416) (lf 7896134305132256542774) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1548465) (lf 1062930883167813640) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 93468420816916) (lf 16980353181) (lf 16980353181)) (node (lf 3424553) (lf 9076680887656518287410) (lf 3424553) (lf 3424553))) (node (node (lf 12752117930) (lf 10805673996) (lf 12752117930) (lf 12752117930)) (node (lf 59928551661581) (lf 16375513096) (lf 59928551661581) (lf 59928551661581)) (node (lf 16711753897) (lf 1098986069003108374) (lf 16711753897) (lf 16711753897)) (node (lf 3441021) (lf 9076897078030818508882) (lf 3441021) (lf 3441021)))) (node (node (node (lf 46181367611413) (lf 7379409283991684235292) (lf 46181367611413) (lf 46181367611413)) (node (lf 135252279746738) (lf 765702107411333156) (lf 135252279746738) (lf 135252279746738)) (node (lf 119311307530437) (lf 115458116829196) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040563618382004) (lf 7231889378995314442276) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8117414157133615890572) (lf 7527109338470707314718) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074909) (lf 13557309514) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 1062960569982205966) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672658419772) (lf 15838576678) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 128655344124075) (lf 9371927876426256826426) (lf 128655344124075) (lf 128655344124075)) (node (lf 117111747322053) (lf 1125984577425457160) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 9224254823753788719124) (lf 14967038111) (lf 14967038111)) (node (lf 3408193) (lf 134152364916786) (lf 3408193) (lf 3408193))) (node (node (lf 11879653521) (lf 129753177489422) (lf 11879653521) (lf 11879653521)) (node (lf 121509793800333) (lf 6051198665889813790732) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 1108015258624950294) (lf 68727060930605) (lf 68727060930605)) (lf 5829873768000938803216)))) (node (node (node (node (lf 39585103085577) (lf 7822203192758487072784) (lf 39585103085577) (lf 39585103085577)) (node (lf 33538661834789) (lf 909815645347594260) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465169) (lf 6272631652368769122316) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167116) (lf 1107970178647638042) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1253401) (lf 7600842270470639566876) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 134151224066086) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 9932275726) (lf 1761367) (lf 1761367)) (node (lf 1144050661371822262) (lf 115459727441956) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 270361) (lf 7379481348182792060968) (lf 270361) (lf 270361)) (node (lf 4228309023) (lf 16778215457) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 81366410772500) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 9076680883258471776298) (lf 1056893) (lf 1056893))) (node (node (lf 95119232770189) (lf 115459526115336) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 1125993373518610440) (lf 14564270277) (lf 14564270277)) (node (lf 2105565) (lf 10334978070) (lf 2105565) (lf 2105565)) (node (lf 3539285) (lf 134153572876356) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112161730035853) (lf 8043483061248158040088) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702322573477) (lf 115459526115350) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948497) (lf 7231889365801174908940) (lf 16174948497) (lf 16174948497)) (node (lf 16443662515) (lf 9076680874462378754074) (lf 16443662515) (lf 16443662515))) (node (node (lf 50031738740763) (lf 8043699236229295472668) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 1157559256062263338) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901719) (lf 93461307244558) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 11408850982) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125355869667493) (lf 9150548926545760272430) (lf 125355869667493) (lf 125355869667493)) (node (lf 499769) (lf 107756703039496) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 801722100888158228) (lf 8389369933) (lf 8389369933)) (node (lf 3490065) (lf 9224434979833511772202) (lf 3490065) (lf 3490065))) (node (node (lf 8707709976289488437388) (lf 765700456734605324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128656686547147) (lf 13556596744) (lf 128656686547147) (lf 128656686547147)) (node (lf 16443613413) (lf 909820588183601174) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 135253487173706) (lf 3482023) (lf 3482023)))) (node (node (node (lf 114910844559501) (lf 7896017195049270280216) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339772796951) (lf 945840592800858138) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972369477) (lf 7748515293456293724172) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641320629) (lf 9224470999834437779482) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 51129237069845) (lf 6715425577628246376478) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001260044443) (lf 1062957275004371012) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564270233) (lf 909824986230177806) (lf 14564270233) (lf 14564270233)) (node (lf 138004481663163) (lf 1107993268392067110) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1400875) (lf 9371909859828724056118) (lf 1400875) (lf 1400875)) (node (lf 1515681) (lf 1125981278890524680) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 7453286327881157722132) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 111062620389426) (lf 3391789) (lf 3391789))) (node (node (lf 3288702993) (lf 1107974028415385612) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323595) (lf 1126034055449444360) (lf 130306155323595) (lf 130306155323595)) (node (lf 136354744303784) (lf 1062960569982205974) (lf 136354744303784) (lf 136354744303784)) (node (lf 3359103) (lf 135255768875116) (lf 3359103) (lf 3359103)))) (node (node (node (lf 117108525703317) (lf 7895918118056491204636) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655833) (lf 945846092506480676) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785941) (lf 129751768203276) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 9002776810074652622884) (lf 2023543) (lf 2023543))) (node (node (lf 52228882915351) (lf 8855274911780210950174) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107741) (lf 1062964971585765458) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 1126010965704917006) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 16375513126) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 59926672416811) (lf 10805583880) (lf 59926672416811) (lf 59926672416811)) (node (lf 116561924391109) (lf 1098968476816801800) (lf 116561924391109) (lf 116561924391109)) (node (lf 778333) (lf 9002920916466635718676) (lf 778333) (lf 778333)) (node (lf 3522881) (lf 9224471013028577312818) (lf 3522881) (lf 3522881))) (node (node (lf 32439284441139) (lf 2105358) (lf 32439284441139) (lf 32439284441139)) (node (lf 8117504253868195217548) (lf 7453151215494289850380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61579966644268) (lf 16778215446) (lf 61579966644268) (lf 61579966644268)) (lf 7822122127965194256400)))) (node (node (node (node (lf 42333143965709) (lf 9150404794865009737744) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 1098966829697499156) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965257) (lf 90169349013516) (lf 7583965257) (lf 7583965257)) (node (lf 9298226494919463764140) (lf 93468823470106) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84628054252200188107210760) (lf 6863008536317934354460) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064422427) (lf 137449758998566) (lf 33539064422427) (lf 33539064422427)) (node (lf 65426781003799) (lf 115454224023566) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 1319065) (lf 8043618178033072422952) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 1126034055919255668) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 9932292116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 111062083518506) (lf 2105597) (lf 2105597))) (node (node (lf 97318390243469) (lf 1318920) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 11945787400) (lf 14027399365) (lf 14027399365)) (node (lf 1777825) (lf 945846087204503574) (lf 1777825) (lf 1777825)) (node (lf 3408225) (lf 9224471022924181962820) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43433863553039) (lf 7526983234382605828120) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025301) (lf 134151224066070) (lf 134702591025301) (lf 134702591025301)) (node (lf 49483795300435) (lf 9002776796880513089548) (lf 49483795300435) (lf 49483795300435)) (node (lf 16846315731) (lf 8707809043382299934746) (lf 16846315731) (lf 16846315731))) (node (node (lf 49481915809819) (lf 8855419025868775440412) (lf 49481915809819) (lf 49481915809819)) (node (lf 138001394393267) (lf 882803394304573490) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 134148203528206) (lf 5973385241) (lf 5973385241)) (node (lf 68177976049722) (lf 882803388063301670) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 3154452519) (lf 9371765743541136310324) (lf 3154452519) (lf 3154452519)) (node (lf 1056817) (lf 114696) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 1062930883167961108) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 9076897056040585953322) (lf 3473689) (lf 3473689))) (node (node (lf 25841409253391) (lf 909815644810723340) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 1062964968028782600) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547813) (lf 1125993373518610454) (lf 16443547813) (lf 16443547813)) (node (lf 3424633) (lf 9224480033421971603530) (lf 3424633) (lf 3424633)))) (node (node (node (lf 114361021759633) (lf 7896134288639582126104) (lf 114361021759633) (lf 114361021759633)) (node (lf 65424633258023) (lf 10805788698) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 9224254819355742208012) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 909817289648685092) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 8043591150937750011934) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 13154394180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278219) (lf 1107983372787269646) (lf 51133398278219) (lf 51133398278219)) (node (lf 9372081034554964132026) (lf 1098989367538040870) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3892674603) (lf 9372080996614564446262) (lf 3892674603) (lf 3892674603)) (node (lf 2105505) (lf 129749620015112) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 9002812830075578630164) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 8707809056576439468082) (lf 3457327) (lf 3457327))) (node (node (lf 7583703057) (lf 88521021014030) (lf 7583703057) (lf 7583703057)) (node (lf 112713566560397) (lf 882782497342078988) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1126010965704917014) (lf 15906726091) (lf 15906726091)) (node (lf 5756068777307456864272) (lf 9224480052113669275756) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 116558702772373) (lf 9297870667660967264284) (lf 116558702772373) (lf 116558702772373)) (node (lf 3825541145) (lf 1157559255659610148) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 134149814779916) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440148023) (lf 9002812838871671652388) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52231030431767) (lf 8043681222930297585694) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091067) (lf 1126015363751493665) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 1108000964973576206) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513899808129212) (lf 1126034055449444390) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33538124898317) (lf 111061479989322) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430101705) (lf 115454224154632) (lf 14430101705) (lf 14430101705)) (node (lf 761937) (lf 115458653700116) (lf 761937) (lf 761937)) (node (lf 3424585) (lf 111063828348996) (lf 3424585) (lf 3424585))) (node (node (lf 102816619602099) (lf 137449758998542) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898083468) (lf 9002677717688710758412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 7748371185964799000602) (lf 139104127639757) (lf 139104127639757)) (lf 6862900443329807499280)))) (node (node (node (node (lf 41784394776589) (lf 8043681215233716191248) (lf 41784394776589) (lf 41784394776589)) (node (lf 93091568025198314593337364) (lf 90170758299670) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448521) (lf 882782497342275596) (lf 14027448521) (lf 14027448521)) (node (lf 1657395039200477232) (lf 97866870046746) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 118757994471572) (lf 7527109337371195686940) (lf 118757994471572) (lf 118757994471572)) (node (lf 67624193450035) (lf 909820594022334506) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804250415315) (lf 801725399422943246) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130805) (lf 137449960325156) (lf 16712130805) (lf 16712130805))) (node (node (lf 28590255439909) (lf 8043618180232095678508) (lf 28590255439909) (lf 28590255439909)) (node (lf 12819292319) (lf 765688905285599240) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 738671705299648532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 8707809052178392956970) (lf 3449251) (lf 3449251))) (node (node (lf 130304812884133) (lf 137449758998536) (lf 130304812884133) (lf 130304812884133)) (node (lf 5235114059) (lf 945863679390810120) (lf 5235114059) (lf 5235114059)) (node (lf 1925349) (lf 107756703236118) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 9002956974950468698186) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42884040736783) (lf 6420223625954293252120) (lf 42884040736783) (lf 42884040736783)) (node (lf 6936804533563976614036) (lf 738678859909857306) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120410953392339) (lf 7453286323483111211020) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 9224317877447106904090) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102265185861787) (lf 6862945487022662680606) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015911276699) (lf 1157554858552557618) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 882798990016725006) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229403) (lf 11945787430) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1384489) (lf 8043618185729653817398) (lf 1384489) (lf 1384489)) (node (lf 1564849) (lf 765693303332175880) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 7231889370199221420052) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 7748515314347014651954) (lf 3440925) (lf 3440925))) (node (node (lf 104465417232554) (lf 945832896219463692) (lf 104465417232554) (lf 104465417232554)) (node (lf 59929625469003) (lf 15838576648) (lf 59929625469003) (lf 59929625469003)) (node (lf 15369576617) (lf 909834881834975254) (lf 15369576617) (lf 15369576617)) (node (lf 3539321) (lf 9224435001823744327762) (lf 3539321) (lf 3539321)))) (node (node (node (lf 46731190542357) (lf 6420178592157042720796) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 1125988427864424474) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995510293) (lf 9002920912068589207564) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461493) (lf 1098968476816818212) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 121506572230797) (lf 8043600158137004769310) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124077) (lf 1126007669787672644) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 13153894414) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084845) (lf 14093533222) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 129205167055019) (lf 8043735281518988918842) (lf 129205167055019) (lf 129205167055019)) (node (lf 46184589230149) (lf 882790193923571720) (lf 46184589230149) (lf 46184589230149)) (node (lf 17114587355) (lf 7748515297854340235284) (lf 17114587355) (lf 17114587355)) (node (lf 3359031) (lf 9224317890641246437426) (lf 3359031) (lf 3359031))) (node (node (lf 16174686383) (lf 97867339808782) (lf 16174686383) (lf 16174686383)) (node (lf 130306155323589) (lf 9395355660) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 1108000964973576214) (lf 15772246187) (lf 15772246187)) (node (lf 7526956208386795044880) (lf 9224480056511715786868) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 30238650343447) (lf 8043537106642709839900) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639145) (lf 97867339808806) (lf 12416639145) (lf 12416639145)) (node (lf 121510330671253) (lf 9224470992137856385036) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775538391) (lf 8707745998485074772004) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 104464343359642) (lf 7896134291938117009438) (lf 104464343359642) (lf 104464343359642)) (node (lf 12684992669) (lf 1157559260491448428) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139035) (lf 1108015258624950286) (lf 138003542139035) (lf 138003542139035)) (node (lf 14093889002893308837950) (lf 7748434245155675324458) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 59926403915789) (lf 10804641800) (lf 59926403915789) (lf 59926403915789)) (node (lf 14362984648) (lf 135247849373704) (lf 14362984648) (lf 14362984648)) (node (lf 106390194915959185433296928) (lf 129752305074196) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391821) (lf 8707809066472044118084) (lf 3391821) (lf 3391821))) (node (node (lf 102266796671155) (lf 1157515274120101908) (lf 102266796671155) (lf 102266796671155)) (node (lf 12322848423588720623630) (lf 909804095509020684) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 132507057823917) (lf 765696601867206682) (lf 132507057823917) (lf 132507057823917)) (lf 6420241635954756255760))))) (node (node (node (node (node (lf 40134926082057) (lf 6715398548333900709904) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 801729254290505748) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 6567734521552385032204) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590573) (lf 1062934181702844442) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47281013456919) (lf 9297933718055750565916) (lf 47281013456919) (lf 47281013456919)) (node (lf 16711622837) (lf 311329) (lf 16711622837) (lf 16711622837)) (node (lf 9002984002601856041108) (lf 909808493555515406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310421719) (lf 9076707901557701165092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1318945) (lf 9150566932148176764958) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 16510099574) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 1108019656671526926) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708849987774) (lf 8707746001783609655338) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 97318390292621) (lf 10804838408) (lf 97318390292621) (lf 97318390292621)) (node (lf 1477229061658451976) (lf 1062942977795899400) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1826977) (lf 9076897043945958047764) (lf 1826977) (lf 1826977)) (node (lf 3457359) (lf 129755526299716) (lf 3457359) (lf 3457359)))) (node (node (node (lf 94568470151309) (lf 6862891440528599253016) (lf 94568470151309) (lf 94568470151309)) (node (lf 103915996995749) (lf 97867339808790) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432081) (lf 1107962482066243596) (lf 14027432081) (lf 14027432081)) (node (lf 16577896691) (lf 8707745992987516633114) (lf 16577896691) (lf 16577896691))) (node (node (lf 32437673631771) (lf 9297996768450533867548) (lf 32437673631771) (lf 32437673631771)) (node (lf 67623924949035) (lf 11409825834) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108007568621101266) (lf 945846087204503566) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302812229816) (lf 909820588183601190) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125906229502117) (lf 9150404811357684154414) (lf 125906229502117) (lf 125906229502117)) (node (lf 516157) (lf 1098955282677071880) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 90169885884436) (lf 6241820749) (lf 6241820749)) (node (lf 3408145) (lf 129753781469226) (lf 3408145) (lf 3408145))) (node (node (lf 8707655931444491223180) (lf 738678858970333196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314800843) (lf 1126007667169984520) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007269) (lf 135247849373718) (lf 2007269) (lf 2007269)) (node (lf 3408241) (lf 9076861044835752968266) (lf 3408241) (lf 3408241)))) (node (node (node (lf 82209907429036952849072140) (lf 7379481339386699038744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9002857885867424645268) (lf 909815645750247450) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 133055538430163) (lf 9076599801972504543244) (lf 133055538430163) (lf 133055538430163)) (node (lf 65978550091828) (lf 135250265948186) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 1286173) (lf 8043555122140730982430) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 1125997774183022642) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 1098971775351734286) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791643) (lf 1062957271447273510) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 11879653541) (lf 9150512902146787754038) (lf 11879653541) (lf 11879653541)) (node (lf 1548449) (lf 9932275720) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 9002776801278559600660) (lf 6376087639) (lf 6376087639)) (node (lf 3457321) (lf 9224254840246463135794) (lf 3457321) (lf 3457321))) (node (node (lf 3288719405) (lf 1098966829160628236) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 16509747208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355549839560) (lf 1107993268392067094) (lf 136355549839560) (lf 136355549839560)) (node (lf 3473789) (lf 9224471030620763357266) (lf 3473789) (lf 3473789)))) (node (node (node (lf 46182978224149) (lf 7526983236581629083676) (lf 46182978224149) (lf 46182978224149)) (node (lf 135252682408119) (lf 801730904430362660) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311307530389) (lf 9002956940865608237068) (lf 119311307530389) (lf 119311307530389)) (node (lf 9150688575524852891828) (lf 7453250307880231714852) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302559) (lf 7822257243650597011486) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 1098989370558283850) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 13556596750) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 1099008059235991590) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1417261) (lf 9150548944137946316878) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 801730896981164040) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587343) (lf 7748542319452104507412) (lf 17114587343) (lf 17114587343)) (node (lf 3440961) (lf 135251876560946) (lf 3440961) (lf 3440961))) (node (node (lf 16174686377) (lf 270350) (lf 16174686377) (lf 16174686377)) (node (lf 130305886822541) (lf 666609713215078412) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 1126029657402867734) (lf 68726792233005) (lf 68726792233005)) (lf 6420169578360718196752)))) (node (node (node (node (lf 39585103151113) (lf 8043564121643404345360) (lf 39585103151113) (lf 39585103151113)) (node (lf 33538661834773) (lf 945844442366623764) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448841) (lf 7231862344203410636812) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167084) (lf 1125984577425555482) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13745439023113) (lf 8043564128240474112028) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 135247849373729) (lf 1531963) (lf 1531963)) (node (lf 48934106587159) (lf 1098959680723648526) (lf 48934106587159) (lf 48934106587159)) (node (lf 1117028513516011702) (lf 9002956954059747770404) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 270353) (lf 9297942731852075089960) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 16778535034) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 882786895388655636) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 9224254835848416624682) (lf 1056889) (lf 1056889))) (node (node (lf 130303739125925) (lf 129753177489416) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646789) (lf 882803388063301640) (lf 1646789) (lf 1646789)) (node (lf 1810593) (lf 90162503909398) (lf 1810593) (lf 1810593)) (node (lf 3359063) (lf 135253084520516) (lf 3359063) (lf 3359063)))) (node (node (node (lf 918828892453732493) (lf 6198817661073102192664) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702322573461) (lf 141303082745878) (lf 134702322573461) (lf 134702322573461)) (node (lf 8855378520966094717072) (lf 7453250294686092181516) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846348531) (lf 9224254827052323602458) (lf 16846348531) (lf 16846348531))) (node (node (lf 31887850700827) (lf 8043708243428550230044) (lf 31887850700827) (lf 31887850700827)) (node (lf 94905178124558541550665754) (lf 1107978977626996778) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 107756703236110) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 1098971775351734310) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125356406538405) (lf 9371909855430677545006) (lf 125356406538405) (lf 125356406538405)) (node (lf 499761) (lf 111055640576008) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 882786895388786708) (lf 6241755165) (lf 6241755165)) (node (lf 3522833) (lf 134151828045866) (lf 3522833) (lf 3522833))) (node (node (lf 1433647) (lf 801729253753634828) (lf 1433647) (lf 1433647)) (node (lf 128657491853515) (lf 1098989367538040840) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906676933) (lf 945849385739436054) (lf 15906676933) (lf 15906676933)) (node (lf 3506545) (lf 137452510462026) (lf 3506545) (lf 3506545)))) (node (node (node (lf 96767761850508) (lf 9371765728147973521432) (lf 96767761850508) (lf 96767761850508)) (node (lf 34638307680295) (lf 1157540563290570778) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995625029) (lf 8707745985290935238668) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 9224480007033692536858) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 33537051025421) (lf 6862999530218191224862) (lf 33537051025421) (lf 33537051025421)) (node (lf 7010609527555859234970) (lf 1157554859760517188) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711884953) (lf 945853783786012686) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134042) (lf 1126007667169984550) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 32438747504683) (lf 9371927874227233570870) (lf 32438747504683) (lf 32438747504683)) (node (lf 2105529) (lf 2550317064) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 7748434233061047418900) (lf 6376054863) (lf 6376054863)) (node (lf 3457325) (lf 9002920932959310135346) (lf 3457325) (lf 3457325))) (node (node (lf 7583703085) (lf 1125988426924900364) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082829) (lf 1126035154961088520) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355549610152) (lf 13556596758) (lf 136355549610152) (lf 136355549610152)) (node (lf 3383707) (lf 137454792163436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 117110136316053) (lf 8043492070646436053020) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 1062939682818326564) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319301) (lf 9003074034455920082956) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523817079) (lf 7231925407792333471780) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636696870927) (lf 9150422816960100646942) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 14094180434) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 1062964968028782606) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067180221) (lf 16509747238) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33538124898341) (lf 88520082333708) (lf 33538124898341) (lf 33538124898341)) (node (lf 125358017413317) (lf 93461307244552) (lf 125358017413317) (lf 125358017413317)) (node (lf 778329) (lf 9076707892761608142868) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 9224480020227832070194) (lf 3547567) (lf 3547567))) (node (node (lf 3624304691) (lf 134151224066062) (lf 3624304691) (lf 3624304691)) (node (lf 8707800064226900869260) (lf 7748299120674179547148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68177036410924) (lf 1108019656671526934) (lf 68177036410924) (lf 68177036410924)) (lf 8043483056850111528976)))) (node (node (node (node (lf 42334217707533) (lf 9297978747454954586128) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 1157559254585868308) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 9002749775282748817420) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007367613317292) (lf 9076563780872066908186) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84628054252200188107194376) (lf 8043600157037493141532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624059232283) (lf 801734202965245994) (lf 67624059232283) (lf 67624059232283)) (node (lf 12618104422856315822162) (lf 129749620015118) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445950812216) (lf 9003074047650059616292) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 7527055302971760164908) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 1157562559563251828) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 1098959680723664916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 9002920928561263624234) (lf 2105593) (lf 2105593))) (node (node (lf 130304007577765) (lf 1056776) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270277) (lf 1098976173398310920) (lf 14564270277) (lf 14564270277)) (node (lf 2105553) (lf 11006148630) (lf 2105553) (lf 2105553)) (node (lf 3440993) (lf 9224480030123436720196) (lf 3440993) (lf 3440993)))) (node (node (node (lf 43433863667727) (lf 7600770210677578252312) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996881045) (lf 135247849332758) (lf 103915996881045) (lf 103915996881045)) (node (lf 5772050515) (lf 9076563773175485513740) (lf 5772050515) (lf 5772050515)) (node (lf 16846315699) (lf 115459056353306) (lf 16846315699) (lf 16846315699))) (node (node (lf 102815008792731) (lf 9150566931048665137180) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399583387) (lf 882803392157089842) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901705) (lf 135247849373710) (lf 8120901705) (lf 8120901705)) (node (lf 69277487677498) (lf 909824986230177830) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 3691323431) (lf 7822257255745224917044) (lf 3691323431) (lf 3691323431)) (node (lf 96718788214909369626001440) (lf 134148203331592) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 9932423188) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 9224471008630530801706) (lf 3490073) (lf 3490073))) (node (node (lf 34637770743823) (lf 909804099200434188) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132458688581) (lf 14093533192) (lf 51132458688581) (lf 51132458688581)) (node (lf 15369543845) (lf 909824986230177814) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 129756465823826) (lf 3449251) (lf 3449251)))) (node (node (node (lf 936845490254913676) (lf 9298113859841822457880) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 65424633258007) (lf 1098966830100152346) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610181) (lf 7748542315054057996300) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028021) (lf 945846087204519972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736230924) (lf 6863008537417445982238) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224218816401005428890) (lf 1098986072023400516) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 67626206978131) (lf 909834881834975246) (lf 67626206978131) (lf 67626206978131)) (node (lf 9298289549712696230074) (lf 1107996566926999590) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3892690987) (lf 8043681238323460374586) (lf 3892690987) (lf 3892690987)) (node (lf 9445588753034933305504) (lf 180232) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 9076599806370551054356) (lf 8523603999) (lf 8523603999)) (node (lf 3391797) (lf 115460666966066) (lf 3391797) (lf 3391797))) (node (node (lf 11879702701) (lf 90170758299662) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629963) (lf 909804095508955148) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726059) (lf 1062964968028782614) (lf 15906726059) (lf 15906726059)) (node (lf 5829855753602429288464) (lf 135256305746036) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 116560313385109) (lf 9371657643955939688476) (lf 116560313385109) (lf 116560313385109)) (node (lf 8120639529) (lf 1125990077601628196) (lf 8120639529) (lf 8120639529)) (node (lf 119311307415701) (lf 135249326424076) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975031351) (lf 9076599815166644076580) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550798358) (lf 7600977379558972555294) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685058221) (lf 1126015366369067090) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439131) (lf 1126015363751493646) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872510601273245884) (lf 1126035154961088550) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 59927477723179) (lf 134151224172660) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695945) (lf 129749620146184) (lf 1695945) (lf 1695945)) (node (lf 1056857) (lf 9002956945263654748180) (lf 1056857) (lf 1056857)) (node (lf 3457353) (lf 9002920942854914785348) (lf 3457353) (lf 3457353))) (node (node (lf 133602945179827) (lf 88520618328084) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 9076464693983683182604) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 90170288537626) (lf 139104127639725) (lf 139104127639725)) (lf 7526983229984559317008)))) (node (node (node (node (lf 41784394874893) (lf 7600977371862391160848) (lf 41784394874893) (lf 41784394874893)) (node (lf 93091568025198314593222676) (lf 2550407190) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948559) (lf 945832893064986636) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132188794928) (lf 9002812833374113513498) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 972878685320454292) (lf 7822257242551085383708) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 34638576050203) (lf 909820591874850858) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577667287) (lf 882790193923571726) (lf 16577667287) (lf 16577667287)) (node (lf 16712130777) (lf 9076897052742051069988) (lf 16712130777) (lf 16712130777))) (node (node (lf 2953117733) (lf 9298140892434703007788) (lf 2953117733) (lf 2953117733)) (node (lf 17114325175) (lf 882782497342062600) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 6272631656766815633428) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 115460130095146) (lf 3482023) (lf 3482023))) (node (node (lf 130303739076749) (lf 88520081391628) (lf 130303739076749) (lf 130303739076749)) (node (lf 6040420427) (lf 1062957271447273480) (lf 6040420427) (lf 6040420427)) (node (lf 1990885) (lf 115454224154646) (lf 1990885) (lf 1990885)) (node (lf 3539297) (lf 9076743951245441122378) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1187857) (lf 6641584554839210524696) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 88521021112346) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133605361377491) (lf 7748434228663000907788) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 129752707727386) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119857371906203) (lf 8043537107742221467678) (lf 119857371906203) (lf 119857371906203)) (node (lf 138001528610995) (lf 11946696754) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384969) (lf 909820588183601166) (lf 14564384969) (lf 14564384969)) (node (lf 139105067229371) (lf 1098976173398310950) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 31338833174565) (lf 9371783759039157452854) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564833) (lf 801722100888010760) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 7453250299084138692628) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 8707746006181656166450) (lf 3473693) (lf 3473693))) (node (node (lf 11812593834) (lf 1157540562351046668) (lf 11812593834) (lf 11812593834)) (node (lf 59928551710733) (lf 1099008059235991560) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712081609) (lf 945863679390810134) (lf 16712081609) (lf 16712081609)) (node (lf 3375485) (lf 134154512400466) (lf 3375485) (lf 3375485)))) (node (node (node (lf 46732801155093) (lf 6641539521041959993372) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322675) (lf 90162503909409) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135043605) (lf 9076707888363561631756) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 1107975676205776932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 103914386137229) (lf 9150404802561591132190) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124061) (lf 945866983227408458) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905995) (lf 1098986069003108366) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727732084797) (lf 1098993765584617510) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 102266259734699) (lf 8855419042361449857082) (lf 102266259734699) (lf 102266259734699)) (node (lf 5100863557) (lf 909811792090447880) (lf 5100863557) (lf 5100863557)) (node (lf 14967070879) (lf 8707745989688981749780) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 129754318340146) (lf 3359035) (lf 3359035))) (node (node (lf 11879686313) (lf 107762944606222) (lf 11879686313) (lf 11879686313)) (node (lf 114912724033677) (lf 1098955282677088268) (lf 114912724033677) (lf 114912724033677)) (node (lf 1126029664986939562) (lf 1126015363751493654) (lf 1126029664986939562) (lf 1126029664986939562)) (lf 7895891089861657165840))) (node (node (node (lf 47830836387863) (lf 6862963500321660567580) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 107762944606246) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 9224479999337111142412) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775538359) (lf 107763145932836) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 122056529404058) (lf 8043708244528061857822) (lf 122056529404058) (lf 122056529404058)) (node (lf 16980091053) (lf 1126029660020228204) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 1126029657402867726) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889951) (lf 97867943788586) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 59927477723149) (lf 88520618311688) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646665) (lf 137447141064712) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 9003074038853966594068) (lf 1827037) (lf 1827037)) (node (lf 3457357) (lf 115461874925636) (lf 3457357) (lf 3457357))) (node (node (lf 1089973376620331187) (lf 88520618459156) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1504253957957607438) (lf 945832893064855564) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 139104396091597) (lf 801725399423041562) (lf 139104396091597) (lf 139104396091597)) (lf 6715389541134645952528))))))
set_option maxRecDepth 524288 in
private def p34145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb406a47598e261c644a8871512aa1c244a784490a460dd43758949065e102c30f474f8b3a175c84484118e261c5c4a9871512aa1d64208863b0c7a29d44a585d50b3a1c6438b87150b2e17242e3812520ca185a208c41102321784389871912a21c544aa87090022067c48c81cf05d6060c3a6874f0e361c7c3d387c70dd615d430d44118eb2087c2ea85a10b3a178438987170e32254438a89550e12165c2c683550692039444c853105da1bac3e0871b0f4e2964330907320ca185c4a181250822244c0e9861e8eb3087c2d0859d0e261c5c4a9871512aa24d4331863f14ea296210fc59d0bc21c4c38b89530e2a255438480591586046449f8935026218fc17382730bf2087c4a187590a5a1c743e286ea927f2b0c7f48a750ba617542eb859d0e261c5c4a987190e2a25542cb8349068208ac168893f155a18f44a5907320ca185c841c1250b9141ce38b87190b8d3fa62d0859d0e2e1c5411d866296070b4449f4ac38e261c5c4a9871512aa3fa456189350c7e16742d0866316053fa62ea85d70b42167438c87170e2a165c2c683530692068c30b83ed1fd211fc3304fe98bae3fa48414ac38b42167438b8715158619847f48b02958701c45614fe98bae1674389871712a61c544aa863d0c7e252c49a807121122b0e2cb835506a62b0c2fc8b1780aa00a2561c5d70b3a422a53aca7500b2174c2eb859d00221784389871712a61c644a8871512aa0d241a08119033e246409881cf05d6060c115874f05a21c7c49f873f155a18f44a5806f00e2213c44c810d0a62035a556cb17155a0a9c5614a758b42167400885e10e261c5c4a9871912a21c544aa87090b26163450b8119033e246430b81cf05d6060c1f3874f09161c7c4a587c70c7a14a43754a178e261c5c4a9871512aa0d3c1a48247126a18fc53a8a170426080456140b78e261c644a884110e2a255429680110e2e254c384858d06aa0d3c1a486631fd208f483988990042038440c810f03aa081405c80b7210a253c470884f0a9a12ec2be87990e3e1eac30d50738a5a1c241a4834102160bb437587c90e421d0406a80a505aa08127f4c7170e2a198c330871312a62554384858d0b0a01647f4806f00e2144c4278899129e043425d82ed209e41cc2a4894d06ea2522845d08900220164389871712a61c544aa87190e12246430782eb0b42422c58186610cc601bc038884f1132043413c84bb0a621a6c06b90110f65422e389871712a61c544aa859706aa0d4c31e863f129624d40388055004d4226389871712a61c544aa87190b2e16341a983490346183c30b85a10baa171c1f683650cc2252c31e908294b3285c38983490b1a0d54072889914b2272455685970b260d4c1a79085109e016c02e8935129609042428639040a0a3c0aa801300af015c40c4a598e260d242c6835501ca22644e48a17019229642c9834f210a213c02d805d126a252c1208485058e421e31c8204a10b164c1aa834f013d420e55689c90e260d4c1a48a75034605c448c49f193e21c4c2cb835506a6266c02a80411031420631b82cb040941fe16580bca0fb023c007507b8436048a83cc4e9087141de0b38152a0eb1c4c2b3859aa0e714942a3904ea097077c8254887a0e60b8416e8886a0e721fc17588a6a0e30cdc34c90510ecd413e82780d6a0df0d042c281028f3715f43cd8462a0db15f437c87cd0f251d5e3ab821ea0bf417c28a506b8b5604ba834c6370401419e2628484a0c3156c4fe9060a0cb0d9429d83ec93fb14cc29a837293f727f44fd83568ecb1d9419b5063833604c2830c41d071a166a82fc443088a18d428c4e939d260cda82ec5df0b45416e3198202a0b30984101863304cd415e317868aa0ab0a9c0f950538e461e7a828c71d0f69413e2be873b0f861e52826c7c30e99412e092814a8f371e543c0c7c30f11179e390879b0af90f26175852d0bce060c1e487510f3a1e02749c7630f9b1f3c3e64e899d2613ac74450498f861d5a823c2a91df141162d48370a087174c30a50418c6e0812308c5d30c2140fe2db8130935326a44d38356a07b0454812859306ad40ee06b821f0e7a1edc3ac50398c5e168a81bc629204140d609282f7047d409e2e99026a067174c818c5a50b45026e08a809a81fb044407e502f8ba6168a500c9ff14020d5a417c111022a20ba53dca7914f60d5a815c073205601e2816c28920550d9e1b385a2a05713248125029845601ca502ca03140a0d5a813c5af0b45133631b85a28143045426680a0a04b04540505023835e0592810c5db0b45407e2ee85a2a0270bb4809501d8bba0ec280dc631203540662ed9018a037128c224475f8f9e1d7a80cc2c902c9405e38c8603084a078c312501587660e7a37ec70b0df9404e3868531066e035c3b290118f861cea807c7110c3a403619b87ab0f5a1da22f5c70d0e2217aa805c631089140261c7837ca00f063401350058c5a18cc63d50038b6a168a800c6330b451e9631982008f1f1f3c3c747858f4a1f3c3c24fff847604c27fec59706aa0d4c01180529ff706d40ab4ff981d202d27fbc6350b453fd622884389fe70f541b94ff1819202ca7f7c0c900d13fb612a81f29fd708540f84fe98e2e1c542398660926319dc498496b8cea25aa7f3c3b9073d3f961b283ea9fc705f41df8fe18192007a7efc5b91615) (ReplayFast.packedGroup 6 0x1c6c3a6873b0e4201ac57e863f126a0bac036884f04f2043425984b7069e0d240c18119048e0164038809301ea2262010c7130e4212cc38b8953014601ac38a89550b2e0d541a9834f0692008431f8935016e174412381ad00e22c5a2e8c7190e2e049c09285d083a70d64080c059091502de389871712a601b44278279021a028c4a084b70e32254420a810103a600440128023113220640ea80b70e4e1ca4395871b0e3a1c7c39d87330ed21e6407a809483a70404389871712a61c544aa80210c7e24d4036884f04f21c644a880a3128212dc20a806b0b2e16341a9834907ea06b41ac8119024a0e24489877b03a60514391874a80431c4c38b895300da213c13c87210e3225440518941096e1054035871512aa1c242cb858d15fa1a6c2f187b912861c7c3bb8101071200841ac83f482031c4c036884f014625040018ffd103101b625987130e2e254c0518941096e01ac38a89550e120d4c1a487390f12421402c806f00da24d444c82e704e61a6c08087b3035a1c6c08c87568f1312cc389871712a61c544aa863f126a01bc84247398e4212cc389871912a21c5c4a9806b0e2a25542c98355069e24642f28afd0c7e252449a47218e321c5c051873880430044389871912a21c5c4a980a3128212dc20a870904f21a6c3da871d020204343948899004220640ea804a82030044389871912a21c5c4a980a3128212dc38a89550e12272408085e31032008c4a144b38146411438a871312aa1c5c4a9894b0c7a1c644a880a3128201ac2cb858d069e1c844a183f500221e2457e85e51232008c0128819113227c425947898e321c5c39cc5a70b8d1c862f1835b159d12b62d9837281471c4c38c89510e2a255405189430bc601ac2c2835506a60d3c1a4834106f2041481e8a2f129a238403f884e81471c84389859706aa0d4c1a783490682028c4898055207a2064000884e8147028c03584ad15fa16f439c806b0e2e1c543358661040e18b40f78abc8e7301ac05183b306fe112c1b2835d159d12b603587130e2e254c38a89550b2e164c2c6835506a60d3c31d863d0c7e252c49a8365091601c41fa80552096009a051c06b0e261c5c4a9871912a21c544aa85970b1a0d3c2f28aad12323ff440c80a307ea00440128899095a040431f899a895b1c4c38b8953095a0de44a641018e2a1c4c4aa82ed0a621c644a8841903aa043c38b89530e120d5408044b38e2a1c4c4aa82ed0a621c644a8841903aa043c38b89530e120d5431e84b302031a6c3d987b50e361c7439d87290f2e0354023857d014a03c483788e081471c4c38c89510e2a25542f28919155a1c5c4a987090b2616341aa834f06920d641b2894b0c7a12cc294869b0f661c6c3c4846300b2028c427805d14b103d638a871312aa1c242c28355068214c4176857d01aa0cdc07a80a502022382390c06b0e261c5c4a9871912a21c544aa85970b1a253c2f285e31232250c55689910e720fd40088023004a206444c810f03aa14c417680b70e4e1c6c39d80d501ae1c8425d87c1109d2ab6389871912a21c544aa85e512321c5c4a9834f13e309dc13989131337412c49a49918e261c5c4a9894b09661c544aa863d0e3225444a785e31286179448c806b0e120d4c1a4869b0f6a1c743948ffd133620642d381d50cd602dc84181ac816f00440118819021e02da4a7c06b13211f062c9834f20491ce603587130e32254438a895506ca250c2f189908e43029403587130e2e254c38c89510e2a255438485970b2616341aa834900b2122c070863b11321a6c4e480c90f6a17942f1871d1232250c39483f5004620640ea80b78832012a035c5a5016e1c4c38b89530e321c542c9858d0b0a183439c806b095a12cc25b84bb129a252c4a0884f06ca1204241806f0cc6189c253406b8e721c6438a80b70c1a1784389871712a6255438485930b1a16144f8805900d618ec31e863f129624d4240806f00e20d641e98365109e22644a0810d0a620bb4390871b0e761f0406986e9014a14544a784ed09de2b82390c7130e32254420a8773070901ae4f880590bc21c4c38b89530e32254438a89550e12165c1aa835300d62264085853105da272437583310f821f2438d87210f4e1d0430f80d70832004402b406b93e21c6438a80b70c1a183c2f087130e2e254c4a8870900d61a6c3da871d0f523ff440c8a7583aa106430f4a1785ce1baa035c27904e6213c035893493e31ce438c8715016e183430787130b1a0d541a489f1142e296644c802501c9285e2f087130e2e254c38a89550e12164c1aa834f139209e4051884e93e31c4c38b89530e2a25542c9858d0c7618f4242894a93930bb4298869b0dd61ecc3acc7c30f811ce639c8758929301bc051493f88c21e043d947598e2e1c642e4474f8c72168a39cc7190e2a02dc30787130e2e254c4aa834f06920d0439c85a30c7218d481a89350c7e1d3c5568b028e9f02dc38c87150c1e064c4f889c88e7318ac2d144118f6e1f1210fc7230e7102de3a7834908220d3c10f859d0e2e168438a85d70ba6285c331823d0cc218ec38985d50bc21c642c9858d0b8e1d6424183e70c2e02dc4a14759802218ec1a48341040a0b5405287130e2e254c38a89550e12164c1aa834f0146213c086827909761a6c3d987b50e361c7439d87c10f521d6405c88990a62)) (q (ReplayFast.packedGroup 6 0x11bc83d450189ea14042cd507b9dda41ec69b50b58b660dba859c46f088942c631a844895fb036450b80bf00ea01e415c82c502222bf2857c20703dd42b62128624a1570b2c50b50a9883e189206ec0bf022603742cd50a78d4e173a852c6290f5542862258438a01f096404546d58b72396c36a81731d921056543841502a52a1e0b98154882b0ee454383070246047c1af85ed05b609bc0e48415201d1b562dc90a08da71b542d086d2a147050408f50a19b4612541c79045089610da84fc41b06dd42763a18336a13718dc84950998766112c1b950978b5241141b784bd0a76166a84ac5cb0b8e0a2c260c4c10d4d424e2d485a2a123077c0a5508f851e0924102508d89a60e7a845c173024542260da8152a10b023c044507384ae07ba837c2b5040541960358386a0a7085c0f7504f884e0152825c237026140f635c85a2a0770a3c0aa503587ca0dca809c31d020940362698a16a0070ee47ffc45306c53ff60aa8123051e250a7f4c455086d2c5e020801c960708540f74afd850a0d5a570c2a503e51d9e3148766959f084c0914ac3854a2af60f88155040e2ab60b3813094eb114421b45e98db618642f44755845a29620dcc1b90eaa1da252cc6370596080a517c6292005285e06c80c293e30efc1ce49c981ce03124b2c4d312ab0fdc1d0494d89d610ea4a1c207040521de06c80788f9f028c3cb47c38216413a3dbc41712a9174608685d08f17042c3c542eb85ca0baa3d6c70d13911e8e25a88768f43042c809479f896a25923cec70d1285199638786648cd7042c335476f84fa098234dc70f0d351a66387869881ab042c06a40d38216034a06bc10b01ad1be638586f88df71c2c37d4045821e011234bc70f0d2d1b9638686e48097043c0254047821e011a04bc10d012d024e0868092812b043404a46e78e1a1b9a375c70d0dd51b8e38686e28dd31c34374461b8e22186a3a9c76f0ea51de63ce87788e871e743a147878f5a1e1a3bfc7ad0efd1d563d687548f331edc3cc47758f6e1dd23c8c7c30f211df63e1877c8ec31f0c3b045bb8f9e1e842dd47998f4616ea2bec79f0af91e5e3cc857c8f2b1e5c2be47938f2a15f23b5c7930af90cde3b583368ed31da419b40f7821203da024c10f009103e608480f8925b1c4c49647158e2a25324a8c71512a124c608b89309033043c40c499b8e2229d24b5c283209525a6211906492cf0a0c81a4051822e0142027c117009d015608b805481c3044c0704053822e014a071c11301c5041608881048c4b1c64312409d822a027204fc115013d1bde38a86f68e0f1c4c38346a78e2e1a9a07fc11101fd040e08881028e0b1c4c38247038e261c0a37ac7150de91bce38a86f28de31c543784953822e254a3a2c7b70e89251e36d86d68edb0cdc2be90530ed91d8e19b82af0ebe1d8a33bc763066d071619b876f0ed906fe0df833d038919ce33b87170e2619ca4a2c5d70326058a497c6dd0bd1237e020803a8cef1c5c389867712d6008233bc6710cee251a40ac8df00662052493c6dd0c85236e28683b08ce719cc4b44811902200c446d492589de0e82339c9450ce6259a48fc7170e26249c48f86730ce2249248fc7130e2e249c0108675125d200648d887f002a200240fc91d0d5a247a405c80b103e00dc3fb480f93361fe401b880e933700cc01a88ca932303a401e49658216017413a809692ab000c0e680130e41193e327865b0b4524c60f08052925b15743834927924e24c44964953885a07a402a495186021bd24a7c4230a6a166a30ec7110c39253632f853d0de5252e38a82870cae1a9a072c11301c92526319844892870bb437449418b5e0dba49ac57f0b060fc248cc60b0b25244e08780150a5e035a470c10b05d2004c06b48bb8c5611cc22345d184f212ec2be85d1012522a61b683710b5e0fc2391c38f0e4509de13b814491330f54014487780ba14ac2c6484f84c218cc345472d8f3a1cb240cc1d50832011a3e0c50d075d1ee60b3802c8f6b11fc1b847b38c4e1eae2d385a28f5316d47ff478b8a6219ac37587898f921d063ce87408ef7189c2d147778c5a168a3b3c5b30b451d2e3a588bb115202b443b474b8e9623cc05489648ebb16d42d681ac8eaf0d941fa474d8b5a183a30fd00d0c3d1d2e05580a712151d1e15581548e7716dc1b947398b6e0dc239bc10d0a62016c33547338f5a1d1a2c6c10d0b191cbe3db87328e571d9c19b47238b52171a1a9c3530682070a390c10d012e012c38fc7330f6e1ca238ec7cf0eb91c6e3dd87098f3a1cda335c2ed01ad199631f8a168c2f15f402385970f31184e2be85d18e661edc3cb45978e3e1caa208c4110f15164e2d783728b1b025c05b80d6896f16d409744ad88fe12b2259c353069e052a1aac5a9071e0dba1a4c7230e5d0bae085903a839f165c1a9835500a903d619b87670e3a1ed434d40b78e761f0c39840a38e3e1eaa036c6170b3a184a035c7ad0eed015e335859f0cc9008638c87170e2a1c4c38485930b1a25544a889530146250420a84b709661c84036884f021a09e40108919039e179430f87a90e3a1ccc3ba8057012e074c1c4405780d60044389806d109e028c4a0859706aa0d4c001805680d71c4c38c89510146250420a871712a61c544aa80211232179438481cf0c3e1eac38f87990ed21ea438e87330f4e) (ReplayFast.packedGroup 6 0x20dc04088fca4030d4419f81c2a3ff052c31285cea3fb114450a51fb822604441a3833f22cd47e612989aaa3ef16642c790930b4616941fa51f5851e02f28f9c1170226009a8f8c117022600a28f7c69d0cc528e67f68a3893630d341a38351067e26fc22989b0a3db1cbc39540b7864e0ca405b80d6a3d70bb437351e98b4e1a742e651e78c5a08028f2c00112f5478e225820700f547862cf85a105ee0bec30a51df833e04c28eec22b20d512ce29985590965193605e853901c906ae2e485cb09960a1c32686a70c6609020d3c1a7068a06aa8edc34b068609ec09781290b6206a28ecc1d50832187238fc2790976025438f8048a3af0ed41db87948d2f09e434b51d58ad604128e9c4ed087147462bf858b0809473e1d78401080641b429c8516832f06740cb82d6832b06540cd82d6a39b0c7c2b186890e0d1c5617d8714a3971bb436851c98bb240e248cc91900ad471e2258074a38b10ac02a51c387b6067c0154103864a15ac08151c18a6e1bd28dfc31f0e0946e60c691b8a37b16ac38b51bb8b6a1dea8dcc16102c6425c8cb51b7831a063c1fa51b58bba0c8c18c8164a367132c2638738a363177418d831302c946be36986d90c521bda8d6c5b70bba4644098812d02c60bbc8cd51ab85ea058a8d4c5dd0e770eb42db873b075e0dbc262855b0a66107416c44bf8ab212fa8d3c18f0b6218528cbc18d2262463c8cb8130a34b1b7432451a389d20e828d0d1150dcd467e0d78160a333058c0b0812d026246441779198a32f0bbc8cb519d859a030a8cdc5dd22ee05848ccc315232f076416b51958a8603928c9c53f01c9464609882830259463e0c69131050604c28c6c0410019462e29d82d890f308dc43c43f3883610121f7c3f30b160fba8c4c5670e09461e2b38706a30b142c858518382ca0bc40b044bf897e166a8c0c5d70b4545fe0c9802aa2fb0f441c682d8a2f709f48ba51798aca04128bbc5dd02c545d60ef82f105ad45ce13e82d6a2e3117c1b0516f947e03244ff516d819225fa8b5c11102260b1c05e502982260454814516989021ea4241516785a202f242ac113022a01d241cc1170222045442a87df006620e28b2c6390889458e2a086f281ff159407f5161897a15862b082d8a2bf18dc101515d87720e728adc3170abe02ec081515985fa0382029c05303b605828abc5d9075d43ce860867f206510f625e843d094d15e62b985770af21ab418590f284d70c141358764a2ab14c43ac9011209a1ba406a82ab0301454e139863f0d2d45461e99104a29f0bfc30586f4a29b16f42d14911a14a1bda43cc0df00e502de05b8092907f20fc488805d10f144462d5812aa1cf142c1d750cb87ce0dba84bc161062a058a841c5350a76111a836c02d0052078402a506180f201d41429024804300848734afd80422bf27efc021212d037601080dc929f00848654501804214022cdc021129d0d5e010906085b300842cd42d780420d5a122c2d706720b62121c2450686090a585c3f707612a2e8a58908946702a445349ed86ee0dba48fd0830349231e31c8448902b05e40a948118aae0c4483647198c6a408238bc62f20411a4645688fb014e2562339c50f017d19c67ef88808b0b216c46380ab118512ce21e851486a7176c1668162869f14c406b409181221db21a0c6390405073e155815680432a2c25987190e2e171c1bb8379039e0d4c3488b0b069e0d0434882670b0a0414339891f146627b412c881100421c5c40a86711615213e12981ee8e27176c88846918e2e1c4c1a78341109e1a428a5c963014e22e28a4c1731ff93f7e05488c489673f7c2d584b2a28f13ac21c5145a0a21e528a1c37f06c145062288360a27f03640164fdf8e321c5c2e7859f0e2e1c4c1bc8a8b0d163f7a89ec4ed087544ee1038876a2731b742f751378386059289ac8e911ae020441948f38d5623ca899c3d5075944c60c6812ca25f19b437c512d82ce428a895c4d3074144a610d8120a24f064c1f6511d8c4e4472892c2cd1289448e2eb9118a2430a9c0ab511f82ce047a88ec5ad0b45446e2eb819302c144662d885a2a22f059c0aa51158eb21e4a889c4e9087544461668164a21f0e8c289510d858e0592885c45106c544260fa8130a20f17541ed83aca20b17541d651038a661462880c63721d943fe17e81a8a1fb077431250fb898a12f41be50f9871a0dc287bc6350a1e111a87ac495210943ce37387590ec943c624a8436a17f0ee41b1839f089642fa877c5c50ccd43b61158202a1d716ac2d150e98a1e42c2873c2f703ae0d5a4dfc9bf13760d5a527ca4f14960d5a872c4510c91438e12a81eea1c3114469c50df877e0ee460e506f8c6e089c83750dda15e04ba86dc1e30c49403e12481fe9d27125480746fb9d261bea86cc167207508ce0a48233096d435e22590d589a610e2869c4271261434622f90cca19f05e400e46c38d8619a2866c3b906c5432e31a8447088a126c28050c9a10a370a863c6d70da20c7c49650c58db21b3c17a86f6a187147c1b150c185021a9a85fc4d3088d09a612b81f284cb09a419d8264a17b0a947f650bb89a6405220ac5b9082a396a85cc4d3088e41ee22583628dab16cc2378372882b1b542dc817308291b5636a85b902e63b241c7907b20891b5636a85b91db90a2e14586a6a16f01ac3cb507b88e2))) (q (q (ReplayFast.packedGroup 6 0xd1c2c782e505da24e4923914a9173045442881131142045c40d8107066e22dc2e28956916f1c2439684b915fd1f4e31d8655229614c43734277822e206c0e881d5122a17044af425b8dfa045c0888107022620ec12d80a705be1fe413b856f0aee15cc25a84af097212ec480890311ea241c38186810e9616f439981c503a2075445f85c312091cce08882750b8a22fa2dec595069a04443e987cb0df219b4353863b0caa16f2340c587067e1a0438347038222044c182830b11ba0ab6341874a84ef044412d80a7022e1fe416f883b069a041c0898347055a22fc00081d104ea1c0c3a59249120a1c4420c87d1060a237434189070e661c84025805900b61ca446a90510e8a1a6c13b863b0232091a399c27503a200040888113068e0d4400880130192161404b81ad0e6a046439982768fa309d40e88001066e22dc39689488e0720ec13a81170222029c3fc81d100020b7c083859906a21c2c18588b7066e0324396804b08321c0a156c11104b6029c08b87f910761bf40838113068e163c45c82ad065209b413c827111ba241c46a85c1120a1064341874b0ebe19b434289030aa21be43e885e7213a491e32b86f68ebf044405381170ff20b7c2ca894b21824274484863b0dce1f1c05191d88d07161c19f86830e0d0ab612d80a70222044c15683070616232c3a592470b0e0d4419f875ea48f0d1c2c786f523db1b8437b475f8e0e1c140de862f0bb61b5a156c25b014e045c08887f90b320d4415681d50e050ab612d80a71172045c08887f905be20ec083872b066e1cbc3968aff11ea0ab42e289068b7b1b9c48442ad84b6029c08885bd11aa20ec08b87f9020e22e416f872b0e5e0cdc3968aff11ea170c48287410cee1d7c0e2878d0f960d1c2c782ad0dee18ec32f89010a56118a2dec10704b6029c45c82df0e561cbc41d805b0b7a025a231c05d12260d7c23142ad84b60b7c05386fd0222044c1a38351213a24243ce86e70c7e179431d88d50b0a259c09281eb034a05341564aff8006105c4b8c0971293032402548b982221c4438789050b82241a2dec11104b6029c2cc83510b7a1c44381c625120916f612d8111014e20ec08b87f9000623d402d820705be1bf42ca8107022616642c783370e82244c348870312020d741b28add07d616f42ec85a3214a18d424047039226044c08a844b0a5601ec47080d7162e274212dc83b022e04440838113068e163c08a886f0fde0c2412d88b90dee1c0c32b8655112601ec45882db04e2017c25a8971116e21f42e088b503aa1cac39780970006171445548b7800207448f680968e07044c12d88b9107622dc13c84bb0e05247e33786f88e07044c45b870f0b1e0d1c37a86f70c5218ec088886f0612045c3f781070b320d442d3869b0c4a1ef445a81d5038a0b7416d888511261b8436c85db123d1b862c3833f0d761ecc383425b8222044c4378309022e1fbc41d859905c2096c45b827909761b844a486db0da612ec13c870d0b0e041c19f81c50f7a1a6433687068dc3044c08886fd0b0e0cfc57f92470e061d2c088811310de155c38681170fde041c92488b503aa10640e2876d0f7a1b8434d52498b320d4431252478e1a044c08b87ef020e166433686990f7a07144a4c1cd03aa221486d88b48e3b18cc10286891291096e36d883b04b61b4c38e4a258cb222c238ec6fd0226045c3f7899d0006000445585c510f9096e2c3833f0e0e0b8438686db0222044c4378309022e1fbc41d86fd020e16641a8866d0cf61a0c44b807d04da28ec36b86250bb622d451281d5054a19dc38e825a8dfb161c19f86a90e0a1bf2922c11702221fd40ea88eca487044408988ef01522292519c111022628ca920c1110226045441380a9106548fe40c80c90125451645b80a7120d42760538531121120ee0888113022a20ec053882c903f1c3c13c84bb228a1a6237ec58f068e1aa437a81170222044c2cc874b247a48ec40d86fd039a075440f90db12bd1bf608988a10b1e0d1c35486f512c614c4176811111d6155c188811510a2045c40d870b020e42740e287d30dfa48fc4af866f12c216fc4ab841709721db291fc107038a1ec408b91d91035427608888eb0aae0454428811710361c2c083827504f224544b085c112be10642e2861d12ae1ebc25c85e681f301f4136909d01f148f608881130d621ab4545523b8222044c3558a33946623c291cc029035948de1ea9133075e0d5c1b74e8184f6099a694c1d7035934866908d2908a63a02690c45108aa348291ac2b3040548ce0b8811ea463042c08480b0813f0a1403784c9013d48be2ee83aca45b00948ca522b89921202914c47508f60b62913c62f0ba61b62912c3af08360ec2911c5d30c521bb436b52218a6a0fc290fc62b2231487603480ab03e145ce163822b03fa080c2d0859f221a058c09781d70636062c8b9521b889601e290cc2c722ed485e116862d0cd1485646d850d0b421122909c20304f60812908c3d50755483e109812303e2059c1478162a2f7175c2d89198a18b17648625161862604c48bd84b6a107106c31a90830c6a42c48b08446a41b1194822520b88a610e215fc2bf04be08128dad1510ab60eba161c5dd06720b0c8da91aea4130e3c2d485caa40f16642c783eb23e1481616680bca40705f408f48fd892a10ea41bc111022a) (ReplayFast.packedGroup 6 0x40f2370c6d70da618bc8c346af8222044c0608a548d0f1ae4849466b822e044447f8823006224aa32ec6332061196e2ea85e587b60eba2f1c5d50b4515e62c3833f0e09118e2d3869d0b8d09de2d3869d0b91032e08981110182032c52a425b82ce058a0ffc279097641c20a2c1450d5e1ab4485414591e623aa068c7590dd1032e37e83470b1e07fc37b825b0226032c06880ad022202ac13b885f0b1e0d1c37b887505c2148c0a281170fca4924438841903aa1c4408a88250dfa161c083859906a20cfc383870508c618bc36b87930f2e17642ed87590b2e1ba42f185e510ce16141f881a500220494025800110b109de0688111019602b405581130b1e0d1c37b887505c2148c0a281170fca4924438841903aa1c4408a88250b0e041c19f827104ee1c1c33684630f2a1db4828830522a62184341887288c7044c0888115104a12bc25d886d0d0221ca13bc58f068e1bdc13b41ff828a044c06580d1015a045c08880ab0fca4924438841903aa1c4408a88250dfa041c31d81ff10ea148c17086e70f92179c25a84af097621ac43688730cb21a0442f874b04e215e20ffc1450226032c06880ad022e044405587e5249221c420c81d50e2204544128107068e163c37a862903fe195c32f865d10e621ac2d1902104f212ec28f86bb0bce1d2c1858337052a2a9a0ffc1450226032c06880ad022e044405587e5249221c40ea8711022a209437e810710be0b6c13881ff0e960c2c37d41ff8226044442f858f068e1bd408a88250d76193c435807b00be284a0a2c0cb01a202b40898111015604544128587068e163c19f85470a961394271886d0e961c1c38286890d0e118c43085d90b461b5c37b865b0cba21ac42f807b03fe017c0f68a0681a3045c088859906a203443fa81450832189447641458b320d4431280cb2482051492184bb020e044408980d110c61494370866b0e96152c2f387af022e1fd48ec88ec8cd7032c92081452486044408980d110c614942c38107067e19ac383866d103d1c2610f834912e119ae06581452486044408980d110c61494920854709ca138c47484bb0222044c4318587068e163c19f87070e0a19b434384630bb21b5c2d186f70cba18ec32d88cf0d2e239c02d893e88c7128c56f41458dc2044406880cb0226118c33581450a8e152c47486810e951b8608880d10dfa044c1a3858f0e161c344bc874b23da23c2335c11101a2032c92084b50972239c471866b0b7e491408888ed08c6045c3fa85c5117a0004025872d0f5e1872335c111022e1fd408988630b32163c00880150eae2392231c111022e1fd41a7c419082e23b42df88e2828b032c088811301a2218c29281170fea490408385e70f2615f43e4874920221e041a4821f028a23b42e085bf117a238c0e8827515fd05160658111022603444318525022e1fd492086fd068e16642c7861903aa118c31d86f714661e742f185e511ca16140a288e7069e233c138873715fe00443ab88e2869f0444089886305da045c3fa834d068e19ac008834f009601640008247024a22f2335c3470b32163c1a881ad07ea16ac09283650b95051608881170fea044c431834706a20174320866b119e00440d68119024a22f400082750289118e08881170fea044c43183470b1e47ac47886f70caa195c47388cf04e20b9457f846281a3032c92081170222041c08983470b1e0454054854d0fd203443a5870b2492228c20c86e10dea1bdc8d7863b0bb21c2492186550cae227c448807b0a3e12d402f8793141a1e0427584608e13044c06580a92492153408880d10e961c2c2c783470dc21bdc31d86f5235e176492082790976167434a811702261fa44518419020e16642c785c70d361eec2f385210a3e22747f2889e8dc3034413bc6fd04b71b4c58740d18226032c054859906a2034431288a281a3032c054858702260cfc38387050cda096c92182770a46229c35d80d084ef032c9208117022602a43f484190a9a041c40f425b822602a49208683112a01f451840d182260d1c2c785230a3e229c44f864f0ded032e12d859906a2032c312895e8197045412d885104ee258425d82790e8a044c4508117103604444758107068e163c1a881d508321f4c8a586f50dee18a406880cd05ca0ba406580cf12722474390865d0002245409290210349034608888eb02260c44370874a819b204420c81d50eda0cdc06680d10e5a1c2440c80e9012520460ea88108fa7075425d827905da1f4c408c0f301e203b419b872d0e1248fa3e9c2ed0a6210640ea84bb04f21db42be80ef01d60d2440c80c90ba109de3a2825b022a214408988a1022e206c08888eb0dfa16541a68107068e163c483827704ea09b41388915127a24e42e0868312be1d2c20c85570fa61bdc35385c5229619b44ab8531097220423e9c11510a2044c450811111d6041c31d86590cae25748a5852b096a46823a2c25b022223ac37e8113068e163c385870d12f21d2c8a586bb122109de12d830d120e09dc08a88510226228408b881b022223ac37e8107068e163c1a883370eca1cac3968709116e1d643a2895711722454000879f12ba1f4c37b914b0b7e14c43ce814512be046420c85e50096247400881ac9173096c186890704ee22e2186c11111d6044c188830d0e961a0c49e49078226096c450811111d6)) (q (ReplayFast.packedGroup 6 0x1fe416f883b020e1da43b28337014622dc05b87d10d5e01740538111117e23d406585e10c36170c43040b7822e0444357805d014e1fe416f80cb0bc2044c20984190d2221842ff860310221614009915480bb1abc06581170222041c089811511d6214440d82e5016e017406b87490e1e12ec07792230af21d2c18880cd01e6257a077c11510a2035c3a484bb0e1e017417281171036044447586af0196041c08983470b1e060c4af87d303aa10640668963062203bc07586f30e961c7c2e986b90002000c48a914d12ad060e08888eb0d5e032c2c38113067e060c188874b06671c14383830d8c5e40ca0c1c11510a2035c3a484bb00ba02dc17281171036032c08380f38e1e17843d6869b12c61ef430081c5039a247206bc05d016e0b9408b881b022a214435780cb0bc2041c18680d712ee187c4af85c1122a00044cc40d78d5e0c3402e80b705ca045c40d811510a2044447580cb0bc2041c08992230af21d2c385881f12be075406681c50ae612d43e5895d0dd619544b1405d816e0b9408b881b022a214408888eb0d5e032c2f0810702260ccc136827904e21d143a489390d061d2c2ab80d70cae1964408895d0a6212d402e86eb0f161f2400980150bce247434884190c06257a06bc11510a209e43a4826d0e8a09d448a8331019616541a3858f0b8243cc4af86f30f62204205bc11510a2032c2ca83470b1e18ec05b89630de6035c13682790e8a43cc3a440d781960d1c2c7863b016e258c37985d3022a21442ca80d700b201744ae848b090a16bc7fb40d7822e206c06b891d039a0b9408a88510d5e041c07985770ae612ec47087490e820c3419b40f381960d1c2c7863b016e258c37985d3022e206c06b891d0026073408a88510d5e165408881130f6e255c07985750a5e14ac390869112ba00041b28915090218d48a640f3822e206c08a885101ae24743db895700260734172811111d61abc08388e10b1a1cf43a080010e5e245404985c501d61d243878336816f045c40d80d7123a004c0e6811510a2044447586af0a620f243a484bb04f203cc02c87a101d602da079c3c90e9218f44ae863f12720454428827901e6045c40d80d7123a004c0e6863b05ca1abc06585e10b2a0d341a3858f048e122c08c83650306255c45b87508793045c40d80d7123a07343d8895f0e1a0b9408a88510d5e041c18685c10b7e24544ab8275116e0cda079c1171036035c48e81cd0f62257c009811510a2044c4ac802f01e61d242e091e5122903ce08b881b0826035c48e8013039a18ec172811510a2044447586af0b2a0d341a3858f0c7e18f425d8279127225740798059048e122c08c8359079103ce298870d0f4203cc3e140d78c760b9408b881b022a214408888eb0d5e032c1a6834710be204438685310ca20cc40e881d5122a257c2e086030e92256431f84bb0826005449c8125048e016406b87c30e7a03b439780928ca3217c4088531022e206c08888eb019617842c385990f62257c30189590826005439f85970efe011c1e380330ca11cfe08b881b0196217c40887b112be180c4ac80150be617f4172811510a216541a683470b1e1cfc489873700b2017449c824112ba1d3c24247b18a621c34172811710360454428811111d61abc06585e1020e044c3e984190e920c344cd87af0f62028c39681c5104609b448a87450b8a1a0c4ab874b0972155c3cb485f85ca045c40d811510a2032c1a3858f0c0217dc30586f30c0e257c4ac80150a5e217c39f80d700b2229c02d8938914f0d341a384cd0481217e08b881b0832075406585e11033028c30d4651873210144ad42e58d5e045c40d811510a2032c1a3858f065e0ba406782e505da247449c89630c0217dc4af88190002000c328891512ae18ec4b386f30c6e453240cc1171036106406585e100961cb43d7861a8ca3247406585f71272045c40d811510a20004001891512ae049408e914d0ca229ca3e7c6eb0826445230fc1d50832187a3c6c113022e1fbc45086af019607340ea88850c0221823c0c5ff24751df620c87cf13351b8e20980150f261df41e340438222044c35780cb2446217c2f280a90af21d2c2a5870b022e1fd429292410c76041c08a86550cae01ec47388cf096a017413880428bcb1abc42f92410196488c31d85e1022e04440838113022a1fa443185790a9a1d2c38586e30caa195c03d889f1122147c25a827100be010e50d84ef09da283423085d50bca1e343c089a1043e1e4c02180968dc7044c08b87e9248228cc91d85230dc61f1c051899b1146170440c887a90bf032c911863b0d5e178408b81110226045405580ad0fca20942bc874b0d62217c43a82e10dca1f1c051899b10e2170442cc81910b1217e08881150226209432a865700f621ac42f805f1435225608881130d5e032c91185790e9621bc184883b0c76041c14b923d0552195432b88b1112609c402f876520920872430c111022622d40538904903b1abc41d81170b8216fc43089950002001c40e48618222044c43e80a7117d208e00082750096033c0e2481f822e206c08a88510b82245440cc00113291d26357874912c12046357811102262a2a3abc595069a0d1c2c7805900ba016c1208485126d1d26088811322891d163578111022624f446b80a911291bf606585d30dae1b64302c5d30c0a) (q (ReplayFast.packedGroup 6 0x44c3f4887b0002074413a811110c615342ca81070b1e1ca439683490e5e1dd43d7861b114616fc44d896d09720e242be809706b2147c02c848b113d028e02286af022e04440898115015a1f9442c8824808f1abc02280a70196178402385c50146045c0888107022649043f488631146226c2a687110832266c25c80030f5e1de42f380d70711028e02286af0196178408b8111020e044c08a80ad0fca209443888650e2210644cd84b900061ebc0518779071202dc3cb80d78a42430a05bc0450d5e0444089854b0a8e1d2c340886c814f04440899243015a21ca023c113008e17044524047808a1abc0888113015a170443940458d5e045c089804511421fbc02381d103aa21f443080d70196011402386af0226228408b87ef03aa218405b878d102207344428603115a14b420985fd0be6074443e8331066a04444378115105a1784083833f0976029c04a807d01da225c2f3876f0f9219940c18892814f0114023878d1022044c08b87ef039a221406586af114207544308603115a14b419785e10e621d6405386e8819b03a40788613012902de08981170fde074443e8115105a000c2e188aa808f044c022811110de045c3f78047006248044474047808e044c02288a10d5e04444378309022a20b408383470b1e02dc35482970de618ec2bc874b0e1622543a484bb04f203d205bc113008a228408a882d022e1fbc05b800110fa033416e82db110a25ac44940cd822a044c022882d008e045c3f780b7000221f400188ab0b8a1d2413c870f1142044443783090196041c3959051019a174c07986b9229903ce06585d302260114450811110de0c2408a882d0d5e0d34083833f0e96489c36c85570c6e03e41318896819b04540898045105a21f445585c50e9209e425d83470b1e1bcc31d869a816f011c05b8113008a2284088886f0612045c3f780cb0b2a0d3408380490e5a033413887490d4e03cc4a59223112625e416d833684e3044c08b80450fde02dc024872d008e2284088886f0612045441680cb069a041c19f870f04f21c7c19b807d05ba0b6c44b88851126098c2fb8607030707dc2d140cd8226045c02287ef016e012439287cd0e5a2284088886f0612045441686af0cda03343a4871f00fa01fc076889711661be4344874a819b011c08980451142044443783090196041c0798183066e0b7416d8885112617dc30380cd0cf6168a0c1c113008a228435780cb02221c44385897910c21d2c2e986b90bf6168a079c11502260114416826d04e2225c44986830199011e05b8113008a2284357811110de0c2408b87ef102203cc2b6852d0a521a4445880a7008e1d2c369818305ca012439282a30f9a44ba172c115022620b408b87ef000622ac1af82df86ca2b72151c0a702260114450881105c21c34088886f0612045441680cb0bc216541a681070e4e1cb43ac83370dca09e431d86a70e91060e02386d30222044c35780a7008a21bc0748a3a808f044c08886af102203cc2968691008a161c19f8047115e461c382862f0df9011e0898045102203cc29488b102221abc29686910ada2284170870d016e21bc1848115105a045c3f78107006603e444b86830e9209e43b485970f0e01240238003002222ac4b4839907f903ce40880f3014f1aa42c3833f0222044c3578811008a029c45040f38226011445082e10e1a02dc088886f0612045441686af019617842ca834d020e1ba43df87c90f961f340e2826d04f209c444b874911261a0c3a585570df2179c33684b5144a1a9a05bc113008a2284088886f0612045441681170fde1abc06585e1020e15ec2ba841308321a4443086030bfe204444380b70dd21f2c0e2827504f221f406bc5c10e9102de35785870222044c19f86a9014f1ab402ec7050e95011635780cb0bc2045c088805d1076029c3fc80d701e602dc19482a3060e1c0c3a484bb0306204484e879d0f8a1f1c3e5872f0b2e0b7c04b8709012a0324206899100890b7e357805d014e044408b87f91076035c07980b70652032c2f082a303064274408879d0f9222dc47a87c70146000445f85c3133621820c1c6af00ba029c06b80f3016e0444089830b0e960c1c465829f022e1fe416f80cb0bc2060c43082e50b0a181c2c38351067e0f2638287070e2e06f2172c4190026060482687a70c35060e08881170ff2161c089833f0bfe17ec30088fb005e1c1438380150e2e26b2079c11702221abc02e80a70ff2032c08987110e1a218448485ff0c0223ec017801512dd035e08b81110d5e017405387f90196161c089833f039a07542c288610be6180406b87050e0e03be31786d681af045c08886af00ba029c3fc81d510c2032c08981cd0b0a180c47d80150c02427440885fd0be60b7c41d85e1069a0d1c36981450f3a273c3e48945033e1d0455889130e6e0a942d1805911aa2b1c3168246816f0444357805d014e0b7c41d810702260d1c2c780b70ade15cc25784b5097612e448189010e9223d434087330e9607142de86a9247a195437940b782221abc02e80a71076032c2f08113016e09b413c827111ba1d2446a86830e960334408909d247a1e743e480d70aa2240c342881d0ebe218206bc11702221abc02e80a70ff2041c2f38419103a2182066c0cb0b2a0d1c2c7894b0cae489c37940b7822e0444357805d014e) (ReplayFast.packedGroup 6 0x181c81e870480bb0b740e681c480b7010c3578045008e02ac0888115022602b441282790976045c3f2870f0196178408382e10dd207143e481d5039a179c43885850826180c433404b80861abc02280470156044408a8113015a209413c84bb022e1f9438780cb0bc2041c358854b0616012c43a852305c21ba43e487cb0bce07142098419039a219c43886030b09012e023830b008a152c35880430d5e02ac0888115022602b44128279022e1f9438780cb020e012c29088670bfe182c438858503aa0b7437d404b81961abc0228047015602b4024830b0a961ac40218111022a044c41284bb0e1e041c3b587cd123d0126089811702221f94209841910ce17fc438404780861c3c02286af0196178408b8111020e044c92084bb04f2011c31d9223009202a429287f50af21d2c2a5804b0006105c06b80950bce0cbc0e687c90dd616143008a328097011408881130d5e032c0239223009202a42bc874b0a96045c3fa85250c76010c92084bb0e1e041c02584130bce1eec02e404b808a1abc02480a90222044c06580470b5a488c2bc874b0a96045c3fa85250086490413c84bb0e1e1784472804b012a180c2f8858505d2004c2c6805b119e1e8c2d1865311cd025608881170fea041c4769245083202da025c11111c6045c3fa84bb0e1e000405188bc8093032c02392230d5e0114920811702261fa402480031136012c290851f09ba22741af82df113d012e02286af0222044c43181170fd249040658047244615e43a583110a9a18ec021827909761c3c083804b012a1eec3de85e7038a104c20c889d1146180c2ff8886812b12ec02ec66f0d2d012e08981170fd21abc02292410092000c44d800110f607542e188a28093044408986af0196011c91185790e960114431854d022e1fa431d8043248209e425d870f0bc2041c024804b1146017419781cd10fe180c300889d0f9e28ca02ec113020e490408b87e90222218c2a6804b11460c440668413014e1e0444e404b83aa1064066404982261abc065804724460114290851f09b6137444e8aeb07a60d8c56e4047822e044c02286af008e02a43f4924101960d1c2c7805d0a46148428f84d91466227444f86f30bea0124000809710f5012606586af008a011c0548113022e1fa402588a308320754021924104f212ec2f0804901d2025440c8734812f044c44e81170fd2000c44d835f229a0d9431a8aca8093045c08987e908320754024872d0f5e266a02ec11702260114357804701521fa402588a30a9a010c92084bb0e1e032c2f081070ef9012e08980450d5e011c054854d0086490425d870f0196161c0888107067e03cc078887b01f215f42f38349043e1f2404b887f009622742ff810100ba28ca04bc0f3022e044c3f4924104f212ec2f0834d068e1804519866511220494123805901ea025a025c11702261fa40e68017009603d600180f4820303cc2f081130c0617fc44386e9146503e602286af008e02a408980f110f6045c3f4841701eb170c44d40f181961abc02280a901e6045c08987e90a9a010c920827909761c3c2c38111020e0cfc0788413113a17fc51980f500bb1aa4355805c81eb02a408981170fd2041c920854d01e603c4209889d0bfe28cc3018887000207442f080a70dd203ac3e2872f012903ce08985230a4228cc2ff889c81e300040e880cd819a15f41a48048814f045c08987e90bc2041c2ba8413113a180c2ff8887146607143e586e8808f010c3578045248209e425d80cb0b2a045c08881130b1e1fd44318525008e22f400080a70e9603cc07884130832239447686030bfe161436982e90026273c3d1858d07ce040447340a78222011c45e81170fea010c02286af0196161c19f80a70826106447288ed0e0e1c142f885ff01dd029e9208111022e1fd400081d10226218c292827909761c3c2f08107068e163c38487cb0afa139c3ce8a330de61ae481940478222045c3fa86af0196044c0539245039a161430188e50826011c07940a7808a044408988630a4a045c3fa80430d5e490413c84bb0e1e032c2f08107014e1d2c2a580d70146238a079c6af008a0444089874b01e2152c43185250086490425d870f019617842ca8587069a041c1a3858f067e04542f387c90f3a28cc37985d3244e1b6431b86350eae174413184a7226903c61a3858f0d521bcc91d40a38222045c3fa81070b86028a06bc003082e02de384857c814f011c06540a38efa23b2023c587067e0cca021c0450d5e032c2f081170222041c0898115008e02a429280ab0fea20cc47780430b8a1704471834f11da491425c871113361ebc45b85e704da152c15687448087011435780470152044405588ef022a20cc08b87f50196044c45e80010146488c2bc80430e9648ec4ce40a38d5e011402380ab022a04440548833022e1fd400081d111de032c2f08595069a044c353834f0146012c0088013002a1614472860b0bf247dc519867b0cfe19f43178145226a28ea051c111022e1fd42ca834f022a20cc00081d104ea163c394872d0e5e1dd43d7879f0c36239c47685bf11c612e41c481d3012d011e02286af0196178408b8113014e179402380a324821fa406b80b70832105c45185bf113502de08b81130fd221ec00081d1016e012206bc11702261fa408888630062480444440b7822e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cda3c5c5a50b4e33ea3c3c44b094611023c1c5110cb51e0628883ae8eff031c03d477d811a021a3bcc115068e044c1a6852f847e01ea172c52f05c91dbe0eb8339038502d63b4850509f218f2041c0b5010607ca3b4c3b10bfe0eba040c067010210da175c0e9054a02bc2e881f303e202d40bc824d09b20baa3b2c68f063e46223afc3c50eaf05f458b475388be0d8a3a8c5a71da91d3e2d38faa8e97085c0f846af8b521aba3a4c58102091d160b985d081eb03d436c47358b4a1cd2398c5a50e611d06085810d00c51cfe2d2873e8e6b16ac39a473f8b4e3b9a39bc5a71e511cd62d38e968e13169438447338b4a3c4a398c5a71bc51cbe2d285a71afd1cb62d285a71f491cae2d38e6c8e53169c6b6472782f20552392c5a50b4e3d82390c17102451c7e0be81228e2316942d38e408e13169c7dc4703878a05f400f46fd84363fba37dc3c506c50bf617e81628daf114c36b46f988a611446bf46eb88a611445fa46e584262fd2371ceab02fa306236bc4511a8d1b3628883b08d73084c09046b189a6251c32446af8b4e16947c446ad9e1e38bc1528f468d571b74872469b854e0552348c45f0d211a5e10b80668d231b7449d4689a43a10e2342c08f0d07086c22a80668d03114c1b0467f88be3ee233dc2c902c519be22891468ccb115421c46578a460eb232ac0270056150c0704653830e058a1f4c3e905b119462ad91028c9f036403a463f8282048231ec33105b210041d6461f8386058230ec48110a9186e2de82468c27059c09146078b3e167415d820506360592302c6890409180665a8451196117fe20183308bfb076c2fdc027209e00b217bc2f7034917de4a9802a89870a1426190248beb031c05945bd85f20bdc2de834505f20bdc02a80268be71b7435a452b832614aa2f3c2c702c5179618d80208ba30a940aa45c1877210622c6c3eb20d902e605c858c8b7f0c8c34645bd805a109c013459786260b5a198c3cf06610ca68ac802a86170c2c194458d85e603822c2c6c505ea1bca2b0c3b1244a15822bdc933119a01fc42545798af2234c03e884c8af3020c04088308aef00a417e802a8adf11142b784488aeb0c840824573822a044c039457183b601522b7c533091506860d0819905ad15b60b3828f22ed155e15281f08a57031c01641d183a214ac659844b0b3e111425185518b72340a2a6ccab08a2329a295cd0108a233c20e8c54d0a5632cc4f485b91a06148c251859f0b3a0ebc1d681d109e613fc20082d90d3e1a2c8df868e8a5714ac2a6cce70b4a433467c452b8a5633c22a5c4c900e514b6299853b075d14ae2ce8525a1aa0ebc291c3b306c5147624684368a3713ac1d044e7842a438a26ec08d00ed12d6046800e89130b241a0448782ce467a21ec50b03a2420c1d84335866a07ba20cc4eb073d104e10a884e87fb0b1c10143c98912162424343c7894611121c4c167227d0d3e1538a8686930a947f5433584921a3a199c48d04921a54347433187b20b62197c51700850cae15481f08653322422f8cf2864f43ec2404311a04a0284261837c861711442298c8e86130ecc174c37f06bd0b9608786e283ff04340ff42e18b6a4582135c2db04d50b7e18a919685bb0e2c8be40a78836029a156c62b2165072e0e5861c80930bc402442a384fa476a14fc3d32369014e4988052808b12ec02242978a6247aa138c5b5242d09b62d987b4843f0e5c90641d5831e45ea0e9c559087907462ec90e6837b0b1c06241838c7243b20c0c5310f3905162ee83ae80b716c402d410185fa48b207cc5b123bd03d619291d481e716bc86540f18a82453a077c5dd02c9035e2db836e819b15144a840cb831e04c205bc2ff015314f437a40a78b16164420e836f06da16cc24240a3867a0d2c13040978a3a15fc28d40958a6e1bca02ec2f50d7e1bca02dc19f0259012e2ae870480931b340ad82d0808f1bdc81986f2808b09e434c40438b0e0444089833f01961abc025874b00861c1438385d301dd010e08881130d5e012c3a58045008e02b405580cb00b6012427285710ada010c08a882504f2045c3f2870f0bc2041c2bc85d30d7218142d188670c0e16140178017136a0f1c8bb8783135a0a7c02e405b8d5215e2024c11102261abc025874b0086011402380ab022a02b441284bb022e1f9438780cb0bc2161c083833f00b60c9c04b804910ea1ba43e485e708261064206886710e221a42f886e10e09012606580430e1e1abc0228047015602b408881150226209425d805b064e012c3a5830710ba025c0248753053e0cac08b87e50bc2161c1a8833f012a219c05185850c0e0f22051c017030102562fa860b0129025e0888113068e163c29185210a3e21d4433886b0bea181432786f2812b0d4419f81630379016e08881130d5e012c3a58043008a011c0558115015a209425d870f0196161c19f805b012a161416e80490a46148443a88670c0a1c12024c7cb0bc2044408381130afa1ba40248874812b044c08b81110fca041c04a857d08261064433860310e1025608881130129016e02186af008a011c0558111022a044c056882504f2045c3f2870f0196041c02e858500b60256291852110ea182c433405b8d5e044c0888045008e02b408380430e1e02ac08b87e5022a209413c805d0b0a012c3a580cb0b0e0cfc02d88750bee) (ReplayFast.packedGroup 6 0x32da14dc5a7206e0a4e4538fda838f04ec24390a28197032c2288293016a071c8a3829b0a5e09a415288d68a5f3b5c175c7b1228e3c6214dc4510a5d071e0658293016a176c0568451038e218c0a691471d0e16ac436914715d21bec0ea8fa6838f11444318413228e3b5a065c293016a0a6c0e382eb015a3bcc7d88e9f0b56213c10385c101963f42175c0ad1de6341c12980e910c62244442884f0896361c21982070162031c03c41c7838e0a6e056829a838f0bac0e38495129a226a0e3cef31f62071c5e542eb85d6125412b88850b7232d2175cef30f5e0a3c8bb912d17950a4e05a829305d602d419a8fdb0c0309a41528f32866b11448e942eb8cde1144431889e85373bcc3d88f348527251c7ec40b585d602d4149869d0b4e18bc0f5894d228e123422590570d1e199c380827b04c10a4e17580b5052619bc31784eb0b821cd40418717054a40cc79442938cde13ac2e0833501060a940e3873f0e2e3aba0e3c4eb01060a94149829b051e25342499231228e094c42781412146082409d81c7035e10641da881b155621aa19acb7b177e1ec42d2871717150cce0d7881a85d702d4199866f066a169c31391470896114c33382eb040e213c69d823b1cc10cd60529147066a112c2298ef51d4236243d8884f0b563cdc103885f00ee01e40978131051206342a6d0250b12038a199c66f0a9a169c313869d228e112c3338207066625322a6d147089e113419a8b1516263bd412987af109e253414d82930412124c5e68141214604ec0e388b708310cd627582a901050bae2d382ea8667123419a42eb8552252a05ac951016a0bac19985ab1d090cce175862f0b461f0c3d88ac31ca90bae31786010b4e0bac2a6833285d70bac2ce8751175e1ebc147825b2145180631785a30f861ec4769454d88263fac1528ea686673c5c3d88ed485d7114410a8647086e0ccc0f740b5a39218042d285a70b5607ac21880a3016a14bc22984510a9a1cd4175872a8a5f176429240a38c5e164424f83930d3e1a3c34580a30e02257205ad1c90c0216942d385ab0bb207ac21883590a4a114c228852f016a1edc3d887451dcd1ede39b8cc7186a1d7c5c546018c02169c2d5886308a611444ad87b68c03169431781eb0c02164424f83930d3e1a3c05191b112bb0984312827d0b9d18062d385ab0bb207ac218835910c6114c228852f016a256c39f860116f61d7c612495b84a6112c68080e9110a10cc05881ef018e36044acc20700f125464a885ab0b4e16944a38faf1d3a3f647e784510e8a218c799495192a23ebc77887b11e66407c3138fd912af114443149518552474c225845112960aa43d78eec9297189c3338949840e07c24a3c2a909da020a49fc62723dd24f637690429273176c37681930c2924de2ed87c68cd31764314866891cb18a447247818bb21e02366c5d90d991df6074877c92670a3c134410d8216043403249318bae3bfa495c109021a0212385c42512291ace385870d0d65247e2748fe691131a743338889098a1644231891d8b9a24560f386249227081c03448f58baa1eca02ec8f5128a196c29b805c91eb17740c988f48cc3189c34e86609223095c24a88849217175431249098c66407a483c4511ec924160cf87a8920708b4098490183ca015245cc5d5117123fe274920a91f708b407c46698dda19a247ac3db0c2923ce0da8cf091e316e479148a785521eba334c6690cc614b445340ad892a095c21d808b015a09a2477cfdb0c523f5a476c2a704d123ae314903291d30ec4473c4d324152396376866891c716e47e648e18bb228ba46ec3bb1841235e2dc8ea691ab145402148d38c4e2222467c5d72239233615387ae919716542c784810ef122fe1d7804307ae0b62041c083087522f62de82409173100420182d907ae13ec1d748b7876a1db245ac3bb073d22ce10380f891631b6c30a44998f1e1262457c13903e51fbe3d4869d0fde199a456c2a71ff50cbe19f858f068e0b4c19748ab89d63b62453c4c7090522962dc8fb091470aac7fd48a18ac61c1244fced3113b16e47d6489b8b723b5244bc2a904d1225675688938b723cc2448c45310c710e44318362911f16e47e047cf8f9e391a2b6c56d03e1222634e86670cc614f42414887840e0482442c0e9011521fe78d86291e2d21f61c986a30b8d21ee276886490eb168434e90570d76198a3b2c7650d1521ce103812290e31a7423185cd10df079c854486d95d2317c8dc8f1890d7113c226876c90cb0aa47fc486389a61eea430c53f20d9217e0c5904a90bb051c2fd48598c4e199a428c5b91bd521364f491b917b9212e09e813a907716e46c146678d3a199a419c5b91aad20c60c687a8904b114437d48238b723c6240fc18d02612076313869d0d15206e2ed8164903313bc1cf4811878a2c5a3fac69d0262199c3f7c0b70cc51fa61c886248fa7176426647d18c6e40823e7c5b91c111f362dc8da28f97085c8d247c98bb628ba3e3d1b9031a47ca3e2c5d90169110629684408f87176c78a47bf8bb23fda3dec16706a51eee1d981448a5f04542c7834702260d342ca8a15090214ba3dbc5a71cb91ed617782408f630a943d7c25303e51eb60da89908f4f0dfc22583608f430a940ab43e987c20fa23cfc21b08be3fba3cec17302a51e3622f8d408e7b1dd439e47378b4a)) (q (ReplayFast.packedGroup 6 0x9ec33d85e52031157637685d324461b442ae85330a29155612e822304010cde225807681ef155419b874301ed038e03980770a7e038a587c62d04052c0631c9085049208042bdc207127d15e62bc857a95ff14cc2ae82d8957f2afc565cacb09d613b47bd4acb9f0a13bc7b84abf9c5e38942748e2295572aac6fd8df509d237ca555ce8909de13b47414a8b831e06348db83ef0836407251dcef11c1213bc76948ab91563b8c70284ef1da122ae45584ed09d2380a455c8ab1c1d241e31c84468a5b14b44834a33883e43f2512c5d7234d27262ee8160933b421c740834085fb0bf405e499b93323b1476584551a5d26664cc90e11a65266622f84531dbd025e1a0915f012e145c29a922e812f0d048af809692f302f418e820492db062c11381630b3a04c24b3c639040115160668545128a038a4afc2c702bd0b86316822d04020b84101494d8c56111a4a5c029084241b249fc08f00cd241e25e85608cc714cc25e855905b112fe25f8370850309ec140866290fb0b443c6c317017d12fe1b984bf088d1dde1b8836f097a462a333c3d506dd195e0da8edc8c3711443c645ff89da3fe20e8c1d71295071e0da8efe8147169c3bb405d80ba071c05180f50a4a0fdc22887ad127d028e2dc80b7014607443e785250896114422989671099074605b85b901461ecc31985a30b5607442d290890a4a11447e581730ccd017602e895f01ea16e40e383f70a5e100405284310c362c1c681899110c606bc2288161223640647eb91cf21b6169c43e85fe8c3716e429787b3121216ac0e8899110c606bc228816112da44b4333452f816e028e7b387b3120e149202ec1c70b7202dc02e865708a225340518f670f663d9202ec0b7038e16e402e8979154e225470a87b30c6618f42d1849f0d3e16ac3b2868f14b20b2c297825d0c3525e62dc80a30a4925c61038161040206bc4b4c2490275028e225845108a6213442a80a30f9e259e7eb822f10ed028e3d98633121239141fe860724324434111802080bb38747b38abf1dfe1ecc31e849f07261a7c02e80a30b45071e0e385b912ce16e4292845112da24fc02081b500760fdc07a496798ee1ecc46b8c7492b705c4844484d9b061ecc6c041c792be071c09c85b9016e21344318451127e25b407480390082256c63a484d826e04e42dc80b7109a25a44b3886308a225b4020803900fa00224b3c97112cd071e0e3895e92b7169c3d9901f200a311a0e3c5b9038e2244431844b08a224fc4ad80e9110a0214219808d0162031c03a41c78b7202dc4b481c710c611444bc91bb1eca3914580917292f31f3c58391731ecd25de31986271ec925c66818cd30b5624220e3c5b910c61144333896d0282071a4b6cbc70f662f124b3cd0319a6328c4b3863307fa486488682291a5125a62dc889112b5259e6818cd30b4a2422426cc4318ee302c88689092432075c30381c2896f081c25b47ef847612da334c5ad0cd102de3f7884d016e17642ce8253109e1ebc10382a7025634123f7c84d0fde11442ea85dd0b3a02dc129808320a638547938d450df630cc85780d9025e222643b902d00e51fbe2ea85d90bba16842ce80b704a610c41ac88951e5e42bc3f78888825706d4844813b02ce04f4095496382ce4222426c8d7109a02dc129893f036a42244278167040e04ec09e911092c303642fd484d909a257e4a688d788a21492426c0b7109a255c05b85b911ae25844af85ab0f8d258602080f50f5e0fdc1479023007521362dc893f1a0627a42d591bd03aa21348cc8d0519f2059c1e2913892bf31d48dd8c7692b7360c3d989571b0124fe2dc893e928f094c4a3493f9a021ecc68148d791ae2f120d5c59f035524e62d68938887b176421e486f8b4e24fa330c5a70cc11f0e2ec87c28cf7176c33d41cb8816072a14fc5d5053d1da6141814a81471d942d280a280bb167c2e6805d10de171a07ac3b1075a134c1d9895a816f02dc3b480f50bb2257665488ad1d3903d604182530b7232a474d8df7115a07cc74e828f0a2218bc07a80c48ed302dc3b485dd1cd51da63b48e6a92a30a3c062454b81b2152c43b494b818a22de19081c28ed3218c22886678b723a643d98e9a8c7b18f42838768816f22dc4728253129605040908215040e25442ce85a10bb217542dc8f271e5e3cc4333893f089614f405b86f5019a1bec1a285fb1865256e21d835f12b312341bf837c92a3094c4a58141024208544a6c8950f663cba4a5c14103e60a3c07781af027523960a082530f5e428c0a7813a916f2de445b8b6b166a094c42788e51711251e42788e5836a04ec08d9088916f22dc5b548d78bba1ecc5e348b7882617745e287b3113716e45e3487581b202f2436c285047d1ede2d388748ea30a3c4e446cf89a6031231ec76909f618f2065c089019607ba297c511142d13760ef82ff0351121e37686ce8853031c4ac42eb89a63fe214dc42921b5096e147825b0245032e10384dc816b021c063808d00e902b62d390368107032c05a829b015a0bac75882a501063b5c275848681070a9404184ed0e563bda175c5a70f6214bc78c82eb0896213c3d782070552170479c88e51e5514be3d8852f1e721cae2ec90a48a5f1ec427682a91ff2332214dc5a7206e0a6c24a8257227a22142dc8cb88537169c81b829b1dee13b415484879ff2) (ReplayFast.packedGroup 6 0x42762c38595094e181482785a90b3e408c22347078b0e163c19f850b0e0e4312826c9dd13aa278c04189de8c0b176c852858f068e413c2cf80470b2a161c164904d00861b442858605094d413e2ca85870e2e413a838c5870b32128c1be91850809415e1a8833f2033070c80c4ad7878a0d7a513c34d02220d1c08a82470402289c5608a67140e086c2bc4a8d94ae28d456b808315e129865468a7f14c226ac4ff879f147d413e38c84a6a09b176c2cc858f0c6e426c3e8903307d616ac08b8113068e0d4491c867a9523095c54849178c6e0b24102490d8592421a47bc9a100822742464ca6d2052283a41ec5ab02611fee48687fb000620f2445c04102e21ff2405c11702222322019c1170222044c019880b11ee245c009888a91ef00c401a88f6a097134c1cf83a107ee00ca824c50d0a222bea093d1f3024e47c2821c92323e526061a3833f0a162604021503d84263fba81ac595069a16641a885a70b4a16ac35391fea047176c2ca834d068e163c81090a50b5608fc2b9848a942b085450a498193020b3a808c71905a540160888113017d20fe089811508e201d211ec351069a052c1a3823d022604545408a0d14d6262c50e8141107d3fde1e989409fcb085431f4f71869a0d1c2b9861d0b6e08fa76cc32f0e2e47242974ea789a602fa744c5d322393a061c790448c3b16542c7861c95f747ec1974ac58b661d9c81b85d90a5d0cbe2c3832e90d30efc1cf480395c6284457d89c3159a1fae1dd87528fcf2b9c5068753159100ce08b81110fd600cc3f380190fe200dc3fe47e7822e044408987e7006e1f92019c1110226005c019801510b51fae3f5801510d11fae08b8113100600643f54aaf8b0e0444089858f141128863178836943b2ae4506821715cd282628980be93ef262c0478a0c93a7274c4be908513a12236129825915891f6e165850f0085001e0da8aa6800b001c00287da90d30444089888d006221a24c2c635106d23662c383470b1e0cfc46c492393d22a240b39089154d2326491880700662322297c587068e163c19f852e930304440898347067e19cc8b348d985aa146402148d58c6e20de2e99118905f094c86e480f81d2044441b88d88cd7045c088880f0cd51f5e4f7845f13a118262c381110226163c05f80bd059a144a297c2cf11a906ae1a6834706a20cfc55740f582ce2b3c50440978c1214bc1d181ab0bba0d642cc858f236e059c1d9809701ea261c4c1898111b645ac4c680b7131103d63eb85dd214628fc46d80f515051f5e2ee8a61147a287446d916b14da02dc533409786a20d340a584d3012e1f5c4eb8a1d1ff203a4147835f02ca06bc01c8003000a20ba3ebc117022204541af90a3023e27645108005000e03a43eb4097814a134c2c3898512fa26044fb8ff913120a3c0918207012d27de0918207042627da304c1ab06b216642c7912707d514be0d5804302b60d642cc858f236e18240c9852e93ef15cc4bf452f8222044c05f901d00860a3c1a3859906a20cfc1bd86250a5e0b4c46389f71462017457749f793b2288451f8a830bfe2a52297c351069a052c1bd837705924614740852f144228fc53e8083150514be1d9866d06b21ecc465852f13ee3ffc516452f8a5e2bba740c34d0b2a4294853491193b2288451f8a7d1506244454846098356010c0ad83590b32163c8db834706a206b430480430222044c05f901d1d0216541a6835123023a9c81b8e889d4f16541a6834706a20cfc169862d1d131a9c1bb8e8782961732740c347067e472480082d2955f278c58b89be934726b44d789a3134a22fe1528ff88cd308ec2b945f98222044c1a3833f0746010c05f911903f20b3a138d001133906ae1d981270b1e16641ac83ed068e0d440d485f90c12182c30181ab03460ba41ac858f0b320fb42ca834d2232171c35386330c6218bc45f41ab86a20d1c0d181a906b209c4097823b035509c62ca858f024a15cc90f84830cd209c445fc5950b0e044408983470b32163c19f82d1117e281605e8516835706ac88c41279d020d640cf92071d12059c1d9811102260d1c19f8a05024e0ec40218a7b0ce60b3c1bd88c694f7010c2ca858702220d1c2cc833f1d0d049e1ac819f240e059c1a3833f0a1a142c16a8a7b0c720d0409385a294f70d64903850b0a1a134c1a6834706a20cfc7538aa314f62a5c5208ab1055216e42f98aaf23762aa2753cea70ba21a6c52e4ea794861d1c5634a0586b23a845028ea7150642244f14ea79ffe0d341a38351067e27448448a00940b0d341a38351067e2a847ff8a049d431654089858f022a15cc03a823b09013a262ca858702220d1c2cc833f074a17647444e8187660d1c1a881a50c12180c7404e9f89a60a3c0214e8980863a1e06e82d49d030d341a8814b06be0dfc2e54e6d9caa40d487c82d89cab11dc23e82d89c8314ec2424e2f8b52173229ec5ab0a7938961dd8362962b16ac0a38b148a7b41ac8ba813089eb1bc437b84f50a7a241a711c2f505a924b6383892d0ac6231a707c31b062a0cec19c8247047a18b41024e03890642d42424791856a457a278c7930f2213c26f9c31304cd378e2db812c9a8f13ac0584cab831a057a647c1df21fd2f362ea8524962b07840964b1383ea241c03880c2929b0be4072474385f2464a235c46b1299165e13d85968bcb))) (q (q (ReplayFast.packedGroup 6 0x2992461c85b10c600ec461916b1105230e42d88650ef1220e08b8113118521963f989a490b7216c441803b0d6e1de42c3858f0a3228c443283bb148e2784074891b015e18e422480c9003212345068885205209245358873040121961a6834706a20cfc43288c5148e2974527898389d20e7a462c8c5123728c448d8adf11622bda48dca311ff217fc2758aea918b278420c89e290cb161c2c7851910c922c62778ff8910700ec431885b155e45ac54e877907762194269886310b600ec8b58a9d116a1de2432d07b120d216e431803b10b645ac55345178b0e0d1c2c7833f0a2d216e52a88630d6e28c41a3833f10b60b544ed82eb0085216e35b803b028a134c5188ff90bba276490081611fe2059c4e8902913ae428c4be477990c61adc01d8a9922d6216c0a284d322d61de242dca4515ba2b242778778802b045c0888113118a216c00a87f0806f00dc0ab48638d6e055c4f481b51511200e4d09029134d1ade0888113051e00ec0dc80bd0d6e40a44018863068247c410386df154e21944d2895b13a921961558721139d218e5328a77055628f2401c5870b1e010c0888113017a146490080ee8d6f161c2c7828f0086044408980bd0a320d4419f86b70ebb070c07746b78d6e00ea379c0e901611b7e53c8a3f05562a5235bd1f1051e044408981b9017a0cfc4ce8341040e1adc52e8a1b139e3fbc22584a322c91ade55382ab14a906e602185870222044c2c78a0480770444089803b23ea00ec51886df03721b2c55c87af150106e60dc803b0d6e401426986f30eba200c9058a06900718240898115238e218a3aec75d1003044c08a843923c607c23aed20b14251bce0dc803b0c1215ce5188abb0bba09a40f88af3040e1bcc2b98a0e8de7085c1098af1237629b236fc03b0eba0e6435b86df07721bcc8f881f3135d1bce0dc91f114620d341a3858f06a20cfc4d789c304ae273446786f3138e220c7f589a88ebb00ec35b83bb0dbf200c1cf46b7807628c455a8a7f0e0e0a3c3d7466b8b0e163c21884e90a2619aa01dc33f068e0b4c0dc85870b1e010c28c80ef035e48bc1fb8a310076290c4c889dc8bc70d1c1a8875c80770cfc1a382d30372161c2c780430a3248bc01d85e323e2273a2f1c04309a647c451889a510ca267a01dc33f068e0b4c2c3858f0086146407781af07ee178c4ea803b0082260a2f1ca31035e0fdc4c885e3055227d22f1ca310f5e2762187c9a3133d06e61a3833f05a2044408980bd1162178c1a3833f05a206e48f889c7139e26b44d282a70086134c7f585f3134e270c2d88ac2837322c42f18a31068e0cfc168804309a606e452b8aa9054a3fe44f741b994620d1c19f82d10086134c4008a310086134c51287af147e3fe44fa8a3100861ebc26986b50e8e3fe438686df02d61adc518810702ae4154187824d037122c61a3833f05a2010c2698a31158e2a5c3838a43055621067fc89dc8bc72bec1a3833f05a2044408980bd022e044c2f188411162230e01489ac916322c44d287f3148922c608b8113116200a44e748b19462045c089874702ce00bc8fc905490832ad43f989ae8bc70d1c19f82d10086134c2f18ac7152e290c1558ff1140e1d1c334817114cd178e02184d31462178c400cab114820aa47fc89da8bc7236402184d3144a20045228a5d0bc61b6c35a45e3802218ac1a383511082068c0d485b50bc521064618a530b5a175430a4801944a236402184d31236200456e8a2910821ad42ea88b09453059c3a3480191b2289448d8011068e0d4451485d51002487c0d14801944a010c26981170226185436d86b5145a05c44004a2da43e29da514c04309a600441a383510352230c2e8817114de3fc43d48a10923700441a383510b5a16d40d48841118629bc0b885d091870f140bc891a908328c40888115159a05e40f988c300fa2102512c2a5054e29724efcea70871145e28b8043028a0b52488c17102a5240e2d691808fe71fcc8f848d18b6a240a465c62d2301220e08b81130b32163c80383ed144920f60898115238d203e0888113209202fa405c0171105200e26990048fe7025c8f94127822e044c80381268e0f044408980bc8d97143480246c986fe1ce230fc28f03e118161a8833f03861c4a11eca55022e0444446880f01d2202c01a87f281eb0d4419f90190bb642942ca834d06a20cfc07a86a70c0a08f489b46058bb642942ca834d0226163c1a8833f0b523a0438c85cd090a40ac4b5861e847b08f4302863520461112302c2cd051e0d342ca85db214a03d435383470b1e0d4430e82410c0a167c36585cd029620f454583af12221b245218ac1156a2aec3378ab88d931ebc51c4605a06a408207ac34d047a0cfc130837d0bb642942c3859906a218bc8de90710d26424c46581c3080a277c51381610d92051404b80f514d108f630285db214a413c246823d20e2277c14782cd0b5216ac383904d100623424efc5db06a20cfc89b48d1919616542c78481069a0d1c11f811114862b0455a8a671576281c074845104362342401c5a910061ebc53f48038b522a347f585ab14da020c51e4707945a28a453a8a34847b18142ed90a5209e167c2d585a50b5216542c381110226129c3398707213a074c11e4779948a277c7fc8a28847b1de42cc858f07d6044c11e906d14c2200c85f85b915b5) (ReplayFast.packedGroup 6 0x4540d6810711d20d8c8e38a06820f041c09381ab09a628c447e858f0b32000c1fa8ad30766482c50c911d23fa0d8a0d6c111022600ec03d80bd051e203c36585728357401403d41278076000c2cc858f0bb217542ee83a514f60fd2083c111022601ec05e828f017e134c400407b8076000c1a3833f024e0f6c2ea81ad23ee01ec31a863905a6010c1d1843f06f901ee01d81270baa01ec85281aa80f701ec08c81ad024e169408381cd8b2a0d341a886a71d0d01ee0d681270b4a00ec2ea800315a6025c2ca858706a20cfc03d8107094e0df40e181610bf204c203dc07b00062b4c1d98a73221629b203dc07b0076049c2ea8ad31462073453680830146299a0e6ca2f035506b6001830915a506ae051832e82ff16b4465407b95a6000c1d98113022a05fc03d89f882ff2b4c00183b30076049c1ed85d50ea6295c8fb90a5014618ac197412780062b4c04b85990b1e47cc1fa4063811e018a083c03b0baa1694800800307b647dc3188ed881db18d481940af8fe62b4a01dc00315a6163c2cc87f307d900ce0b88b16802b0444089907e80072b4c01d8a31068e0d4419f80030f0200cc00880af13d203b40748015034606a40838127059e010c26986f301923a845188a070106283a093c003015e27a41a883470066004451880ed01d200540d181a90b621f4c01d41078b621efc01d40ed8076000c3c08a54815f00ec00187811462051491784d30a160fdc05789e313aa020c82b89dc815f28c4018833f068e0d341a88a4f241627e4395861c806700ec001878114621fcc4d28033028a48bc26983f70062267a019c99f0f020d341a38351067e455c269850b0066268c4df920b100500ce4d289ad146203a44b78399069a0d1c1a8833f09a6142c01989a30de63fe44df8637051e0a548af8205040e09248458121024622140428275029e123c24987a300720b941b14033934a26b451880e909a6268c7fc8637051e457c1028207049204840918085029e000401c40319ff2264414783328007000c0188865007601fc0198031069a045c0888113068e0d4419f8923005e268405789bf1362277a057c113007604443394033806200ec03f89231106045c089802f00760d34088834706a20cfc33980bd0c3a0a3c3d4851713522a1c4e140318076044408980af0066000c52383bb01da00c2075d07b21ed02be01880ed124600c4001803b0222044c1dd83c5148e2b8c28b86730c3900c6001803b0d5228c42ca81070b1e00c41dd83c507820f0c4ba8a47141a2b8c03f8923002a145c2458ae721ee117c56f84372416154c24784f080ff044408980338ce6182200ac0eb002900c6001803b015e00c44fc8605141a248c0198a02806300ec00180af0ea601fc49180310a2e2aa401987e68063248c0938a9d15c605e40a990cf00620052093c923024e2a8c019c39d073e0fdc2698033008606bc1478156824f248c1a8833f13e20fdc0dd803280ff28c401d80030ea616541a68111068e163c1a8833f022a181452b8629024e010c14782c9148609a452d817f149e120c229843710a601fc47c417f8f0e0d8a093d08d148d02be088811313aa274490289e11246276c3a989ef073e145c26989e5008602460bc903a800700ec0938091000602bc1dd817f035627443a987c913dd06ae1dd8a310222044c07480eb10ce0054064818f142217045078635217d02be5188a0d13c2032407480af1d3e1bca0bfc17f13ae27444f08fe306c603244f287d7003e059c28b417f9462044408980e901d6219c58b916c8007049c00183bb01d901ee83d8074800700ec0938091000628c42ca81130b1e045457389e101d203ac00a80ed078a2b8c0c78a6b0246081c10a807b1572122424040ed907a0d8a075c1170222044c075886700261fda075c1170222044c00c80170fc9000e518800313c203a407585170f520054571817d14d503ae008866902ce18a451880a502260d1c1a88115035a29ac091820700f611cc56f855d01060b2455c400380220eec00181670bc61c6451880a50b0e163c28a8043051e0b24075808309d62102075c1ab1319000e1dd86290226045428b87a906c60d7c225807b040e000c53785c1217e29b2001ca31022e044408a812302fa2794074898f106a000c3fb4091824e00ec088811312461adc28b80910f5203ac54e8aa314ca0eec0be8671073d03ae3d48111022603ac1dd88b509a613ac33888bb02e229b2075c113022a2b8c53586fb23c61c82048c923022602440758a0d15c603241e28179110103ae052811102260d1c19f83bb116a134c338804302e205e416788d114dd02464918a310222041c089811512e62a745018aa30776032437d888110ce006c414845908ba0e740e6817f01da03ac20680908d6f248c09385950b1e1adc24587790b2a163c24581170226283457387e70192117c40587ec8ef302941a3833f077622d426984eb00860b3c4838a0f0ea62bc235bc855024e00ec2ca858f0896120437d86350d6e0d8c1dd8a9d15ce05c41a48ffd15711ade1b183bb14d620dc57145178b5a24f2093c7f3138900ee35b877910b6230c01d87f31462273c4da84ef118900ee28b803b10c61de442d88c3014a28c4093814509a61adc462cff9133d145e3f98778824f145c08b8113068e0cfc4d682d5005e049c1a0816710e6)) (q (ReplayFast.packedGroup 6 0x158216cc0030bc90b5e0018afe859f000c2cb4295800614f213ac0030c7909c600183e884c7000c45c425980061f1211ec003087908b600183308343000c0d041d5800648a20e6c003246d07060019172832b000c0ca41978006065a0ddc00303a906e60019082835b000c8cd41ab800645d20aec0032331056e00182de824f000c8d64117800646a208ac00305b9044e001873a8043000c010411180063f7a083c003129d03d60018500815f000c2cd408980060d5a03fc00320e901f600182d88087000c16b402f800600dc0179008806f0f2c1d6402f8cc60ec200ac3d30b5e27b48a840138b661dea003c5d32071000e00184d302b5000e009848d000e049c0014007800e000c089848d022202fc2d481aa8027005400380130d96000c0898117113228c407a8037015e00bc020808f101e001c51881170222044c1a38351022a41fc0dc843b1542283c4648073205205c40fa81a30ffe01f43f84037800e1b2c0018113022e22641a6834706a20cfc21d89be805f001c36580f50082045c08a80070fc2144421d80070d9606e41478113022a045c3ea80031542445c3ec817900322bb41e987dc802b001c00986cb022628c408a916b015e00bc00a8043011e00dc857807280870224518402f88762aea00ac00700261b2c518843b04a62a0a009c007002601fc0174013805e004c00a80370226045403a844b086a2bba01bc43b141d00560038003146220fc874850f0fb6128c0218a0712662862009c02f002a01640038a310026274c4ee843b04ae278c4f98035894643a2009caa71246004c14791f3020d004e02c8007022e04440ae850f002600dc1d08157006a1fe2009ca3113ee004a0aeca31015e023c043803708762b7a01bc0370741041e491800706a20cfc021850f08762b7c0d689ba815f10ec4c64015805e0054003402f9462000c0ae883f005e001c0838707051e45ac0578ab904d207c45748a1d09460ab2057c00722d628c41d083f7015e26243d78986815f28c40479085015e277453e883909462232057ca3104a602bc4ec84a31071041e0038707051e45ac5188a070f5e27fa017c1150006045c003815d107e28c42ca8587069a04441a3859906a20cfc491802f141a280c4bf81070086037416889a111ee21a43fc88050fc2284403e81710b5e204c88489fa820f05740178003107e248c8f989a1141a27441a8833f035900be491800302ba20fc518802f13c227dc54e8013020e47cc4da4107822a000c08b898b146220fc4fb80410fbe1f6425181d302e229ac364800a8027001c2ca8587022e04440898599022a037441687e1108a004c4da402f946205741a3833f005e010c168890708962c044ca402f9462248c0dd808f210a0574491811702260e7c1d083b307ee00bc0e084a3020d070608b8113022a20ac3ef88431072004c4cf41bb822e044c1a8833f12fa0e7c1d9802f12f606b60dd904a82bb161c2c7851302b7401400340f58876278a01dc207207d001e0ad8003068e0cfc0038043059e0b4c1c780f4800f161c2c7815d000e146428a8635007502be518888d152100ee8498002800f001c2c385950076142c2538003015e167c0d5c38f06de0e8c1be40af82ba001c2c385950076142c2538003015e0e8c0ad80030b2a163c1bb8ac50b460db47b88e02815f0df41b383ac800f0cfc1a3815b05a6134c1a8875d0006056c197883f067e00ec089811711320d341318a3106a207044f480af000e2234403830f008226520aec33f00760d340ad82630006045c51881130b3a16840ae8899074e176480f83a5037e0cbc1b9883f03a627a411e80ae82bb16842ce833f00760d340ad8263000628c42c38111068e16642c781150a32145481085d3107e248c0ae922106e61b540e98241026215e45138a71042628520aec59d0b424084821415b8076000c0ae815b069a0cfc2db82670355056e001815d0b6e06b42d1803b0b2a0d342cc835102b604c411686a7071e035c2e385f10c4906b60ae9029000616542c7862d0c721214740415b82b6248a0d5c5870b1e010c84385150fa606e20aec03b00060d341a8833f04ce052c2d4838f039a17343168e810cb20802083ca31151209645834097848e01ee2378e80807700ec03d80970006128c08381278b0e16641c7840506f9041e285890722ae000c1b487d2812f2954577803b00f6025c00186330bb2424a04bc5870b1e14545728a3100860a3c2758ff913d101ee01d86330006161c1a38599067e01ec04b81b9051e0b54800901f02ba1014083891b13c6278420c9099228d041e52e8a4b148e19ac4ea4097812e00ec03d85870b1e1464319901f067e161c01d807b0b1e14641a382d500060cfc13884a3074e4022057c33f068e0b54518834d02260d4408a89ab1402261c8b786df011e209a04bc03b0946231a03dc5a9000500ee00185a91db200ec1a6833f04c218c42c3833f0946407c34989810e0900ee01d832f0e2e14ba01dc33f0b0e0d1c2c7803b059e010c03d84a320bd01ee1a3833f00760b3c02188d90c620d3413084b30d261b1c2d1403b8b0e163c01d87190a3100ee1a3833f2022010a001c00315a6025c8f980af024e000c8fb863300f6000c01d8111022602fc1d185870b2a1b2c2538ad307660ba41be40af815e000c01d812703560e8c56983b30226) (q (ReplayFast.packedGroup 6 0x173438585c6800b24742e340018ff600144048001108d210e66e8f09036a3b22261c4c300f12106279807c907f0ee4866835f08960dfc2f4431f91d61172025c69d103a1a3c18f804a85af131416b483d83ae076c32a47df854e07c23edc20303561e923b1c5ab0b0b08ac37c91dd0f4a1614098455d88e2411229bc33d0ab9011e29b80468e2b169c46942798c7609e2297c50f0fbd0bb61a5852e81a70bb406946df857a25e2036c5b700d9158e3ed8562867f16a419f45c3856225b22ccc5a710b1161613e85988ac714d436f4095898a0252183c5370b0909be34785630d1901b607983e7033e016c07c85c30c22378c2c980d70e2a170c0364219808606540a38de2839305cc08f812302aa054c13781c9042a0864183876290730dbc3bb84630d3a160c48a8e2e906b095c766482d82fa428a415c3bf130520a60df81db212e070a413c35b0a4e42dc1c24813868a0382407c3c5219d0f861f0802a83ff1c3c0ff480b82fa05c479348079bd239147c680831f7d1dae12a82571b451c6e2a88cb28a53127c03e44938a522cd213cc7c508aa117c79e404584f20112182cce519b60eec5ed4297892605c40b98bf084d70c1413540d3852e14c406940f581ea42c2294c1411965126624c876a89f3142403e44bb8a6a156403e44118a521042049c55b09f2100403e4045808a12ec38d8092900b05e458b45e98cc217a4231480389460df2400c4710c720b823ffc7850a0601f23fcc90d05b212222fcc2c7221a17e40b1471d81b60acc05e44c38986111232fc50f21ee296416590810cbe1b4c18f871d12591076117847300ed0a7e2d783d322a20a7c20e46e583d61b9410b821517c91a1e35d86868883177431884a3230a1d943fb84f308811fde201840100fa131c24e441d86e60dbc20e830882b716c44a2815b22351fce1dd910a8fe318cc16381f68fdb0b1c0fe47e98a0e48423e0c0d9004d12f628687c1075616842018401088e112433184bd0a7e01f23f3c38f0b52171c3f2c4c71d010cde007808d066d04562018401061219a408a83728e9b1bb43a647df859a1c4c3ef80c48fc3007c1b180c724351f7e19091788fbb1f7468b8dc508a6376a3eec7dd1a26117c6df47dd88aa114468747db8b021624887458f881e149c2c747d9863a010a3ebce7f0fab114474c448397422d1c22f8bc488bb120c22e8f208f8b353c6aa84511a951b9660b86e518891efe1e5807c8f47440411581ab20d11e1e34e859d08c6079e2e681e70295121e31485d3090d00de200803686331a3c346831911410e9e2d483a680e703640394515869613042ce851503ce17323c2c449088e1dee250846900f91de62db822b035608023bbc37108c610940ea47618ad215d23aec425061d1d162b285868213042c0848d468e7718241d647218a7601f2383c22f23cd1be6115905a8dcf0c4c18e80bc8abb157419080bc8dc3036481546bd89d23fd22b7c14702591186110802085b718dc35e42af8c62128c2b7426b85b607b41358761055d1046373841108c10b3e17782ce8dbf156c20d807c8997132c35346d78b9a1fa42e446d5871e16a4251863106fa3a041b484488ceb19d432346cb8d3a169c313876506ea21c20d5c313026204bc13e81aa8d9317643b346bd859207de10181f704091ade2db8131025a081c09e893f20fa112c364449d8c62111c22284f3093a01f2179c0c5017e0bcc8ca46718a1a0b7c338836506f2110a338c3cb07a20dc4232807d0942100c1be40a78cb6441c2ad83db1fee16bc0538593098a27f403e41f784f603bc8bb91b1004107d60fa81f7218d19ae02083bf219d19a61b7837108360c22331c0bf0b0e030a32bc0d9142e161c05f4651a0f6111231ec345069608fa30ec5112339186e7df82151d190b7e2cf850d05be1122261c4c300e90b7e2cf859d0a1a0b7c223460981b2252a2fec5fd004d181646382df120d17e610192130041102e31b908105b20ff21ffc1db2389072e20581cb0f0a0ffa2f2c53105da0352169c55b080909161698245062a05822f1c6f105fe46aa2cdc46906e611a42cf84468b330c4c0d545979a521c4c0d345958c5611cc222458f89620d6c3cd44cf872e4112146c28d099e40922c3c3170209025629d842300f9011e02386bd012915ce65886571d5115862b483f28abb0bbc18a80428a7b07c421c86410d690cde0908361040e0cda297c185035a04a2296c46500f914662ee86cd0a220b3437045158b3a4252285c3450672070c0af45019dda085475e44bf9ba2364c10a8db689670e4403e44939a4a05e45f2448b9a4239ec747845f1a45034e3c480d28907186c78284551a79117636b8f0a88b335b41098f4e887f357c37c8d72887b356410a8d88886b05c4610440d9e7e0eec7a541a38c1a078c0d143ed9e260eec78343e9868a0d2c12043b1850a026a1d3c47105c10e962879081162629621b4c55b0a66119403e8089213d0d9e06486f286af157c2b288c686a30b1c10242fd856e0bf21a3c34716ce2db410b8b38869b2d7c5d58b8316d21d145c84347868e2e5c10d8b3e868f08541098b48867f106c199c39506dd0cc62228651089104462d4836f07be0442197c3430506038a170c32f0889000e00182e0865f000c25f430f80061dda184c0031ca90b960018e6c85bf000c29642dd8006) (ReplayFast.packedGroup 6 0x166e3179030839307246fb87cf061a38cc2cd85db214a25ea2cdc59b12f725ec722459b9c2a166c71f497b88a2433471f49798772442a45dc121026e07ba347c20720b507263e7868f117637d471c8a4d149218bc35490331c6a072470989171c36085431f8b60922f18bc16cc2d9122d22ee71987cf0d1e37dc45d89790ff225ec5ae8e2b1fca38624bdc9331c6525e6499896f9c2225b464f48bb81da38fa347c68f1c6d1cfe103886e8d7725bc48b468f84c21f3a2cdc17308e70ee483d873e8503169c81c847311761b0433042618b4e40e434e862f0946207434786c70e021aec14088c704c10dae849838f0b5217c4310859b01ea0daa3f3c3b306a90a2e90487230fce0a2a4bac5af2301041e2fa810692e716948c049718bda072e2a481ca92330ee448c496f8c6e0b6616482d9040524661b1839f0896134c483470584761ea423f89188197112c0654687854e3faa13ec6330ef21be2137c6270d3a1ecc3c38e2f067609f4141826f0d1a21bc343870492db05cc8444965868640aa4a7c2071287112c2cc40a98b3202a44374341845606ae4b381ab068124f62da87c692670ee4188472188361c82496c2130fbd095612a82531ba5248e10981f0923b0bbc168491b82e20552055c01f01560e7a188c631062124560c7816285ff13a41c7901506dd0b5e318868b05ae402a0d4c2ff035247040a248f9871623a401b46158b4a185247bc34503851276318849d09fe111a054c2f501510ea62cd83a88deb15fc2c0848488d3085c3ef40f588d21dec07a87ff06620df22cdc465071a0db21d4c6f5006e0ea442084030b351bd61ba85a1088a23a41c586f5089123a62ce836e91b316dc89848d39762023c6b748d18a6a14ec22148cb8c7207da2b8c4270ae11bd6232884085f703c437a82fb207d1fde31887f70ec91dc610b884e892f125c3b847e58fca12ea3dad03f23221ed21bac49b09420eb41ba83a90b3a232a1bac4a109360eb420083750ef60db2465c4a109360eb419984a109360eb442083aa875300dc42083a89193059c58b48c59ba22ebc0478d6c91870f7c06b47bf8b16164424285f587160dc2294c4a50a5112ee1c785a9000904766ed8daf023a344c10d8d9487af17d403c43cd834e34a440d43ad87a21efa049d22f01260512131c3cd0baa098c1d643cd8baa0f5c1e684bb05b922e62d286212129166e2cd807c8ca3063c81f43118946194203ac079062201d2446cca11c3622b470248818b7233d2439cdd71f7a3b6c7aa88cd1e39219e2dc8f5a908313fc420486587ae0f3403e46ad8d5a219415582a71c3121968238e108cff05e4844443f887e19fc7be84551f1119fe229867e90b716e463d411d96a6367c6eb811d1b291e463c88b70900f36cc78080b71d5d1e4e77c8ccb036a3ad23c8cb4f16ea020c5ad4311850a0c423c4c56f008504760a0811c8e87054c0bc8173181d08e611c80428e7f21cc2cc45e5877217ba298c22f161d06060c087890bc9042e085853123411cc61b88e4106dd1cbe4038f648dd338c46e68f4b01063e6234ccc230c8716e463b452d8b7231a208ec17302390cb619686e8878f13fc279852d22c90cb62d28c210b4a1cfc1e38c59164630045ed8743065a167c39781410c860b7c6048121040e16e41018c71051e0bac80d43c78b4a1cfc34c879118e20f1c39847918b721a623c5c45121e11cfe2d2873e8eb301c48c947438b4a1ba45918c211fca1aba39fc5a9189d1cd6847813a8e631cbc321836106fe16e4638880312ca406a397cc010e5e31bc4e084510e6231641b183b721e210e453a90792282151c25582728e631cbc637859d11ad0f1e3978c6f0b3e112c22883c718c51cbe31d86ae8e4b18dc10291cd0da513d627a82fb0f211c4611492348e1f241c843834101862c4c3a146e98b56169460946998b4a3082321c5a518c50cb62d28c4084e71c341da91d70f2641443ac86430d320cb413986e90c91190e323864305ce1ba2386c70d0e1e190a357c78b0e6a219c39f81410e5e1c943578737036a167c38881568d5f1cc439f86af10cd1cbe39a873f10ce1cc43c589470d5e1cda388c28f12860482384c59d241d1abe39a81410b3e1674851812102ce081c0b18161051e06bc3d7872512d2080202ec73f0d5e220439b805d0bf21c9416f88650e11017602e871081630a3c0fb405d8e7e219c02e885b0e6a050444087370b3a047c0b38161035e1e2c020803901d21cc202ec8670e6a0504446872f0d5e167445c83b306c6112c3c5873101d202c402e87089173220439b8145245e134c3c5894b0e62228606386f2911b220439b87350b3e167408f86b90242059c4b8872491032204433488382e2428a440c78b0e6a167c39f8141036a048409d820704923fec10081ed0e4921c62ce886988a61492433c5a70b4a2efa0edc7c103b62582432c0b70e61218e0da815090b716942d38c6e8bf3167c2ce86070bf121660c8850a8047008c869460b85fe182c6944021850a008242ac27d0506259a05ac59f04fe0a1410040b18b3e111c22284d3091a02d4058485385761554021484786fe0fdc1be484581d23a4a41ac0e9011e021a3c7c4e90cc91ac62cf859d0d6210e224bc78f092d20261df84188ff713ac33243b184a620d2040c08103dd027e2db809f076208c405083708e17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54670d82db1c2500f601b87d3047a38da01bc4d102a200dc3c083d51cfe134401b83cd02a2017436683f70a22141421980b7007a3242219c4d1006e0f3421981508a0b398c05b8d9089a3054401b878107aa1e0c1e684d10a0a3d0466e9089128e05cc6e04505879a1e041ea83b30d9a14443c185d90806195c85285052146235c0b98fca8a0b10c428280b70fba1492282cb970ea62cfa268c151006e01743c083d51e1200dc1e681510bb2017485288d7100d03861af836306fe112c268405d8f0218740128352806f03846fb8151006e038428c85051c52328c2ec81b511ae16e43ce805d2392390a282ce290bb2235c2dc85048a331f5470e86d91c5105460a88ca90ace14642bbc6cd07ee144401ec1b502ae1d4401e456782a214641618e6a8a3303840a88df68a0b17642cd88eb1c9513362d49038879b144436685d90acd0b0e2888781059a1c4c1a9860b0a320c8c369415181c214140a883cd0f020f4c1e882c3099a30cc5ee8947180513363c083d307a20b0c1d986cd0a22100c33180c7099a05c400f44cd998a007c00d817d00822e1a1e6cc0b0aee3854049c9ad0125054628285d9099a1b343c0851107ee0f4c1e885670586310c0a88efe858714443c0871306a60b0c1e644cd8a0a03842ec881b099a1d0a40dc0e11c3a1f5616d8e148e87426c64e44cd92b6133460345058a0a1d0c36685111036100c3ea8f0919ba251c6e1481b8e861e04366841b0a22141405b84030cc6150c1fa85d911ae23ac6f4474381c238a428280e10db302dc6c645058bb2141436685110db2159c7a046d98e86176436685110ace0fdc621815182e2054466945678c6e0b2c40d85670db105460da803d01ce25440a847438f021b3420d85110806198c063854307ea1f5440d8c2b0e8632ea40dd0810596404c06247d5859a1c4c2ba80c48e871e041d985d911ae006c00f88eb0082059c1a98b8a8a0b038471480e10a0a15dc60384cd17a115de4ad8ca28a0b03842ec88d71c2a0b6c8528e1e807b06d401e44cd836a1e744868e3e879b182c28c40e1886203821d6c81b02c6075c0e183390799038626683ac806f0f542ec803701c20d1402a857681c3038412c40938a0a024a266c7d30b7216a426643ad8fa639fc1d680830fa6365a266d1c91d350eb63e983ad1ce510ce2ec8089214a39bc46b8e74875b0eb43e985d901123a343e98e7f0bb213342d388d71d310eb63e985d908660b6c73890a50a0a39d446b8e6f135a024e1d6809288671f4c3a184330bb239fc017c5a9005e3a02219c7d308661f4c73985d9214a1f544e0474393861f4c2ec8743213639ca3a1ce651cde210c3a1890d1cf9270e3e9843306b21764852848b1ce627062ec90a5121a235c60b86fb1d2d10ce7388ca7182239a431b81b52066205474543d7889610cc1eb4813a0da204c02a42bf8c6e0afa4dfc21321c5096e10a825b1fd526ee2dc8cc8936b3c342738f0a936320b479349af840e18fa4d3d0a316610e361c681229323332465d84e7198d219668190bd19a50e3610387e086db3cc463b867f1f9903862c8858907aa0e341b6906d08ee03823e9c7d310ca09644c885d9214a0b6c4d389ae933f20a40b0486593621f4c2828093075a269c43282db0bb242944cf49b1934e1f4c16d89910bb242944d7c9ad086226ae05289aa935b164400a87e493571cbc7a084131b85269e3e982db132217648528359086202944d3499f98a23d047c6899f1f0d26a62dc8f8e934f235c39749a58b723c324d1c17321451f4e4d187d31322176404489a910861764852879d1f0e3e3448683491e81268e3e985d90112268c784402f822a00ba3e9c991134a176485289a9134e426c3e98d010692334a3e9c7d30692310c4418b949353176485288d70fa6340202ec1b50f3a01724d3c8430e86269c1a48f87121a3d024d3c91118a51f4e2ec90a5036a1e7402e91c90fa63f5c85e8f64934b17644d18f090d923cbc84d8b890c7e085477f49a39322176446b90a51e5d0dbe147905a81130f5489983af0b5202241b749a188a640f2282c4030a0a40724cfc2150e3d26462ec90a5047a3efc4c88f1f05b626567ab82150c7e2eda4c8ccf1132247243e98fc1217a3d5a4c8c5a5131b25b47db498b82e23ff2143c6a721820a1c1004987843624fa4c0c495222523261dd88c8921b18dc81941f58bb613d424481f5121925f60e48e08922f18c448b497b87ce164a0e4c1c90f9e38cc4bd898112fa261c137898d1315263e2d482fe931b16a417f8e32930f16a417f8dfa92fb18bc4be498192f607242d487cf1c6618cc4be82ff1c9125f62d48717204e37dc70a8e3f02e6428c5b1497b83921f3c36a8e3684df0e3c137496f8c660c6410241c99c5207244be87cf1c6637dc4b7897b130e262c4c08e32931739347108989842a22ea4c3c62712e638fc5b1894fa19a253c31f497b92fa07243e7896f1c92387470a88cd1b1925be719896f12f638fc866844b08a616641178d1a92df25bc319897292df38cc4b78e4913031af4722496f92de13a4724496f92de482c68d497d92fa38a24bfc63112e525f63e781c91c6e18c42518331088a1e9c401496f8a6208bc383886f04be388a48bc4a30096406a0e4c7cf1bee07244b785db0c5e245c70c87ab1c56085431f8b5c92df0c346fb896f1c4d) (ReplayFast.packedGroup 6 0x374c5a882610c7e086c6e842d989a6406a0dcc25b1ba104267d689bf1ad5034669f89bf1e3101ae6729149197d007600e806b021233042ed90a50d7633cc0688cce821304246778173134d0426819862f11010076035801d021206e42ed90a50bb63d5c12d8fbe83733c7c0da87a10371042635d898d1e3d007600e806b0ba6169448690a50b4640e416c8109036a1e8443341099dfa3c8c2738f2080d70424035803705b605441734305a29232f2173ccdd08320ee467c42db85b6176c35d90a5199a33a47f28b2e85b7339465f8173043b428c5974109803a01ac2e985a502120b642d141098ba6243485285a50ba640e4432899080d70074035821d09d604240a882db0bb61aec85283050b82146c1fb83f907f610641de83490ff610ec12d91471a9612a455b82e6869304242758f4315b210ec907914709521e6a182c5db1f9619bc12d8f3e85b70b6c18285c112da033c77c8f0b042a18fc5c043059e4e06d43d08f5e85b7042427582db0b8225b428d8a9b019e0fdc1fc83fb08323c2c1de87fb0876451c69e84a905cf112c2dc80751142126216dc63709d63c9c1cf90891ff60ecc0b3828f0406081c016863f018e1bcc5aa421d806e08742d482db0e2e227a16dc5a905b60b9c4b68dad0f86211481c8f1885cf3c4c7a589471b990b6e84d8fa312da1f0a10ec03702f6176c85286bb1e9a096c7bb8baf010612fc31f417b9e2a25b47d1410b854a3fea035c01d006e2434085815100d5042e2e985a50b460b6481c90a5121a042c10e817a85b316942e98193128a446c84b86bf0386188c307421d89d60e7c84483b302ce17dc308417b8b723c343378f34821705ec10e810b128a096c1478fed1f61087685e83491f6105ee79d8f4f1ea21e2c6db410b9df63c642738f16803b00740858fb718ca20b45db401d8216007401b817b02a2068e7d1882d1759042e085801d0192223a0bdc15118b5042e00e8037021605468a3844b1d01042e486806a819318bc813406b8b5e174c85290391e9a3eb42738faa803b00dc00e806b019231347be882d173903260648bd5189e25b461680cf18a62c7c31f90a3042a059c33d8c3a8193032466b880919b50326064895b1012054479f80cf021608547c441519e0e18dc1648203040e042e31f8b9e819f42942ed8f0881933dcc0be896d02463c0c10385db214a3ddc10a84d11e7501ae00e890d11d626aa00ec0370192007408580cf17b226e462b89bd18c60ee41b1835f08960dfc258839f073a139426d83f707f21e5c03582b506fa081c5ff848d0efa01da067c037019e2f5c2e08bda819f033c2e08c6c819f31644b680cf0d7630ba085cc65006e042c475866f18e9042e62b890d019f30f40418bfc803b032400e83bb019e042c0a88cef02fa0e320a8c10b02f60eec02c86a906c6256c0a885db214a068c10e817d0bca190438f421d9eaa104c6eb41a39f720eec1af84b102fa179409182e7082105ee0bd8cef02fa269a0bdc63712b60b640a8cf1d105a2e12085c3bb083103462098c94819f0eec20c890d11d6174c2d29039132a16e47e2401d806e3e6c0648037003a034405286e90d52042c1b1836107820f0c4758151019e08547a641519e9e020c6e8410b88a223ac452862f021503460be86fb0e06048c2258428803b032401b801d0df624347d140cf94ea12ac09182b521ca05ec0688772803b07ac02c844b089a11440a8817d105a0f1456b87032406048c00e80cf027e105c10e838700d61d6a0a8c63702161cb47d28531045e1b0c852410b8bc2174c39685a2819305446328151034622d41dd836306be12c435484e5019227c40be85e50e0617ac204812305ce190408540c9877635d4064879f00360b6c0208bb511d63efa0d1c03718ae359c064879f1f3a1c0c4758f9882a300dc0a881a3060a22d49058bf2860b0c141f6920b190d0fb626c863b0c5223ac1f6817d078a25b47f08d3f0e52408226cc439081b114c2288d6c87db35a44d08f4a834705440d1866f0b821abc31b88b5205e31b20d1c151006e068c182d20b17d9068e01b81a3190e114c37d8363121a0c120d1c03702a210e422984511ada23ac35d8d6912da34fa0a8c03709d605440d18bed187a114c10986888347136427184eb0a0a0d8c1b086fb081e068c20688eb07d9103637e8a750e1a282c6a684ab0106139c24c43ed9ada11647f741a39ad240f4206415189d600dc0d18bd717da114c4868c5912da30bc0a882c90fa2086c35841a389d6134c01b850506c60d8437d83b307da0c1464381a30dfa33a21f6c40f0df6136427184eb09a600dc1f685670dfa29d43868a0b09561e543ba82b5040e457c14782c90a3234fa2b3cd6d1fde081c8af828f0592146478b43ed876600dc0d18d691fde081c587828f05920fb428cc17110c5068e2e992230b5a1bb40d185168a0b114c6b544d18592457a15ac63f070d068e15a82c9034510ce10988ba85b70c2c4758cee82a330bc0568c5c823b0eec7ff403d84a6221201bc23d006e3a3411e803719e200dc3e9803d1c6e01740a882db006e251c36684030a221e0c2ec90a50cae047216dc05d1e3d05460a88ca1079a333a0a8c1511c6e1e0c1e681b992da3d520a8c151079a017477e403d806e00f416187810a220f3436681b905b615dc67842db9dfa36bc209872b1e41)) (q (ReplayFast.packedGroup 6 0x32f42ed90a519be2c0c1298c9281a300dc00e897d023e03ac068831f03ae3302068c21d0bb60a048928cef07724294068421d998200d44dd40eb81d60d4c1408167134d03ae5e98cc1077603aa08fc03d006e00744be8431023e10cc10e80d903ae09cc103821510ee01cc8158cc7205a0a341a585a711d61b5a0ebc2cd03ae1c4a139c63f1655087664185db224a4294645830b2199047e10e8215023d087610e85db05ce429459b421d88661aa46198cc7060a23ac661411f8c7e048c3de8b2a81a30c2c1b14021800e00dc00e897d197e0d4c0b3821c800f0c8c01b801d12fa001c01e80d1023e0b3438983530502059c01081d7159e3572010c3530e260b342ed82e70042483c5a0411f9e120346003803d006e00744be8273023e00dc00e897d06a6059c1408007224a1c4c16685db007a096c09182130b7203440eb8d771ae611cc6bc40d18246084c10390a303d603446c187b3068d047e21988bb042a081c6a280d910ee01cc22590cd06c60d8439b83b306fe00b40b3811f027a0a342e6438d81b2034443b828f089607cc1b1813707661ee408f436789a6074218fc0d90a1e43a43398745142d09ce01b801d12fa001c01e8273059a1c4c1a9861303ae08540f580ad08b1008650b887501a2134c19084390042112c32742979c1e070a139c273042a3c5c354887f0f861eaa139c63f1705034643b90d7142d001e01e8297007a09cc1098037003a25f400380d11865001e01b801d12fa09cc01e8213000e0c7c1b3438781ce1b3a1b3c213109e438c6d585db04b6429438487171f250c7e02c83bb02460d8c0b3817d0896114c1a990f7063e3c72003c03d04e600dc00e897d000e256c62d4007800e1aa46198c4b136e26cc1408c5708a6482c21b836306c2151c29084ab081e13c2068c61306a5001e10980590246059c0be83531e261ccc00380d084e700f414b8272864700f414bc1b52112055c45d811b823607b409d4273807a00dc00e897d04e630cc1a981670bb6096c85190a5164d0a0629790e884e709cc01e8037003a25f43548281060a0a5c1a982e702ce176c12d82db214a2e8a16dc3bb07190a5e01e829705b63c1a182c3bf02fa17bc091801f042a034a16dc5d30b4a23ac81c89b4852f00dc00e897d007a0a041dd836308962e240a080410c7e002400d8207011a1dfa140cf150bb60b9c12d85b917621ecc5d74273807a09cc1408be9006e2fb40da815721120a3c0b38297008e1b9445d4281806e00744be835302ce428c58c4273806e00744be895b0502050441682db04e60b9e896835285b734fc88f8352850300f401b801d12fa35ac5a08b3d0776176c1a9816706c6096c091844b1692081c2dc8599169509ee32680c484e734f46a183bb11d603b422e836283af285c43a85090ae905ee85588750a12404a023d2232176145a01ec17b006e00744be803d0bb60b343898353075a07440eb819103860cec19190a5008e052c368859f0c5e1b5c26584c10b9628cc1be403d807a05ec77f8f5f13462e520fac3b704e505ee01e817a83a30b3438981d106a505ee2d285d3207204262dc8f66807b243401e81090c6e452467c4109806e00744be840b198900f600e890d006e25f452c8207081600f40da879d0c7e2ef201ec63f171100c6874850f0cbe296484082cb074a1c9413d82470dde13d200ec01d006e00c40bd81090c6a041c076803d03ea0b6c2dc82e719963384209828119bd0b9e31a90bf0c7e334467e8215050233ea16dcc93217e325a0fac037003a00c40bd8109007a333431f85b9042a33ac1408ce88213050431a810701da00f408481b903ea1ae466541f5a17e1ae466841b9990a42fc6454109990e3334035c2130c7d00f631a80ed020e1fe40358109217e00f2035c63500d505ee018801d006e2cbc31a810701da2cb485f8b32821318d40768cdb0ff20c1201ec0ed19f100c60848031003a18d401b83a7007a05ec08580ed06ce176c38c87ab0c7e085435790bf1f1905ee01b863501da05ec2ed87ab0372104c7d5417b806e05ea01ec635074e00f408580ed03ea1c642ed85a7021607d412d8bc4807b2d4401e8413091a16545d74109803a00c401b8635074e042416d82e701da0da67a090bf1ebd0b9e0a081090c6a03b417381b50e6a055a173c2e706cf18d41a4cf09217e3c9a173c9af09110b6e31a83a702120b6c5c780ed217e2e4a16dc635074e042407687f903ea25b45de41f59e1242fc5c341099e9a04240768fa30c7e25b410384891e2904265c880ed175625b43fc8b828063007401b80310212041c31a80ed03ea16e4130cfcd217e3e3a084c1070c6a04240fac261055d00c600e8037006207d4083c6350b521b541c7810708de119414580f5084a0d520fac01d006e16e4076863505b60b9c78485db0f560abc0fa8f4485cf25b47c342db81da18d485f82db0b4e3f34157c4a320360abc222859105a643ea16dc0ed0c6a168c7e682610946406c15784450d8e131c3454087828244a2018c63501da00c42dc82db01d2021c222844905ce16a41b4900885cf3cec7b987f912da3c0a16dcdd30daa36f2018c63501da16e416d80e9010e111422482e70896134c1b083630de60dfc1d980c706fa0fdc4a580310f5a30ba043c48d0946234c04342e7888a112422584d30df60d9c6b442db9a22) (ReplayFast.packedGroup 6 0x1b54128414d823e102431c809707320b8c0a6842f1d9210c61b58430885f16ac82e42e38c720e64217897305c63a92217c5ab0c723b1c10fc38f01ae01ec10f82870e15102604b80f516e23aec75a86d5071e035c03d855d051634b430186b6823f047c6d143ad81ea366a08fc0f5023e42fc31c8ebc823f025c2d583ad085e16ac1a0811f184603e447d820716f23bb42048d36823f18e408f442f86822ddc69a800303563b9c103840988be24fa1d6c0f51d79094631885ab0682000c15740f5873213dc07a424d8daa36720d8cda91b3a0e3c06b807b07660a2c6d281778c3224ba07acda3012e16ac0bb80f503621b5428b8ece83630eb476783b120a903d60bb80970b560e640d885e1049a1464128807b0daa0e3c06b8e81043e0a2c29d842507e203d42d087c6849b10bc0d8817704990d1e353870a849b025c1268347195e32dc1c7807b04ae157465a905319010d1e2d58347075b0e3c06b8e8100f60ecc145839d084a0fdc2329008868f2dcc1d881ef040e04c40b3818d21be2c5c60e41b182ee06c404b42519d9e32bc1a38e00836306c436a8ec703763a920d8c1b1037609367528eb1071e3a0412b855d08de07bc69582171d5d06c67638ee9071e3a0412b855d08de07bc69a82171dcd05de28785370a420ee41888177075a32e20bbc50f0a6e14848ae83b906be0e7c2048549219a147c25883111de20a9c82a912102aa09a43598251049a06c40bb8a8f0ed914de04b850f0b5614dc29c8ac3193514e61cc8a3b117e3822287c50f0a720ee41cc8a3b073d14e628783b9012e42fc1af83110b420dfc1ce839f07ee134c1be84a10cc6031c44a85ab02ba1f1c0b3801f0d3114de04b842f0b563bbc12b9055197241540f78b7f040e03e409888c9185114be1dd8b168a43025c2d58eeb0a2f0a9c55e450f9dca143c28b85199d6632b41a38dfc8a2f06ec04b450f812e10bc2d581bb195a2dbc758825703de081c07c8c1907762ab458b4505818e019204bc399012e13de08380ed0c6a3b9485f8ec8882b105477244f584ae07bc0f5850087db16dc3da42f3881e0fb2140c62705e506a61ac828081e303c40d444e78b221f92272c2b110a5138e1a2883c89b718cc3ed44d9867614da197c289065d1196232877a85f7150417d42ed868a0bb2180c3010a8913462eb89148983177430244bf8ba61d3225cc67109790f2e1e588f889670be43ac40b98a7202e2244c6330aa911ae08c800688b33d3c3138f5087db12c441342f38b561fd2156c5a71071052e2d48776812f052c04b82658daa01ec14584a105e5025e04b814b071e15741cc807b04861b54132900906aa0ab42b08ec31b5239841f6821f013a15e2179c38f0b521d741aa42ad871e157436a8399055a40241aa83f70836158410f82d3087a03cc179892512f910f614584bb21520d2c353443180f60a2a217c4a3076f402c269850306460eda1dec25b1d950c8e1c883930719052e0a5809707320c8c4be83bd196510a6269900a877b3bc475e82a91162368a191c3990646128c1de4323912a396c75e8ec906461684315841d84b63bb21d3d0bf19f10d1e15488b0812f0d1c0a58399012e25f477881b78fce206204bc639074e1b540db82c707fa26749098339012d06de31c83a7212616a436a83991b32177c5b78d2b06d606dc156828a87c317e42d143a5858e0ff41a88071202602f21a3c14b1d9218e4756832392e642fc772414b8296396a0dbc639091a126c58083a5089617d20a5c399029606dc4be42e380f6424c145836b0bbd06de1718da2829706dc0a583f7064644ac4634323836e0dec0a5c3790946126c31c814d0732052c1c79093074a01ec45c85de82970de4250849b073205341a385a701460c8c2ef807d0c420e442e385cb0d4a0a340a5841d067a077c0f28105085e0f841d9908d05e50de68b288c706fa131428184f709650d1e24d84a109460de41a3807d117210a448c8ee488530534421879d1d8d0d1e27b8347120d10465d090c91ac10e963ff84f70f090b8e778831f196506de75e83a5194a39846c78a6314be0a9c0ab9055036e06c4126825702aa07c417185bb0ced0fb6109843c877b18c480d8917055e1114269850308ce0e341c883b792aa200a1d6d05504ae32da1d2cebd1de21a1c82a8eed0ed6245c777438d80fa13dc22183478a7e198a191c4f708d50c7e15588b08617160c2c6430591d63a62173c23501410ad60478008853737a46f08e891bd509de8f4829b04ed0a063e2827908a63d6201ec03d1ead09ce225913a843b213c6d540d582460d8c0b783b7076a0d8403380690972035439e82b483733edc41f8fc0823f0eec85c88b482370a94075c8af0f4100f62298d528043450c3c3401d89d6482a003c007003a00842dc8d03019233e40b990a316690086003803d003a06d44a3895b0b7225b40a98ffb023618fc1c7802101923782010cbc101e62ca200ec007007a16a401b801d12fa16e401085db04b60b9c38b903717950086798826f13123cba003c00719ba03ac0108037003a25f401e800719ce047c21981b9063e32544728b308373322431a80ed0371047e0758021006e00744be80070b7203445ec803517c103ae0108037003a25f401e800701d622ec2198207071a3232075cbdd01a3244409a923280430084003803d01a2))) (q (q (ReplayFast.packedGroup 6 0x386083800701c2326465982d91946143480d855085b332cc3d88cc5015e1542070c331063e0b641a4850d2036214425e83b30a1a0384286901b06210d261a48d8d055222b47f68db1015e37aa1a4c8cd114e385405787ce85b30b64704850d05be406c7778da311da3ab480f862b09e90b661548da304d23fe416c8eee863f3b2418f8e290a1a406c4d4431f863e370a198c3311de10d062dc8fda866337b42098fd90c56245c2d3901f062103862ee901d244a0dec201838d0886131c26480e0815f128c318901b0882111427f922f06fa43ec057431f85521ebc1348ff905b23b32171c4cb0b91041e0258f4d0096041c0038ce700963dd47d7889f094618c4222844b1da6316c45686fb1e2a25fc7d142a38096227a083c04b000e3dd444f84a30c621114225836307660d84083837f100618241984007847a012c74280071da50a0e1c588c284cb07942fd4261842e39720e9cd1d042a34e20bbc6f70da5041e36a863101db245c15740d581b2182489f80291006061c8e2409780f60992025c0d519320e64025809705c603b204bc097009603b45108106812f035466980ed0c62012c0bb9123087a025a0bbc0ed020f18c406a86d5074d03b604b855101ab0e6402580d501da060c0bb8a210732041c2174183820e09420bbc04b01aa03b404b8a210c6a0e648de81070b560da4129884f040e04ac1a440ed81aa03b406a8635050605dc03d826082ef0a0c13280d50c6a098206ac04b0732035417180d50096000c06a86390732072404b804b01aa26a4428812902ee04a42dc8fd71b061fac22f8bc70d3222cc49f41778c7216e40e941298c720d0411581830b3a080418982670686215405a8129054608ac1f0817685470b5403982a282ef063407140d581aa36ec06a831f076e05dc6e143b786b2035418f86310096025c6f6842f224622b46d8431f81aa10c207ac2d700f1035607a809701aa012c318817706d2448c77f841b1ff503d606a8917012e012c251863101ea094c0bb8f9103e60aa41db8e2881eb42fc18f912301e90e96103884e81eb16c412980f5109e0eec10380f9025630ca18fc2531f963f3c07a9053119a07cc1d983bb1afa3c9c1548c6d1c7e063489f40d58962025c06a831f0b7201ec7c7431f8c5642fc47189030621035604b884f040e012c06a831f062219444d4431f84ca26a206ac0d5062316e444a88cd1fb503563d7828f09a216e42d58fcd217e168406a42d7825e323c098411f846241aa06ac84f040e1ebc147825302ca06bc09d813d025d012e04b804b023e11ac06a86d51cfd0356235863501da035208fc097009611ac23740d5a17e3a52025c04b01aa1b5408f8cdc8097102431c80d520360b5c251804a85af035436a84090c720e6415782d71b8618e4251916508960e641888e2507660dac1bc860918050b5e20480d509461b541cc901b09a6047c16b83a107ee0de47848f91063e25f216bc40901aa128c8b286390daa0e64157901b089625fc0d883312206200c2c182d71f1a3e1c7c8824d8d2a249a0d8c6390a060e9208fc11f01ab10a406a84090c72025c141807b0362224c74d81b502ae0a3c10182070c7e2f1a0d8c63902fe06c46e390bf1bc906c60bf8399036225f41268e9a836318e40d88f97217e3f520d8c63908ca249424683f703623e3a126c63904990dae19881b0849b0ff41638351040e267418d861312bd03561cc84090c72025c0e480d508dd0726145836b04c9035620480970392214431c80970506074c2d291811fae224c6c18f8f1fb6086c3f5845f063e03520e9c1d3049a3f320e9cf93217e3f420e4c09710a2102431c809709ee238c2d291810b72224c04b81b5073210247ed831f0392244434c81d3118e0de428183f30c1113de2dc89191f1d11962778ff9211e22120e9c4a10cae03641bd81d300e9102623289170811119623284b18212025a232c4290812025c232846f8b723a6a232c62b012e01ec2dc88511f1e251c85f889512e63f3220fc199238910262328cd308121b5423286310732107c1578dbb012e25fc2d281c70732406c31885a309461b544988f411ed239cc18f89110622072462183b30a061824191880288cb102420f809712fe10f46f48d971fca2d5a21ec253083607ca204c4090863214404b44298aa2025a20fc41f08521b54217cde11266370a214c097083e2142211c3f907f61db220fc4090c62025c36a841f04a60da220fc4090daa107c3188368883f1b54318841e874f0e9c66e441f883e42fc7e58b031d29107e7c68b031cfd106e36a86310946406c22284d3089614cc1d083f7100643ec1bf839106c201f428186ac8813025c20d840884cb0e3c13284e705160df420f843c8837094c084440985063d9c7eb8b031d350eb646883eb0846106c1be42838b72025a126cf8f21a2360a10fc2c7038206f42e1864c836345943d3837c82ef128c21483a107ee0e3c401414d85064784120403b854e05540f881670075047e31884a320361114269844b07420fdc8a1880281eb0e74423835e812f0e6427b8097023e03d412681b1023e03d41268399075a18e46ce84311b4103d604b8399029a03d4171814d01ea178404b811f1d9218e42d5821e81eb025c08f80f51d863ad436a838f01ae01ec1d98ebf02ee0a2a0a6c11f012e0e64204814d05c7) (ReplayFast.packedGroup 6 0x25e4d4807b81d606e403d8097151e2a4c77b8da709d210ec1d087990a9e123c8eb839e812f072404b8cb309d21af421d88fd0742124433c8a23143e0fe483c920b073e163c0f781f31a1a0cdc104820d053a050c43541c996fe26045a740979b52095c24a80cb012d01ee00080eb073208942ed90a503a6451c4be835302ce048c10a81c900f5089677780eb000208940e9843721e219e45818da4844b23ac20a8eac837303ac5b981b91d99074e228899903933bcc0658da4837336741d880cb21ea34ba0d8c2b701ca02fa075c0011d1a000408180eb03063f947df81ab8b7209bc7e0418380022eda075c0eb020600045db8001111e19b47f28f7f1f7e233c0dc412984b63b7a075c0eb01eb000474640eb8252040400080eb030603d47f2888318ce09bc29641838002307c0c18171024608540aa8edf054e23ac771418380022dd476d83bf0eae32c2094c10101ea03ac094888300023192094c0011d8a307c1dd8171162e32c2075c0eb020203d40948001020618fc1098d74829b23ac4cd412981b2040c31f90a3040e059c815834b12c1040e0008edc81eb00045ba80f5054e1ebc5a9410180023c7a075c399000225f40758e571cd200043d88d9481eb2dd42358bba81d70e644be800101ea0a940758001073225f407a8cb1054a0004085857302ad03d67548b851fca11ac7908f2509de0aa435a8fed06561b6c39f8f2281db20fc79140cb84ae1254065843681c308ec07a40b99e5e447479340afa1be2372052c2250401025e6d490851a7501ee0e9821304c1012e1dc8818806b458c307400788be261a000c007006a01ec076800104ce040a01ac03501da00043e7403580f6001c286804b118d0006076871b000200d403d80ed0252001c05285dd1196130414780b909a6025c7fc8c031fe23452052c035014a368c6f688a31b610296000803500f603b4094814d112a0aac7fc8ffb09a634dc5bc81c9118d025e0c6899f200d01ee04b8007014a06c403d8ca3000e029405780971966326466987b1198901ee080807a814b1c6c04bc007012e029400380e1015e040e3e78101800e1774000850d097a0b7c46d92250f8e100c331854303760fd2052c00701c202bc0708001000e00d40528107031e06340b38103030604043e68dea820306ac0808c471ec60f1458b8b9883570aa444b87af184e3ba41e28b1716f9060e01a814d86823bc2083c5dd139245dc18a88f70489040e4d48ec881c30384081807b1b19040e0708dbb1b62042c6d140e181c203b62518631000e00d480d80ed088903f608180fd063a1a4a070c07b01c2391c01a80e11ece0a4c77740e180f61f3c01a80e1020316e475e40e1912e180203dc0070002143425e82df009648542248443080618ac390866308ce04048c8813105f20902025c00705be12f4286800109361284131822d0cc6150c16e85a1088e12cc16b4035847a001e01a8001000e16dc025807b0c7220040d582e1040e112c07086d5176224fc6b740e1800e01ec336810680f7001c36a804b1f5a16e4025800700f60e3c2ae80e080f701ec00340e19d6e34c476a825720a5035669f82171e2d001e00380358096373a003c001009605340258f4d0306012c01a800701c23dd44538e33113e128c318891712fe11141d682af1f46112c06a86fb18b5060e02580351f5d03860258dcf0002012c070814d84a2227a070c04b006a001c78a8f4d119a3eba01ac04b1b9e001c00085ab0c6a408402582a3030600d47198f4d04a62b8478a403181f2053402d4001800200c40708287036211ba143c0e100963a120e4c48d1069038600080e1012f0ea40d883d3012d0386018800100961b5407081c91ea2041e31c810683931b54025838f176215740a086b91add03862dc8031800200c4133804b03920382133c3cb06ea0f1c46341c98cda00c431c8001020f01ec0e44031800200c40838eef03630dd41d4918507a20f2c3fb880306ca1272083c0310002012c070c6d51dad00c6000800709720dd48c28e091de23af444b8da2800f012c769400181c200040038031020e1542070ccb30063000401881b101c2143480d8e9a81c3099c0d880e1006200040038d97050e37dc4518e6a850f232c05784c1051e0bac6fc42678002038401b80311d3906c62dc80e19cb600c60008007020e06c407088cb09820a3c26980310f9e3fe442840e1800e00040d8823d020e03842dc8f31036a3f6c0e78e46838f175481840e1800e00040d880e11b4506c608386390a1a12f416f8907118e126c25082630cc60254116870b09661c3c14386a504020af413340e1820e03847774107847a128c80d916501db13cc3fb880321f60b62070c23d0c7219b477888951c1219b41558ff92292262c26986990cb63b92018cda31ff23822000c04b1d0a012c67380e1000e041c018863900963eb4251901b22ca00040d880ec8003012c00380e11f5a2eb4083901b0a06128c0188ed30c723c540df81b5122e0de419182af0eca10141f98421091218241468c5b00024244445410780963a14003804b01c23dd408381c709463eb20e3c63906d5041e2358ed281c3012c336889e800f001c08380e11d7a3da466981c71c3a143480d8108838f16e47b380af1dfe071c0e742d987222102070c107000e038474e8e5b1b2e233473580af08dd)) (q (ReplayFast.packedGroup 6 0x42b414541e7876e0e3c2d4828b0d4e079a1dbc5a90bbe40021cac3dd072a250217dc26d0fde1714382427d84fa00bc17d85a1038d0ec611583b0864f16e479c427d84fa0c9c1db8f1f131e3c521dbc3b71eae0f1e4668dd8876f00ec4c78f4c864f3f0c0a18fae84fb0e3c13683550b6e09f411583270516180c098411189d214f2038c11100e2011a1d8c779040501c62f0807105f716dc1a0832680e333c417d85b70bc23a041aa844b08ee01c449a8721075f1474804436781b20d1c4b58078821f08ac15e810e85f70bec2f08327198233dc64a827d119a333a17dcd05131e339a022c1670089044602385e1064e04440234045826204b4103813d109e1914022800882230bec2f081110b6e0e3c74083550682112c1b38071126a19a4804848d086e3e6a038d131103e06340a380710bf50d9e2db83411e290bee1b385e105f616dc1c78e8106aa263c2258fbf049b0934385436786ce0eba088c1110bc20c9a17dc47f04da1fbc256823b00af171417d805682230ec413e8111036a16dc1a091211e990ec608883af8b6e3ebc1a0ce8108fa0f2c08a83ae82231784193834102860d9c1c7835507663d5c466839d16a60fdc335837d17fe1294088436782863f0a1a3c12d028e25821a0c1b50b6e08ac83b8130864f03d42db838f1d020d541368477068d08562c88214860b0004182430780020c1a057c359015d0c2e00087be85870004193429580020b0a08fc63309c9043e07a829480f7046403d40a58c4e029207ac149023d02c60878616808f011c65440ad8cae02a62bf830a808f03d40238e5a813b112c03a40518b5e02c2023c09d00a202b41d880371cd63a1473f81b502ae42242dc828f02ce3a6c023883f1d290276028800101520d0473983b11cfe0d9c04e8e8486cf3a7473f84e9073e0ee474a88cf08dd0d061a08366875b114c8e943678c5a3a142ee87aa86830d9c74e8d2709d20d049058e7e868316cc1a04367873214c414782c712fa2aac7fc8d96815301441b380a907623a141d68e72815318b40548d27076239fc229846f01460d84052837f0f0d0ec6137846e815318b4298822f08de3a140e380a886cf01441d883671d3a39ac4568e7286cf0d9c74e8d2711fe39fa1b3c531051e3fec735434185fe3a7212dc0d900e609fc815420d81e60f9c06c8029083e44fa028c051006e3a141a08051006e00041db820d0916451c4be836708710836028803706820edc1e883c7041a0744269843904b639fa1e8c051006e0d041db81d7078d0ede1a08001037e0f441f083b709160f241218d271d3239ac7398217036a24821f0c05108de18bc7358b6b182a40cc3358e94876f014401b834107a20edc4be80d9066e17ec0b390891cd50f4602883411cfe3a644868451219a3a521e3c97d076f1f5c8a3417ba1020b2c0bd43418286014401b8e84841b0d4c389876f0b2d03fe06c8337041a0d02028c05101fe3a7473f86bd1d3103fe1d8805081fb03fc07e43b1931e3a721d7c529201102c61f1847d06e5014e1aa8e81051624d4212830880a3014c05880511d0a39ac2378e731d3a3a6473f81b5047a3a540d3c6dd02ae0a3c34790e480a3014c0588e850796005473581bf1d2a06d41c785a916d6199c60a81a700a205e402087fc81633a142378e731d3a1fc43198d97016237da029c0531d0a0eb673f809d816e365a029c05312ba39aa029ce850bba0f2c00a8e9d1d323a542f189ad005e022436e8b6b00a602746938c151b2e010404787e2875318cc1f043a78c66424a1cdc309099e01f21cbc24903f905de813817681170b2c0459080872318b411783fc871b18b480f438b8bba44340de876120390e1e2af8104816302c42ff437b84921042045c24901150de6109871e841b0f9c079820d01b20cdc8e2802886eb3bf42288f0086d707943e04369818e018a194c813065241b2060ccf11a0219bc66e403989a6010446f80390736039c00d80c701810d963c68a1686b7193c436887685cf11fc136887705ce193a1a4c5130b1614d4836433389da0ccc8e9434192c20bde0d282f712c90cde1a5863d20550cce1eb843a8663081c00543238ada048a18fc3d30f010c761e2880481ef010446f8153007205ac07b408d8a221b3405f85690cc5002e225807900ee031c046801b06b6002a18cc3bb0fc10c4606d80c280973e6c7bf804b1f6d08361f3820c860f3bf40758f10860b3e840758f5c85f30a9c48d42c3858639c2175c0eb1f350216047808485c70b8c2e542e1854e361210ac5a704290b7e2c8869f000b0e5c002408b892a022c1c388fc85bb0b1c2fc8263002a177490c80ef039b073469442d98baa0eba161c0eb1d050abe8668e58836306c406242a58b66407a151c3df06650a4e2ee819307b6446c414917e851b44346949218850f0f9c079819322360ffc01542678b12160428942638bba0ce41a281c32305098602e82c284b711441824251a27e436450b42458b02198a11ec5d50cb908961538726814f0a7c05342158d460012106c47f0b25082622a87ca83a71a7418c41c987aa0364304889920da44cc21588e883730c1c30a40a584ba029203dc07b01d6050e1aa8e810766112c21b848d073a0fdc804409783de19d421b407b81d601ec04b84330b722f1c0a184e9028241e41cf835b066e360a0a1c46b1fb5) (q (ReplayFast.packedGroup 6 0xeec4c18d09076237c21ffc09d1f660f1e4568ce8853b0444005809d053a0f1c1fac21118d50f1e088800b053a0fd404e820a84230a9c82a813902ad082e1e383bb1bbe33dc57c8af506c6213c3d79089073a116c22b820b04220a640b5842287eb02747d083e1854e1ebc6e5429d813a114414e87f320f230141d88be2853b027414e83c398c222b45eb429d88a20d8c1e083c3158616e453a843922821c342a384ab0366094c82a892b09e106ce5158498801702741f08aa5036630c47888b85198201041dd836300160e946d741b3813a06cc3f986bd187106ce2288f1b185e2a7c5c1836307820f0c53a8439228212342a3837f095615f41be8dad197e0fdc42787af11be082c108829d036607121f0cf371e423c5c61a83dd8776260a1dbc7af1b91044608880331e81044604e803302223e5478588ad19bd04461a6809d006604441cdcf85119a36fa088c03307360a9c08888ad19ad0e6e019809d1f210d360198f08859315348154177836a340204ec001073605dc04e8f5682ef05dc1a682c922010d362d58177013a1c5c0844177813a05dc1a6839b8b561e8a1a6c5ab069a4724084434d869a2884084434d9dfe0e6c3d487ef0476429408481670f6e21bc1a684a50d82137432b8e1c87370e6c0b383b71c3a0d1c7af817918850ede7a6866f1ec90e6e8448cd2869b422466885c1199905de04e803313521d8c7a040ad80b6441c8e181470802015204ec09d111e46f404e85b9015a3f0478f81770b5633c447987a11c6e0b5e4b1834682ef3c7c510839a815b02742dc8fc10c5e3e6c2ec90ea813b05dc04e81bb015a46f42dc87c905ae0ee47e642d786c611447eb40ada37a00cc4d4409d82ee1aa41db82d7013a02b407c88eb040e213c1a685b916b10d3607c8207109e17842dc8def053711448a08a7506c610e41c18547146e07d2056c09d0b723f34866915d0b82112c1fb807501b2391a04ec09d0066288414d8bbd015a0f7214dca210cda1aa412883dd0d5e0a6c129884f069a33e21eed0cd22ba170422583f700ea036441f8e4484a311448a0866f14ea43341b184390706151c1d984d303ea094452840ad94420e647fa866f09a62d8c06c80ac853719b414d409d912628841cc803307ba0364054865709a60e8421c83f701390b5e16b8177076e224c1b685b10bc21aa42dc8ac311d60f845e58d0718f6392c0da8ffb116a0fc6147803887c311448a08a751c4a0d8c21c85470956272c0fa436d8b720db42a843dd9b62020c70a42d794420f742d583e1109e081c16b80f520550f8664c8c030cfe37821eeca21076e36c47938c330df6213c225845107af081c2cc8f2e87a300cc4d243b782ee0edc01985ab01ea370c784825315c2437471480d9068e25ac81543b7806626a40198a211e122e8462882e599ba19ac7c34177806616ac17281770b5624dc2d58dcf1e2a339c1d8c253109e0d36103812a863b00cc7ba41778b5600cc0bb82e5a39226a412ac0b710a105de0bb91bd113d05de0198f7502ee09542d581ef040e16e478c812b19d505de0bb8c5b1e2a339c18e8bac84330654096417794423e8a04fc0f50b5640b4815807305ad024e2d5903880a703d42d58195068d00ce000803300a611ac02340538066014c2ec802e80a7086401981e7012646f402940938066027c0f381770126042477f8c43172a334c510866b1ebd05de04f8f4c812705dc17240538bb616dc3e3828b06aa024c029860302b90b961c780f51d0211dc35383550b6e01b438542198066079c10c828b06aa405c81f8207051b213c4284219806608642db91c8843300cc14681e702ef16dc03682df01ea18bc740828305ca11f481288790a521bfc10c90090d26156c1898176851b00cc2db8717006618bc813828d069a0ebe78f839b99e23edc632866b176d0d360a1828d9f3600cc5108e8106aa112c49a83f3075d079e31485b708fe09b43f7823b21dd065e0cb8788813f18dc1d840718c9e027c43b4033800200cc0f381bb051a079c08c80711f6d0a3601981e703760a340f3811900e23f3c4c78fa2860b06142b7428d851a00ca0f3c03303ce0a362ee802e849b177414641e783ce11fc74041e783ce011c0198f9b049a3eac13ecbad1fca3d32126cbad1f5e16e47d68e810c6625d42258fa3105a474c62d8e33058e403421c41e7808e09f412681e71ead0936019827d1f863efc2d483551d020e3c22585b91f8218cc8c0824d1f6d09f613e8047131e3f647b48fe5179109f60198047131e2f2431f82070b723f6c319827d07fa25f213ec4eb0c7e451c21d820720b60a3c1eb40ff872a0e6a019c27d01fe005401941e7976e186c31f403380663c7c78a898f1e6500ce01980ff008e079c1828141176d0c169198c64806703fc02381e706aa0ecc0198305131e2eb2182c98f1106316a019cd0518f200cc5e441e7871e03ca07fc27d01fd072e0e5839e822b08046f9820281ff16a41c7826d01fe0f2c08a802f068240241458515121503fe1aa83b31d02112c1c7826d008e079c1db80ff12fa0c14183841923a63c6a182c97d060a21cc20c8fa91f4a1a1c7a5430592fa05cc1a6874706090ede740847d071e09b41aa85a9126a0fc4334842520121c8c145867d0bbe424a1a6c17312fa1064851834c83cf3a0423b838f04da0d540f3834b0912) (ReplayFast.packedGroup 6 0x5c26b81f102aa1acc127824b07020e0c107816b0ed9017e2ea8f5e802f0a9c0f882a720aa055c0aa8133001e003402f801706b902766c483dd1ad9002e000800a808b42a4856922e8017002c07185ab01e200cc7bf80f11eae03c4005809d008a0cbc71b8fc3114e3762022c0f1001606ec0e085b9013a01646ec8bb71f823edc6788f9b18ca094c12883c5008238940f78fbf162e190402241c18bba05745db8fb719e2070463240f180660ac47a0809d006603c47148dc3114e3e42078c00b013a00cc0dd832f01e20c7415bcc511f2220ac7c340f180160cbc0dd885f013a00cc2ee901f135205743138ba11b8631447c88f8719ba3e340c280f101ea094c02086dd009e010c8d888168563002c04e803306320ac415b818d1062041c70e8f4d0cde1cba15bc00b03760ac418c800b0b720d1c42f82b7059208ec103809d069a3d2c7a986ab1e9d0d1e0dd836485630c64005809d00660ac40c68831103e041c3978207068e1af44278dec868f38cc0418dce8563002c0dd83190016217c15b82c90476081c04e82b1069a38cc42781f10552375218cc5b9001602740dd832f06320d941a387a904a2059c5cc8c4719aa14bc7a84365a03e3d9c6218f5f104a25da18cc00b065e06ec2dc809d05620d1c11d87a904a2059c1b2831918ed0d967d38c5f078a1f821a3c32f068e0d361a68c790d7a31d21a6ce25116a11442748fd8868f06ec7d18c5b104a3eaa158c5dd016e05746f08c0319322d5c0e0c1671021038e11582d703820d1c2cf820304020ac4071827f05910d1e11582d70382217c15b82c8865f063489f87c112c207942b8812d0b3a05820afc185025a07640af42d78b56207a164c2c901c50ade118832f025d07ce0c582b70a15002e00581f30b7208ac2d587630262258c68141f38b721d8c798400b83e6002c04e80331e82073e78480b59f2222b466e400b8016073c04e823b05ae1ea40b39089016a154216bc0b51129073e005809d05ae3bfc1a38f6519a63da422881b506c6073c84483b3071238721a3cf6519a6310c5ca8451036a01041b1880f11be0ecc7af83f722090b5e005809d016e0b5c193cded115a326216bc00b055702dc6d8425184760a0205ac8f50501002e0058003001608ec3d4809d016a067c12885b905560a047ad42ab80660274005823b04a216e47bf82d70f5202d40cf85b5013e0a047cf8fbb15860ee471d82ab073d0b5e78f8251801602d42dc8251013a1ea40cf823b00660a0416b8f6f1ec63d0448f8f5085af02743d4819f04760a042dc8167042242246854251813a1ea40cf823b00660a0478c8f0d1e560ee41b18419089621dc70b40b5816a07ce78f8f57013a043e1088fc2816b02d40058033021e07cc27482111e8222d462141f384761ea40b3809d18f2422418c809d0066338a087c0b5001602747998c3309d20f7411d83d12142166205acf1500161ea40b3809d1f5e1a6c7a6400b8b56002a029c22b01b201cc05a902a8017002c02981f304a21614447809d045603e42c282d7021e16e47ee891f1fa1043e2c286bd0b7202747fa866f09a6393c0878a1685af08ac09881670b0a16e48448cea84a30b5c7ab805303e60c9c16b82510016027c04e8347033e0d3408890bb227d0d360f982d7158638da1a3c09f013a2b0c446811109a63f9c439432785ae07cc12883e11e910b5e12881f30016014c16b86bd064e03e410387df1ec90c9e108891f1ec10b5e12881f305ae0f1c7a742d783e60944029800b08a20c9c66691d305ae38ca193c05308a207cc128800b013e027415391d31c660444269853c84a307cc005809d04a23d7404e8cf702160b5c71e425183e6014c005809d064e09447ec819f2322016c04f866f1c9203643e081e51fea010c269836484a307cc0058053064e02741288f6d1fa6342486690890216112c0b38e4d06ce04b2128c5b9013e02743378ff509a604441288b64864f02747d9809d1ea6114467681b521120d8c3d08167076644fc71941f380a607cc2c2832711e2208c27485b91fea3cd2193c32703e73c7c0f98053068e1af4797434780a607cc0058f171df6114407a91d31c6603646d683a520550aae269811083e70274799411181b221f450b409f846e418a029c00b00660d3404f805301f2081c11587df1e81014e04f85b9069a002c019805304561614098816702aa0a3c15581fd04b638b2029c09f069a002c019809d0222081c11b87df0de23cfc7a180330dba027466587931ff60a3c3568875142e03641a3805309b2157c8098125125204dc487411180660274097813102ce055408886ac813f16e4019809d00163e5c0f980f9013d07ce04e80330ec63d1c0f986ad076d07ce04e8033068e04944178dc8813f027401987631e8e04bc6e4825303e61ab404f83668223027c43b400b8b56002c2c2811107fe0dd41d8852c87ff04440058585013a0dd41ff84010d7a216a200c5b918fd0ffe1ba811100160ec6115813102ce0eec11587e086eb002c2c2889c864f161404e8326822300cc088800b045604c40b385850b7242246704111801616141e8400b813a044400583751eda3d647a783dd18890dd600581111eae02742288f4d0fe641e4624429d9df60dd47128c2a8017044404e800b053a0ec41088fc6876302741ff83b118fa22b45ef43b1813a))))) (q (q (q (ReplayFast.packedGroup 6 0xd3415f8043028e16ac000800b025a059c0f185cb044e42241bf8153026a097c1658d8122823582165c37f20fa326212fcbbd168e400c5d04227a102097415f85ab0c6e0d340218147025a0654165835d06ca030c27e80048157000c0558001111d00162d587bf00fa46cc00241f38b56051c09681e305c502ae0f982210136000483782bf0086051c7cd8221013616ac000812d21b2410471b825f032a3edc0558c6483e708842d5809b0c6e00041a6908104be010c0a3812d032a002c1a382d8837f3c748668f0482ef2efc8018ba28137000c04d81bf037605da0dfc09b0bba16ac3e381bf121216e4000800b0f9e3f5c6c18fdb1f8211548e9417783e6026c0bb800b02be00041a382271f46316c1a8c40d0df5089e005809b02be089c1a841f38136002c0af800100160b641ba82b71ee905de005815f043e07cc0728177071315d488640e58afe157c072809c82ef002c2d0817686a3002c72283d31a350d1e7cd8d75078e3efa190c3751ee90b6600583751efd089e2759147116a1baa0dfc5dd043e4864886832108c21fb48098507071505de10f83fd06a2404c2bf855f129a02720afc18d0b86057c2ce85f90c0e058416b84e3068d057e2e1818d0f8e463c89885a102be19540f28043057632ac18d8204814f0b1c1a892130fb1027616380c28137000c0bb800b0002029c22e83c9037e027405688951a8a3cbc7998f27171216ac11086dd09b6026c6d88227011e0e22053c00102ee06fc04e80a7036506fe0bb809d037e16c42ea9001112906fe0bb81bf0016000422e8f2718661bec78441bf800205dc0d9c5b7001622540d3ce8106aa0b7c72041778006002c0d981bf013a05dc16c83690b72360c6468d811b0a02b40da81a71af90da60058d60837f06cc04e8177037e114c005800105b20f241b480ad076d0da6229908906c621c40b383b307e604c40168de9178a081c1b443b7801615446808cf9166a341464c85ab0442136c36e808f01360f421c4c6f110ad06fe04e8177037e002c00081b305b20f244218ba11b863e34110808f08aa0eda16cc00100160e220bbc003036605dc16c800b00020f240df800b1ac232346c08b4717e6114420042d9813a05dc00a800b191a2fcc33f8d7c82ef05dc0d9800b0002027416c83c9037e3e442298bc918f23414200c041036a203458a804e85b3005463c8fcf0cfe34120bbc40102ee06cc04e89a91ffe482c1d984d305b20db2200c177013a00541b64177836602740bb84008813175488c44018c6610047c68c7508a61bec0e38fca880318cc33284d709c210240e38400881311540868fe90e1a19b47ff91710956103c43887970932003c832440198a23e1c421881482ef06cc04e83cb002a1024103840118ea3f2c0bb88148803115420044098b6e136a200c6470d2a12ea1ffc23d1f0d0f8682c81fc8367000c04e81b307c200047e143e18002002c6ba800b00020d641e485b91f823efc5db85ab044208f422f809b1bb23edc04786dd09b60f4642b82270de10ede04d8848871316dc7f983cb07aa199c43090668367027400081b3002a3dfa0d9c0011efe002c00083cb1d020d5425d91b31c81027604e8f15000602740058d45076e0f4404e800b00020e2422e907903663cda1e8c09d02010ede04e83891e1e000c78180011e0a13a4785800b1a7a00043328f04813b000c00583b707a20f84206809d1ada3ecc67481b502ae474c1478e332416134c06188c50a09027604e83b707c20f440058d6b001610342d58ce707e742243a98167076600b409880c712250f861f083d1876e002c1e883f31b020fcc00586bd1b090fce22981b320f23f620d9c4530b721af45e490030ea63fa48b8810d070607d42a38664813b02740d983e3801635aa0d9c09d03663eaa1e0c4ed1c6506ce1db800b013a0f8c20685b903663ed42d58bad001e37520d9c3b7013a0f8c1f985b9001610342d58bad0cca1d4c27084d707823fa48b8870d095606cc0078fac87e716e4005809d07c60edc2068c5f0b562ff40078b2087c702741f0c3891ee902761db800b07a20f841f1809d17e90f8e2288e2517e50f86229907907a6114c7128c7c87a7114c35e8e2518f10f461db8389001635847c6878f1f210ede000800b1aea0e241db83d100020f4c7ce845f0b562ea42dc8f9f001e372a1e9c3d100023efc2d5845f000216e46ec90cd176e24fc10384db01f23eea1e8c0010b723e0c0008dbf001635745ce85ab09b63364103908900c6059c063885d02590ede0008fbf00023e6c0058001076e35d400083c78fd631921dbc389076300047bf42218b5608840a4812e8713000c1c2c0010703002c1bac5b7071e3a041aa87310dea0fcc87d400f8af6136a004c5b906b2023c35b816702a604d409c800f0012421404284ab082e154c24b838486cf27f428943658dea24d41b9435da32646541b9434d844e48d2055c3bf02f202ac39343478442010a0afc5f9058e170c8c783511956057c18d8042865f379c49f8bc2863b00f47b490791e990c6622f86fa843b34f4785821704390b267bb8f7b08d2356a158c38f055909461f1847b06e5093e7c882251f0d083e2ea83d3022507061e28ffe82d700047dd88eb1f8904ce02f8cd3036a2c2c46f40f180020a9c00b87af1bb1005e9058453086e151c08682a720aa) (ReplayFast.packedGroup 6 0x13e02785b9000a03dc229809b1c4a31ec8de907918f9026e00281bb009e03dc2298e25013616e4086409b801e013c07b83590002001404d821721a204ac05ac18f0bae02d2095c6bd18e503de02780011f7e003c07b8217109e1fac5ff40f78fd630fa027c005001e002c027812b1f1a0014027800b001e000407b812b08aa16ac49b90791f2104ae0c685b7207e0fb48c78859048103de7bf800502b6002c2db81a7111d013e02783851f19013e00281bb01ee11542dc8001000a002c095838507920fbc2d58305237a31445d2804f19c201047c383bf104104ae07b800100160e141e483ef02561e3c7c5412b88aa001483c8c55174e16ac18283bf19c6013c020882081ef000416c40b58c3e058a018c5a10b3e1f1a002c0310002001405a8f1f01ee0aac78440f7800a00c4000820f036502d60078eff0063003c0058031016a16e46a98d83191a28844568d84816b001401880ad0b6217842dc8409025602d435491c911de1a642a88b09160a085c0da9089109e155c0f881ef01ee2f1a05ac5e1015a04ac1078001026a02d2095c001001e3d5c6218f6508aa2e5421c84d3026503de0ba8299049603da018c5ab025600040188005026a472412a888e826b0c9c05b825320aa3f0a095c5ab000216e4005812b1ac2069c6c1412b8062001400085b902563f5c10b828c8257002c8e481a7016900c6007800b0256354c00785ab0002002c01881a91eca0fcc669412b801e00040058031035203560078c4301831bec7af4031800200662d5800f001604240d38f40802f0a9c6e4400580323c5400c800b1a8a005c007800b0156001400c80011e1200c479490031e4100c600c8001000a3c2401890031e4d00c68688f1c8033005c0058005003235ac7d58031042e213c6e74093915a339a018c001001e002c7a78f3b199a09e42d583f28033001400b80010032024c01885ab00163454129884f040e04ac64640318126003c2dc800b0b56030406a810d206600c41d98ffe821b114c35490031ffe10e426f810d06c210dc25581f51f95035635485b900223e3410b84550aae2af40f78299052204e434b80690c92191c0ff818102da054a060c6a900223dfc5618fbf042e117c8688649030201a2049c00f0d5216e40058f411aa606a45ca8363219a0d840868383012610e426f81f51ec228847b540939eb628847aa401980020064049800b04223612049c00f0016024c055c0f900b6052445e40938422024c0558f9520063f4a055c5ab042e11544278dc920060fcc67f40939f0a3f1c8688fbc8033003c7a08f571eca1af47b44005802e0004036800b1d020d5437a83e50009005e007800b002e3bfc00c80d5109e36b200cc00b002e003c0e54017812602ac00085b90016030400b8a211f5635ac62d801906ea3de200bc00b000203041e180171ae222b4643401780160e0416480191f3a3ecc00b8bae8033085c22f875320a601a409c801902a503060078f4c8157024c2f0800b000216e40558a2101820e1409a816b1ac6361c3f98d7882d728842dc85e102d604742dc8f8d042e213c6e3416b80023dfc3f5816a826b1aa40008c6918a22ca463d8bf7042e213c14d40c18b720004007800b188e3dac1ba82791c4a3d02055c001001602ac1c28135042203040bb8d890fe635920bbc211023a00047ca8ba7042e199467181f1157e06d41f840c180162fe463e8217109e3012055c00f0002002c1c2809b015635546a587f31a9d02ae0078001013603047ac87eb1e79024e05585b902ee087478c87c3012508760bb800f0016072e0008eff06ea11746198e25043905de005800102ee0dd462d8fa31ad63eac0e58217102a04e40f741cb801e002c7a081a90df505de000800b06ea05dc10581cb0443357c21f8e24839705e48448179077e0e742f681cb1029082e0058bef17d62fc437590cc82ef002c105822102ee10fc7128f8682ef07cc40a813903de085c0bb8bb88443003c0058f4103523892105cc6d18ca400c62841f3877e05e440a89f1100a25c41cf40ab870a003c0058001015611740f9820b01aa3c6c78b8f111e261aac781420b841610e42748d491e5a400c787420b9e0a389461841f3853a3be2055c00b015607cc105822104be22b41138c8684bf3ecc7bd88251f51089e005820b04420a9c3d78dbd002e1d2c5d7422197da31842348c5c84173e747d084691acd07ce055800b026a08440df8f911c4a114c2288d88837f2fe4639900318a904d61fa82111f8e082c7c240ab801e002c0558c3d1e92353479d81c11e9502ae005800f015603046ac8d4b0d7a3552060c00b001e026c0608f6d1e8e09e471240c1801e0f743c78f428157002c0078f591eaa3cf413c90cc813730fc6248c450d7a30ea007c00f11aa026a007c09b001e176431b90ea801f026c35d8003001e225400780ab01823c540058f271a8a400c78440c1801e00040d940ab801e00040058f11015611740df40ab8002002c2d581a6801f000c007889f001e02ac060800b0b7226a47e690031b050306007822106aa0a2c0f990ac801f030405585ab00162eb47d58d6b1b9e115400740c1826a002c04d80010b56069c110906f057e010c0a3812d02ce42240608ca2826b026c05581352102097431b834d057e010c0a385ab025a059c8448ce6826b026c840825d0c6e)) (q (ReplayFast.packedGroup 6 0x199c1e5847b06ee07543f48328802f00f40dd8016807b002400b85d5000a46ec01e85b9112a23ac7ed88ad0aa100f60028009002e17548dd800f0211005e0058017000a002401e85dd0c7616e4426403d807a002400b80050c76002c2dc8d451afa21345f981790bb20b840aa403d802e003c0058d52802f00f400b800100ce01141e285b91ffe3f0200bc03d002e26a2022c03d11c5005e0228009000a17741e5801680cf00f4321404586da00f602280050b6a0024313901f239200f4033806d016e114c37d8de080db000478f8fc3044a3eda033c009000204cc632403d808a00142da80090c4e407c8e48067007a093c784406785623142022c0450002003c7ab8f4108a60352022c00f021200f61588004802f424c740864b0975002601e801700120014005804502b603e410388eb00da019c6c2406d801e002c0048d5280cf1f7c6a24045802e06ec002801711d6003c0008009001635d40a18d53039e01141dd89831b0900f600483e2802f00241f1803d002e002400580670b72360c002800b01363512033c00b0b72360c002800b191a345402781b504a6212a01ec009001635f4005803d001200142dc8d61107e360a022c00b17e5005e0048005001e002c6a880171a960ee41b1835f08960dfc2f48832802f16e4007800b001200141588d568013005c0dd801700120014033809b113d005e0048f15002e0014004804511d6024c7d740458012227c0078005001201b403f8f4d003202d40048001000a002c022849f1b9e0e9438a40b58bbe46ea03fc009000a0ac444f406d801e002400285b900ce23ac7a6806d00fe3dd478a8bad01e23eba03fc5b500023e6c1288e81072a112c23a8437091a402403f881d1f5901b600780050012019c7a688eb078630ba033c009000200f47d18c5b1f3607047ba403d81ee001200bc00f1e9a002600b81bb000a005c475800900da03e410385b9016a073c01e8453019e213c83c8ab300cd033e3ef884f1622019e22984391ffe137c26a83b50e82019c21b84af093100f6000803c816b002c00b800900da0014475800f1e82051c000831c8013001400b88eb001e002405a80cf039e114c7128c79042230ca067c8eb1e82114c83c8e25189102d6007800511d600040a3803d821e3c7a004c14306aa0ecc00b8395000a23ac0678001001e04ac77e80091b71005e00080050b6a16e405a8017103e026c09689a91f82400c7e64017800a02d400c85b9029203b400b803d08a600148668fcd086e1234022403d800a18a400589a90d3a0114380848d06f61a3200bc5b9016a0524076803d002e114c09c907920063cb209cc0b5029203b42dc8005007a005c2298211219a3f541408207065d005e78480050b6a084455e8f97002e0e94140403d8002003c0058f411ebe00f486640ed800a006400080ed0c523c7c447869d009e1c04479813d12d21a32076c5b90002052c002800f02a603b409c8211107e3f220a9c39b1e09052e0008005001e3cf47aa883f1eb505260a1838f00020014156888e819f00040028e8108f616e41ce83f7201214a47e4803b1e4502d600285b501ee02d481b80cf02960ada067c3b100020014447883f1f6d02d600280f7000202d41d78149019e052e2298e25219a31b2067c00518a20b9406741499742047459240b5800a03dc05a8001001605240a9814b02d630b4787882b1e0d05ae1088c5503e63e2a0a9c4531c4a41e40df414b970208445d341498b7200140a4814b01da0fd410881f31f7903b60768f1c82972e141088bba829331345ce8f0503e63df20a3c0011ead02d6005800f00023d0401e80d4813716d440f89370062006419e869d013602d46554139800221ca096c2831d02196425d412b801e2e5207bc0011d020e3c1aa8475126a052c2538721201102d618d85be8137189c16781d2809f16d413b812c808b1c0440e4019846616d40ca82190262051c11c4005801e002c002809b0bba02d4002809b008a177400c800b009e03dc0958d7f11ae357a095c0f70016013c00c8d6117e620946c0404f8136001400c800b022e049c1d98167009e2fca04dc005001e002c04d8019000a002c0958385027206ec6b44139837600041108bf08257002c00c80f7070a04ac5f683511ab504ae2d585b90bc20064002800b025604e471284511b0e20ac38b8d88827300641b4412b8032000410540f78016000400c8d74809f2d1c58b8c8c80330014007800b009e177400c80b5831a425c4e481c307d20bb200cc005009e0064022c5b1031e043200cc04f0002001400580190b560c14086804502ce02d47e58c7501ee07047c640f79f0233cc4088bb88033013c00080050bba003c00580f708aa16ac1828045016a04e400c814911ae04aa0a4c4550df626a48de80c184123e4200cc00f0182006209ccc4318a204ce05b8c0282571dc46e0410d939245dc18a81c303b204b207bc04f0002001400585ab060a011405a8fb71efe0c6463240b58b5600040d3828a809f0014007800b0136002c000804f000a02d47ce8c5d06ea3ddc22986fb03763e9205ac04f000a03dc086812b0266085c3a980b5078a1dc46e64133801e115437d81bb1e9504ae0078c3d0ee22ff2086c04f0016000419040f7801e00040278f49042e213c6e5404f800a013c007800b013716ac40f918f1179) (q (ReplayFast.packedGroup 6 0x64c037820d01b9064e0b5804d00e6036431c89670e221b7c13f804282d701341a586e080df04bc026c39901b2088c114816b00de1b7c026804280df18dc0fc8174809b0cf40b5839901b201342c081050b02162483f8a08809b0134037817b81b241820b5c04d00de036431c84c2809b08a411180d90c9e05ec31c84670dbe010c0c0804d04e20d5c28180be809b08a411180d902f618e436f80430302193c2368471089605ac103839900a60fac026802702ce048c1578e5282f7193c1cc817b02de08a4111805301b211f429d80dd227e060436f81a1034905ee327844b045e064c240820d02f506760168181034905ee029804702d60e640b7817b02ea0a3c0ce8ea9150e3b6a0cecee5150e41e475941938732193c114822301b2164423b84c7098a41b406e83eb0dbe068402187c103ca07a42e7416b87320364019800102de05ac06e87110dbe05dc111804303020ecc0c9907b0c9d064e1cc800101b205dc037808720c216242c085130cc5060606c802903c244fa0bbc033025e037631b862d02ea07e415e887700e61324240857f0b1614cc08280dc82eb036450b88750abe144c2c4853320c105be06c840b058e027443a855f0a2614cc29a864f10ee44fc1428229030e029c02185a109b244320b5c001006607ac0068f0500a639942358f0f09d22e040a0812104e610e206dc5ab01b5057e46b8eec826b3b4c09a8e5102d62dbc77687a902be059c75283bb026504d6769813502be3a9209ac1191da6000475483bb026a3a8c03d8e250896114477686270f56166411a816d85d21e1a09aced3077600440008ea9026a260c759413580023aa44868eab026a442c7768473112905ae76980011d52057c3f98ea482bf00040a18ea882a7195c06c857f0b02100c161906082970d6c2de8876829327f427c4147851e030c06280c701ce018c0f680848117000476d8da111fa26042758eeb0116381a034c45300d102d605a9024827f00044cc90cc8273057c11582d6826b1b8c0b9843480af16ac0f3805682672c5c659412f84b60802096c2a912920cca03cc1d700f2036488d81930bf9014e06c822b00a604bc03981310512065415e86e703f904ae15881a68253030c1c380bc824b3b441dc8eda821f00145ba40578fde08ec23f837300ae09b2079c0d910ee01cc26484810afe13ec33140f187960e3c7fb809a81db1ecc68040df8422003206dc09f0221025e10b809681ab00146cb8e7f016e3a32067d0eb1cb50336377819d046e036c18140b5850a0a2409740b1881a474a01bc005006d024e235800508de133473f408788d6003a033c5b9000a019c1378fda80cf021c1ac838f001e00cc0338d8900be03cc5fc803311063f946a48d590bae16e41d38d8a80cf0e3c0078bc90282021c079806718fa37c415a80411a11019e0338bc8810f024c0584067801e019c341808f1bd9019e0008359001e019c7e38087177502c601985a90616026e14584bb0c4a0d2c27386a681270e3c2d480330002024a033cd7b00663e1202fcba700662d32027c5d11c1101160418e08805f3af40278001005e233c76e8eed008a3b4c02f8ec9019216bc17f8ef080bf233c77680451da6000476e80670fe6308a022c0011dba00544ab8ec8805f00bc7728ed300023b7402780450bb618bc02f90931d91017e2ed87b312f23bb2022ced300023b74778804505fe16742d9841c808b3b240008edd1da63bc42748fe71dc900be2ee805f009e000476e8119005e47241308e09064614042d98ec90106368a017c5dd005e013c2ee87b30089024e16f873080ff01fc000838f0b5226b4398407f8c4e0a9203cc00101b202a41a4865680db00040758ed0808b098c03c80450bba04644ab8ef51dce32d45bd875f184a369443d806d1c1501e62ee8001025101b61ad82750e76160487d83a30cad019e4a2828f1fd5013e75e804f00f6227a027cebd0bba013c764802f00bf483c69b404f80023b744ab8eed009e3b942ee8b7919661d7c6118da30106382413a83930429013e0818015009e177469b88691d91013e1498699053e17746598ec916f201042928331064501162ee83bc801b00040068f570212003c0688c43008a3d3400b8f4119a625b47af805f038e235c4bb404588d63da40008f5709d22e5431f8439040e263c2258f410b321af47b2400d801e01b403c800d00ce1542006c633028200340da8044801b18cc068800d19ce08f44d18cf8801b0504235804f214634144f589e702d241e48d189832226149c254854f05e6101c058800c80f3226c036800f00f218cc03f9149175a08f45de407f88d62cd40da908902ae05bc0b4828f20b6081c090813f1792265c4c9907923460a840e2844f089a0fe41fd857c80f3003c036846b01a201e45928bad002e2e8203ccbc9131e2e82036c00f000233c44478633009e2eda033c1b5028218fc0ab8207051e0e5c09d404f836a0504022c63f02ae081c147900f027500f66ba8fbf010e2eda00bc3d506a9003e0028046801721dc03c80df05a9002627483c0800b00140048017009e011444a800f00160024002872b000204d2005c00b000a16d40048017007a013c4d4400f801e002400280170212013e0008019067a02b42da804f23920ac43658281024a17ec06686610a7e43ec8b440458bba24f201ec3d51fe6) (ReplayFast.packedGroup 6 0x32cc029804d91ae3b7201cc051121a23ac77680011da601ec2d2805500b60a5460f8b7501ea06ec026813519660eec58b88b5157a053c01c405b88a23894613878b17f501560248ec880a730745b9884311bd01463c18ed3061a01ec0008049004624340a688eb00a601b40288da280a7008c0554051a1e2397a024c31f01920144769804900f624340288ebc80930124023405186b2174c0494049930a012402885af01ea03fc284804d019a065c07d80c4809b0ae4162819680930c7c2e9876706e9010e0028033048d00a60478064804f2dd42db8027183e2b0c75480290262081c1958ee30bb60572014c5b715863aa40b380291da6045c1d98132805316dc5618ea9031e3b6c0b383bf0265009e0138167031a174475440278b6e04c410385571d5224dc1958ee28047010c0268049004e008c89f8055012a14d403e805d0abe016c43a4023804e008c026854b0052193c23c8052805301c443a80270052152a038c049004e152c02e804d00b7247419e896080ab012402e804d142e0bbc0884049804e025402485090046013402a830905ce052a02ac027227e008c0248511012a14d4284807d0a9601341f588eb00a718f44b04049804e025489f87c10046013406c80430cae01544a980990b0218f425f825905ce0faa021c027012a1f04039854b00aa0d2c8124029850a06a2013c05d009a00a419c8027142e0b14088402780e2081c06c804d00ba008c02484d3004e157c43a828f00860ecc014807906720cf40d283e70b024184225836300b6014a038c0270052160419d902500e5010e01385830085016e0f8800c80a707c477c4027804e1624299817a804f0124011805d00520ce419e81a5004e0b142e98875064a083402986292395014e19d833900460004026823f03390126011805d00520ce419e80f3034900a602e804d01b204a417882d1011a008c02680d900ba00a410682e7013900a606c804d0002017409482f105a2021c02483b31da60e7c26986630b0215fc05f856b00520fac0cc848709022bf2024c0290087036483640298002008c02680d902520bc402e82d1010e162c2c185910cc6134c02486c50a223b4c1cf83b300520604216842b034a18344a090610b5a1202013c05d00020134289811080470174000804d01b2016c01180270052066c08880430a6a160c1e785128087036401180290086009c0cf805d009a016c0cd81110a6a0fac06c802300520174026805b004e066c0888507045a00042b190fb00e9008e02d804300ba000402680d900e2109c01187a901b614d40ce823700a60cf402a4071830201542c18591013d016e02180d900e202842c4859120da198c28883eb033e016c13287c0814301c404fc0430002036483086630a66120411d88890fdd01c6021800101b215fc2c08509017e15a483086cd0902241405440438b6e027c05080710b02142450b82c5016a01cc118819500860dac10c407181b202ec184807081770f7c014842b01ad02860e4804d0b6e027c02e800101b204441b3858320da0ecc269800500f30e7c769405d8002036402e8079014211f406e8875017e0b3405d8512820b00bc02340dd80f2017400080d903ae05d42c380bb8b0602ec803890111b102ee02380790066013401740a180f201343278877050a02ec05081a905ce1ce40c8835a8177017400080d910ea02fc166826720c101e602e80788133162429d906080bb036402e8a17017e407418b8569020901762ee805d0176059432988b680bb21d416085dd05fa13ec02e800101ba27240c380430e76072413a85630132193c23c82c281bb21d40ac81da813b0cdc17b40958f82109c89f405385a204a2026c00101b20134163809d02de21d42af857501dd013602681eb01b2014c0378095044608a4117812f1da6037400686df1e063c4478b804308a2148c0c0412f81e6014a04ac053012a03ce2ea83db0e75025602681771da501be019829f1da5014e029806f06720d0c11482b307c1014e026805303d60254769800d1cce3c4c7818f1108d605dc0d08f1a812b0254383822f04b5025607981eb012a00340978a1710ea157c80982050c662252097c229044607ac04a800d057a010c0c083b31e5e3c7c8858f08812b0f340a98053012a21d438e828f057a011c0b5812f01e63bb41038223008606041d98193034e3b1c8858eda834f05cc2f98eb2825f08bc097419d90ee48ac0394095812a03cc316812e812b02544b080950366193c117913f07b2069c24040958366193c117822900a606940ce818103be078c27d855f0902025426385ce8367014c114822301b206a40d2819d067a456c09441a981b217ec81281a7867a1d220a9c0d909a6285c159806f02a644fc0d383d902d604bc111822f0352193c12290248353134c50b80d9017e12042c08586834f054c3e0913f084e134c50b82b300de0af406c80bf07d615fc082415389a6285c159806f215601340f581531da60374006812f1e263c6c7818f110343081c11786ab1e2d054e2698a170566014c0d2834b0dc2134c50b82b300de08bc0a9419d942e0acc0b3806f051e42ac0b5812f040e08bc776819382aa3aa47598eab0d563a920b5c62d03f203ca037c04d00a603640198ed307aa0672026c05302d60e640c9816f009a29640ba82b300de06944b0406f8732)))) (q (q (ReplayFast.packedGroup 6 0x3141ee8fce818b05f423940358182001c062803518b6227c7d588cf034500d60628007018216e42ee80c9006a1ecc0518f67016e37aa01ac0071a022f143af90a31f961abc0b389c922ee0c5401a40c998ea1ecc34c40c58182255c228800718b6227c37d8fa30b4a175c800827c8183003c00340bf806601c47698143017d01c6038838f04da03c205fc00100663b7205dc0bb1e1102be05f80af1a8a08bc0118895186616642258e24817f04040578d4500463c2479787f3186502be0008f1f1e2a02bc75680051a8a3c24735846b1e661af47978707045e14c418982d505ea21bc44a40af815e02ee0198eac815f02bc6958d3f000a347c05ac46b131e019a057c0011a8200cc75440ab80063bb2054c00d1d79029e82a8137246502860248ef0813f39e42358f7a803b01fc003800512fa0004037809f1f5e00747e1409f800e01fc002897d000201bc04f8f9b0e9e0024332409f800201bc03f88ff009725cc025409d80020bac7ab40939e9a3d0447f8f6880ff001c0028047000e027404981090126027403f80151e82000403f88cf013a024c2ee8f6511ae3d5a049c007086601ba01ac00704c6177401b81590386024c0ee8034813b001c131807f0bba00dc04e89c922ee0aec0e181dd013e024c8b185a50c1d027e0bf807e813b01fc04e80ef013e07ec0e3409f80fe0274077809f03f2071a04fc1670f4a001c851889a813b01fc0c48007000a05640e191b11c1e07f2044c26300fe0a4c2ee9219058e44340c488b704f501fe003800504c6011c04485dd000e001404f807f2432443404e824c80ff01fc00085dd0142391471b88d71c5102860008007007a001c03f806f006e02840038141225222447c640a19792120c8e9407f879601fa04fc5dd0146022204ec09d030e46c40e1407f80fe026a04ec00704c602242ee80052432443412687ed030e0a5a044c089000e177404e87b3021102760038005048600dc2ee85e301120004023806f1ebe3d947b48f5704361b7422a893b021201fc1e440898002001c00280470bba00dc03780890f6601fc2f18243079202747e58f8712ae3eda04ec0070426000401b809d07623efc3488fc2813b001c01b889101823e32044c007000a011c2dc85dd111e3f341bc8699112202244d4406f805e35ac04e866d0bba01bc426895700fe358204ec83b000d026612e86a112dd01be0008d74805f001c41d806f1ac200046ba802f0cda247c35e8d7d0bae2132037c0011aea263c017c007000a349c2358d84803f308c0118d36800f01bc7698103000e3b2400f898f1de1007e00f802f008d01960638074800f01bc769801f008e040c04c806508a63ffc83c8e2507663bc42ed86bb241e2dc460d8ebb1b46001c49c8eec80cb368c04e806f1da6040c032866f1dda13ac04c8cb301063fe447e828f0a623b044678eba813b01bc769810300ca10641d984eb116a02646598d0d1a6a2f9c29586f280cb026400f806f1da6040c4be80651a6a0124778805120f101960378ed30046019445a8c228133007c0378ed302060ee480184191a6e25f4011839f00cb040c00f806f1da6134c2748ef106a60b341888064803f02640008119003e3b7204cc0011dba01bc0a18ed2812f11546ff80971c1902563a98eec80df01bc0814093828a17740dc816280df01bc04985dd0146057a046c62d02bd01be0498ec90d760e6404a806f0bba3bc404682dd1966098c7048099051e07dc8bb80ef0b3e073204cc4ed1ff2368a04acd37012a00541e5809b0b660e3204ac6bb1de217741d480131dda11548e98e0881270414046c119003e32cc09381670bba044c1d985b70f8e01f46114081996601f658b8b7880f3251c006405785f6015a039c08700cd01c62d4834080db042c00640658092165a031c8ad001901760028ed280b70ee40fa40538c5a3bb2018c2db1da500b610980811b45007e7648047005a007c071801f031606340c2803100021aec001899908720d8c26987bb115500c610f80e5014e16841c4401f831a32cc0b3818f003e17740188da316f2308c58b88d7078a3bb475d91bb01963ba2018ccb300622ddc58d81c1167500c66118b1707660f140a288e71a69007e76980af003e00c458b8be720063082018cb1b023a2cea00fced3015e0164018898300a62ddc58d85ef003e1fcc0694053962e308a018c0af083100b6023802d00623b4c02987a91dda11440dd80af06c5014e76980531c120d4c02d83bb130634ec80181bb1dd5016e5f388ff1851014e27588b5003a2f9a018c053021900b6023800102b604e402d8ed3005a1e445bb802320062cea016c0470272016c769815b005a3aec1dc8030805b011c0ad80011b46020c02d8ed300620ecc1dc8e07004600b469a4031808e00c44c18ef10bb6033a02dc5dd00a61f1a017c6bb005d00fe7a482131acd00b6015802d007e031c15a802900c604f425b899a807313a42758b7f00722d6a02ac00101d63ae2029c0050b6e3b2400280010b6a3bb42ee804c80a3114c69b4049810e00e44868ebc80730c34000804911d63bb401c814d00a234bc5b98217127e3672028c051007201240298ed300020534712869880a700040248039029a1e041d98363007223ac77680491a5e3b3410b90731b3900e64758eed0002014402485d300721b3428883f703a2) (ReplayFast.packedGroup 6 0x114c5e6802c807700b401c802b1de20a9c01d80451da602b44918e5a808b00ac77882a7005a00e40f588ff00aa16c455e403b80023b74611803908a600b40158ef107ba2f34769402d800e3ab401c802b1de23b94234834f1dda396c2da85168057002c69b802d1da6040c022804f00760164866805f16ee451c21c8e0709a616ac015405f805a3b4c0f58103009e00ec51088eb00923bb4337809680b3001c8a390031bfa0124755403b809e040c01680771da601148668b771cb2084c01d404f80463b22022c1030046002c0288ec8805b000476e80231d92002c02880451cb600b401c40458bb2008c764804191c2057a011c0231dda00e410b8b790206115401dc93f1b4500e60058d36806b101487d40238002008c77886c91da6050c76e402b9b46051c55e40238036004c011803b1cb5008e03d82f91da6005c34c4013802616cc1c7826f0d3a035c23185f10e15006e0038eac8017002c00d802301a2003a011c00b000a011c01a802b0016006c00680050072008c08d897c807311ac06f8be2806b00ac005801b001a00140da87a112fa008c03c846b00c63012015c0010016006c00680bf0056035401a8037001a029c6824035800a06d448880468057002c01b801b001a001401a8039008e06d4006802b0f422c940118b628073000467880b7193100ae00681b50f42050431f90a300c6055c0b48b11161a09ac09d401b8002002c00280350056006c01b8f1f1cd6225479980391866008c70a8b8923a60cd431f844b07ad00e601a802b0016006c44a8b89006300040028e6b1e3e428c0be880b0baa235c05c401b806a00ac05f8059003602bc78a401b8016001401a802b060e006c77f808700622e0c1ee8b8c806300140238f15010e01ec71287f3116a18fc22584e9040e166479b401b80563bfc015800b000a0c1c2dc8087003625f40118c2f181a30dc58e8c390c7e3f9483c8207128630d200dc02b0016001418380350106021c0968db4801700ac756800b003600e40208031008a0ecc3c08ef105f23af2022c01b007232cc0b8807c806300d400d803902e200c2020c01b007205c4027800b1d7900e60058ebd0072000402080348037002c01a801b1d7a0004020cda3008a3b7200dc01b0073016400f401b808e00e400d8cb280730004005804700be3b4c008803500562dc45ba8e250fe622d42258eed007216d4070401b80be3b4c020803507760e7471283f70896019400d405f801602a401a805f1dca16c42ea81030a2e235c778872b1dd9017e0bc8035078a0202005c05f008e01b47698103006a002c31b862d1de21af4776400b80ea01b47698103006a017c01591491dca01dc77890790d7a112c7768707045e14c4189800b184501de769804911d625f43378eec80eb01b47698103006a017c03a898b008d01d631687f31dd901b602f8047020600d403685a1011901b68a481c71dc9017e3b185ab0f463bc402f80031dda00d434c8103004611448e987ce80bf000c776822b006a017c769810300da03d408a85a111ad01b602f8ed30c661be420480911dc9017e00080031dda00d43f98edc806b00d405f8ec8806b02fc0158005006a3c2402f809f00c6335a02fc0bf006e3e440318cdc806b00ac01a800d017500d605f802b076200d40438f0f170213a40258023025a3842025c0051cca30b40258cbc806b00d41cc80bf000a008c4be808701be01b46714035800a02fc02c80df008e11ac02f888318a900ae05f802b0762030400380bf006a17744d487b317423e3403a8c511fca428c7a0817d07fd01d60608007017e2e844d4846b1f2233740118e291b8613b409686f30c7e3d040638207091240aa025c141009500d600380c108d6001405f8f911eea13a401a897d004631445d0814119ba012e1d0918d08760fdc4ac403588d602fc7c884e915aa2b445d081410c7e0e8421c843b0832081c2a7844b00ee0bcc25a402b800e030423585b9000a00d4011804b005625f405184eb0cde10648a3851b0772112c1fb8075018e02cc147894506023f2c3308fcc8147012c01a8023000e0014015897d018211ac673889f1f5e373c5d6863f025a17fc103836f1e9900ae025803500460304003846b0b7217740158fdb1c8e04b419a810901463f5a015c5dd009600d40118007018211ac015810702ce03144ab80b70f6637a2062d0a3172900ae01a85dd0096008c01587b311ae3912015c0350c6607dc08f81870bba267c01583b3051e012c060800708d603143d988d71fb1031688580ed066617fc1178de88097000401a80230182001c23585b9009603142ee82631f823f0c1498e3719e237645db87b31f6e178c45380e902823efc36e8f57214618cc244816701fa06b446040c580023e6a025c00100460304003846b0b72001405f839901d625f406280c90c66012c7e140c9800233d47e48ddd1162206414783b9128a3eea062c001199e3d746dc88b110320a3c1dc89451ea900d6000803501822edc00080070b723f046328141018a3e6c2ee87b324063efc7db823d1fca3d5a062c001000e00141cc809d0c6625cc9018fb6806b0304003846b006a03143f986bd18f1031601a80c1000e031463a8699119e2c944a78c6c818b0e6400380c108d600141dd841912fa0324062807b07220422064c3dd1fb10316003846b119e)) (q (ReplayFast.packedGroup 6 0x760028038802f002c000801700220014778801d0eaa266c69b80051de21d54776920b219a1d4c34084df16ee2a14045838300b5007600280ab0c7619bc09f8e06802f001446a8ef080230014778801100020014005802b1a663ae431b8837024a00140018094802300147788001000a00fc00080050bb2000c0268eec8013011c004800f800a040a004c00b008e0014028800900ba00ac007800518461bec5e68ee4801f001c004805d23a60d8c21c83b309a614941d5859d0b42252c063800f00d2081c098816702aa0a3c10180a8801f0014008801f1a31002600080050012002c47f802b1a5a000c4cd907880130004002803f000200140058003133634cc004820700020014087893f1b3d0026000800500063bb400480f91c4a307a004c0010016001469990d11db5001e01580070012005c7a04007801e001c019800500fe002404e801d001e001c05a8020803b003c003803300fe0024010801d0cda00b4849802b08b22e446a686851b6d00b60008007006616a42eb812a80430304007401d80160024015801d001e001c0028e7708d63dbc0168021131e00bc7a8402d80020074004800f000e00147ad8e9100fe01ec7cf4021801e001c2dc8017001200ac7a2401d806e003a004c0010012005c7bf800f005e002400b8ba1001e001c00280470282002400b801d12fa0b1c4d4888720b50076000800f000e1aec00b8009159600140238141001601bc7ba8cdd228e04846e180610de500260078009000216442c18007006600142d4830b04de0cfc25390088013003c00e80070066002414380010b5212ec0958e810136196431686a5022900261c7800700e600cc03f800906fa474420282d30ad222a40de80208013001c039803300fe1234016830f0bf2002421d402d800e00cc03f857f0aca156445481b10043112c0048438803b003c003803300fe001400e897d000200841fe82c7242625d400380050bf206ac00280330616010c1a286250ed24822010c0010042001a00ec01d001d0086319888e803b001c0008073036e3e6a00bc00f002e00740c180070d76001400585b9005e0084016897d0bf201bc01888ff179d00c6319918120062ef2016c41909d619bc1dc920b16922d144678b4a804300bc0058007000a1aec010897d17660eb45a14021801602245d6401d802e00ac5ca4017801e001c00280470056002c00e8017004201fc7a640218056002c1ac8399000e11ac049806e803b001c0028047000e005c35d802f003a175c2dc800b00de114c01680050062373c04c808f0d0600847d54031800e050400b801d001601bc22985a1005e00148a3897d110e0ff2016c89f219a3f3200ec007000a011c0a0802f003a25f488f85e6803b001c2dc800b000a011c0a0801d005e07ac00b90a30c7e059c1038161035e04ec12491e7005a19bc8a384531b0d00b600385b9001602c4016401d8752400431986bb06b2002c00e4017805e001c002809d0002001c0058017007a030200bc0011f3600040bf801707723eda00bc62d0f56001c0028017014a05b200bc001111e001a00ac01500a5003e756800f003611ac00b810100aa00c401d8f0f17023c0c274804a80770404018803b00b100c602a8017003622545c48f09006230ca02cc02b1dfd015600b8c33003616a423580670202015417f8f27002a3c5202ac17d0036428c5c4401780563bfc0008f1f0002016400d80330b520a8c1aa80171d020f9c1f28055090a00d637a803480b336c402c800b1a890166784802b1dfe046400d88950202114c23586331712026404786831e5e00843d540558b6618b408c838f04de01541e584bb0d4a045432c837080ab16cc02a801b08d60bfc0334055803616e478c811904dd00ee78a8359015e23fc00d846b1e65006e00d804e8073008c75d401b8072006c02a803b18420cb42ea90010d3100ee01c800b0206015477280150cb63b24269920b1a6d00e601c803b0206017c00d8103184642844bd403b80aa3b9201cced3020600e402c8ef109d2482c764401b8076006a02fced3023213ac27480a112f900ee0b8800b00750166000805500b2243476d40599d9204641cc805900ee01540058d3480b3114c1cc80550232482c275897d009229641038b77127e368202ac04f0016006c0b9803b807634da029c001079616a4038812b0135013e0118ebc808b002c696403f80463ae201dc1231ffa086c02940378b72001a017c00b00fd00b67a886bb1f6900ae0118005008e008c2198023005600b4235800b1b0a00bc06f8d44805b002c01680370076003a01bc00106b2035405b800b1a2a084c31f80b716ad00b60008005001600b401b807f1f863c7c7468d750d72018c249402d800200140f5800b007e3a0a015c001004600140f5800b005603ac02383b1005a00fe01f863f175100b6000846b0016019c03f8f1f002e0d3c17c801518d900ae0118005001600ac0168045006e01fc73f8d611f2224b47844045800a002c6ad8b9b00d639e2016c023000a011c0168023001600ee6b5806b175900b60118005001600dc03f8067002e0054023802d00c62e244d88c32805b008c002804700163234109884f193100ae011800f001602d46b0806b1741008e0118ec9000200ac7788007007200ec7548453005a41e4769402d8002001c01d80391d52) (q (ReplayFast.packedGroup 3 0x144c78ef10c5e40cc005812a801f003c02340118006002400980148007011c004801101e20014001804e80230024008800100ae000c0028e811b46112c00b8ee116ea3ae4699825704d200a40428027051e031c07380bd1c09005e1aa8e8108ea00141c7805d0b6e263c0a88ef111d603dc38582a30032196481f80251c12052416280c2802300241aa8009051610940008e81001600d472040098012011c0028ec88013011c00280091de2004400b805d0bb200140204017808e00140048ef1003a005c00880050092007c0118044803f00142298023228e37fa00ec0470012005c008800b000a007401590031a59) (ReplayFast.packedGroup 0 0x2b00020034003400180360004001800f008e0024008805d0b6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34145 : (runProg 6 (evenMask 217) (s34145,get4 s34145 0) p34145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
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
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h55 h57 h67 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2628 116)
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
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s34145 := ⟨⟨⟨⟨⟨⟨Z158,Z4802,Z158,Z158⟩,⟨(R (R Z1304 u73 73) u81 81),(R Z6184 u83 83),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u99 Z2004 99),(R Z6927 u75 75),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2775,(R Z7413 u83 83),Z2775,Z2775⟩⟩,⟨⟨Z522,Z5093,Z522,Z522⟩,⟨(R u96 Z1446 96),(R Z6418 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2183,(R (R Z7040 u71 71) u83 83),Z2183,Z2183⟩,⟨Z3031,Z7528,Z3031,Z3031⟩⟩,⟨⟨(R Z773 u75 75),Z5293,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1561 96),(R (R Z6690 u55 55) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,(R (R (R Z7167 u55 55) u71 71) u119 119),Z2333,Z2333⟩,⟨Z3250,Z7640,Z3250,Z3250⟩⟩,⟨⟨Z1119,(R (R Z5966 u68 68) u75 75),Z1119,Z1119⟩,⟨Z1831,(R Z6819 u68 68),Z1831,Z1831⟩,⟨(R u112 Z2473 112),(R (R Z7287 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3677,Z7751,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z287,Z4869,Z287,Z287⟩,⟨Z1335,(R (R Z6242 u75 75) u83 83),Z1335,Z1335⟩,⟨(R u112 Z2065 112),(R Z6966 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u116 Z2878 116),Z7443,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5143,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1481,Z6466,Z1481,Z1481⟩,⟨(R u99 Z2226 99),(R Z7075 u71 71),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u116 Z3087 116),Z7565,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5514,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1606 96),(R Z6723 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z7205,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,Z7670,Z3337,Z3337⟩⟩,⟨⟨Z1141,Z6034,Z1141,Z1141⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6844 u55 55) u68 68) u119 119),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2515 113),(R (R Z7327 u75 75) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3784,Z7802,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z354,Z4955,Z354,Z354⟩,⟨Z1356,Z6302,Z1356,Z1356⟩,⟨(R Z2130 u97 97),Z6987,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2965,Z7480,Z2965,Z2965⟩⟩,⟨⟨(R Z668 u69 69),Z5206,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1506,Z6522,Z1506,Z1506⟩,⟨(R u112 Z2274 112),(R Z7111 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3139,(R Z7586 u83 83),Z3139,Z3139⟩⟩,⟨⟨Z992,Z5671,Z992,Z992⟩,⟨(R u96 Z1647 96),(R Z6754 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z7231,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3456,(R (R Z7693 u55 55) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1198 u71 71) u119 119),Z6081,(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨Z1937,(R Z6876 u68 68),Z1937,Z1937⟩,⟨(R u116 Z2672 116),(R Z7357 u75 75),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3874,(R (R Z7828 u55 55) u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z478,Z5061,Z478,Z478⟩,⟨(R (R Z1407 u75 75) u83 83),(R Z6350 u83 83),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2159,Z7015,Z2159,Z2159⟩,⟨Z2993,(R Z7500 u83 83),Z2993,Z2993⟩⟩,⟨⟨Z720,Z5257,Z720,Z720⟩,⟨(R u32 Z1523 32),Z6604,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2307,(R Z7135 u71 71),Z2307,Z2307⟩,⟨Z3175,(R Z7616 u83 83),Z3175,Z3175⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5744,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6786 u68 68),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),(R (R Z7253 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3591,Z7724,Z3591,Z3591⟩⟩,⟨⟨(R u96 Z1241 96),(R Z6138 u71 71),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1966,(R Z6899 u71 71),Z1966,Z1966⟩,⟨Z2734,(R (R (R Z7388 u55 55) u75 75) u119 119),Z2734,Z2734⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4816,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1309,Z6194,Z1309,Z1309⟩,⟨(R u48 Z2035 48),Z6941,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2779,(R (R (R Z7419 u55 55) u83 83) u119 119),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5104,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1456 96),(R (R (R Z6434 u55 55) u83 83) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2187,(R Z7046 u71 71),Z2187,Z2187⟩,⟨Z3044,Z7545,Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5305,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1575 32),(R (R Z6695 u55 55) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2337,(R Z7171 u71 71),Z2337,Z2337⟩,⟨Z3264,(R (R Z7648 u55 55) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z1125,(R Z5986 u68 68),Z1125,Z1125⟩,⟨(R Z1844 u52 52),(R (R (R Z6825 u55 55) u68 68) u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2477 112),Z7291,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3708,Z7760,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4912,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1339,(R Z6254 u75 75),Z1339,Z1339⟩,⟨(R u112 Z2073 112),(R Z6970 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2924 113),(R (R Z7449 u55 55) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z622,Z5147,Z622,Z622⟩,⟨Z1485,Z6482,Z1485,Z1485⟩,⟨(R u48 Z2243 48),(R (R (R Z7091 u55 55) u71 71) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,(R Z7571 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5530,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1628 32),(R Z6729 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z7212,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3394,Z7679,Z3394,Z3394⟩⟩,⟨⟨Z1145,Z6048,Z1145,Z1145⟩,⟨(R Z1918 u97 97),(R Z6856 u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z7331 u75 75) u83 83),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3828,Z7811,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z378,Z4972,Z378,Z378⟩,⟨Z1360,Z6321,Z1360,Z1360⟩,⟨(R (R Z2135 u73 73) u97 97),Z6991,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7485 u55 55) u119 119),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z676,Z5223,Z676,Z676⟩,⟨Z1510,Z6538,Z1510,Z1510⟩,⟨(R u112 Z2281 112),(R Z7116 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,(R (R (R Z7593 u55 55) u83 83) u119 119),Z3147,Z3147⟩⟩,⟨⟨(R u116 Z1030 116),Z5686,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1651 96),(R Z6761 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),Z7237,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3514,Z7705,Z3514,Z3514⟩⟩,⟨⟨(R u32 Z1206 32),Z6092,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1950,(R (R (R Z6880 u55 55) u68 68) u119 119),Z1950,Z1950⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7361 u75 75),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3878,Z7832,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5065,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R (R Z1412 u75 75) u83 83),Z6362,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨Z2167,Z7020,Z2167,Z2167⟩,⟨Z2997,Z7505,Z2997,Z2997⟩⟩,⟨⟨Z735,Z5262,Z735,Z735⟩,⟨(R u32 Z1533 32),Z6622,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,(R Z7149 u71 71),Z2312,Z2312⟩,⟨Z3182,(R Z7625 u83 83),Z3182,Z3182⟩⟩,⟨⟨Z1096,Z5827,Z1096,Z1096⟩,⟨Z1755,(R Z6798 u68 68),Z1755,Z1755⟩,⟨(R u112 Z2436 112),Z7267,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3617,(R (R Z7729 u55 55) u119 119),Z3617,Z3617⟩⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z6154 u55 55) u71 71) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1970,Z6905,Z1970,Z1970⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z7392 u55 55) u75 75) u119 119),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨Z247,Z4843,Z247,Z247⟩,⟨Z1314,Z6214,Z1314,Z1314⟩,⟨(R u48 Z2044 48),Z6952,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2783,Z7424,Z2783,Z2783⟩⟩,⟨⟨Z568,Z5116,Z568,Z568⟩,⟨Z1471,(R Z6442 u83 83),Z1471,Z1471⟩,⟨Z2201,(R (R Z7054 u71 71) u75 75),Z2201,Z2201⟩,⟨(R Z3050 u115 115),Z7550,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5345,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),(R (R Z6699 u55 55) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,(R Z7180 u75 75),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7660,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1129,(R Z6012 u68 68),Z1129,Z1129⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z6831 u68 68),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u112 Z2481 112),(R Z7308 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3735,(R (R Z7765 u55 55) u119 119),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z308,Z4924,Z308,Z308⟩,⟨Z1347,(R (R (R Z6278 u55 55) u75 75) u119 119),Z1347,Z1347⟩,⟨Z2083,Z6975,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z7463,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5173,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1497,Z6490,Z1497,Z1497⟩,⟨(R u48 Z2253 48),(R (R Z7100 u71 71) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,(R Z7576 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5585,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u32 Z1636 32),(R (R Z6741 u68 68) u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R Z7219 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,(R (R Z7683 u55 55) u119 119),Z3433,Z3433⟩⟩,⟨⟨Z1151,Z6062,Z1151,Z1151⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6861 u68 68),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2555 113),(R (R (R Z7339 u55 55) u75 75) u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3832,Z7815,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z5007,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨Z1372,Z6329,Z1372,Z1372⟩,⟨Z2144,(R (R Z6997 u55 55) u119 119),Z2144,Z2144⟩,⟨Z2979,(R Z7489 u83 83),Z2979,Z2979⟩⟩,⟨⟨Z680,Z5240,Z680,Z680⟩,⟨Z1514,(R (R Z6553 u55 55) u119 119),Z1514,Z1514⟩,⟨Z2292,(R Z7123 u71 71),Z2292,Z2292⟩,⟨Z3153,(R Z7605 u83 83),Z3153,Z3153⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5704,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u96 Z1655 96),(R (R Z6771 u68 68) u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),Z7243,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3533,Z7710,Z3533,Z3533⟩⟩,⟨⟨(R u32 Z1218 32),(R Z6102 u71 71),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1955,(R Z6886 u71 71),Z1955,Z1955⟩,⟨(R u116 Z2680 116),(R Z7374 u75 75),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3885,Z7846,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z504,Z5069,Z504,Z504⟩,⟨(R u32 Z1425 32),(R (R Z6386 u55 55) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2171,Z7029,Z2171,Z2171⟩,⟨Z3005,Z7515,Z3005,Z3005⟩⟩,⟨⟨Z739,Z5266,Z739,Z739⟩,⟨(R u96 Z1547 96),Z6642,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2319,(R (R (R Z7154 u55 55) u71 71) u119 119),Z2319,Z2319⟩,⟨Z3206,(R (R (R Z7629 u55 55) u83 83) u119 119),Z3206,Z3206⟩⟩,⟨⟨Z1101,Z5887,Z1101,Z1101⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6807 u68 68) u83 83),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2458 48),Z7271,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3652,Z7741,Z3652,Z3652⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6160 u71 71),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1974,Z6912,Z1974,Z1974⟩,⟨Z2763,(R Z7396 u75 75),Z2763,Z2763⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨Z267,Z4848,Z267,Z267⟩,⟨Z1325,Z6226,Z1325,Z1325⟩,⟨(R u48 Z2050 48),(R Z6959 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,Z7434,Z2840,Z2840⟩⟩,⟨⟨Z607,Z5137,Z607,Z607⟩,⟨Z1477,Z6454,Z1477,Z1477⟩,⟨(R Z2214 u35 35),(R (R (R (R Z7064 u55 55) u71 71) u75 75) u119 119),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z3077 u52 52),(R (R Z7561 u55 55) u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z883,Z5453,Z883,Z883⟩,⟨(R u96 Z1602 96),(R Z6714 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,(R Z7189 u83 83),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7665,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1137,(R Z6018 u68 68),Z1137,Z1137⟩,⟨Z1871,(R Z6837 u68 68),Z1871,Z1871⟩,⟨(R u112 Z2485 112),(R (R Z7320 u75 75) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3761,Z7798,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4931,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1351,(R Z6286 u75 75),Z1351,Z1351⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6981,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2939 113),Z7471,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z654,Z5185,Z654,Z654⟩,⟨Z1502,Z6502,Z1502,Z1502⟩,⟨(R u48 Z2260 48),(R (R Z7106 u71 71) u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3132,(R Z7581 u83 83),Z3132,Z3132⟩⟩,⟨⟨(R u51 Z954 51),Z5603,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1643 96),(R Z6750 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),(R Z7224 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,Z7687,Z3439,Z3439⟩⟩,⟨⟨(R Z1173 u55 55),Z6073,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1930,(R Z6866 u68 68),Z1930,Z1930⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7346 u75 75),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3862,Z7824,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z459,Z5057,Z459,Z459⟩,⟨Z1380,Z6340,Z1380,Z1380⟩,⟨Z2151,Z7011,Z2151,Z2151⟩,⟨Z2988,(R Z7496 u83 83),Z2988,Z2988⟩⟩,⟨⟨Z702,Z5250,Z702,Z702⟩,⟨Z1518,Z6559,Z1518,Z1518⟩,⟨Z2302,(R Z7130 u71 71),Z2302,Z2302⟩,⟨Z3157,(R Z7611 u83 83),Z3157,Z3157⟩⟩,⟨⟨Z1070,Z5720,Z1070,Z1070⟩,⟨Z1712,(R (R Z6777 u68 68) u75 75),Z1712,Z1712⟩,⟨(R u112 Z2428 112),Z7247,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3566,Z7715,Z3566,Z3566⟩⟩,⟨⟨(R u96 Z1232 96),(R (R Z6118 u71 71) u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1959,(R Z6894 u71 71),Z1959,Z1959⟩,⟨(R u113 Z2724 113),(R (R (R Z7379 u55 55) u75 75) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z4736,(R (R Z7850 u55 55) u119 119),Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5075,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1432 32),(R Z6402 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2178,(R (R Z7033 u55 55) u119 119),Z2178,Z2178⟩,⟨(R u51 Z3019 51),Z7523,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z749,Z5278,Z749,Z749⟩,⟨(R u96 Z1557 96),Z6651,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,(R (R (R Z7163 u55 55) u71 71) u119 119),Z2329,Z2329⟩,⟨Z3234,Z7633,Z3234,Z3234⟩⟩,⟨⟨Z1105,Z5951,Z1105,Z1105⟩,⟨(R u99 (R u67 Z1800 67) 99),(R (R (R (R Z6814 u55 55) u68 68) u83 83) u119 119),(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u48 Z2467 48),Z7276,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3658,Z7746,Z3658,Z3658⟩⟩,⟨⟨Z1287,Z6174,Z1287,Z1287⟩,⟨Z1981,Z6916,Z1981,Z1981⟩,⟨Z2770,Z7409,Z2770,Z2770⟩,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4805,Z159,Z159⟩,⟨(R (R Z1305 u73 73) u81 81),Z6186,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u99 Z2014 99),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2776,(R Z7415 u83 83),Z2776,Z2776⟩⟩,⟨⟨Z531,Z5095,Z531,Z531⟩,⟨(R u96 Z1450 96),(R Z6422 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2184,(R Z7041 u71 71),Z2184,Z2184⟩,⟨Z3032,Z7539,Z3032,Z3032⟩⟩,⟨⟨(R Z774 u71 71),Z5298,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1570,(R (R Z6692 u55 55) u119 119),Z1570,Z1570⟩,⟨Z2334,(R (R (R Z7168 u55 55) u71 71) u119 119),Z2334,Z2334⟩,⟨Z3260,Z7644,Z3260,Z3260⟩⟩,⟨⟨Z1121,(R Z5970 u68 68),Z1121,Z1121⟩,⟨Z1833,(R Z6821 u68 68),Z1833,Z1833⟩,⟨(R u112 Z2474 112),(R (R Z7288 u55 55) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3679,Z7752,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z289,Z4878,Z289,Z289⟩,⟨Z1336,(R (R Z6243 u75 75) u83 83),Z1336,Z1336⟩,⟨(R u112 Z2067 112),(R (R (R Z6967 u55 55) u83 83) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z2879 116),Z7445,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R Z617 u68 68),Z5144,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1482,Z6474,Z1482,Z1482⟩,⟨(R u99 Z2229 99),(R (R (R Z7078 u55 55) u71 71) u119 119),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u116 Z3092 116),(R Z7567 u83 83),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5524,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1607 96),(R Z6726 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z7208,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,Z7671,Z3339,Z3339⟩⟩,⟨⟨Z1142,(R Z6038 u75 75),Z1142,Z1142⟩,⟨Z1899,(R Z6845 u68 68),Z1899,Z1899⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R (R (R Z7328 u55 55) u75 75) u83 83) u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3787,(R (R Z7808 u55 55) u119 119),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z366,Z4960,Z366,Z366⟩,⟨Z1357,Z6306,Z1357,Z1357⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6988 u55 55) u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7481,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5211,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1507,Z6524,Z1507,Z1507⟩,⟨(R u112 Z2275 112),(R Z7113 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3140,(R Z7587 u83 83),Z3140,Z3140⟩⟩,⟨⟨Z1001,Z5679,Z1001,Z1001⟩,⟨(R u96 Z1648 96),(R Z6756 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z7233,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,Z7694,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z6082,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨Z1942,(R Z6877 u68 68),Z1942,Z1942⟩,⟨(R u116 Z2673 116),(R (R (R Z7358 u55 55) u75 75) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3875,(R (R Z7829 u55 55) u119 119),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5062,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R Z1409 u75 75),(R Z6351 u83 83),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2162,Z7017,Z2162,Z2162⟩,⟨Z2994,Z7501,Z2994,Z2994⟩⟩,⟨⟨Z721,Z5258,Z721,Z721⟩,⟨(R u32 Z1530 32),Z6610,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2308,(R Z7136 u71 71),Z2308,Z2308⟩,⟨Z3179,(R Z7617 u83 83),Z3179,Z3179⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5745,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R Z6789 u55 55) u68 68) u119 119),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2433 112),Z7255,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3614,Z7725,Z3614,Z3614⟩⟩,⟨⟨(R u96 Z1242 96),(R Z6142 u71 71),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1967,(R Z6900 u71 71),Z1967,Z1967⟩,⟨Z2748,(R Z7389 u75 75),Z2748,Z2748⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4817,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1311,Z6201,Z1311,Z1311⟩,⟨(R u48 Z2038 48),(R (R Z6942 u55 55) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2780,(R Z7420 u83 83),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5106,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),(R (R (R Z6436 u55 55) u83 83) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2188,(R Z7048 u71 71),Z2188,Z2188⟩,⟨(R Z3046 u115 115),Z7547,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5306,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1576 32),(R (R Z6696 u55 55) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,(R Z7172 u71 71),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7649,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1126,(R Z5998 u68 68),Z1126,Z1126⟩,⟨(R u99 Z1845 99),(R Z6826 u68 68),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2478 112),Z7292,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3710,Z7762,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4915,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1341,(R Z6261 u75 75),Z1341,Z1341⟩,⟨(R u112 Z2074 112),Z6971,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2927 113),Z7450,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z628,Z5152,Z628,Z628⟩,⟨Z1486,Z6483,Z1486,Z1486⟩,⟨(R u48 Z2247 48),(R Z7092 u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,(R Z7573 u83 83),Z3108,Z3108⟩⟩,⟨⟨(R Z931 u81 81),Z5561,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1629 32),(R (R Z6736 u68 68) u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R Z7215 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3395,Z7680,Z3395,Z3395⟩⟩,⟨⟨Z1146,(R Z6050 u83 83),Z1146,Z1146⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6858 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7333 u75 75),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3829,(R (R Z7812 u55 55) u119 119),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z379,Z4979,Z379,Z379⟩,⟨Z1362,Z6322,Z1362,Z1362⟩,⟨Z2136,Z6993,Z2136,Z2136⟩,⟨Z2975,Z7486,Z2975,Z2975⟩⟩,⟨⟨Z677,Z5230,Z677,Z677⟩,⟨Z1511,Z6542,Z1511,Z1511⟩,⟨(R u112 Z2285 112),(R Z7118 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3150,(R Z7594 u83 83),Z3150,Z3150⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5692,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u96 Z1652 96),(R Z6762 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),Z7238,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3515,Z7707,Z3515,Z3515⟩⟩,⟨⟨(R u32 Z1210 32),Z6093,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1951,(R Z6881 u68 68),Z1951,Z1951⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7370 u75 75),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3879,(R (R Z7843 u55 55) u119 119),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z497,Z5066,Z497,Z497⟩,⟨(R u32 Z1414 32),Z6370,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2168,Z7021,Z2168,Z2168⟩,⟨Z2998,(R (R Z7508 u55 55) u119 119),Z2998,Z2998⟩⟩,⟨⟨Z736,Z5263,Z736,Z736⟩,⟨(R u32 Z1534 32),Z6626,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,(R Z7150 u71 71),Z2313,Z2313⟩,⟨Z3184,(R Z7626 u83 83),Z3184,Z3184⟩⟩,⟨⟨Z1098,Z5836,Z1098,Z1098⟩,⟨(R Z1759 u97 97),(R (R (R Z6802 u55 55) u68 68) u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2437 112),(R (R Z7268 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3618,Z7730,Z3618,Z3618⟩⟩,⟨⟨Z1254,(R (R (R Z6155 u55 55) u71 71) u119 119),Z1254,Z1254⟩,⟨Z1971,Z6907,Z1971,Z1971⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z7393 u55 55) u75 75) u119 119),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨Z261,Z4844,Z261,Z261⟩,⟨Z1315,(R (R Z6218 u55 55) u119 119),Z1315,Z1315⟩,⟨(R u48 Z2045 48),Z6954,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2784,Z7427,Z2784,Z2784⟩⟩,⟨⟨Z588,Z5122,Z588,Z588⟩,⟨Z1472,(R Z6443 u83 83),Z1472,Z1472⟩,⟨Z2202,(R (R Z7058 u71 71) u75 75),Z2202,Z2202⟩,⟨(R Z3051 u115 115),Z7551,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5362,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z6705,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,(R Z7181 u75 75),Z2342,Z2342⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7662,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1131,(R (R (R Z6013 u55 55) u68 68) u119 119),Z1131,Z1131⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z6834 u68 68),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u112 Z2482 112),(R Z7312 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3758,Z7766,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z309,Z4926,Z309,Z309⟩,⟨Z1348,(R (R (R Z6280 u55 55) u75 75) u119 119),Z1348,Z1348⟩,⟨Z2084,(R (R Z6978 u55 55) u119 119),Z2084,Z2084⟩,⟨(R u113 Z2934 113),(R (R Z7464 u55 55) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5178,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1498,Z6491,Z1498,Z1498⟩,⟨(R u48 Z2254 48),(R (R (R (R Z7103 u55 55) u71 71) u83 83) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7577 u83 83),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z941,Z5592,Z941,Z941⟩,⟨(R u32 Z1638 32),(R (R Z6743 u68 68) u71 71),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),(R Z7220 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,(R (R Z7684 u55 55) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z1154,Z6069,Z1154,Z1154⟩,⟨Z1924,(R Z6862 u68 68),Z1924,Z1924⟩,⟨(R u113 Z2556 113),(R Z7340 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3859,Z7816,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5022,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1374,Z6330,Z1374,Z1374⟩,⟨Z2145,Z6998,Z2145,Z2145⟩,⟨Z2982,(R Z7491 u83 83),Z2982,Z2982⟩⟩,⟨⟨Z694,Z5241,Z694,Z694⟩,⟨Z1515,(R (R Z6554 u55 55) u119 119),Z1515,Z1515⟩,⟨Z2295,(R (R (R Z7124 u55 55) u71 71) u119 119),Z2295,Z2295⟩,⟨Z3154,(R (R (R Z7608 u55 55) u83 83) u119 119),Z3154,Z3154⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5706,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1656 96),(R (R Z6772 u68 68) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),(R (R Z7244 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3534,Z7711,Z3534,Z3534⟩⟩,⟨⟨(R u32 Z1219 32),(R (R Z6106 u71 71) u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1956,(R Z6889 u71 71),Z1956,Z1956⟩,⟨(R u113 Z2712 113),(R Z7375 u75 75),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3886,Z7847,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5070,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1426 32),Z6390,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2172,Z7030,Z2172,Z2172⟩,⟨Z3006,(R (R Z7518 u55 55) u119 119),Z3006,Z3006⟩⟩,⟨⟨Z740,Z5267,Z740,Z740⟩,⟨(R u96 Z1548 96),Z6646,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,(R Z7155 u71 71),Z2326,Z2326⟩,⟨Z3207,(R Z7630 u83 83),Z3207,Z3207⟩⟩,⟨⟨Z1102,Z5907,Z1102,Z1102⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6808 u68 68) u83 83),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2461 48),Z7273,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3653,Z7743,Z3653,Z3653⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6162 u71 71),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1975,(R (R Z6913 u55 55) u119 119),Z1975,Z1975⟩,⟨Z2764,Z7403,Z2764,Z2764⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4854,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1327,Z6230,Z1327,Z1327⟩,⟨(R u112 Z2058 112),(R Z6960 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2864 u55 55),Z7437,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5138,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨Z1478,Z6455,Z1478,Z1478⟩,⟨(R u99 Z2217 99),(R (R Z7069 u71 71) u83 83),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3078 u52 52),(R (R Z7562 u55 55) u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z894,Z5455,Z894,Z894⟩,⟨(R u96 Z1603 96),(R (R Z6718 u68 68) u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2346,(R (R Z7198 u55 55) u119 119),Z2346,Z2346⟩,⟨Z3331,Z7666,Z3331,Z3331⟩⟩,⟨⟨Z1138,(R Z6020 u68 68),Z1138,Z1138⟩,⟨Z1873,(R Z6840 u68 68),Z1873,Z1873⟩,⟨(R u112 Z2487 112),(R (R Z7321 u75 75) u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3762,(R (R Z7799 u55 55) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4932,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1353,(R Z6290 u75 75),Z1353,Z1353⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6982,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2946,Z7472,Z2946,Z2946⟩⟩,⟨⟨Z660,Z5186,Z660,Z660⟩,⟨Z1503,Z6506,Z1503,Z1503⟩,⟨(R u48 Z2261 48),(R Z7107 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3133,(R Z7583 u83 83),Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5636,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1644 96),(R (R Z6751 u68 68) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R Z7226 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3452,Z7689,Z3452,Z3452⟩⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z6074,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1931,(R Z6868 u68 68),Z1931,Z1931⟩,⟨(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55),(R (R (R Z7349 u55 55) u75 75) u119 119),(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55),(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55)⟩,⟨Z3863,Z7825,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z471,Z5058,Z471,Z471⟩,⟨Z1383,Z6342,Z1383,Z1383⟩,⟨Z2153,(R (R Z7012 u55 55) u119 119),Z2153,Z2153⟩,⟨Z2989,(R (R (R Z7497 u55 55) u83 83) u119 119),Z2989,Z2989⟩⟩,⟨⟨Z703,Z5252,Z703,Z703⟩,⟨(R u32 Z1520 32),Z6562,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2304,(R Z7132 u71 71),Z2304,Z2304⟩,⟨Z3158,(R Z7613 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z1077,Z5727,Z1077,Z1077⟩,⟨Z1723,(R (R Z6780 u68 68) u83 83),Z1723,Z1723⟩,⟨(R u112 Z2429 112),Z7249,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3568,Z7716,Z3568,Z3568⟩⟩,⟨⟨(R u96 Z1235 96),(R Z6122 u71 71),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1960,(R Z6896 u71 71),Z1960,Z1960⟩,⟨(R u113 Z2725 113),(R Z7380 u75 75),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z4737,(R (R Z7851 u55 55) u119 119),Z4737,Z4737⟩⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5077,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1440 96),(R Z6404 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2179,Z7034,Z2179,Z2179⟩,⟨Z3026,Z7524,Z3026,Z3026⟩⟩,⟨⟨Z766,Z5280,Z766,Z766⟩,⟨(R u96 Z1558 96),Z6678,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2330,(R Z7164 u71 71),Z2330,Z2330⟩,⟨(R Z3235 u55 55),Z7635,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1112,(R Z5954 u68 68),Z1112,Z1112⟩,⟨(R u99 (R u67 Z1809 67) 99),(R (R Z6815 u68 68) u83 83),(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u48 Z2468 48),Z7277,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3660,Z7747,Z3660,Z3660⟩⟩,⟨⟨Z1293,Z6178,Z1293,Z1293⟩,⟨Z1992,(R (R Z6919 u75 75) u83 83),Z1992,Z1992⟩,⟨Z2771,Z7410,Z2771,Z2771⟩,Z4785⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4808,Z160,Z160⟩,⟨(R (R Z1306 u73 73) u81 81),Z6188,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2027 u71 71) u119 119),(R Z6931 u75 75),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨Z2777,(R Z7416 u83 83),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5097,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1451 96),(R Z6429 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2185,(R Z7043 u71 71),Z2185,Z2185⟩,⟨Z3035,(R (R Z7542 u55 55) u119 119),Z3035,Z3035⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5303,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u32 Z1573 32),(R (R Z6693 u55 55) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,(R (R (R Z7169 u55 55) u71 71) u119 119),Z2335,Z2335⟩,⟨(R Z3261 u119 119),Z7645,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1122,(R Z5974 u68 68),Z1122,Z1122⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z6822 u68 68),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u112 Z2475 112),(R (R Z7289 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3680,Z7753,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z293,Z4904,Z293,Z293⟩,⟨Z1337,(R Z6246 u75 75),Z1337,Z1337⟩,⟨(R u112 Z2070 112),(R Z6968 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2890 u119 119),Z7446,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z618,Z5145,Z618,Z618⟩,⟨Z1483,(R (R Z6477 u55 55) u119 119),Z1483,Z1483⟩,⟨(R u99 Z2232 99),(R (R Z7082 u71 71) u83 83),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u116 Z3093 116),(R Z7568 u83 83),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z920,Z5526,Z920,Z920⟩,⟨(R u96 Z1608 96),(R (R (R Z6727 u55 55) u68 68) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z7210,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3392,Z7672,Z3392,Z3392⟩⟩,⟨⟨Z1143,Z6042,Z1143,Z1143⟩,⟨Z1905,(R Z6846 u68 68),Z1905,Z1905⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z7329 u75 75) u83 83),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3826,Z7809,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z374,Z4961,Z374,Z374⟩,⟨Z1358,Z6310,Z1358,Z1358⟩,⟨(R (R Z2133 u73 73) u97 97),Z6989,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7483 u55 55) u119 119),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5213,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1508,Z6526,Z1508,Z1508⟩,⟨(R u112 Z2279 112),(R (R (R Z7114 u55 55) u71 71) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,(R Z7590 u83 83),Z3141,Z3141⟩⟩,⟨⟨(R Z1015 u52 52),Z5681,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1649 96),(R Z6759 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),(R (R Z7234 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3510,Z7695,Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R Z6086 u55 55) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119)⟩,⟨Z1943,(R (R (R Z6878 u55 55) u68 68) u119 119),Z1943,Z1943⟩,⟨(R u116 Z2674 116),(R Z7359 u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3876,Z7830,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5063,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R (R Z1410 u75 75) u83 83),Z6354,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2164,(R (R Z7018 u55 55) u119 119),Z2164,Z2164⟩,⟨Z2995,Z7502,Z2995,Z2995⟩⟩,⟨⟨Z723,Z5259,Z723,Z723⟩,⟨(R u32 Z1531 32),(R (R Z6614 u55 55) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2310,(R Z7147 u71 71),Z2310,Z2310⟩,⟨Z3180,(R (R (R Z7623 u55 55) u83 83) u119 119),Z3180,Z3180⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5746,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1749,(R Z6792 u68 68),Z1749,Z1749⟩,⟨(R u112 Z2434 112),Z7256,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3615,(R (R Z7727 u55 55) u119 119),Z3615,Z3615⟩⟩,⟨⟨(R u96 Z1244 96),(R Z6150 u71 71),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1968,Z6903,Z1968,Z1968⟩,⟨Z2749,(R Z7390 u75 75),Z2749,Z2749⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4819,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1312,Z6202,Z1312,Z1312⟩,⟨(R u48 Z2039 48),Z6947,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2781,(R Z7421 u83 83),Z2781,Z2781⟩⟩,⟨⟨Z565,Z5107,Z565,Z565⟩,⟨(R u96 Z1458 96),(R Z6438 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,(R (R (R Z7049 u55 55) u71 71) u119 119),Z2189,Z2189⟩,⟨(R Z3047 u115 115),(R (R Z7548 u55 55) u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5330,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1578 32),(R (R Z6697 u55 55) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R (R Z7175 u75 75) u83 83),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7650,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1127,(R Z6002 u68 68),Z1127,Z1127⟩,⟨(R u99 Z1846 99),(R Z6828 u68 68),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2479 112),(R (R (R Z7303 u55 55) u75 75) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3715,(R (R Z7763 u55 55) u119 119),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4916,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1342,(R Z6266 u75 75),Z1342,Z1342⟩,⟨(R u112 Z2076 112),Z6972,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2928 113),Z7451,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z634,Z5160,Z634,Z634⟩,⟨Z1488,Z6484,Z1488,Z1488⟩,⟨(R u48 Z2248 48),(R (R Z7095 u71 71) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,(R (R (R Z7574 u55 55) u83 83) u119 119),Z3109,Z3109⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5574,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1632 32),(R (R Z6738 u68 68) u71 71),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),(R Z7216 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3397,Z7681,Z3397,Z3397⟩⟩,⟨⟨Z1147,Z6054,Z1147,Z1147⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z6859 u55 55) u68 68) u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2553 113),(R Z7335 u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3830,(R (R Z7813 u55 55) u119 119),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z395,Z4985,Z395,Z395⟩,⟨Z1363,Z6323,Z1363,Z1363⟩,⟨Z2138,Z6994,Z2138,Z2138⟩,⟨Z2976,Z7487,Z2976,Z2976⟩⟩,⟨⟨Z678,Z5235,Z678,Z678⟩,⟨Z1512,Z6550,Z1512,Z1512⟩,⟨(R u112 Z2286 112),(R Z7120 u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3151,(R Z7595 u83 83),Z3151,Z3151⟩⟩,⟨⟨Z1042,Z5697,Z1042,Z1042⟩,⟨(R u96 Z1653 96),(R Z6763 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),Z7240,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3528,(R (R Z7708 u55 55) u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u32 Z1215 32),Z6094,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1953,(R Z6882 u68 68),Z1953,Z1953⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7372 u75 75),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3880,(R (R Z7844 u55 55) u119 119),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z498,Z5067,Z498,Z498⟩,⟨(R u32 Z1419 32),Z6374,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2169,(R (R Z7027 u55 55) u119 119),Z2169,Z2169⟩,⟨Z2999,Z7509,Z2999,Z2999⟩⟩,⟨⟨Z737,Z5264,Z737,Z737⟩,⟨(R u32 Z1535 32),Z6634,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z7151 u71 71),Z2314,Z2314⟩,⟨Z3189,(R (R (R Z7627 u55 55) u83 83) u119 119),Z3189,Z3189⟩⟩,⟨⟨Z1099,(R Z5875 u68 68),Z1099,Z1099⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6803 u68 68),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2456 48),Z7269,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3619,Z7731,Z3619,Z3619⟩⟩,⟨⟨Z1255,(R (R (R Z6156 u55 55) u71 71) u119 119),Z1255,Z1255⟩,⟨Z1972,Z6909,Z1972,Z1972⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z7394 u55 55) u75 75) u119 119),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨Z262,Z4846,Z262,Z262⟩,⟨Z1316,Z6222,Z1316,Z1316⟩,⟨(R u48 Z2047 48),(R (R Z6955 u55 55) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2785,(R (R Z7430 u55 55) u119 119),Z2785,Z2785⟩⟩,⟨⟨Z590,Z5127,Z590,Z590⟩,⟨Z1474,(R Z6446 u83 83),Z1474,Z1474⟩,⟨Z2205,(R (R Z7061 u71 71) u75 75),Z2205,Z2205⟩,⟨Z3052,(R (R Z7557 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5368,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z6707,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,(R (R (R Z7184 u55 55) u75 75) u119 119),Z2343,Z2343⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7663 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1133,(R (R (R Z6014 u55 55) u68 68) u119 119),Z1133,Z1133⟩,⟨(R u116 Z1856 116),(R (R (R Z6835 u55 55) u68 68) u119 119),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2483 112),(R Z7313 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3759,Z7767,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z310,Z4928,Z310,Z310⟩,⟨Z1349,(R Z6282 u75 75),Z1349,Z1349⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6979,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2936 113),Z7469,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5183,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1499,Z6494,Z1499,Z1499⟩,⟨(R u48 Z2255 48),(R (R Z7104 u71 71) u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7578 u83 83),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u51 Z943 51),Z5597,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u32 Z1640 32),(R (R (R (R Z6744 u55 55) u68 68) u71 71) u119 119),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),(R Z7222 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z7685,Z3436,Z3436⟩⟩,⟨⟨Z1160,Z6070,Z1160,Z1160⟩,⟨Z1925,(R Z6864 u68 68),Z1925,Z1925⟩,⟨(R u113 Z2557 113),(R Z7342 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3860,Z7817,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5030,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨Z1375,(R (R Z6334 u55 55) u119 119),Z1375,Z1375⟩,⟨Z2146,Z7000,Z2146,Z2146⟩,⟨Z2984,(R Z7493 u83 83),Z2984,Z2984⟩⟩,⟨⟨Z695,Z5242,Z695,Z695⟩,⟨Z1516,(R (R Z6555 u55 55) u119 119),Z1516,Z1516⟩,⟨Z2300,(R Z7126 u71 71),Z2300,Z2300⟩,⟨Z3155,(R Z7609 u83 83),Z3155,Z3155⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5707,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1657 96),(R (R Z6774 u68 68) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),Z7245,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3540,Z7713,Z3540,Z3540⟩⟩,⟨⟨(R u32 Z1221 32),(R Z6110 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1957,(R Z6891 u71 71),Z1957,Z1957⟩,⟨(R u113 Z2713 113),(R Z7376 u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4733,Z7848,Z4733,Z4733⟩⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5071,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1430 32),Z6392,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,(R (R Z7031 u55 55) u119 119),Z2176,Z2176⟩,⟨Z3009,Z7519,Z3009,Z3009⟩⟩,⟨⟨Z743,Z5272,Z743,Z743⟩,⟨(R u96 Z1549 96),Z6649,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,(R Z7156 u71 71),Z2327,Z2327⟩,⟨Z3208,(R Z7631 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z1103,Z5923,Z1103,Z1103⟩,⟨(R u99 Z1796 99),(R (R Z6811 u68 68) u83 83),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2462 48),(R (R Z7274 u55 55) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3654,(R (R Z7744 u55 55) u119 119),Z3654,Z3654⟩⟩,⟨⟨Z1281,(R Z6166 u71 71),Z1281,Z1281⟩,⟨Z1976,Z6914,Z1976,Z1976⟩,⟨Z2768,Z7404,Z2768,Z2768⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4863,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1330,(R Z6238 u75 75),Z1330,Z1330⟩,⟨(R u112 Z2061 112),(R Z6961 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z7440 u55 55) u119 119),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5139,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨Z1479,Z6462,Z1479,Z1479⟩,⟨Z2218,(R Z7071 u71 71),Z2218,Z2218⟩,⟨(R u116 Z3080 116),(R (R Z7563 u55 55) u119 119),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5459,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1604 96),(R Z6719 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2347,(R Z7202 u83 83),Z2347,Z2347⟩,⟨Z3333,Z7668,Z3333,Z3333⟩⟩,⟨⟨Z1139,(R Z6026 u68 68),Z1139,Z1139⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6841 u68 68),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2507 113),(R (R Z7322 u75 75) u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3763,Z7800,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4938,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1354,Z6294,Z1354,Z1354⟩,⟨Z2110,Z6984,Z2110,Z2110⟩,⟨Z2958,Z7473,Z2958,Z2958⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5197,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1504,Z6516,Z1504,Z1504⟩,⟨(R u112 Z2269 112),(R Z7108 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3137,(R (R (R Z7584 u55 55) u83 83) u119 119),Z3137,Z3137⟩⟩,⟨⟨Z989,Z5658,Z989,Z989⟩,⟨(R u96 Z1645 96),(R Z6752 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z7228,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3454,Z7690,Z3454,Z3454⟩⟩,⟨⟨(R (R Z1196 u83 83) u119 119),Z6075,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨Z1932,(R (R (R Z6874 u55 55) u68 68) u119 119),Z1932,Z1932⟩,⟨(R u116 Z2670 116),(R Z7354 u75 75),(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3864,Z7826,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z472,Z5059,Z472,Z472⟩,⟨Z1390,Z6346,Z1390,Z1390⟩,⟨Z2154,Z7013,Z2154,Z2154⟩,⟨Z2990,(R Z7498 u83 83),Z2990,Z2990⟩⟩,⟨⟨Z706,Z5253,Z706,Z706⟩,⟨(R u32 Z1521 32),Z6566,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,(R (R (R Z7133 u55 55) u71 71) u119 119),Z2305,Z2305⟩,⟨Z3163,(R (R (R Z7614 u55 55) u83 83) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z1083,Z5733,Z1083,Z1083⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R Z6783 u68 68),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2430 112),Z7250,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3572,Z7717,Z3572,Z3572⟩⟩,⟨⟨(R u96 Z1236 96),(R Z6126 u71 71),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1962,(R (R (R Z6897 u55 55) u71 71) u119 119),Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R Z7381 u75 75),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4742,Z7852,Z4742,Z4742⟩⟩⟩,⟨⟨⟨Z518,Z5083,Z518,Z518⟩,⟨(R u96 Z1444 96),(R Z6406 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2180,Z7035,Z2180,Z2180⟩,⟨Z3028,Z7526,Z3028,Z3028⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5286,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u96 Z1559 96),Z6680,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2331,(R Z7165 u71 71),Z2331,Z2331⟩,⟨(R Z3236 u55 55),Z7636,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1114,(R (R Z5958 u68 68) u71 71),Z1114,Z1114⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R Z6816 u68 68) u83 83),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u48 Z2471 48),(R (R Z7283 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3672,Z7749,Z3672,Z3672⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6180,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z1999 u35 35),(R Z6924 u75 75),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2773,(R Z7411 u83 83),Z2773,Z2773⟩,Z4799⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4814,Z161,Z161⟩,⟨Z1307,Z6190,Z1307,Z1307⟩,⟨(R u48 Z2032 48),Z6935,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2778,(R Z7418 u83 83),Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5100,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1452 96),(R (R (R Z6433 u55 55) u83 83) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2186,(R Z7045 u71 71),Z2186,Z2186⟩,⟨Z3037,Z7544,Z3037,Z3037⟩⟩,⟨⟨Z777,Z5304,Z777,Z777⟩,⟨(R u32 Z1574 32),(R (R Z6694 u55 55) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,(R Z7170 u71 71),Z2336,Z2336⟩,⟨(R Z3262 u119 119),Z7647,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1124,(R (R Z5978 u68 68) u83 83),Z1124,Z1124⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z6824 u68 68),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u112 Z2476 112),Z7290,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3684,(R (R Z7759 u55 55) u119 119),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4910,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1338,(R Z6250 u75 75),Z1338,Z1338⟩,⟨(R u112 Z2071 112),(R Z6969 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2921 113),Z7448,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z621,Z5146,Z621,Z621⟩,⟨Z1484,(R (R Z6478 u55 55) u119 119),Z1484,Z1484⟩,⟨(R Z2238 u75 75),(R Z7088 u71 71),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3101,(R Z7570 u83 83),Z3101,Z3101⟩⟩,⟨⟨Z927,Z5529,Z927,Z927⟩,⟨(R u32 Z1627 32),(R Z6728 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),(R (R Z7211 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3393,(R (R Z7678 u55 55) u119 119),Z3393,Z3393⟩⟩,⟨⟨Z1144,Z6046,Z1144,Z1144⟩,⟨Z1911,(R Z6847 u68 68),Z1911,Z1911⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z7330 u75 75) u83 83),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3827,Z7810,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z377,Z4969,Z377,Z377⟩,⟨Z1359,Z6318,Z1359,Z1359⟩,⟨(R (R Z2134 u73 73) u97 97),Z6990,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7484 u55 55) u119 119),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z671,Z5217,Z671,Z671⟩,⟨Z1509,Z6530,Z1509,Z1509⟩,⟨(R u112 Z2280 112),(R Z7115 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3145,(R Z7592 u83 83),Z3145,Z3145⟩⟩,⟨⟨(R u116 Z1028 116),Z5684,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1650 96),(R (R (R Z6760 u55 55) u68 68) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),Z7235,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3512,Z7696,Z3512,Z3512⟩⟩,⟨⟨(R u32 Z1203 32),Z6090,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1948,(R (R (R Z6879 u55 55) u68 68) u119 119),Z1948,Z1948⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7360 u75 75),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3877,Z7831,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5064,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R (R Z1411 u75 75) u83 83),Z6358,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2166,Z7019,Z2166,Z2166⟩,⟨Z2996,Z7504,Z2996,Z2996⟩⟩,⟨⟨Z724,Z5261,Z724,Z724⟩,⟨(R u32 Z1532 32),Z6618,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,(R (R (R Z7148 u55 55) u71 71) u119 119),Z2311,Z2311⟩,⟨Z3181,(R Z7624 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z1095,Z5825,Z1095,Z1095⟩,⟨Z1750,(R Z6795 u68 68),Z1750,Z1750⟩,⟨(R u112 Z2435 112),Z7265,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3616,(R (R Z7728 u55 55) u119 119),Z3616,Z3616⟩⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z6153 u55 55) u71 71) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1969,(R Z6904 u83 83),Z1969,Z1969⟩,⟨Z2754,(R Z7391 u75 75),Z2754,Z2754⟩,Z4754⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4821,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1313,Z6206,Z1313,Z1313⟩,⟨(R u48 Z2041 48),Z6949,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2782,(R Z7422 u83 83),Z2782,Z2782⟩⟩,⟨⟨Z567,Z5110,Z567,Z567⟩,⟨Z1466,(R Z6441 u83 83),Z1466,Z1466⟩,⟨Z2193,(R Z7050 u71 71),Z2193,Z2193⟩,⟨(R Z3049 u115 115),Z7549,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5338,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),(R (R Z6698 u55 55) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,(R Z7178 u75 75),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7651,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1128,(R Z6010 u68 68),Z1128,Z1128⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6829 u68 68),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u112 Z2480 112),(R (R Z7307 u75 75) u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3716,(R (R Z7764 u55 55) u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4921,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1343,(R Z6276 u75 75),Z1343,Z1343⟩,⟨Z2079,Z6974,Z2079,Z2079⟩,⟨(R u113 Z2930 113),Z7452,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5167,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1489,Z6486,Z1489,Z1489⟩,⟨(R u48 Z2249 48),(R (R Z7097 u71 71) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R Z7575 u83 83),Z3115,Z3115⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5576,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u32 Z1633 32),(R (R Z6740 u68 68) u71 71),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R Z7217 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3399,(R (R Z7682 u55 55) u119 119),Z3399,Z3399⟩⟩,⟨⟨Z1148,Z6058,Z1148,Z1148⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6860 u68 68),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2554 113),(R Z7336 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3831,(R (R Z7814 u55 55) u119 119),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5001,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨Z1371,Z6324,Z1371,Z1371⟩,⟨Z2141,Z6996,Z2141,Z2141⟩,⟨Z2978,Z7488,Z2978,Z2978⟩⟩,⟨⟨Z679,Z5236,Z679,Z679⟩,⟨Z1513,Z6552,Z1513,Z1513⟩,⟨(R u112 Z2287 112),(R Z7121 u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3152,(R Z7596 u83 83),Z3152,Z3152⟩⟩,⟨⟨Z1044,Z5701,Z1044,Z1044⟩,⟨(R u96 Z1654 96),(R (R (R Z6766 u68 68) u75 75) u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),Z7241,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3531,Z7709,Z3531,Z3531⟩⟩,⟨⟨(R u32 Z1216 32),Z6098,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1954,(R Z6883 u68 68),Z1954,Z1954⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R (R Z7373 u55 55) u75 75) u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3881,(R (R Z7845 u55 55) u119 119),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z501,Z5068,Z501,Z501⟩,⟨(R u32 Z1424 32),Z6382,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2170,Z7028,Z2170,Z2170⟩,⟨(R u51 Z3004 51),Z7512,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z738,Z5265,Z738,Z738⟩,⟨(R u96 Z1546 96),(R (R Z6638 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,(R Z7153 u71 71),Z2315,Z2315⟩,⟨Z3193,(R (R (R Z7628 u55 55) u83 83) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z1100,Z5879,Z1100,Z1100⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6806 u68 68) u83 83),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2457 48),Z7270,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3620,Z7732,Z3620,Z3620⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6158 u71 71),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1973,Z6910,Z1973,Z1973⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7395 u75 75),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨Z263,Z4847,Z263,Z263⟩,⟨Z1317,Z6224,Z1317,Z1317⟩,⟨(R u48 Z2048 48),Z6956,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2786,Z7432,Z2786,Z2786⟩⟩,⟨⟨Z591,Z5133,Z591,Z591⟩,⟨Z1476,Z6450,Z1476,Z1476⟩,⟨(R Z2210 u35 35),(R (R Z7063 u71 71) u75 75),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3075,Z7558,Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5422,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z6708,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,(R Z7185 u75 75),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7664,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1134,(R (R (R Z6015 u55 55) u68 68) u119 119),Z1134,Z1134⟩,⟨(R u116 Z1858 116),(R Z6836 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2484 112),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3760,Z7768,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z320,Z4929,Z320,Z320⟩,⟨Z1350,(R Z6285 u75 75),Z1350,Z1350⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6980,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2937 113),(R (R Z7470 u55 55) u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z647,Z5184,Z647,Z647⟩,⟨Z1500,Z6495,Z1500,Z1500⟩,⟨(R u48 Z2259 48),(R (R Z7105 u71 71) u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7580 u83 83),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u51 Z945 51),Z5601,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u32 Z1642 32),(R (R Z6745 u68 68) u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7223 u55 55) u83 83) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z7686,Z3437,Z3437⟩⟩,⟨⟨Z1162,Z6071,Z1162,Z1162⟩,⟨Z1929,(R (R (R Z6865 u55 55) u68 68) u119 119),Z1929,Z1929⟩,⟨(R u113 Z2558 113),(R Z7345 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3861,(R (R Z7823 u55 55) u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5040,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1376,Z6338,Z1376,Z1376⟩,⟨Z2150,Z7009,Z2150,Z2150⟩,⟨Z2985,(R Z7494 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z697,Z5247,Z697,Z697⟩,⟨Z1517,Z6558,Z1517,Z1517⟩,⟨Z2301,(R Z7129 u71 71),Z2301,Z2301⟩,⟨Z3156,(R Z7610 u83 83),Z3156,Z3156⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5712,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1658 96),(R (R (R (R Z6775 u55 55) u68 68) u75 75) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),Z7246,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3564,(R (R Z7714 u55 55) u119 119),Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1229 96),(R Z6114 u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1958,(R Z6893 u71 71),Z1958,Z1958⟩,⟨(R u113 Z2714 113),(R Z7378 u75 75),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4734,(R (R Z7849 u55 55) u119 119),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5072,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1431 32),Z6398,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2177,(R (R Z7032 u55 55) u119 119),Z2177,Z2177⟩,⟨Z3018,Z7520,Z3018,Z3018⟩⟩,⟨⟨Z747,Z5277,Z747,Z747⟩,⟨(R u96 Z1556 96),Z6650,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2328,(R Z7157 u71 71),Z2328,Z2328⟩,⟨Z3210,(R Z7632 u83 83),Z3210,Z3210⟩⟩,⟨⟨Z1104,Z5943,Z1104,Z1104⟩,⟨(R u99 (R u67 Z1798 67) 99),(R (R Z6813 u68 68) u83 83),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u48 Z2466 48),Z7275,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3656,Z7745,Z3656,Z3656⟩⟩,⟨⟨Z1284,(R Z6170 u75 75),Z1284,Z1284⟩,⟨Z1977,Z6915,Z1977,Z1977⟩,⟨Z2769,(R (R Z7407 u55 55) u119 119),Z2769,Z2769⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4868,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1333,(R (R Z6241 u75 75) u83 83),Z1333,Z1333⟩,⟨(R u112 Z2064 112),(R Z6964 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2866 u52 52),Z7441,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z614 u75 75),Z5141,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1480,Z6463,Z1480,Z1480⟩,⟨(R u99 Z2223 99),(R Z7072 u71 71),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u116 Z3086 116),Z7564,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5501,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1605 96),(R Z6721 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z7203,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R (R Z7669 u55 55) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z1140,(R Z6030 u71 71),Z1140,Z1140⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6843 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2508 113),(R (R Z7325 u75 75) u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3764,Z7801,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z353,Z4939,Z353,Z353⟩,⟨Z1355,(R Z6298 u83 83),Z1355,Z1355⟩,⟨Z2121,Z6985,Z2121,Z2121⟩,⟨Z2959,(R (R Z7479 u55 55) u119 119),Z2959,Z2959⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5203,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1505,(R (R Z6518 u55 55) u119 119),Z1505,Z1505⟩,⟨(R u112 Z2273 112),(R Z7110 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3138,(R Z7585 u83 83),Z3138,Z3138⟩⟩,⟨⟨Z991,Z5662,Z991,Z991⟩,⟨(R u96 Z1646 96),(R Z6753 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z7230,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3455,Z7692,Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u119 119),Z6076,(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119)⟩,⟨Z1934,(R Z6875 u68 68),Z1934,Z1934⟩,⟨(R u116 Z2671 116),(R Z7355 u75 75),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3873,(R (R Z7827 u55 55) u119 119),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z475,Z5060,Z475,Z475⟩,⟨Z1399,(R Z6349 u83 83),Z1399,Z1399⟩,⟨Z2156,Z7014,Z2156,Z2156⟩,⟨Z2991,(R Z7499 u83 83),Z2991,Z2991⟩⟩,⟨⟨Z714,Z5255,Z714,Z714⟩,⟨(R u32 Z1522 32),Z6602,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2306,(R Z7134 u71 71),Z2306,Z2306⟩,⟨Z3165,(R Z7615 u83 83),Z3165,Z3165⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5743,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6785 u68 68),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),Z7252,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3589,(R (R Z7723 u55 55) u119 119),Z3589,Z3589⟩⟩,⟨⟨(R u96 Z1238 96),(R Z6130 u71 71),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1963,(R Z6898 u71 71),Z1963,Z1963⟩,⟨(R Z2731 u119 119),(R Z7382 u75 75),(R Z2731 u119 119),(R Z2731 u119 119)⟩,Z4745⟩⟩,⟨⟨⟨Z519,Z5091,Z519,Z519⟩,⟨(R u96 Z1445 96),(R Z6410 u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2182,Z7036,Z2182,Z2182⟩,⟨Z3029,(R (R Z7527 u55 55) u119 119),Z3029,Z3029⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5287,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u96 Z1560 96),Z6686,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,(R Z7166 u71 71),Z2332,Z2332⟩,⟨Z3249,(R (R Z7639 u55 55) u119 119),Z3249,Z3249⟩⟩,⟨⟨Z1115,(R Z5962 u68 68),Z1115,Z1115⟩,⟨Z1818,(R (R Z6817 u68 68) u83 83),Z1818,Z1818⟩,⟨(R u112 Z2472 112),Z7284,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3675,(R (R Z7750 u55 55) u119 119),Z3675,Z3675⟩⟩,⟨⟨(R Z1302 u81 81),(R Z6182 u83 83),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z6925 u75 75),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2774,(R Z7412 u83 83),Z2774,Z2774⟩,Z4801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34145 ok34145)
