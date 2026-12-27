import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s34971 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3326247) (lf 7748524331441874059332) (lf 2113540)) (node (lf 101716168335525) (lf 6862945487022662680606) (lf 101716168335525) (lf 101716168335525)) (node (lf 963880284776317062) (lf 765700457405693974) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1826977) (lf 108864805060676) (lf 1826977) (lf 1826977))) (node (node (lf 13624369291) (lf 3318163) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 9297996775047603634216) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523139655) (lf 1157562556342026308) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057823949) (lf 9224254820455253835790) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1252030385236410391) (lf 7895891089861657165840) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825639465) (lf 9150548940839411433544) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 666607519426314248) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070709319761976) (lf 7453232285785140805654) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 34636696870935) (lf 8043708241229526974488) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 17248239642) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066955) (lf 115458251046926) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 7453367401470543560740) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 1062957271984472132) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 8043591150937750011934) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 1157536165243994138) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 13556940874) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124955787) (lf 3408241) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702701) (lf 9372080988917983051816) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 1157562556744679498) (lf 13893197967) (lf 13893197967)) (node (lf 16175161519) (lf 1062927585170522126) (lf 16175161519) (lf 16175161519))) (node (node (lf 31337759301653) (lf 7379454313390888255504) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624059232283) (lf 9298276022413756923988) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384979) (lf 7748371176069194350600) (lf 14564384979) (lf 14564384979)) (node (lf 140204578791643) (lf 1125982378402938902) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1318945) (lf 7895918118056491204636) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 15570575464) (lf 2105535) (lf 2105535)) (node (lf 8389369947) (lf 137448886583316) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 945846089486581796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 1044946172009840714) (lf 7305658333200028598407)) (node (lf 837765199746654346) (lf 7896107270340352737310) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 181424653697099) (lf 765703206922960934) (lf 181424653697099) (lf 181424653697099)) (node (lf 128108474212521) (lf 666610817961197582) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035389090458612408328) (lf 3375485) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1482805) (lf 9372026949020989390894) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 1126029660020228204) (lf 16174948559) (lf 16174948559)) (node (lf 16175177961) (lf 7231889370199221420052) (lf 16175177961) (lf 16175177961))) (node (node (lf 32437673631771) (lf 8043708236831480463376) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 88520216551438) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 7748515291257270468616) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366109) (lf 9224254827052323602458) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99517413531813) (lf 8043564128240474112028) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 747686058359308302) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 115459056353306) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 8707755006783841157158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 92919001325701) (lf 3293515) (lf 92919001325701) (lf 92919001325701)) (node (lf 846773498580123812) (lf 9298140884738121613342) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928551710789) (lf 1157533967294447658) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925291) (lf 9224110705267177717774) (lf 1925291) (lf 1925291))) (node (node (lf 99516071190661) (lf 900827138327379996) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639143) (lf 8043708259921224646714) (lf 12416639143) (lf 12416639143)) (node (lf 981902380739748034) (lf 6051171642093026263048) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727597867093) (lf 9224281845351552991252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 981871590655615114) (lf 6641584554839210524696) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091053) (lf 1157533965012746248) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 8560235080896750436360) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577273406) (lf 7231871364596804927524) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 161631833538599) (lf 9371783744745506291740) (lf 161631833538599) (lf 161631833538599)) (node (lf 8412634141899923931268) (lf 1157507577538592788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 107763280150566) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 8707755008982864412714) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3522857) (lf 9224263857341322543172) (lf 1138823)) (node (lf 128105521160359) (lf 6862963501421172195358) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1157536164975558678) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 129755526299716) (lf 1810593) (lf 1810593))) (node (node (lf 25840603766799) (lf 3473761) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745452175) (lf 8043681228427855724584) (lf 11745452175) (lf 11745452175)) (node (lf 52232104534031) (lf 1157552660871446598) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057627309) (lf 8707754993589701623822) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985504407) (lf 6862891436130552741904) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639513) (lf 9372081006510169096264) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 8707538817509052563464) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058409375531192) (lf 8707628897198181531670) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 52231030431771) (lf 9372026936926361485336) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 17248337958) (lf 516157) (lf 516157)) (node (lf 122610245001371) (lf 137448483930126) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 9224254832549881741348) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 8707773038774536716358) (lf 13221798021)) (node (lf 32438747504683) (lf 9150404802561591132190) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906181) (lf 1157552657918656538) (lf 128107668906181) (lf 128107668906181)) (node (lf 1062977070777794724) (lf 14093811794) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 6420178585566483398790) (lf 3506545) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686313) (lf 8043699245025388494892) (lf 11879686313) (lf 11879686313)) (node (lf 14966972559) (lf 115456506216481) (lf 14966972559) (lf 14966972559)) (node (lf 17114685647) (lf 7748326146669990330388) (lf 17114685647) (lf 17114685647))) (node (node (lf 84628054252200188107210760) (lf 7379481334988652527632) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11585104751533025091626) (lf 9372026971011221946454) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 122609976631495) (lf 7231871349203642138632) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663447770) (lf 738675009069023258) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 270353) (lf 9297870667660967264284) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 1319028) (lf 2105533) (lf 2105533)) (node (lf 6241820701) (lf 108861718052886) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 1062939679798427684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852274697) (lf 3260743) (lf 8707908153360427843666) (lf 40133852274697)) (node (lf 1053944579064422538) (lf 7600977379558972555294) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 113813212455051) (lf 891803996489564198) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835670185) (lf 9224047654872394416142) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559497) (lf 3473789) (lf 114910844559497) (lf 114910844559497)) (node (lf 11363716799950966136868) (lf 9371864822732938641460) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432081) (lf 90169080578056) (lf 14027432081) (lf 14027432081)) (node (lf 16175145137) (lf 7305793440084505690132) (lf 16175145137) (lf 16175145137))) (node (node (lf 1270064576834273307) (lf 6862891440528599253016) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094074909) (lf 17248092168) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 9224254817156718952456) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672121417788) (lf 891797396399898650) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125906229502117) (lf 6863008536317934354460) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459212463588810756) (lf 1157532865903755278) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604059) (lf 137449289236506) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 1044926380800540710) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261177481) (lf 3490125) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877763674276) (lf 9372080983420424912926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082885) (lf 1044928582843695146) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 9224119712466432475150) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 981891933633462330) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639143) (lf 9150566947541339553850) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 7748272096877392019464) (lf 1744981) (lf 1744981)) (node (lf 17114800343) (lf 9224317874148572020756) (lf 17114800343) (lf 17114800343))) (node (node (lf 1286173) (lf 6715398552731947221016) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 1044923633363648520) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195803) (lf 8707908112678497615880) (lf 67626341195803) (lf 67626341195803)) (node (lf 17114816703) (lf 8707610890496253411364) (lf 17114816703) (lf 17114816703))) (node (node (lf 100617059360903) (lf 8043708243428550230044) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 1157518572655034388) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 127554489745446) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 8560199070791429079082) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1089541) (lf 3260715) (lf 909834884653596740) (lf 1089541)) (node (lf 101716168319113) (lf 9150359766565317345310) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 141297311449110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105553) (lf 115462009143366) (lf 2105553) (lf 2105553))) (node (node (lf 1216014782356914191) (lf 3178857) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 7010555477762724118670) (lf 8855401018067335692328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448523) (lf 945866983227408458) (lf 14027448523) (lf 14027448523)) (node (lf 139104127393965) (lf 8707773007988211138574) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782210711) (lf 6198817656675055681552) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 9372062994310682837068) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573102740) (lf 7305604282303086018568) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 69827377979451) (lf 7748515298953851863062) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664369572614550765582) (lf 6420178592157042720796) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 17248583748) (lf 499769) (lf 499769)) (node (lf 138003407855771) (lf 93468420816916) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 891802893958037540) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 8707809067571555745862) (lf 11208302727)) (node (lf 163831125213227) (lf 7822257243650597011486) (lf 163831125213227) (lf 163831125213227)) (node (lf 8560262142083443769540) (lf 1157533966891794468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 137454523727976) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842271574581174406) (lf 3408249) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686377) (lf 9371864818334892130348) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 1157562557281550418) (lf 5436465169) (lf 5436465169)) (node (lf 139654084772014) (lf 6272631656766815633428) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 119307280507017) (lf 7379517363785671557136) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845873339) (lf 9298276025712291807322) (lf 16845873339) (lf 16845873339)) (node (lf 118211661586583) (lf 7453250292487068925960) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135045110511911098) (lf 7748398207562563272730) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1319057) (lf 7379454319987958022172) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 725160913396727822) (lf 1450145) (lf 1450145)) (node (lf 14832853205) (lf 10067279894) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 7748398214159633039398) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205152083120300036) (lf 3424585) (lf 9224435001823744327762) (lf 9740205152083120300036)) (node (lf 11068532865974057410602) (lf 9298077834343338311710) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8634058124478226456770) (lf 1044926383820439590) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117020815994978472) (lf 7748326143371455447054) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 936845490254913672) (lf 3383707) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416622741) (lf 9372080995515052818484) (lf 12416622741) (lf 12416622741)) (node (lf 8855378520966094717072) (lf 108860778528776) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818463007429755056) (lf 7453376399873705295892) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 102814874558603) (lf 6420178589958019465240) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107741) (lf 738678858701897736) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 8707754990291166740488) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606910172) (lf 945840591928442906) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1026919682362613892) (lf 7527109337371195686940) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377215173) (lf 1157536164438687758) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604047) (lf 108862657576996) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 7453367404769078444074) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7379454313395251101828) (lf 3277139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637770743823) (lf 9297933724652820332584) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960629963) (lf 891820489163980868) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 8560054940210190172174) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087519273109) (lf 1144024269602144328) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564855) (lf 9298239979323086733370) (lf 1564855) (lf 1564855)) (node (lf 64327403610181) (lf 9224011622776840503304) (lf 64327403610181) (lf 64327403610181)) (node (lf 17047683286) (lf 6125057705276382412822) (lf 17047683286) (lf 17047683286))) (node (node (lf 85837127663781805736280084) (lf 9297969744653746339864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 1157562552315494408) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 1125974681821544456) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056895) (lf 7305676355290286866468) (lf 1056895) (lf 1056895))) (node (node (lf 100067236438150) (lf 9150566931048665137180) (lf 100067236438150) (lf 100067236438150)) (node (lf 179226167328839) (lf 945844442366623764) (lf 179226167328839) (lf 179226167328839)) (node (lf 761937) (lf 107763548586026) (lf 761937) (lf 761937)) (node (lf 3227941) (lf 945849388021465130) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 2483200005) (lf 3457325) (lf 945863681672626244) (lf 2483200005)) (node (lf 128105521160329) (lf 8043564129339985739806) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 765700457674129434) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 137452242026566) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 3178861) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288702993) (lf 9298239969427482083368) (lf 3288702993) (lf 3288702993)) (node (lf 14027448463) (lf 1157554860163170378) (lf 14027448463) (lf 14027448463)) (node (lf 9298240007368015970476) (lf 945833994858676238) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870386017198214) (lf 8043492064049366286352) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416524441) (lf 8855419056655101018196) (lf 12416524441) (lf 12416524441)) (node (lf 52232641372183) (lf 9224065665972369047560) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523833435) (lf 8707773012386257649686) (lf 8523833435) (lf 8523833435))) (node (node (lf 8191075032088930599054) (lf 7379409283991684235292) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564861) (lf 14093533217) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675162) (lf 115458653700116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 909817292467552292) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 1062958371496099910) (lf 13355835527)) (node (lf 102815948431499) (lf 9150422816960100646942) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 90170758955044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803301) (lf 6272559595874242691086) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44533509398537) (lf 3506553) (lf 44533509398537) (lf 44533509398537)) (node (lf 12483739828) (lf 7379517380278345973806) (lf 12483739828) (lf 12483739828)) (node (lf 5436416017) (lf 1126027460996972648) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 738671710534139924) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576596) (lf 8043618164838932889616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550758555) (lf 9372081028500401651824) (lf 12550758555) (lf 12550758555)) (node (lf 8191327264458147414166) (lf 765686711228645384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084829) (lf 9224137733462011756570) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1315079681447624741) (lf 9297933718055750565916) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1614019) (lf 725164211931660302) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 93468823470106) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 7748515307749944885286) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110510650499207) (lf 3162443) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125925) (lf 8043735266125826129950) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058124478159274122) (lf 1125991177113255974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 7305649321597894688782) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777897163456660) (lf 9372080996614564446262) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107603027) (lf 129751499767816) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 891794097865015316) (lf 8389599349) (lf 8389599349))) (node (node (lf 120407194820747) (lf 7600770210677578252312) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091067) (lf 765700456466169864) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 8560199052099731406856) (lf 14564368537) (lf 14564368537)) (node (lf 1153060608667254972) (lf 9224416956638909235226) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1324087980348211239) (lf 8043618171436002656284) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125907840311429) (lf 1157552657113350158) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070927) (lf 129753378816036) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 9224254835848416624682) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10403045515) (lf 3359063) (lf 10403045515) (lf 10403045515)) (node (lf 11879702699) (lf 7379535391378320605224) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472298815690) (lf 1044942876494856260) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127639757) (lf 7748515294555805351950) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650343447) (lf 6198790635077291409424) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292327) (lf 9371864833728054919240) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400632852) (lf 7305577260705321746440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17047404726) (lf 7748371183765775745046) (lf 17047404726) (lf 17047404726))) (node (node (lf 990895282853224602) (lf 7896107267041817853976) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325087) (lf 17248190484) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 91268994875406) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105599) (lf 8707628904894762926116) (lf 2105599) (lf 2105599))) (node (node (lf 57727112241161) (lf 9372080982320913285148) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211393151111) (lf 88520619098132) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827037) (lf 127554758180906) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 1062942978333311018) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1106053) (lf 3424553) (lf 8560181070686570725444) (lf 1106053)) (node (lf 92919941079177) (lf 7379454321087469649950) (lf 92919941079177) (lf 92919941079177)) (node (lf 963883583311200390) (lf 1157518572789252118) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1810649) (lf 111063828348996) (lf 1810649) (lf 1810649))) (node (node (lf 13624500363) (lf 3375457) (lf 13624500363) (lf 13624500363)) (node (lf 11745452199) (lf 9371783751342576058408) (lf 11745452199) (lf 11745452199)) (node (lf 44535523139599) (lf 909835987185123398) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057823917) (lf 7453376396575170412558) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1252047977422454807) (lf 8043465042451602014224) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639541) (lf 9298239987019668127816) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785941) (lf 7231799291609604079624) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955257345633878072) (lf 7231889371298733047830) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882915351) (lf 8043744270026546003992) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 11007172644) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356819) (lf 127552879132686) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195139) (lf 7748515306650433257508) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 1126007667170377796) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 6863008537417445982238) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 945840589646340122) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 137452510462026) (lf 15906676933) (lf 15906676933))) (node (node (lf 113811198697611) (lf 3441009) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702697) (lf 7527055302971760164908) (lf 11879702697) (lf 11879702697)) (node (lf 14966972615) (lf 1044950573076250706) (lf 14966972615) (lf 14966972615)) (node (lf 17114734799) (lf 9224434964440348983310) (lf 17114734799) (lf 17114734799))) (node (node (lf 48929945346069) (lf 6715389541134645952528) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 9372062998708729348180) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441748119) (lf 8560027915313891016712) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578791611) (lf 6125057707475405668378) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 270367) (lf 8043492070646436053020) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 17248878696) (lf 1548473) (lf 1548473)) (node (lf 6241869853) (lf 90170020102166) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 9224317882944665042980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3162439) (lf 9224416983027188301898) (lf 1122313)) (node (lf 1053944579064430763) (lf 8043681222930297585694) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 181425459003467) (lf 1157518573862993958) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905372803273) (lf 9224038647673139658766) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 97316511015049) (lf 3391869) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538661720085) (lf 9372080992216517935150) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448465) (lf 141304022384756) (lf 14027448465) (lf 14027448465)) (node (lf 16175177937) (lf 7453250299084138692628) (lf 16175177937) (lf 16175177937))) (node (node (lf 50029859676187) (lf 9372026932528314974224) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 141302814277665) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 8560172030501967134728) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366077) (lf 7748524308352129875994) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 125905692598437) (lf 6862999529118679597084) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 1157516373229092878) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353181) (lf 127553684439066) (lf 16980353181) (lf 16980353181)) (node (lf 3293463) (lf 8560199068592405823526) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110512261111941) (lf 3342667) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709976289488486564) (lf 9371927861033094037534) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249052440094493458500) (lf 909820594022334506) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846250187) (lf 7231871352502177021966) (lf 16846250187) (lf 16846250187))) (node (node (lf 117108257235077) (lf 981891931620196380) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639127) (lf 8043735281518988918842) (lf 12416639127) (lf 12416639127)) (node (lf 117661972979906) (lf 6272532570977943535624) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727597867061) (lf 8560235087493820203028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 981886983952629915) (lf 7379454317788934766616) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091037) (lf 909815644542287880) (lf 16980091037) (lf 16980091037)) (node (lf 51133398212635) (lf 8707809033486695284744) (lf 51133398212635) (lf 51133398212635)) (node (lf 1720445434923302974) (lf 7305658340891777351716) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 100617059377319) (lf 8043681221830785957916) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670170696942895236) (lf 747686058761961492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 108862791794726) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 891806192492920874) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 7748542345840383574084) (lf 1597575)) (node (lf 128104447402121) (lf 7600833264370896437278) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 1157552657650221078) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 13154287684) (lf 1777873) (lf 1777873))) (node (node (lf 43432789811215) (lf 3490145) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226791) (lf 9298059825442386935848) (lf 12819226791) (lf 12819226791)) (node (lf 100948774286038799349235726) (lf 1157554859894734918) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 891790799330131982) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118208171548823) (lf 7379400270195359711248) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 9371900864724097204300) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 6051225685288554807304) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056315) (lf 765694407810039830) (lf 2056315) (lf 2056315))) (node (node (lf 34636696838159) (lf 9372080980121890029592) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 11409825834) (lf 516153) (lf 516153)) (node (lf 138003676356763) (lf 82473304375316) (lf 138003676356763) (lf 138003676356763)) (node (lf 3260675) (lf 7453376408669798318116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 882795696851320965) (lf 3375425) (lf 909835984165224518) (lf 882795696851320965)) (node (lf 1342104577880981547) (lf 7379535385880762466334) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 119310502109321) (lf 141297579884570) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 137453047332946) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3539313) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686289) (lf 8855355984270085161004) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 115457378910290) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772278959) (lf 693635714260353044) (lf 15772278959) (lf 15772278959))) (node (node (lf 84628054252200188107194376) (lf 7600842263873569800208) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11585104751533025091610) (lf 9372081014206750490710) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967038163) (lf 7453232278088559411208) (lf 14967038163) (lf 14967038163)) (node (lf 1144052860663447738) (lf 9224110711864247484442) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1319071) (lf 9371657643955939688476) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 2105460) (lf 1515697) (lf 1515697)) (node (lf 8389369933) (lf 115458787917846) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 1125990074984333348) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134926016521) (lf 3293511) (lf 1044950570056351826) (lf 40134926016521)) (node (lf 1417261) (lf 7822338308443889827870) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 1157533967026012198) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621449416) (lf 6051225688587089690638) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 936836693155233928) (lf 3506557) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363716799950966136852) (lf 9298113875234985246772) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16174948553) (lf 91268592222216) (lf 16174948553) (lf 16174948553)) (node (lf 16174948529) (lf 7453367392674450538516) (lf 16174948529) (lf 16174948529))) (node (node (lf 1270064576834289691) (lf 7379400274593406222360) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107765) (lf 725157614459142152) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 7453376393276635529224) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 9224263834251578359834) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 810742502202318980) (lf 7379517370382741323804) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1459212463857246212) (lf 891801246435426318) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376087583) (lf 91270471270436) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 9224416963235979001894) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261243017) (lf 3539277) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025444) (lf 6420241649148895789096) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323595) (lf 1157552658992398378) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930637) (lf 7231889366900686536718) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283269) (lf 927851487487967304) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639127) (lf 9298140900131284402234) (lf 12416639127) (lf 12416639127)) (node (lf 64327135158341) (lf 8559928836122088685576) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114800311) (lf 1044916485195890708) (lf 17114800311) (lf 17114800311))) (node (node (lf 33537051025429) (lf 7600842268271616311320) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 1157552656710696968) (lf 8523341883) (lf 8523341883)) (node (lf 67626072694859) (lf 1044909888126124040) (lf 67626072694859) (lf 67626072694859)) (node (lf 2089183) (lf 747687705881919524) (lf 2089183) (lf 2089183))) (node (node (lf 100067236446375) (lf 8043735265026314502172) (lf 100067236446375) (lf 100067236446375)) (node (lf 1468220762757857351) (lf 1157532866306408468) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778329) (lf 129753513033766) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 909820591002435626) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1409359877) (lf 3309867) (lf 9224281871739832057924) (lf 1409359877)) (node (lf 128105521160357) (lf 9297933719155262193694) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 1125988427595989014) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 127556637229126) (lf 1712289) (lf 1712289))) (node (node (lf 1216014783430656015) (lf 3211625) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3288719401) (lf 9150548923247225389096) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 1157540566511796298) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368016167116) (lf 909805197839646734) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 819742003801809030) (lf 6862900443329807499280) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416622761) (lf 9372081008709192351820) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 8559982879317617229832) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8707745990788493377558) (lf 8389615707) (lf 8389615707))) (node (node (lf 87421577519247) (lf 6641539521041959993372) (lf 87421577519247) (lf 87421577519247)) (node (lf 499761) (lf 13288874054) (lf 499761) (lf 499761)) (node (lf 138003407790235) (lf 107762072190996) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326211) (lf 9224263839749136498724) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 945864781184254022) (lf 13355786375)) (node (lf 163831125229611) (lf 7896044219945569435678) (lf 163831125229611) (lf 163831125229611)) (node (lf 7969930299079227113608) (lf 1157536165915082788) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 15838642284) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574514024582) (lf 3424633) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686353) (lf 9372026947921477763116) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 1157554862176436328) (lf 5436448841) (lf 5436448841)) (node (lf 131957100495022) (lf 7231862348601457147924) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 101715094446217) (lf 7527091316375616405520) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325099) (lf 9372063002007264231514) (lf 12819325099) (lf 12819325099)) (node (lf 14430134423) (lf 7748398197666958622728) (lf 14430134423) (lf 14430134423)) (node (lf 1144052309766652090) (lf 8560054946807259938842) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1351717) (lf 8043537106642709839900) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 1157506477624295438) (lf 2105521) (lf 2105521)) (node (lf 14832853197) (lf 137449020801046) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 8707628905994274553894) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205152083657170948) (lf 3457353) (lf 1062977063193772136) (lf 9740205152083657170948)) (node (lf 11068532865974057410596) (lf 7896134291938117009438) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8043708269824413548682) (lf 1157552658723962918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621220008) (lf 8707556835206096961550) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 12685058213) (lf 8043618185729653817398) (lf 12685058213) (lf 12685058213)) (node (lf 1728595) (lf 111059801817096) (lf 1728595) (lf 1728595)) (node (lf 1007733) (lf 7748524305053594992660) (lf 1007733) (lf 1007733))) (node (node (lf 120407060603019) (lf 6715326495137909162008) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107381) (lf 1157515273314795528) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 891787500795248648) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606910140) (lf 9224317877447106904090) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1026919682631049348) (lf 7600896313666168111132) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111478853765) (lf 945844441963970574) (lf 117111478853765) (lf 117111478853765)) (node (lf 6375989279) (lf 111061680865316) (lf 6375989279) (lf 6375989279)) (node (lf 3195163) (lf 7748515309948968140842) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379454317793297612932) (lf 3342675) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142112670088899641358) (lf 6715398561528040243240) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8707854109071898132676) (lf 1157533969039278148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441600868396) (lf 765690009763528718) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 954862087250813060) (lf 954875284275494988) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12282290327) (lf 9372026955618059157562) (lf 12282290327) (lf 12282290327)) (node (lf 64327672045637) (lf 6051198663690790535176) (lf 64327672045637) (lf 64327672045637)) (node (lf 17047683254) (lf 7231862349700968775702) (lf 17047683254) (lf 17047683254))) (node (node (lf 10478164998020239958042) (lf 7379517368183718068248) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341855) (lf 10805690382) (lf 8523341855) (lf 8523341855)) (node (lf 104575551798932480008470554) (lf 81373390077966) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056893) (lf 7453250307880231714852) (lf 1056893) (lf 1056893))) (node (node (lf 1384489) (lf 9298140883638609985564) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 1157540562887917588) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 108863060230186) (lf 1056857) (lf 1056857)) (node (lf 3309861) (lf 9224317886243199926314) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 4630683653) (lf 3506477) (lf 9224317900536851087428) (lf 4630683653)) (node (lf 6789194545579406164104) (lf 9297942726354516951070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 1157518573057687578) (lf 128107132035271) (lf 128107132035271)) (node (lf 15705342146) (lf 115462277578826) (lf 15705342146) (lf 15705342146))) (node (node (lf 96217938927759) (lf 3244397) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288670225) (lf 9372026945722454507560) (lf 3288670225) (lf 3288670225)) (node (lf 13893198023) (lf 111061479882826) (lf 13893198023) (lf 13893198023)) (node (lf 9298226494919463764140) (lf 9224317870850037137422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870386419851398) (lf 9297870661063897497616) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622825) (lf 9150566961834990714964) (lf 16711622825) (lf 16711622825)) (node (lf 12617996333166656897046) (lf 6125057697579801018376) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 8523833403) (lf 909809595886157846) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104918) (lf 7526983236581629083676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564857) (lf 14094180434) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029609626) (lf 127553281785876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 9224281854147646013476) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 8560235117180634153034) (lf 11208417415)) (node (lf 129205167038635) (lf 9297996769550045495326) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 141298250973220) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 7231790287708884205582) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10035244966473436872712) (lf 3539321) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1491124) (lf 8043618181331607306286) (lf 1491124) (lf 1491124)) (node (lf 7583965201) (lf 1157562558757945448) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132188794928) (lf 7305658332095684329492) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7969822190145161576584) (lf 7600959357463881646096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845856939) (lf 9372081032898448162936) (lf 16845856939) (lf 16845856939)) (node (lf 5973401685) (lf 9224137723566407106568) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084797) (lf 7305793443383040573466) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1315075283132653572) (lf 6715398554930970476572) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1630403) (lf 1157509776159227918) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 107762474844186) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 8707745999584586399782) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325703) (lf 3195211) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884139) (lf 8043744273325080887326) (lf 130304812884139) (lf 130304812884139)) (node (lf 1679437) (lf 882798996258062378) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 7453223274187839537166) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801155093) (lf 900827137522073616) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 8043681238323460374586) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 9127755784) (lf 6107619411) (lf 6107619411)) (node (lf 8121131093) (lf 9224263830953043476500) (lf 8121131093) (lf 8121131093))) (node (node (lf 120409073901723) (lf 7895918115857467949080) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 882794046778015752) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 8707773004689676255240) (lf 16711885001) (lf 16711885001)) (node (lf 1720445434923532382) (lf 1062934182240288794) (lf 1720445434923532382) (lf 1720445434923532382))) (node (node (lf 1324087980348211239) (lf 8855274910680699322396) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125908377182341) (lf 88520216444942) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114587355) (lf 11006804004) (lf 17114587355) (lf 17114587355)) (node (lf 3326235) (lf 7453376411968333201450) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 11879702695) (lf 8043618178033072422952) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464516) (lf 1044942874347372612) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639725) (lf 8560172033800502018062) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836387863) (lf 6715299469142098378768) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282290327) (lf 9150512912042392404040) (lf 12282290327) (lf 12282290327)) (node (lf 102762974726248130400518164) (lf 7748299118475156291592) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 738672810045767702) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224596) (lf 8043681219631762702360) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 17114325179) (lf 10805755926) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 93468018163726) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 765702104391434276) (lf 2105597) (lf 2105597))) (node (node (lf 57727112224777) (lf 6346436652957855711262) (lf 57727112224777) (lf 57727112224777)) (node (lf 963883583378350274) (lf 141297177231380) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827033) (lf 129753781469226) (lf 1827033) (lf 1827033)) (node (lf 3227943) (lf 9224434979833511772202) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1138821) (lf 3457321) (lf 8707755023276515573828) (lf 1138821)) (node (lf 128104447402149) (lf 8043537107742221467678) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 1157533965952270358) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 115461874925636) (lf 1810641) (lf 1810641))) (node (node (lf 909820593553129611) (lf 3408225) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015105904783) (lf 7822320299542938452008) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104534087) (lf 1157536168196784198) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104396091597) (lf 7748524301755060109326) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1252047979033067543) (lf 5829873768000938803216) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825541145) (lf 9372026963314640552008) (lf 3825541145) (lf 3825541145)) (node (lf 117112149942421) (lf 7453160220494521352200) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712016089) (lf 7453250300183650320406) (lf 16712016089) (lf 16712016089))) (node (node (lf 34636696870927) (lf 8855419023669752184856) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 17248321572) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066907) (lf 129751902421006) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 8707745998485074772004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 7748542346939895201862) (lf 11074183301)) (node (lf 8560118009301034107016) (lf 7379517371482252951582) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 945840592800858138) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 127557442535506) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124955783) (lf 3457393) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879702673) (lf 7527109346167288709164) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 1157552661676752978) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114734767) (lf 1125977980356427790) (lf 17114734767) (lf 17114734767))) (node (node (lf 84626873552489231146975240) (lf 7379472327789397770256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67624193450011) (lf 9372081013107238862932) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384967) (lf 8707601867903835865096) (lf 14564384967) (lf 14564384967)) (node (lf 140204578660539) (lf 7305649328194964455450) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270365) (lf 8855148809891132719132) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 15839010924) (lf 1548465) (lf 1548465)) (node (lf 6241820749) (lf 93468555034646) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 1044925281288912932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271621) (lf 3211591) (lf 1062960570519355466) (lf 13745036271621)) (node (lf 1053937981860438154) (lf 8855337962174994251806) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 181425459019851) (lf 882796797234806822) (lf 181425459019851) (lf 181425459019851)) (node (lf 136905372803241) (lf 5682272792713718054926) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697059465) (lf 3416479) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524299813) (lf 8043618184630142189620) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432137) (lf 78074452492296) (lf 14027432137) (lf 14027432137)) (node (lf 16175177905) (lf 7748398204264028389396) (lf 16175177905) (lf 16175177905))) (node (node (lf 50031738724379) (lf 9372080975723843518480) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 137449759055994) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 8707745983091911983112) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658419772) (lf 8560181047596826542106) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99517145063557) (lf 7379508363183486566428) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463857270853) (lf 1157518572252381198) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087639) (lf 129752707727386) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 8707773021182350671910) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001391241) (lf 3391821) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062946280693907620) (lf 9298239963929923944478) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124504285802504266) (lf 1157536166317735978) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846250155) (lf 7453232281387094294542) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136316053) (lf 878304192522305566) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515703) (lf 8043744288718243676218) (lf 1515703) (lf 1515703)) (node (lf 119860996235458) (lf 7231763262812585050120) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528305913909) (lf 8707809040083765051412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981886983818403978) (lf 8043537104443686584344) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228341815) (lf 1157536164036034568) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 945830696323792904) (lf 67626206978075) (lf 67626206978075)) (node (lf 2089211) (lf 7453232293481722200100) (lf 2089211) (lf 2089211))) (node (node (lf 96218610196615) (lf 8043699236229295472668) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172895966150788) (lf 1157516373631746068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587343) (lf 111061815083046) (lf 17114587343) (lf 17114587343)) (node (lf 3490077) (lf 9224263843047671382058) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597579) (lf 3195179) (lf 8560199085085080240196) (lf 1597579)) (node (lf 97318121808009) (lf 7822194193255813709854) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 1062938032812687382) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105561) (lf 137452107808836) (lf 2105561) (lf 2105561))) (node (node (lf 43433863553039) (lf 3514795) (lf 43433863553039) (lf 43433863553039)) (node (lf 11745419407) (lf 9371846801737359360040) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720590862) (lf 141300532674630) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104127590573) (lf 9224263827654508593166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782161559) (lf 7600761199080276983824) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 9372026965513663807564) (lf 12416639145) (lf 12416639145)) (node (lf 8117540287063797563540) (lf 6272586614173472079880) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523849851) (lf 7305793441184017317910) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882882575) (lf 6198817663272125448220) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 17248370730) (lf 516145) (lf 516145)) (node (lf 138003407855819) (lf 90169885884436) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 7748524313849688014884) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9224281872839343685702) (lf 9597689991)) (node (lf 1342104577880981547) (lf 7527109338470707314718) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128106595131529) (lf 747687708901818404) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 129757942218856) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686381) (lf 9150503889449974857772) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 141301337981010) (lf 5436465225) (lf 5436465225)) (node (lf 17114456239) (lf 9224065672569438814228) (lf 17114456239) (lf 17114456239))) (node (node (lf 84122774184073) (lf 8043564121643404345360) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107371) (lf 9298239996915272777818) (lf 12685107371) (lf 12685107371)) (node (lf 122609976631447) (lf 7748380183268449107976) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144052860663316666) (lf 7231889373497756303386) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319069) (lf 6641584557038233780252) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 16778535034) (lf 1515681) (lf 1515681)) (node (lf 6241755165) (lf 127553416003606) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 7231889380094826070054) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3342663) (lf 9224416987425234813010) (lf 40134926082057)) (node (lf 59926403964965) (lf 8043699237328807100446) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410282221707) (lf 909818394999078950) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621449384) (lf 6272586617472006963214) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 936845490254913678) (lf 3539325) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 93091568025198314593222676) (lf 8043744285419708792884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027399313) (lf 93467615510536) (lf 14027399313) (lf 14027399313)) (node (lf 132507057856689) (lf 7748515297854340235284) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 87421711769739) (lf 8043483061248158040088) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094009373) (lf 1157503178686709768) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 7748524298456525225992) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180253) (lf 8560235090792355086362) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1026919682631073957) (lf 8043600157037493141532) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111747322053) (lf 1157533965415399438) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 93469494558756) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 1062940779310055462) (lf 3473689) (lf 3473689)))) (node (node (node (lf 6198790635083801870468) (lf 3359055) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1433647) (lf 7822194198753371848744) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 93469293838378) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 7305676343195658960910) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810733705035423876) (lf 954873085252239432) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819292327) (lf 9371927876426256826426) (lf 12819292327) (lf 12819292327)) (node (lf 46734814781461) (lf 8707502788712033533960) (lf 46734814781461) (lf 46734814781461)) (node (lf 16711868599) (lf 9224434967738883866644) (lf 16711868599) (lf 16711868599))) (node (node (lf 51129237069845) (lf 8043564126041450856472) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309023) (lf 141296371925000) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 9224416946743304585224) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089151) (lf 9224119724561060380708) (lf 2089151) (lf 2089151))) (node (node (lf 95668787273862) (lf 8043744272225569259548) (lf 95668787273862) (lf 95668787273862)) (node (lf 179225630408775) (lf 1157533965818052628) (lf 179225630408775) (lf 179225630408775)) (node (lf 778321) (lf 11141021734) (lf 778321) (lf 778321)) (node (lf 3178789) (lf 9224281857446180896810) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 2483101701) (lf 3326251) (lf 8560235113882099269700) (lf 2483101701)) (node (lf 128104447385737) (lf 6862972508620426952734) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 747686059164614682) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 129755660517446) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1216014783430770703) (lf 3309929) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3288719377) (lf 9298140890235679752232) (lf 3288719377) (lf 3288719377)) (node (lf 14027448519) (lf 1044946175029739594) (lf 14027448519) (lf 14027448519)) (node (lf 9298240007368016167084) (lf 9224281842053018107918) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963857191877664902) (lf 7379409277394614468624) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622745) (lf 9372026966613175435342) (lf 12416622745) (lf 12416622745)) (node (lf 48934106488855) (lf 8707556831907562078216) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615675) (lf 7453376400973216923670) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 6715326497336932417564) (lf 122606218043535) (lf 122606218043535)) (node (lf 466993) (lf 17248600134) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 108861583835156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 7748542328248197529636) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 1044943972986585158) (lf 10134610055)) (node (lf 102816082665643) (lf 8043618172535514284062) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560226109437932765320) (lf 1044925284308811812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621357445551554600) (lf 137454792163436) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 9372062976718496792620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448785) (lf 127554154299496) (lf 5436448785) (lf 5436448785)) (node (lf 139654084542638) (lf 7748371182666264117268) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 119307280490633) (lf 9150404794865009737744) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325083) (lf 9298276037806919712880) (lf 12819325083) (lf 12819325083)) (node (lf 14967038151) (lf 8560054936911655288840) (lf 14967038151) (lf 14967038151)) (node (lf 2072701) (lf 8707628899397204787226) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 6862963500321660567580) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 725162012908371982) (lf 2105505) (lf 2105505)) (node (lf 16980353243) (lf 90170288537626) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 7305793449980110340134) (lf 3440913) (lf 3440913)))) (node (node (node (lf 84122371432583) (lf 3490121) (lf 1126029657402933356) (lf 84122371432583)) (node (lf 97318390292645) (lf 8043708244528061857822) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 1062940782329954342) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941739) (lf 6125057700878335901710) (lf 1941739) (lf 1941739))) (node (node (lf 15944596496389) (lf 3473791) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685058197) (lf 7896107283534492270646) (lf 12685058197) (lf 12685058197)) (node (lf 50033618231379) (lf 115457848393736) (lf 50033618231379) (lf 50033618231379)) (node (lf 958547) (lf 8560181044298291658772) (lf 958547) (lf 958547))) (node (node (lf 120409073885339) (lf 6862900447727854010392) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 747686057956655112) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 9224263824355973709832) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606779068) (lf 8707908122574102265882) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1368103) (lf 7822257242551085383708) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 1157540562485264398) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523603999) (lf 115459727441956) (lf 8523603999) (lf 8523603999)) (node (lf 3244315) (lf 8560172049193664806954) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379454317793767399558) (lf 3391829) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318524510375) (lf 7379481348182792060968) (lf 97318524510375) (lf 97318524510375)) (node (lf 990906280989769924) (lf 1157536168062566468) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1639378441399271468) (lf 9224137726864941989902) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 954862087519248516) (lf 1144046259834699888) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499303) (lf 9298276008120105762874) (lf 1499303) (lf 1499303)) (node (lf 64327672045589) (lf 6124985639985762959368) (lf 64327672045589) (lf 64327672045589)) (node (lf 139654621479094) (lf 7305649325995941199894) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 10478164998020239958036) (lf 8043618169236979400728) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12819325111) (lf 17248141326) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 84671925010446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056889) (lf 7748398213060121411620) (lf 1056889) (lf 1056889))) (node (node (lf 22542605918217) (lf 9371927859933582409756) (lf 22542605918217) (lf 22542605918217)) (node (lf 113812943986823) (lf 1044923634168954900) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056849) (lf 111062083518506) (lf 1056849) (lf 1056849)) (node (lf 3326245) (lf 1044928579823796266) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 4630814725) (lf 3522861) (lf 1044942873474957380) (lf 4630814725)) (node (lf 8560118009301034123428) (lf 6862999530218191224862) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 891801247240732698) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 127556905664586) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124972175) (lf 3342701) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703081) (lf 9298275998224501112872) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 141300801110090) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007367613317292) (lf 8707908115977032499214) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 6346436645261274316816) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9298239993616737894484) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656798742) (lf 6272631650169745866760) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 69827243499579) (lf 8560235088593331830806) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843104910) (lf 7600770212876601507868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564849) (lf 14093918290) (lf 1564849) (lf 1564849)) (node (lf 6241869909) (lf 129752305074196) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 8560235096289913225252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 8707809069770579001418) (lf 13355901063)) (node (lf 129204227498123) (lf 9371783745845017919518) (lf 129204227498123) (lf 129204227498123)) (node (lf 1663051) (lf 1125990077601628196) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 7305577264003856629774) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10035389090458612408334) (lf 3187075) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1523892) (lf 7600959373956556062766) (lf 1523892) (lf 1523892)) (node (lf 14027448525) (lf 129753177555052) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161131920359472) (lf 7453232284685629177876) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7969822190145161560200) (lf 7822320286348798918672) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16845856923) (lf 88519813898248) (lf 16845856923) (lf 16845856923)) (node (lf 8120901719) (lf 7305793433487435923464) (lf 8120901719) (lf 8120901719)) (node (lf 68727732019293) (lf 7748515301152875118618) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1315079681179164676) (lf 6862972507520915324956) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1663171) (lf 738678859104550926) (lf 1663171) (lf 1663171)) (node (lf 14832803997) (lf 108861986488346) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 882796794214907942) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110511187370119) (lf 3244363) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577765) (lf 8855419026968287068190) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 1157532867782803498) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056427) (lf 7748371179367729233934) (lf 2056427) (lf 2056427))) (node (node (lf 46732801187861) (lf 878288799225069596) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 8855337977568157040698) (lf 31339772698647) (lf 31339772698647)) (node (lf 1522266157846528083) (lf 137448081276936) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8121131061) (lf 8560199058696801173524) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073868939) (lf 8043492068447412797464) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685058205) (lf 1157532865501102088) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 909801899304763400) (lf 14564270233) (lf 14564270233)) (node (lf 1720445434923532350) (lf 9224434971037418749978) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 161631296618535) (lf 9150422815860589019164) (lf 161631296618535) (lf 161631296618535)) (node (lf 8412670172896167502018) (lf 141296774578190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070879) (lf 137449960325156) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 7748524317148222898218) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624270987) (lf 3539287) (lf 13624270987) (lf 13624270987)) (node (lf 11879702671) (lf 8855274917277769089064) (lf 11879702671) (lf 11879702671)) (node (lf 1062970472298815684) (lf 1157552660737228868) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307900154029) (lf 8707745986390446866446) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447000599) (lf 7379382255796850196496) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 9298086864632337252424) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 8559955857719852957704) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710125199416) (lf 9224110709665224228886) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1302559) (lf 9371864807339775852568) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 17248206870) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139083) (lf 107761669537806) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105593) (lf 9224137738959569895460) (lf 2105593) (lf 2105593))) (node (node (lf 89464347826477860678565896) (lf 6420223629252828135454) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7896134315035445444742) (lf 1157515274254319638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827025) (lf 11409457194) (lf 1827025) (lf 1827025)) (node (lf 3260711) (lf 1125993373519216682) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 1597573) (lf 3506473) (lf 891820486144081988) (lf 1597573)) (node (lf 128104984289447) (lf 6715389548831227346974) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259987013) (lf 909815645481811990) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105565) (lf 127556503011396) (lf 2105565) (lf 2105565))) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 12819226795) (lf 7896107275837910876200) (lf 12819226795) (lf 12819226795)) (node (lf 43435743043599) (lf 1044943976006484038) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 8560181040999756775438) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1252047979033116695) (lf 6715317483540607893520) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639529) (lf 9372062992111659581512) (lf 8120639529) (lf 8120639529)) (node (lf 119311307415701) (lf 7748308125674411048968) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712016057) (lf 8560054944608236683286) (lf 16712016057) (lf 16712016057))) (node (node (lf 52228882915343) (lf 9371927857734559154200) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 11141390374) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356811) (lf 9530408974) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227907) (lf 882795694703280164) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 8560199086184591867974) (lf 13221666949)) (node (lf 1400875) (lf 8043600158137004769310) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1157540563290570778) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 129756465823826) (lf 15369543845) (lf 15369543845))) (node (node (lf 113811198697607) (lf 3482023) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686383) (lf 8043618180232095678508) (lf 16174686383) (lf 16174686383)) (node (lf 13893165199) (lf 1157554860700041298) (lf 13893165199) (lf 13893165199)) (node (lf 16174932143) (lf 7453160227091591118868) (lf 16174932143) (lf 16174932143))) (node (node (lf 84628054252200188107210772) (lf 7527046280379342618640) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924883483) (lf 9150666042126304673878) (lf 67623924883483) (lf 67623924883483)) (node (lf 119311441649815) (lf 9224110701968642834440) (lf 119311441649815) (lf 119311441649815)) (node (lf 138004481663163) (lf 7748371185964799000602) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270361) (lf 9150296715071022415900) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 17248911468) (lf 1548449) (lf 1548449)) (node (lf 8389369941) (lf 107762206408726) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 9224416962136467374116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666230281) (lf 3227975) (lf 9224434997425697816650) (lf 22541666230281)) (node (lf 1053944578930204810) (lf 9298059819944828796958) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120410416455883) (lf 1157532867514368038) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789159081) (lf 7231799294908138962958) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114910844559503) (lf 3441021) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987297813) (lf 7822320306140008218676) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 81372987424776) (lf 16174948557) (lf 16174948557)) (node (lf 16175145169) (lf 765693308298412052) (lf 16175145169) (lf 16175145169))) (node (node (lf 50031738740763) (lf 5829873772398985314328) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107771) (lf 10805641224) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 882780301540491272) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 8707755000186771390490) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229469349) (lf 9297969746852769595420) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459208065542299652) (lf 882794047180668942) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376087631) (lf 10335715354) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 8560235097389424853030) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187435657) (lf 3457357) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877965025450) (lf 9372026940224896368670) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 12249124504285802504260) (lf 945849391041364010) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15772246187) (lf 747675611254013966) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626117) (lf 900827138461597726) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 8855419042361449857082) (lf 101717107859607) (lf 101717107859607)) (node (lf 119861130453186) (lf 7453124191697502322696) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727329169461) (lf 945837293393559572) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 981886983952621706) (lf 7527046284777389129752) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341807) (lf 1157540562082611208) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 9224317867551502254088) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114816735) (lf 7748380198661611896868) (lf 17114816735) (lf 17114816735))) (node (node (lf 100616656707719) (lf 9371864809538799108124) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 765700457271476244) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 115459861659686) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 7748542331546732412970) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 106661890015364) (lf 3244331) (lf 8707773037675025088580) (lf 106661890015364)) (node (lf 128104984289445) (lf 8043555122140730982430) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 88520753315862) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 111063962566726) (lf 1777825) (lf 1777825))) (node (node (lf 43433863667727) (lf 3539297) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226767) (lf 9371864816135868874792) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300615) (lf 1157562556476244038) (lf 114912858300615) (lf 114912858300615)) (node (lf 130307497500845) (lf 8560199055398266290190) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488007) (lf 8043483056850111528976) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 9298276018015710412876) (lf 12416639129) (lf 12416639129)) (node (lf 990910679573217428) (lf 7231817306008113594376) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69827377979483) (lf 7453367393773962166294) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550798350) (lf 6346391615862070296604) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056831) (lf 13154656324) (lf 1056831) (lf 1056831)) (node (lf 120410684874907) (lf 91269397528596) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 8707755005684329529380) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 8560235114981610897478) (lf 10134560903)) (node (lf 163830319906859) (lf 7600896314765679738910) (lf 163830319906859) (lf 163830319906859)) (node (lf 128107132035209) (lf 1157516374705487908) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 15570206824) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842271574581174410) (lf 3375481) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879653521) (lf 9298077842039919706156) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 1126015366369067090) (lf 7583965263) (lf 7583965263)) (node (lf 139654084772046) (lf 6125057704176870785044) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 101715094462613) (lf 7379508356586416799760) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685107355) (lf 9372026973210245202010) (lf 12685107355) (lf 12685107355)) (node (lf 14430134471) (lf 7231889363602151653384) (lf 14430134471) (lf 14430134471)) (node (lf 9372081034554964132026) (lf 7305676349792728727578) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319065) (lf 6862945485923151052828) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 17249026170) (lf 2105529) (lf 2105529)) (node (lf 8389369885) (lf 129752439291926) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 7453250308979743342630) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740061028098951421956) (lf 3408201) (lf 1062964968565866578) (lf 9740061028098951421956)) (node (lf 11068316686594672508964) (lf 9150503881753393463326) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 129207314800843) (lf 1157536166049300518) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992018976014504) (lf 7231817309306648477710) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7674638256168252850312) (lf 3359103) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622757) (lf 9372026952319524274228) (lf 12416622757) (lf 12416622757)) (node (lf 16174948497) (lf 107761266884616) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 882786898610257940) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120407194837147) (lf 6198817661073102192664) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 1157506477221642248) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 8560181037701221892104) (lf 14564384969) (lf 14564384969)) (node (lf 139105067180221) (lf 8707809043382299934746) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1026915284316102788) (lf 7379535384781250838556) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125907840344261) (lf 909815644944941070) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 107763145932836) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 7305793452179133595690) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379382255801213173892) (lf 3457359) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841409253391) (lf 9150359772062875484200) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 1157562554597195818) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 7453250295785603809294) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954848893111279748) (lf 963880284506996808) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12819292311) (lf 9150666026733141884986) (lf 12819292311) (lf 12819292311)) (node (lf 64327135158293) (lf 639585921662042120) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114521783) (lf 1125981278891311124) (lf 17114521783) (lf 17114521783))) (node (node (lf 51131384569877) (lf 7379508360984463310872) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228243487) (lf 1125988426656464904) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 1062924286635638792) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105473) (lf 7231889378995314442276) (lf 2105473) (lf 2105473))) (node (node (lf 100066833784966) (lf 8855419025868775440412) (lf 100066833784966) (lf 100066833784966)) (node (lf 179226167279687) (lf 909815645347594260) (lf 179226167279687) (lf 179226167279687)) (node (lf 761945) (lf 137450094542886) (lf 761945) (lf 761945)) (node (lf 3195173) (lf 8560235099588448108586) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 4630585349) (lf 3391789) (lf 8707809066472044118084) (lf 4630585349)) (node (lf 128104984289417) (lf 7379481342685233922078) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 1157516374034399258) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925349) (lf 13288505414) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365067) (lf 3342697) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703087) (lf 9371927866530652176424) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 1157552661139882058) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855504637150434525356) (lf 8560235084195285319694) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870386419859607) (lf 7600770206279531741200) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622837) (lf 9372081009808703979598) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 693629117190586376) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 8560199059796312801302) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7010483411371519295630) (lf 6862900449926877265948) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788214909369626001440) (lf 13557309514) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8191345281055680184474) (lf 111060607123476) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3416479) (lf 8560199067492894195748) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 9224416980828165046342) (lf 11208351879)) (node (lf 96218878664843) (lf 8855274911780210950174) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262138234951729288) (lf 1157552658589745188) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361843598065704) (lf 16778215540) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 44531361898505) (lf 3473785) (lf 44531361898505) (lf 44531361898505)) (node (lf 12550856885) (lf 9372080991117006307372) (lf 12550856885) (lf 12550856885)) (node (lf 7583965257) (lf 141302814376040) (lf 7583965257) (lf 7583965257)) (node (lf 139653681889454) (lf 8560027921910960783380) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 6789122479188201341064) (lf 7379535378184181071888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16845889723) (lf 9372063014101892137072) (lf 16845889723) (lf 16845889723)) (node (lf 14430036119) (lf 8707628889501600137224) (lf 14430036119) (lf 14430036119)) (node (lf 68727732084845) (lf 765696606833295386) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 24741763391493) (lf 8043555121041219354652) (lf 24741763391493) (lf 24741763391493)) (node (lf 9445588753034933305504) (lf 1157507577135939598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853149) (lf 91269800181786) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 7453367402570055188518) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92918464454791) (lf 3539273) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577771) (lf 9298086841542593069086) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634058123378647646346) (lf 91270270582822) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846266603) (lf 7231862345302922264590) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148056213) (lf 8043744286519220420662) (lf 12148056213) (lf 12148056213)) (node (lf 5839167571) (lf 127552476479496) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 8707754996888236507156) (lf 1007699) (lf 1007699))) (node (node (lf 102815008776331) (lf 7379409281792660979736) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107357) (lf 1157516372826439688) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 7748542312855034740744) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513899808129212) (lf 1044919783730774042) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 30239724216359) (lf 7896044218846057807900) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 1044923633766301710) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070935) (lf 127554355527716) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 882798993238163498) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454317793767399556) (lf 3424597) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524510351) (lf 7822230227550390878248) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027697860) (lf 1157540566109143108) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057873069) (lf 7305793436785970806798) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 1144052856904466556) (lf 1237015) (lf 1237015)) (node (lf 1499287) (lf 9372062984415078187066) (lf 1499287) (lf 1499287)) (node (lf 64327135043605) (lf 7231790284410349322248) (lf 64327135043605) (lf 64327135043605)) (node (lf 16644751542) (lf 7453223278585886048278) (lf 16644751542) (lf 16644751542))) (node (node (lf 990879889489084564) (lf 7822320290746845429784) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819325103) (lf 10805739540) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 90169483231246) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 8560054952304818077732) (lf 1056881) (lf 1056881))) (node (node (lf 57727112241189) (lf 9372026939125384740892) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 1157552657516003348) (lf 118210990497927) (lf 118210990497927)) (node (lf 106390194915959185433296928) (lf 115460130095146) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162407) (lf 9224416965435002257450) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 10000343173) (lf 3506479) (lf 9224416979728653418564) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 7379508364282998194206) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 1157533966220705818) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 129755928952906) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3285391) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703057) (lf 9372062974519473537064) (lf 7583703057) (lf 7583703057)) (node (lf 14966972619) (lf 1126010968322555978) (lf 14966972619) (lf 14966972619)) (node (lf 17114734827) (lf 1044913186661007374) (lf 17114734827) (lf 17114734827))) (node (node (lf 13745439023113) (lf 6715371526736136437776) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 9372026969911710318676) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 7453223270889304653832) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140443) (lf 1062931983217033238) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8191210140627843072142) (lf 7822131141761518780444) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564833) (lf 17248698450) (lf 1564833) (lf 1564833)) (node (lf 6241869901) (lf 9933062164) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 8707809048879858073636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 8707908148962381332554) (lf 13356032135)) (node (lf 102816082649227) (lf 7600959365160463040542) (lf 102816082649227) (lf 102816082649227)) (node (lf 1486237360290627659) (lf 1157562554194542628) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136904835899561) (lf 8707529813608332689422) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1523894) (lf 8043708253324154880046) (lf 1523894) (lf 1523894)) (node (lf 14027448521) (lf 141303082811500) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279994892218925104) (lf 8560036929110215540756) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1269787) (lf 9371864802941729341456) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 1319041) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973401625) (lf 7453367386077380771848) (lf 5973401625) (lf 5973401625)) (node (lf 68727732019261) (lf 882790197145141274) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1315079681447600132) (lf 7379481341585722294300) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1728707) (lf 1157515273717448718) (lf 1728707) (lf 1728707)) (node (lf 16980353229) (lf 111061009776666) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 9224254833649393369126) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110512261111943) (lf 3260747) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884133) (lf 9150566932148176764958) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458688581) (lf 891806195512819754) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925323) (lf 738668411999256590) (lf 1925323) (lf 1925323))) (node (node (lf 10182981059645284720644) (lf 878304192388087836) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1396149973103861782) (lf 8043699252721969889338) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 120410953392339) (lf 5682236760618164142088) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852433461) (lf 909808496374530068) (lf 7852433461) (lf 7852433461))) (node (node (lf 837756402579759242) (lf 6420223625954293252120) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091061) (lf 891801246032773128) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 9224281838754483224584) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893577273406) (lf 1125984577426194458) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 161631833489447) (lf 9297996768450533867548) (lf 161631833489447) (lf 161631833489447)) (node (lf 7822338331541218279556) (lf 1125988427059118094) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 93469628776486) (lf 14967038159) (lf 14967038159)) (node (lf 3391773) (lf 8560181056392919564330) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904807) (lf 9150422822457658785832) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695823) (lf 141300398456900) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 882783600075374606) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47832447049751) (lf 7600743184681767469072) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639543) (lf 8855401035659521736776) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530389) (lf 8707529810309797806088) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872528070710125068344) (lf 7231871356900223533078) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 17044242358287) (lf 7896134288639582126104) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 10805788698) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139035) (lf 108861181181966) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105585) (lf 7305793448880598712356) (lf 2105585) (lf 2105585))) (node (node (lf 97318121824421) (lf 6715371534432717832222) (lf 97318121824421) (lf 97318121824421)) (node (lf 927851487757353094) (lf 1157516373765963798) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2105567) (lf 137450362978346) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 7453376426261984362564) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p34971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18cc8e98a9aa3ab18ac1dc877f0efa1de41d983af166e18c454f91d3a39a00dc00791d18052473e0118224a39b0ecc1d7821d0446008483c51cb878246e28e4c79f1011471e10a81cea38b467400751c3879a11f28ddd1bb02e947061f791bf879246f641c8842a377183430391b981a614428dbc571192546d614f84bb0d7d46ce1a5874aa36322c48d7c8c5118546ae00e91ab079546b63be877f0c9946ae42087f5037d433e86781dea3531fcc41fc881107d469e3718baa8fa31e7c3e851a580c6003a8d1c7790efa1bca8d0c6e11755467e19c82bea33b18341da83af027200bc09e519b867a0afa8ccc07902cd465e3bf877b0caa1a4a438c00110e2227c3c55195867a057a8c9c77d0ef21bc28c8c00100a61e8c3c0518f8fee1e8e45e87a2a18b1dec3bc87290b224362400c801218a0fba8c6c3b3074200fc01c8290a3170ecc1d0803b006a0a428c4c53122fd461e03c800ea30b1dfc3bd865b0d25460e2db815302f1055e1bc8157033926e63228708869f0d3c1a3834313710d3e4da834f13bd46063ba853d0b8a17da8bfc3bb0805459e2629166a2fb44ec0ba51478bfe1de48a3517b9be209bc6f05179897e003c8a483b9086545de1d085ff033905460a8800ea2eb0c5415d468b8d16186a899d1330bed1d7e2fb875f119e220a8b9c1ad02f145c61ae9145835a16f48a2511d8efa44728b7c315061e0aea8b6c62103a145ae046808b12a145a61508266a2cf0f342194a3f877212fc2ec9159147e1854223855507c91b463bf84cb0da145960f2821aa2c72e3c5c883b6a2c317fc30083b6a2bf0f342dc8474a2bb190430d515b8efe1b428acc5b10b660f928abc447095545562ef853892d72564044896aa2a709bc0ec514b905a0e5a55ec26f03b928fe25f914b0c29285e51f808d0116285a51fca3f01122af28a8c3b907c5449e3af9127072d453e1bf8379057d45360e08224a2971054255514987760fd400751478956197c358514581d205ea8a1c6d51ba945063cf888ea27f1c0489ec799116544ee2fb87df118a221289cc8c5102d44de189830d057544d632f861aa2672214462887491171e7444585f6a26306b42de8178a25f0d3c894512d8bf612aa895c3f5008144a62d5867104a6119c40d8869911a21a2893c82b119f234446747d38fa61efe45f87bea24b2314410512391621bfa3eac8ad0fa9448630f83e284ff09fc124511f866e0bb415f511d8c921c2288dc2a906b6070488ccb8517060eda88bc2a906b607041304c3f8cc611ca61ecc3d187e0eda88ac1af220e18341db51138cca186a888c61d0c3504de0d78136a21f0f3421d4c438cae186a5f1cbe317ca0eda4a7c1ab035e253a620cc4118860eda886c77b0b7e1d62408c7d7113e20423c6c31f0f19442e2ac9106a2130b5c0764be997ce2fa41db5107835e04ea882c4872001065e0d58379032d440e04a90fb108d44061dc83bd1c0543ae1a890eaa1ff198430d50fd812a1fec87dc8ad0f5943e632f83bd0c4e186a87bc2d7057543d61de866708b11e161f688450f0a216c22050f38eca1be2877c66521dd43c61dd852f09cd209e468882690bf0efc42f50ef86760922876c65d0c350fee1dd83faa1b70b6c86d47638ee21d8a875c7730b5e0e5c0ba882d21d323143ef50e78eee1af4872c397114a229c418485f8a0a13923c6c14b0fae1e3442f8444a1c717dc43f88d1110543861dc841707f5437e468887890db234443646738ce6202c44cc8bd1131426684c8442a1bb09bc3fc880d045d436e18f82be8ffb1ff43e0c89f0f8129fe3088607005e003c011847c94fb18441da83b3019929e63bf877d14fe29e43168a7ca1b307543bf877b0ef2181c2ff83b307421974394872b0ac20c7c19d86af0d6211fc13682910146029c2508597077e003c00890d8a17742ec1f6484b9102212a86cd0d518ca435e8528444a1ab433411947878f0e0002869c26f0465434601680aaa19f1fb43fb4b2782fa052a40ac77f0efa2c9a3cac79510294336409879180021e3e3c8878ea197111484c8232a1931e5440050c790020fc4862c7951099430e0bf814b012a1f4c3d5c8bf0f55430630885ff0b1a12ac298803d023542fe01081cea17b1dfc3be864b0c9a10140f983ed03ba42ee42588810ffd42e60119078964f18c43198b2690bb22b442e480f803a1e2640781bb0f121fc23fac7950fe942de12690b5837e42ce3f6880aa15f1dfc3bd90aea0f7000483d81be81d703ac00750b1805e003a857c2590d2942b628986f0a157101c1f650a98c1a181c01280290a211fb645e87eca14f110c852c00110ba428e4568786a1430164067509f803a06ea84ec8610889426e230801d0886423684683c6a133204c430c88110c1425e23084428ff31e143fc81dca12b1e143fc81daa12711141f89091a0ea216a847c4430796423642c8839917a20e2845c01b079542263be87790a5e1bc2843c267039d421616d82bea107092c1175081806a003a83fc1bd20fb000483dc7ed117a1e0283cc02d001d41de23083caa0eb22fc4225073915a203a838d065046541be3c287f903c141b6378906b85ee14e2834c53109cd419e64986d5193941960f09063901a418645f87f8a0bf1dfc3bc82830d61417617a86f2a0b712dc14e86310d7941661d983af03c6087282bc3f30861) (ReplayFast.packedGroup 6 0x1f7c3bd8b3906a216bc0d286070bfe02dc1e083cd069612d40b98b8908c604fc86c843d175e166c90440b78ef21dfc03087970fbe1dec59c83510b5e06948dd40618ef61de43bf8b3906a206943be8b370c22183430383b507661f248918acf00c226242a583090252049c02180d301b2034458f8943008e012454d8b05016e06cc0e08ab30a220a641e083cd069612d489440b7875e0ea416c40618c1a0ed41d780610272480c608406191621de43be877f166e1dbc30883b50766489c594853d00c2250c068922500ca2a6c183870080c31de43be877f166e489c594853d22462b3c45888850fd21dec59c85af034a1dbc11b844907160c1c54d91a300c204240968a670b9e17dc0c880b71691112645887790efe448c567877d166e489c594853d0ede112490186fe889320b40d2877b0ef21dfc59c83510ede22c43be8b370a7a08dc1cb88850c1a0ed41d783a9027a0184224802105b111268ce83b5075e183409e80b50ef21dfc47a8071238a1de43be877f166e14f43bd8b390b5e06943b786110bfe1ecc53385cf06de17dc56084b509620d2c58a8bbb0146112420c84aa8f6704248d14061876a0ebc306813d008646743bc877d0efe2cdc29e88850f661dec59c85af034a23d43b7806b00c22c1425c85f7230202fc2e78b2f010e299c8bb8159001d08de3bf877911ea18341da83af072a0a6c14c829515362acc5609117046e48a409e8061238948a63bc877d0efe2cdc3b79203025a1c0c315914ca447194c5d151238ef21dfc3be8b37224614f459487c9244626245be9227821a468a912c06500ce2a32891c7790efe1df459b83030ef62ce4371876f2245488e18181a50a96035c093505d8efa1de482e48058f9a229c40251f1834e47c2910c8b50f9520be4178396a43f2bcc38b8b2ea43b187c325521b8c42186a90cc77f0ef20ecc1d0808704de0a445605217856e2b3a90ac77f0ef218448a386b4a2cb1dfc3be877907660ebc32586170c42459435852138efe1de41d983a103ca0a44908c6610d5d481e00480030efe1de43be85ff076a0ecc1d783a1007a00e401f819f0446086c5338621240e192c594914901f62c540458bb6a41f069c09580c1241b1f2c45a87b4a4172c7c0748ace9623184430683b3075e088c21c8b10a41315c459752078efe1de430883b507660fe401983f7162a033c58289430092022c5a652058c42192a901c77b0ef21dfc59c877d166e1b843718b1f01ca2b3a412c8d1104944ee0d281430b9644ec0b94bbb8efe1de43088607076a0ecc1d48475089a01f40408449165e03340bc9177162a250c4fb8a670116050c5dd4c8d991a30443bf87790c1a17fc65685390a2e2ca2900c88d0f9d47fe23a8698a3bf18c48ef51fd8efe1de414686b0a3b7043488351b386a205d263ec6e323652c3658691db18e6102c63e51e78c96017c3264a8d8efe1de4546862d23cd2a363bf8779151a2c128a6c3b3075e453249fc62f127d47ee3f38882a3f317dc3e588b5110d1e6e3cd87b68fcf23443f351f78106003a89fd13f114547d601383e4a3e304ac8f08174813f0ed40f88113013e47c2050c3b522fe045405091f1829a45da8f7c77d0ef214dc3785079825a0462586d1db081a41e255bc77f0ef61de45868ab7167147ae0418266a3cf18cc54d4a8d8c5e2a328efc04b16d546a63bd87790efa2cec3bf8b390c22183421d8b090c5a01245b54ab78cde2ada892c77b0ef21dfc59c83b3075209ac55b866f174d2c363bf8779161941e62048c8896231dfc3be86530ef22cdc4c48a9b160a18cc0268b6a961b19ac3388ab296171dfc3be86110c1a10cc3254af985f61bd2564ca8f078d2ac621683e0951f46a40de49e78efe1df4105864c8f3f01ec83c46fd8f3e1eea1a5c34b16160ecc1d4826b0df925f60fa8c52927f011c5b546fd96161de43bd8b130efe477c586434b83662c2c3be877916221dec589877f161a181c1da83b3075e0ea437e862b0c5a18bc57c8a8f23ce24fc8f581a91562099c0e08ac9069647c40bd89e723de0c0c021806b12fa152c06b812b059a44943e451f18efa1de458883030ef62c4c1a5877f161a18bc547862d15f2034c16688210f2e1f248f8804300d625f48f9c54b025547c631583b3075e47be111905f8cc2417a558d1eb0ef21dfc5868b0b0ef62c4c558866d197d47ae3bc877d16221dfc58686fd0c5e2a3c585877b16261b8c8f58ac8a3cf18441da83b300d2034237ec6fd23ce1dfc310877d0c9947b645b87028dfb1de437e8ac916161dec589877f161a47ae0e091dfa3be2ac28f4c6210efe1df4102864c8dfb1de43bd8b130efa2c44181834b0dc606cc3b782c910421e5c45886fca3cf1de43bd8b130efa2c448f2c6d9196d2c2e3bd877f0d321de43be8b1116262c34308860d0c0e0ecc1d48bab0dc22c2c8f28261230a1874311850b174618b457c9089086147963bd91e50efe1a640e49196a3cb1dec3bc877d16222c4c8d38ac8a3c70f1c8d481baa3c31f7c46287c88d3b1e6c45246998d3a185c34c51df8cda2e9a8eec77f0efa1934035864a98771dfc3be8cb71876085432951db96c22d742038b6aa3b31c0c20888b723af229c42951d58ef21bca04ec77f0ef217fc1da83a1096e12e42568a6712862c5404e819ea3a70ee43bf877907660ebc31591d50c5a)) (q (ReplayFast.packedGroup 6 0x1dfc3bc860d0bfe0ed41d783a1027e066c533814102862bcc597882d131204e49018baa846f1de43be877f166e1dec8d08b38816f018407b877b0ef21dfc59c83510b5e1df459b860d076a0ebc05b813f046e010c11c8b1f0ae6262416581388ae7150c0d2830901b213ee09591e102e10b2e3bc877d0efe2cdc11c8b1f0a861dec59c86e1046e02dc040813f06a216bc0d2816911ea1dbc069801f02e2003c07787df00b601743cb8a9b151a22c41838702847308dc05b877f0ef208e4597858f0102018430686070a1603dc3bf877911ea18342ff83b5075e0e84011800f005a00cc0cf853914ce2ca407d89890272480c64642378efe1de405b813f046e0b2c58f42378ef21df43bf8b3707660e841d483af00c203dc88a89890612152c30883b501a2250c3bd8b3906a216bc0d2876f0c1a1b8406c823702e21e5c3f087c911621e64095870310ee012431584fb160a0f0421d42cb8ef21dfc1d983a107520ebc03080f7222a262430883b501a2250c05b8239165e163c04088f50c1a17fc165800f1692011c54d92070a72221459480fb14cd0b2e3bc877f07660e841d483af00c203dc88a89890c220ed40688943016e08e4597858f0b260b2c582804916e21b5c5b342cb8c1a181c1e9850a847302dc040806101ee1dec3bc877f16720d440b488f50efa2cdc3b7860d0bfe0ed41d983af07520e842b082390bd6171c2e585c5162a299c594819f014a127429c8165001e139482e8573222a262458883090c561c0437988b1056e1e5c56788210dc6035c16545738c1a181c00f80230a2108e62b080b7010205a40b2806101ee1dfc3bc860d076a0ebc2b9813916f2262406b82388ae7158405b808102d2058419c813f087a01843bd87790efe2ce41a885af034a23d4308860701a605c43ee87e50f421e7443f88cb0ae6134c43a8885001e0094013847d089122162ff80f707420ed40cf877d0ef2183401c85390de121d605b80810ef61de43bf8b3906a216bc47a877d166e1dbc30686070cd219643a584570dc211bc2858b1e816f018407b877f0ef217fc1da83a10336299c05b8b2f02862e0205bc06101ee1de43bf860d076a0ebc05b8875131204e49018c2a90eb02dc3bc877f074217fc03080f7076a066c533877b16721df459b860701f62ca44428875163e137c2cc86630e5522163bc877f0efa2cdc05b877b167220b458f88758dc230aa416c7790efe0e842ff806101ee0ed40cd8a670ef62ce43be8b370ede181c2a5830901f62ca48d184df0b321c2c40b86e3242d205e1a885af0e8e46c437f47b389be1432224c3a907660984127c77f0ef60d2c11ec699049d02de3bc877f074217fc03080f7076a066c533814115e61de43bf877b16721df459b80b7234e2b3a11ccacf016f0adc8d140618ef61de43bf8b390b5e069403087970fbe0ebc05b876f0efa2cdc4618239047a02dc03087970fbe1dfc3bc88f50c22181c1d983af07520e84135847d08f22acc5d38b7d223209345c6808314fe08dc2248b1f079a2c1211ec0b707660ea41a5823d04d6093e55b8ba6847b02dc030879711861f7c3bd87790efe2ce42d781a50efa2cdc3b783af04730ea43348c7d159e0b6406991b2816f02dc31291970efe1de43bd8b390efa2cdc1a880610f2e230c2d7876f016e19a43a586e1163e31f4567824f0c1a181c1e682d70a2102de12780b7004201843cb88750ef61de43bf8b390b5e23d43be8b370c22183430383b507660ebc1d4823908fa11e41e083cd0c4e2c7c370854309f6034c06c8989027201ac53f91eb039d08e605b834b00421dfc3bc877b167223d41d983a917562df45d3802f0e6e2adc0078baf04ce08f411c872a849f02dc01080610f2e230c3bd87790efe2ce41a885af11ea1df459b876f0c22181c582824f163e1b843a586690a7a11f41a583c318fd14f631383e288c719a4308860707660ea403f808104ce0b2623c8ab70695093e0d980610f2e20843bd87790efe2ce41a8877d166e118c1278acf0dc60c0c16444638efe1de43be8b37151a488a127c46301a602dc01081b300c21e5c46188170ef21dfc0e381c104060854559824f0efe1de447a860d0c0e14441f0853d2399093e3bd87790efe2ce41a88611076a0ecc066894305322e241278b75044e486229ec77b0ef21dfc59c83510b5e1dbc30886070bfe0ea41d0807b00f201f423c86690d2a1d2432b859b0682487a231c1b300c21e5c410877b0ef21dfc59c83510efa2cdc1668acf05ae1df43bc860d0c0e2f84287853305ee1bd2166c6e306060b3205bc0610f2e1f7c3bd87790efe2ce42d781a50efa2cdc05b86e3159e46cc3bf8779046e2c7c30883b3076a03444a188650fbe1dec59c85af0c1a181c1d780d30a7a04f4288898907820f341a584b50f66119a05bc77f0ef201843cb8237163e18441d983b501a2250c46187df0ef62ce41a885af0ede18341d7874b08c6034c09e898901ae2b3c29e80b708760f341a587b3956e2d240e08047153514f63bc877f08922c12231c7790efe1dec59c85af034a46ca11bc7790efe1f7c3bd8b390b5e06948d9877f0ef218341da83af01a6036411b44498ef21dfc30883b3076a03444a1877b16720d442d781a50c1a0ebc0ba8b4901a6012411bc13d131102de8f487790efe18441d983b501a2250c030879710ca) (q (ReplayFast.packedGroup 6 0x5ec4c589f902de00a443b8b788f77152c25d829f035218b402480c108221eec41b885682df1de43bd83b5075e183409e898b0c22181c219851116122c9402480d9169d015e3bd87790efa2cec030804300ae18b43178b091542016c0358069131625140d383090a9612ec060920f0f721eec3db888d106e229c419888f0f9a04a43bd87790bfe0e841da80f7033e29a4069876f0c0e0ea45ba817b031606344fc839702de17da43fd05d043921de3bd8779076a181c1d783a901a605ec16c89f901ae2b4202bc05700b6214c3bc877b14fa25140d4804310ee22343dc80c090ef015c429805b00c21dbc43ac8a90d79214e3bd877900c20ed430883b309761e660668944853b2fdc16c82c715a1016e030877b0ef20a7414f8aa100d2251202bc0430ef61de43be8b3b00c21dbc58484b70a8e015c02d898b025a1e6465b8bf7105a104442a888d11521af482d829f154201944a2482d8ef61de43068607078213dc43a479980ae1de43bd805b131604b43be8b3b1612151c03084b70efe1dbc1d783a90ca6085403282d9128a2b4414f83030d7a192c452861f114e47b427ac77b0ef21df459d860d0c0e0ebc1d482d90a2212be56886e51649016e3bd87790efa2cec3b783091612151c021805701ee069c09480598f9e223445c870080af1dec3bc8b0900860ed42ff83a1033e29a402b898b00b632dc5ec80591815016e3bc877b00ae262c584804300aa1dfc3be8653042a12bc02d801f14fa01ba02dc77b0ef21df459d830900c21dbc3068607075e0ea416c8ad100b61e645fd83c101b621d2257c7790ef6015c4c585ff07420ed40cf8a691612010c61d8bfd00b22efa02dc77b0ef217fc1d083b5033e29a41638be1176601660c684f480af1dec3bc85ff07420ed40cf8a6900aa23dc3bf877d0c1a0ebc09c801f00ae194c1058065128a003c5ba877b0ef218442ff83b30742022c0448b17158612ac041829080af1dec3bc85ff07420ed40cf8a6900aa23dc3088bd91912302c0bf8c29001e020443b40558ef61de43be8b3b00c21dbc1da85ff0742016458484b70c5a151c2578043005e067c5348057196e2f64605818d09ea262c02a805b128a2a8414f8307105913d60d1877b0ef21df459d854700c218b425b876f0c1a181c1848701116622dc45c88b5114e223444388530f9e17dc208812b09ea0f0406988758a222c9202bc77b0ef212bc030877d16760164584862d096e1dfc3b780570ca6251402d829f13161af43bd87790efa2cec184854700c218b43b7913e895f12bc43a4877992e12ac2438b16895f016425748758ef21dec030877d16760164427cb09104718b45d144af8efe1df48b2865280b31dfc30884af08fe0fd402c8823228d016603087790ef601644a284bb053e1df459d876f00be0174550898b0c5e0c1c2a5882da27e1af2411c26d0efe1df4308860d087210cc30f864d03ca20865ca90bd171112be3bc877f095e1f94908918a8fcb1de43bf86b4895f1dec3bc8b17095e01644a2877f076a18342ff83af074204ec0cf898b14d2022c5a680470d6a484c55044af80c212bc3bc877b00b2251414f81a90efa2cec3b783b50bfe0e84021802f00be067c5508a690c5e022c35e80bf0fbf22a43eec88d0f7101661da86110766428202bc77f0efa0ed430883b3019e016402b86528f930a7c25d80bc8f43251449f8aa08f3b137c0b04799896e18b42a391d88f2f145c59540e181c2003a3a5c77f0efa18442ff84ab07ea192a397c0610ef61de4308860d07660ebc11284391542477c5844573849a30da27dc88d0fc90b3620c80728597199c30d42c98476186a0b8c17113ea27840a389aa82e305c451e814315d908f61dd90688473439435f423780c21df43bc8af70c5e2a0a0b8c1450282298a05bc327046102763bf87790d5d01865d583a90c0e0ed43bc877f00c227dc0bd877b16721df459b86e10dc6482a030c77b0ef21dfc59c877d166e18441da83b3075e0ea41d0806101ee027406891151286262405b834b169201240238b0515362eac3718acf047a0ecc1d4914d0382445c3208159a30a09aa05bc7790efa1dfc59b83b307420ea41d7806101ee027488a89890c220ed40688943016e1dec59c8bab0dc22c7c8af8b0500922d2204ec1a50ef61de43bf8b390b5e0d4411b8b1f047205cc3bc877f008608dc58f817113121dec59c85af06a208e43be8b370a960c2416480d7159e034c05b806101ee1dbc308860d0c0e17fc1da83a10fbe1f943cb879d109e232c287851107820b2c1a583cd08f22c1433491a30e920adc3858af30e2e2cbc2cd84df165203ec533809d033e05648e9841085971dec3bc877f167216bc1a88043046e2c7c11c817113121df459b854b06120b24069860d0c0e0b2c06b8acf075e0ea416c85110c4e0b3422d9197174d0b363bc877f0ef62ce42d78351008608dc58f823902e226243be8b370a960c2416480d30c1a181c1d4850f076619a439b8ab71702099c5d786650672164439742cb8fbe1e5c45887790efe08dc58f817113121df459b854b06121dbc37f42c9834a13ea0b8c239016e018407b877b0ef21dfc59c83510b5e06943be8b370ede18443068607076a0ecc1d783a90272480c07280d3159e05c43f087e50f321e7441188cb059a1d2c0d9866904d60b2211cc06101ee) (ReplayFast.packedGroup 6 0x4ac06c80d710ee2c9456883cd0382093a04fc3df07c6188c23c40578ef61de43be8b3b00c2015c4274059964a03644fc405788321de43bd877d167601845d1862f05fe2a82025c77b0ef21df459d806107660ebc02b809f009601640338bd90c5a18bc5848aa108320892033c77f0efa105c90e405980ae42240258bc917ba1dec3bc860d0c0e22945ea405584c247fa025c0570ef21df41da860d075e012c02c842300ce04ec02a810b0211015604f8057009601642118417076a0ebc3bc877b0c220ecc06789450c0e29a40458b1700aa086c8d6849b0c3a11cc42b40558ef61de4534804b00ae18441d983b500b2108c067894501162c5c1f983af0c1a019c09d805502dd019e3bd87790efa2cec4c5854b0612027c02b804b00b2108c20b806701a6018430883b3076a033c4a284bb053e06a4315876f053a03dc09387cf111a21d214ec7790ef618441d983b500ae012c02c8423019e25142ff83a1033e29a40458b1707e6464a033c77b0ef20ed43068607075e0ea416c813d09ea1444568898b00ce2fea02cc09f0ef61de43be8b3b00c20ecc1d78059014218bc43f8aa080cf036c592405980961dec3bc877d1676018402c862f1542027c1d983af044a1de43bd8069128a034c02d885300861df442a8b3a80b3034c04f877b0ef20ecc1d78c3700b2262c0338b6b044a41744be8aa080b31dec3bc877d1676152c02c40678096027c02b877b0ef21dfc1da86110c0e17fc1d983a90742106400f8067025a25140cf8c0b14d205fc0458c29162e452403f808108c6098423a86991965016614e804300b10a7604f877b0ef21df459d8061076a18441d983af019e08943d040598ef61de43be8b3b06122d0c3b780590255012e02584b6814332dc61b877b0ef20ebc1d4829c80971dec3bc8b09013e015c02a877d11ee1dfc1da86110c1a181c1d983af0086033c4a280490096262c550813b044a100432585310c3e142c5928b91175613ac5cf409f8ef61de43be8b3b00c2027c58484491045027e3bf80a10c421df402b864d082e101404f811d0f7606cc0f9877b0ef21df459d83af07422e445d5801700a61ea44148841078e0f2422d86e5049e446c56840a181421dec3bc83b30a8e1df459d8061075e088c550862f1745028604f87790a3a015c3be80a107e6100c084c1090de9100e02a851d02df0bec08d40a180ae14743bc877b00aa23dc29b8402813f01543bd877911ee05bc012851d001e1eec30883b3076a151c067894500ae262c024804716122a843e38205235202841f987e503c6027c40240a18142201607780ed079a453412747c78ef21dec30883b3076a151c0678945035205bc069851d01ee1df459d854b0612049c3e7888d11521eec0238aa100c212ec14f876f075e088c31586bc8a3b1eec3bc877b0c220ecc1da8547019e25140d4816f004a034c02b83e700aa23dc30685ff075e0e8409d819f131629a4024804716122a8428e83f3162e1f940458bb701f22b640f182d70522003c11f82bc8a3b1dec3bc877d1676152c1848b2b01f6173c09387c711a221e428e47bb8a8e015c3bd87790efa2cec1da860d075e201409d898b0a960c243dd4805900a230c20b84489187230c298919291872d745b6877b0ef218343038b67114b142c2758b24900b1dec3bc877d167601841d983af16d618bc55082230a6e2be23ddc0610ef21dec30883b3076a151c067894509760a7c0b780d3241d1e6632d87ba8a8f05bc06981b30ef61de43be8b3b00c2010c2a3805b0f3201a40338aa1131618bc183872f034e152c402812a8f33151c429805b008605bc069877b0ef21df459d8061128a1e643178aa110ab01ac4c583091013152c90747bb8c4a42ba3ccc7790ef625140d4854710a6016c021816f01a606cc3be8b3b00c21dbc35e88a51156229c41b87cd10121cbc550806b13160c248f9472f860e07f22a3c043096f015c1f3877b0ef21df459d80610ede2c2425b862d0a8e103c42a888d115229f44a2829f0d7911263bf877d240905be3bd8779076a18441d9879900ae05bc397841908922eaa397c77b0ef205bc0108061016a01543be8b3b161201c43168215174511263bd87790c1a181c2888b25089213bc416908918ed11265fd8beb09d642245f942ff87660ebc82e822282df1de43bd83b5075e183409e898b0366181c1d4817b16f227e406c80d7164a2b4428883c10ef61de43be8b3b00c20ebc1d08b490f76011c5848aa1079a446c127405791861de43bd861107660ed402b80cf128a1dfc3be816f0e5e187c325877f0ef21dec30883b3076a015c067894502de1cbc461861f0efa24fc326862b00c212ec14f8b3b0ede183490a905f0d7a078c4528ad9114e0bfc22488b722ce2c942a18700927f230c3bc877b0c220ecc1da8057019e2514397861f0efe1df41d788f5843619320b7c16f0ef21dec30883b300ae015447b877f0c1a17fc1d088f5087247a490a82910cc21abc8fb84aa91eb1de43bd877d16760184584862d1746230c313877f0efa192a461c7790ef618441d983b500ae033c4a2877f0efa1834219888516124814586416f8ef21dec30883b3076a015c067894502de009c01288858c221dec3bc86070e5e2c2c30e847d10af4494589416f8ef21dec30883b3076a015c06789450c1a181c1d783a9027a)))) (q (q (ReplayFast.packedGroup 6 0x312c5ff8c1707e205fc8814a7f90ae2f3460f8c0502fe43f40f047af91021eba53ec01f216129a6203884310720f12533cc6118d6101c62e49f983f2077a4fbc01d079527d6018800e91870ea41d090d9068120563be881513e921563bd87790f7520563be88c3102a21524fac8c3160218bc54349e193c246dc61349e18ade15ac61049ab8efa1de40308b330c5e2a5a4c5c77f0ef60184596871115cd26263698cbe92fb11fc452494588ea1a4a4a1d0bb03c124fe65886d5198524ee830883a925b07843c7c0010f1e1ffa461c77f118523de28b88a491a30cf486c463390fe1dfc3be884f0e2229e4577863315b9213e3bf877d0ef6213a461ca91102a2bfa43fc77d0ef20184546887f0c622c1a459c513114b0fc4422c001108a22fc3c14885804642c243fc77d0ef22a3454f4879806a064c05948778e3608ca43ac47f0889215e86381e090ab18b454948538a260fc2427cb35153218cc581482d8e3a1c5c025471b8e361c5402548238ae22bb4402c70d15d51f9665087cf8da632723e6cb810ae22eba3e5c407078d1f1e84c82308f770cec39547b98f6e2464047892c8f6f022c0468a188f5b285c49d47a182fe01de04a800121461eb203ac077000601d23cbc1a501b20c1409546bd80920a64907464185560332116d063045910de1df816709ce178c0cf42ef85de0afc1bc8112886b10d430584368a8f12f48ab451d898a16cc30a44f58eee1af225bc4cd019905ee0d6817a895f08d48b444638556099a224c3b7059e0982201c3510e910f8e011861f15610bfe086830f00b10a7631183e0849f188c1f241798bf217f423c416f8a9e177c25f861482b3195435b413b878612cc23341098bee47ec0c840e1804a45b2050c1a90b5a05d202dc1a5069a05d202cc5530271015e01680c3041a01c2025c3a9075e181c30683b50ef21dec47b804b00ae016c03d80a100b2262c084851101c22c940bd89f901ba2b4416c8021238904263bc877b00960284016805b00f623dc071405980960284016805b00f61dec3bc88f700b20384071c01f001d038602580a1005a016c03d80570ef61de447b8bfb001e008427a405980ae1dec3bc83b50c1a181c1d480588143015c3bd87790efa2cec1da86110c1a181c1d983a901a225140d4810901ee03844c583090a96028445a87cb024e0166069851102f60162070c60d0096042401a87790ef60ed402d807b0efa2cec47b83af027a0384568800f01c62c943728baa82131de43bd861107660ed406889450352015c3be8b3b0ede18341d7813b13160c242a591a90c56028445a88b30f961c0c0848b0900922d7409580d3105904263bc877b076a0ebc306813b1316028445a87cb0c220ecc068894500ae46a43be8b3b0a960c240d4877f02122a8432680470c4221dc09541098ef21dec30883b3076a03444a28057075e183409d898b235210cc02580390efa2cec3b7854b061218ac05088b511661c0c02d807b11ee19040ac8109001d056601c861107660ed4068807b0c0e17fc1d783a90742086c14080a9015a066c24e833908ea056412041098ef61de43be8b3b038a42a425740a18ef21dec30883b3076a03444a280610352012c04387b50f91016e02b805b0142008400f84f517550286303861100ae028423a804b00fa016c016877b0ef223dc00740a187660ea40508267049d02863bd877f07660ea434c82610c4a465a02dc0570ef61de43be8b3b00c2184430683b30752016c1278267014210ec42740a18c561de43bd861107660ed406889450352012c04380610ede0a7202dc61100ae012c303847508fa196402d849d0139016e3bc877b0c220ecc1da80d1128a015c3be877f0c1a10cc4428b090c4a192c58640578096021c3bd877900c21dfc3be876f076a184430383b30752015c31580a100b601e403d807d02f227e40d2810901a225140b7829d8cd246d4454888d0f721f220b7c6110c0e0ecc1d4826708f2093a084c61f085a192a050c77b0ef21df459d83b50c22183430383b3075e0ea40118029004e05ec06882d9027a27e44a28ad11316035c5fd8b4f0dca012459283d31611016e3bd877911ee003c02d87790ef60ed41d7804b006a1834016813b131600dc02b80670c3e1dfc3be91a305b61934325919303e6101428980a10212017c5ff811f16ad0426602811f16c102865f28bed00bf20040ef405b876a0ebc02580350c1a00b409d803700ae019c30f877f0efa17fc1d9864d2326086c29c82d70a0a03ca02bc77b0ef21df459d88f700c21844306805700b60284316862f16122a8421c805f2349028602d80570ef61de447b80a117ee009c007804b0ef61de41da86110c1a0ecc1d7802d006e00d45b58439044604ec5848aa1009a262a050c7790ef6042402d8057009623dc308860d01a60284014853d001e00b421c410980b6012c3bd877911ee04240b780a117ee00a4007802d006a46745b58c0b023e262a0b7c0570212322402d804b0ef61de447b860d0bfe009c282800f194a00d460585390f2d042602d80570ef61de43be8b3b11ee0184308860d0c5a18bc5848aa108720f4c02f800e80b7015c02580870ef61de43be8b3b00c20ed4308860d0c0e0ea403c817913f206945d1862d0c5e2c24550843900d2010c02d806b128a262c25d83090a9602fc3db88a70f9a) (ReplayFast.packedGroup 6 0x79e0f386f29977116c34c4c81840645da0aec15d001d1c6618f872a8d2718943494713991e32042038cba80971c4c38c804a80ab1dfc3bd86110c0e0ecc1d48054a2ef00c40f6516d806e47328b5d1bd07d9459e312861a96d7459c5b581f716ad459e0fa81fb18a545963bf87790caa1ac28afc2d90579456632a86aea2af196422a417782ee45cc1ae80f2a29b16f41ab9172a29316c42cd514780fa003a8a0c02907c144fe01f81f0979315542a683fa978f2f1c5e48614a27716442725129908a0fb2892c4050c9d448e08e8072a24346bc8a5511b88c20f2c88bc44309d2158427250cda19a08c288ac2d7057943f628990f589d2138a875c59109cd43961df9186a1c70d6c15083b6a1771ccc39585b51f712e7e5cf8b9b076d42be263915aa15311846f050a385a62d3a850c001107241da84cc80d0461337e727840919bd15d68718574a11b0b6c0ef508b8812344a83cc85d08852cd600d8b811669304660888629a37005c68d4bf3885a2fca835c5311612100425f906aa0db09b4119506b8802139c20f8c5ca0d31394271851f18b9419683e81baa0b71ccc39483590eb13ee61af87589a53125420d83fe92d7121c4b54cbf8fe241cc1184cad8046116c1ef496b92d60fb2646cb81079531f628184e4966f101459b4c778ac2144c2734c61899615542184c5d8af2160c30a4c4b9f7209bc73c4c3b97020f1a173c20905ce07ba615c0130f1530a63d78812984f00fc5e64c17a11a1102608c795045d302e011841922a12ff6184882a97f7104c1ff4bf7882e0ffa597c1f5165d2fce0118afe97d712f41f04be5802a1e425f0c7eb072d2f762b0844497b309bc0f04bd5a0ca08ba5e6c41708012eee859822e976f0ee430f861a976704b45cac01f00e52e4600e80151a512e0641c800096fb09bc1174b7988160fba5bac40d1a212db610181ca96cf047c00981050f821e2a5aec0130f252d3e19882bc8b87170c1b1817a96931d9c3574b438f2a0c7c11848b1916246bc3a34b3b86fe067a59cc0130f212cce1268b32966f2ac41ff4b3588c213b48454b3383f62cbe00a81ba9657144c594c47f22fd2c963c3800120e61fb458fc231037e0c7c4564b1784da08ba58ac26d0d721aca589c88b11ad2c46313802907c92ac623f844094cf0cf415e49b980f242024b5c441080a116c1f048c58f0622fe83a83ee917b106445ac03300dd22b616082bc914f121c1f8489f8d76226e34e888288930d6c22441a5834a45f2449c08115611af625c86bc813f0ee404f48178ee6205a448c5a3227522368b5896a910306948754797876a299a2a2c5450f2d0b3601182cc8277169409d44038ee6100a41bc77518f920a63be89b88e071dd438147018eea1c020b9c1a502e505d60d281748ec31dc43b0475b8ee21d6a3aec7710eb902ee0d480ba8dff1dd437f47458ee61d12060c1a9018102f60d480bc8d7f1ddc35f412b834e04aa093c1a7024d04960d381248253069c09447478ee61d1a3a4c7730e911aee3bb86ba903b20dc40e47eb911a1faa3c9c8290f251f6e41487da8f8b20a43e247a990521ea23ecc8810fb11f0e44087c28f4f22043d3486f914e21ba433c8a710cd2066453881890f722d443d4851916a2142432c8c510c91f5e44f87d68f7b227c3de488f915a226a444c8bf11251e9645f87a4910f22f444845f7911e17da441c8890bed20ce44385f69063220c2fb439790660e5a3c0c831072d00063c080008f271e4c00047838f0600020c7c1a3031d02fe0d480be8323068c0c845478bb2151a320c1b10c8112de0d884b680b306bc02c453d805214f214ec3b9053912be1aa84ae80af008402b424f8772093a3e4c1a90f912c363bb91b496170ee48fa4b09807a4622583c3b922b12c162aa9166960706b48c141578356055a580c4c522bd2bfe1dc912081a306c406840cb8362032a067c1b1019d0f861dc83e0819b06c40664177835a05da22ac3bd08a9067e0d5819e833706ac0cd43df87720f7a1f2c3b907c9138e1df84e289c30efc2704af98eee416a1eec3b907b910061dd840087fb0eec1fe43ff87760ffa272c3bf09c9139e1df84e688a30ef42284459877a116209ec1af027904e60d7813888a70ef42294457877a115a3acc77b0eb11c263be8708833306ac0cc419d835606723abc77b0ead1d563bd87548ea71dec3a947518ef61d421f1c3b907c50bfe0d782fe95e7020c87a4aef876a318241ac02f20f1200e45a880290570e5c2fb914110690cae1cb832b104e20aa576c82b072d2b761cb883710692b66253803922fd2b460c9919890f301e443c4acf93ce2c2a561d0750fdd2b063bd87790e512ade013800e956701fc19c824895630ef422c815b01652156332885495430fc42b08a9fa12211123c5c78b00012a6e140803703e12a660fb81b8952f1df43bc86f10de618342ff906a952746fc1f64a79803a0f22319c71b0c6618c453c42cb877a0b2a19fc33f0ef61de43954a918dae324a546c40b00bd29fe03d80b2886f1b4c65643b58ef21dfc33086b10512184435785ff095629fc5468083076a0e842c78339057e0bdc21b4a8d94fe1df43bc860d0bfe0ce483682be950f101c1e24a838efa1de437986f105b6144c42b4a7f8ef21dfc33086af0d620a24136847f20be1df437986f105b60bdc2898a7f1786)) (q (ReplayFast.packedGroup 6 0x1de43bd8617067e1cac65087e521122a423f2c8d10d26185c3bf87790d6209b4357847f0c2217fc2558c8523fa2a0c627433f8d26185c46887e516462f448fe833e96471a4c46886110ef2185c3bf86af0bfe021c03384aa8fcb234434987e4964309345924af58c32003a349c6170ef21dfc357847f0d6209b43e786930ef61cac19e87790ef6185c395831f0e5215843bf86b104da1abc23f88d10c0e17fc1d983af07520e8486c859710aa306c62091fd033a2f148618af48f9f1f3c5d54b1d87660ebc1d483a122c6118402a8ba6959f00645674b1b8dae328258cc01d078d2c3e89e883295fb42246494afb803a2bde20283c895e313ac1e44ac184da46d255ac3b3075e00cc8be457380aa15cc65947d382fe052c3e98106950300b48724a3d83ea017a468c61711a246741da48d18c2e23424c4cc29012923463bf877920ba469c358487f9466288c07e895490ef1c3c51e484f8106091a416c08304911c36243878480972eac02583b5105a11fc3bf8779171a1b4c3868bae905b1dfc3bc86af0cba1f3e3698bae8e371df43bc90ac8e1b1974349826d0d61012e386847f190a012c38d87998efa1de4378851307dd1c6e3bf877d0ef2213486486f305b6417462781e104da1ad2386c04b076a319464286110bfe1c342559215013a09b432e83ed194221dc423470d8fca19748fe8c4f00c34314386404b80960184389c3bf21d901860308a968e1b1dec3bc86070bfe2a02025c061009518ce01f84008a7b0eec876423b8efe1de432e823b0d5d0cfe4688c4e84771dfc3bc83b30742129c32e82910d6108de5d38b85049a2e32051c02707c1012e315804b080a015430886070e26323c2058b71004611e41f04067a112419a030c3bb009643b449f404b80ce018438680670e161dfc3bd86070bfe028c2ca804a8147019c3158405109e1dec3bf80a30e362bc2051c77d0ef21bcc84483b500aa0ecc1d783a920ba0adc10e82230042099c0e9404b80962cb2033c0550c5a019c05189890c5a19b402a877d0ef20ecc1d4870d04ce2ad2051c77d0ef20ed41dd80a30cda1c6c386861b15ee08ec55a40a3876a015436b9089194d019e3e7862d080a028c03380551311019e3be877b0e1618ac02a87790c22181c11b8b0f08e6019c0258b31235a1bc211bc45b08c20cfc11b83e0867f1b4c63f423787660ebc8e84067877214f202ac77f0ef645948d28067080a08dc02a8c972182196c19f8ca10f321a5411a91bb0c651e6602a91a5067e328411b8c9700ce1df43bd87790c1a181c3118c75193a1e64649850b09d620b443f862d16421c3c591487f8efe1dec030870f163920b602a91a50c4631d464e8799192613ac303860d0a160cfc2ff8595046e325c033877f0efa2c6c3168b188f33430484483b4867f430432d91a5067e2b0202ac799236601523ccc067105a1e6411b83b3075e417c10e80a3080a21fc57d80548d271dec3bc869295f71c3442a893e953b07dc0ee482d80aa08dc57d479785e6044a349c7290e561584318c31f2195028e202877d0ef6213c318862d153901561da80a30c2e0152051c0a31806469430885ff095619548fe40a3876a08dc033916504da1dfc3bd83b307520e8414886551806465c053869508fe028c22d824b0d261e5c1dc8261104300a4007423780ce10143bf877d0c3a192a033d16504da1dfc3bd83b3075220b4311823700ce0ed432a869504c247a4601847f10412b3e16381bc846f08dc5d1482d846e20b45678afb994a32da567c237105a46948b2826d0c2217fc6448acf15f612ac1468a8318a52bee11b882d159e32dc306861108621df43bd8afb0db22bf2567c47f180520b68b2826d0efe1df43bd86110c1a1874326864b03e620b45678433042a195460191970d2a11fc22d824b188e251461790bd1861311e5678c73217a311a4a2c01d23c520b63be877f0c3a19348b28945105a078c8ea4945a34a1dfc3bd86110c0e196c658861d128932c611b8cb7046e0ed4652d089194908de8d291650efa1de431590c1076a196c3cc833f158246dc66186f320b208dc65851bb8f320ecc1d7905f0439330e86091b70cb6469419f8ac10f3218ac8b2877d0ef2330c3799059046d46de860865b234a45943bf877b0c22181c11a86990d2a188c23a433f876a422430385ff0b2a0cfc2cb50c18caa43041df861b00ab188c02a51b588fe432a8d9d05d105946c623f8856a35b181c2ff84df0b29430682e882d152d3046864889698071dfc3bc915895eb300c17990c0952b0b6c16082ba95031cac394833d0b2d26ae32a861a8d27304422042378d2608da416d1650efe1de41d983a10522195425386ae846f08dc41689aa8d271dfc3be877b0d2620b43878af115ea18bc54046938ef6262c349862f152a1c4453d46938efa1dec598871115d101568d2877f0ef6184430384750d2601528d4c65b22cd46968b28659234a0ed482e91a78efe1de41d983a10522128435751a58cb246728d0c17f012946763bf877909361aba43bd07310ed462e0fb81dea31300cc20051858066038a652c6d5194932c636a9089196124fe844893e901f203c1185181a13e1fcc8c087f0a30721842214cbb849632ea84ed09d102546064309073088a20b4118453d8c22181c1d983af0a7a473c04f517d807e086a8bbc78f03bd) (q (ReplayFast.packedGroup 6 0x139421585d707651f1608383f10f8a213248ec54d11eb177c1d048d18eca1bc2461c58d08ad208e2308440902b0de42ee815b03351f3e18884370e111f3629984e28f570c6c88e47998b5e46bc87491390e9205cc193825086070c0c37186fe8eff02c405685e302220dfc03c819a8efb199c124824506aa0aac135477b88de455a3bcc2b301a11dbe0fc86371822077a3a5c54f0aba046238dd1e1024d055e2f181568abf157c384461592c229dc06c89ac8c2304d4215806e8c1b163427243858d82181c1c286ae8c0f1b0435945ff8b7a13922b9c5b30b72139228ec0f501de0c5488344738d821a5a224c7ab0f7e02545958106886f195c888404b8096438a1fcc04b20d50ede0259068876b012c62e43b3809614720b7c04b02dd0ebe02584488753012c51f43a1809618521a5c04b076d095e12b8244867f2e041e4404b80961f3c33183bd067e186a14bc45b08fe115211bc85514c107a6565897101b2271a067c14313bd027600e8069951e0f22033c5d506e61d7a02ac9e5149a050456f404b8096015419f853c80c7263c50781451411018626f859680ab015449f804a80ab012c84486d7086d012e19f804b174601a40318061019e0ed4033833f0efe1df430385ff0c9a192c0f481f3080a230c2cd809d04da1e6402a41e5864e08ca02ac0550ef6322c5778c8f183e0c9c2b88aeb0466262c409866b230502763bf8779013a11fc35a409d813a033c030806900c607a419f877f0efa192c20283b5118619340f98c8f07da2134864908503bd027603380cf00c201a403181e9067e1dfc3be864b080a027430385ff0b36079442383b511861dec3bc8237064e208a11bc3ed183d0796033806100d2018c0f4885d0f9a111204ec3b515de31bc60d83ed0ae22a7a034c0cf03aa0ed43bf87790c2217fc1d983a109560a4435a4063876a0ea41d9805504c6033c0ea833f0096019c3bf877d0c22181c1d7808700c60794326864b00d2086c021842d08e62c7411b8aa3124e2aac14b84bb09ea1f7c05f406380c2033c19f804b00ce09b4031809d1506322204ec1d5067e01543bf877d07660ebc326864b217a07cc10d8c8b15de30c4647842d049a46046234063952e0cfc0258ba300c2033c0ea83b5013a0cfc3bf877d0c0e17fc1d983af0c9a192c10d806321ca230c2cd83b507520ecc02a8263019e0754033833f0efe1df43bd876f0c22181c1d7864d0c9601a410d91dd085a11cc58e8237124e259c554834b154a2ab45578aab035212c414f854b0612171c2d0836b068e20aa030c0cf0cba0182034c33f0efe1df41d983af0c9a192c034821a83d301e404e833f0efe1df4308860d0c9a192c10a8433077220820f2c33f00962e8a067d05d1711027619f877f0efa0ecc1d783a90742033c0f4809d076a012c6208c6b006e0794326409d83d2033c1d983af07520e8401f8c4123260fe404e41e9867e1dfc3be81e90c9615cc19f877f0efa07a432584050c9a07cc06788d115dd07a6067833f03d20ed40258c6a8ae70fdc8c9409d8cc202720f4c1d523260fe41d9803900160cfc3bf87790742186c35a86610521079e20283ec819f089c1d983a900aa099c001833f11ea07a401f80cf039e07960f29214819f0cfc0f4803f0096033c3bf877d0ef215cc0f3864c83d31c6c3a588f5019e0cfc3bf877d102a012c0f491e70ae5205611383b307420a443bf8779007a00cc55a81e90d6a0fe489588148e97089c47a83b307420a44001833f0efe1de41d781cf0e96089c47a83b307420a4490a48f5819e002c0018009067e1dfc3be8779006e00e401a802d009607a40e781d303e645b438d864b080a1bcc16b82db123907a619f877f0efa0ecc1d788f50ae5033e0f4802d00720cfc3bf877d0016002400180cf039e45b43258405006a00dc0f981d30ef21bcc37882d705b6144c48ec91d00be30145b08b6717d924761d983af07520e845ff8b5716ce2f8a468c71b00be0b6c8d141e9867e000c06781cf044e1dfc3bc83b3075e07a401f918d0e9700cc111874b0d69033e113833f0efe1df406788d103d22efc01f918d00662ad46178b530c9a09bc61b81f914d5234619f877f0efa0ecc1d78037007200b4025821b0c9a30da067c33f0efe1df43bd83b3075e033c01b8039005a012c10d864d16d629c48f28a6e819f089c19f877f0efa18442ff83b3074207a401f803d231a00cc55a819f019e19345b589fb123a29ac0448bc3169a1f96597823b802a41f20f4c2270efa1de41d983a1242a0a440f486f280cf0cfc033823b0096325c4f38b6523d230cc00a877f0efa19340f9805519320ed4632824d20c90b2641f83c884771f9416489e1051208ec46847e593c209b4627833f0efe1df43f249e1989e0cfc3bf877d0ef2019c642804b192e193432581f3080a1ad423f83ed109a43240ef82db0de51f96642804b192e193432581f3080a1e660ee87ff10961e62164c7e505920ecc1d08291242a234658d8afc8fcb313c3bd877921b20cf432e872a85930ed484487e505912156575814113e51f968f783b48593181c42a85ff0b2a32841da83bb17a2015464c833f0efe1dec1d0819f18121f9419c8c2113c205fc52e8a610cda0b2450747e58c0e21542ff859519421dec3bc8693184227840bf8a6314c21c4451a469380fe059a19fc69311a2) (ReplayFast.packedGroup 6 0x327c3698c9a83b7183c30086130c122f1c2768bd2836b0eb41d8822500620872078c38907161c6c0ba40dd86a21d1a06dc98f00220eb40d881ab035a0e9c1d8839f171e0cfc06d8915133223f450180dd01ae01a450f81c5223103760d881ab01b6245419f88fd131e2e3c00883ad074e0ec41cf8b77004a44640d681af0f2600044208ac681b70cfc4c78b8f00220eb40d881ad074e0ec41cf80f101ba1ecc48582c911fa2d1c01080db00010376078833f036206b40ed890b126e037406b81b51261076e078833f131e2e3c00883ad074e0ec41cf893d11fa08d45c381db13960b2416d8b4703b200843fb80db81b6446211ac33f11fa03c44c78b8f00220eb40d883a707620e7c0d78235168e25fc03a911900d226fc0f189ca846b07540788c11067d03c619f898f171e2ddc00f8b4705921ecc07888fd073e0ec41d683a7004a446400f8b47002206b40d78be50f261fcc4208a8481e32ddc00f8b47059203740d88931126e03c40dac2b7125d03c600f8b470592076c4c78b8f004a000c00881ad035e0b0407884e9036a2aa41e441b5873e0ec41d683a7223206c40f981ed036a249411a826081b720e43f683c901b606f247ec1b1035e07cc0238075168d0cfe0d781ad067e252a3d9c005035606b418f814102be2dfa19fc1db01ba06bc17a897281bb076c00182db01ba07cc0f740dd800606bc0d582db02262dec47e81db131e2e3c008833f040600940e28b4716ee047c029896f0f4a0374565433f800606bc0d582db02262dec4c78b8f00220eb41d383b1073e446419f8b47003e2ddc0348957138a03fc4bc87b312ee037483f406981b2035c034433f931e2e3c1cf83b1075a0e9c88c8011008600ac19f823b03790cfe00881af035a0b0407884e9067d23f60d581af140603e44b141db931e2e3c0018011075a06c40d583a707620e7c0d78b8703b601d45a388fd16ee009488c81f51242280c4b1893d183e076416d80f902262dea60fc1ad035e1ffc3fb883f158f1fb4542c3c9037a13a416080f0927b000c00281b10356307a47ec1af131e2e3c307860901a624f447e47b38c1e18243d949c5835e06ac4ab8005035a05844bd814316fd24f60ed81b1035e01d45a38b87131e034c4e280030c1e06ac30480d9023e2dec08a8513127a011c542805f0a1a14c45c9493d8c1e06c4304851112792716069898f171e000c30781ab0c1206bc16d811316f6047c47ec511175213dc4bb41db970e0eb41d389c516ee076c16d82bb038a0b620edc1f3000600140d881ab035e2b1c47e895703b6307e136808901522dca0edc98f171e00441d683a707620e7c60f8b47004244640ed87ff0fee20fc3f683c901ba06f260fc053231e0762563c1f3131e2e3c00180110c1e0eb40d583a70c120ec41cf81af01b2035c0349119004207145a38ac7023e142c5bd81150a2614c402f8b92938b0eb41d88025003e086a164c043131e2e3c00883ad036206b41d881af1216252c02389b1137e09b44e582db03c6086c5c38025038a07645bb89c50ffe036c16449cb835e06b44a581ab1332000c08989cb01f22dea4dfc1ad035626640d8890b000600140548c2f137d263e0118b47073e0ec41d683a7005244644c781f303ea307c5c3498f80462d1c0138b771842047c4c74c2f81122dca4c7c003035e06ac5bd811305b600448bb898e9843008c5a380112321307e0018c1b85ea07ba608c003023e263a604c40d080e2d7a602c3310e550386189830b03dd02c616b80e080c316c42eb8060815f02bc00480b09807057c2db817a97ff108c01983fe97db01b403984cd0c812f4615d826986a60afa132c265074a09a25e2c48711492f0e1d583a3061607440e5862504cd2efe039806d0a9e13341d04baf8016003415782a301592eae14f84bb09e92e9e184854b0252483405f4ba381120dbc0c84b8d87760ef425f84aa97130c3415181e304452e1618486fe8bcf179c0cf4b71805e046a0cbcb85057e065c1bc819d0a5a2dc25c2c37f13c206745b8c5dd09cd2db62aa854d0801097e37c86f30a4a1c2212ec25f04ba0d2a5b5c65f094211525b2c003038a07b25b0c245001207b25abc62122252d4e12c847c969b199c1be837510592cc63578b2d8d6e2cae153915a9647199c23d8af3163b0ffc8bf89fb8bae27ea58dc26d04892bf6330824495df199c427824506ee0a8c1a545c18b8205ea565c83b07912ad62de817a955f074c18981ce8423008410881d08fb71f6c4314aad807e0ffa555c037051a07c2554c7a900a12a962dc83a09547073c1ad81d0952f14dc08c4a91807e45fa23dc08308a911de23d860508ed2a3e0108b6c95071bcc37c85510e111ea63d4884094ef10241e3404f8112013a538c11f00a524fe49f863694d717642ef84e6947f16342734a0f84920d541224a09810601fc271914909cd27ee2a783b293cf0c44384441588da10541d049e584920aa412249e186fe04442f1819e909f199c42742a985520d541a549c789ee0f22140c037050126b61f984aa92ff06c40d7803112fd263e5c3898f16f525fe010897e931f06ac0d78796931706ac0d6833902bd25fe101806c92e300940d681af22110a0614080a892cf009c077495b835a06bc0774901836206ac0d7897f1202022c4ad493f90962252493c01f0c461414585915109c6))))) (q (q (q (ReplayFast.packedGroup 6 0x184c1d8864722b51d7602484b901811d160d587770eea29746498a5e8e83198c30d451b835a0e9c304851b0eb227ca39fc0430871146e0d581ad13460da40d8890f19321cd41a3851b13e20c242a5873f0e5a1d043158745052a0a7c4e086a513dd1d162a583090ee6068456e88bb0db21c0a3a0c3090a961cfc3b981ad0362243c0d086130762456c4f7829f15ba22ec38088cd035a0ec4309915b13de1cd405c81ab0c1218b44f187410e8a1d2437085ab13d601541e68c3f0e611d0646688bb01721d0436c87468e83152c3a08b848e7f1dcc0d681b1121e02e40d581a10e7e18ac38088af1176233c56e8295053e27044f786a50eba05c239fc0b919821dcc0d681b1121e183c0d581a10c2618241d8915b197227bc14f862d0cd62b744f1805511b222ec3ae8c6b02e227ac1e6850b0e770afc37784e68a371cd464c860f075a146c3968709017233040d681b1121e06ac39d89ef0cd619b402a89b70e7e2dbc024804713c619244d9473f8c26182439f842d08f91cfe0d883a7076206bc03a821504d51cee0d681b1121e06bc6498643136615a603a804716dd159632e87308a3706ac0d689a3193202e40d786eb0dd2273416fc11701f21d9460940b9835606b41d38609035e1c2c3ab880505be1bac3748117017215a464c851b028221544f685651399146e0d581af022e18241d3870b0eae29845138a5b01fa146a2b4c1ab035e045c30483a70e161d5c51a8aeb15ca2b4c2b2c0ff0a37303439b8c0e81731c2c30483a70eae06ac0d081af0aca15bc2b48321071e033c3b980b902861cf443f8a330a7e20cc43d851a81731dcc0d581af022e06c40d081ad132e24244e489d701f20bf41b6853f0a36303443e90df0e7e1f445768831017204a2190c1ab035a1cea16fc8050c120e9c3858757035606b416f83210e77051c0a2871713510c860d881ad12920c8439d873d0286242425d84b113b61a8c4e9473b871e152c1848609074e1c2c3ab80cf0ee615a42b281b1034206b430983b1161e222c31588b922b61bfc39d882b104a050c484829f13b520960d881ab12260a7c51b43218c120e9c3858757019e0e3c4128320929306ac0d68a3902862772067c1ab035a033a412c1b1035a1cf40a1836f121226f425d86a513b51cf60d881ab122612ec2588a370d4628ba1c7c1ab035a06bc4a4814312a90c861c6838b071e15a42b281ab034206b430983b10a962c3c445862b117222a48ad86ff0e6e1aec51b814313b50b7e3858609074e1d5c0d881ab0342184c1d881af05be456c45b8321146a24e4575897515d22b9c3b983510612152c14f84bb0e7a1bf456e81850f910c860d881ab03420c841928c990282297c5308919104a297245bc1b1034206b40d789d913e627c4487894d13de0c8419288258ee60c242a5829f09762b7439ec8bb11561bfc39b86ba85bf1c2c4028609074e1d5c0d581ad0c56325c19083250e7a0b7c2e7c9f10282297a16fcc99036206840d687750612152c38088af116e22ec412869d15ba32745878ca10282174c2e78183121e27a44f682df052a1ab437789ba994306c40d5891917560a5452e86a5143132760d881ab193a050448c8bab096229743518a54993b06c40d6890f175612c44f786a313d11cf630483a70e161d5c0d581ad193627cc39c873d1979326e0a085af14c132660d581ad035e25740a0894c961f1dd4184854b161e1c0264bc1b1035606840d681af146a24e457589d912ea2ba43b985af0612152c38088b711721a745d58ae70d462b842e984b11115324e30983b10c8a456a402c1ab035a20140b84c8f817e1e6c3c048058c120e9c385875719162aac4024be181f20bf45f08190991706ac0d6871d0e2208da555c1ab035a1c3c067c0cf14750ae617a82bb05ea19743b282b90de643cc18b8c8b19121ca419b8aab0bae0c5c2a881ef03d6000c005803f007609ec30d85390696137c384895b0c420b62645c65d0eca0bd48798c89066e0ae437985510e122aac0f781eb001609ec21b834b0c123ee2555c2f50eca1bcc87985510e121974644833705722aac31f8829040e186c357834b22c20ef41dd86130955322617a82be85730cc4602835f057132166428eb909da3e1a642c4eb09de3aca63fc32f057931d62eb853898e70c540728559027931be00e846698d7150c37086fe829f053c632c5b722e5044608885e3033511ee333847a98bb0c5c3844c5385560342627c46f08ad311e33082890491310620084bf22fd30de85a8230986705fc0804c3185420982610c6570e65307e8df83ea931326241194c1188ae12f422c4bc78eaa0d64565c2d305792b1e01183de955316cc23c4a8591121fba53bc4192311287e00b8a769397218c22242858672445213bc28504ee0d2a4e2c2bd137f0c2c15f498f8cc6416a48ec4bd0ae6139c48e84e492f313f457f49778cbe11624b9c33712df0bc415f49638ef6176422b4957807202aa4a5c7650d5d251636a8ba8927b1b5c5d64937875a06c41d881af080a101c2068b93168e2ab4019807500de008410e492f8066007c0374797835606bc01d8796924b184c3048bb70c36187423e490b836206ac86847b38da62eb238dc60f0362184c0d7806d00ea008c218449d836206ac01c849d015507a639b82c703d10cfe20481f512890b2629784e2846b) (ReplayFast.packedGroup 6 0x70c44588b90dfe1d6436c80ce84c71bf406041c3865203744a481ab035a011447280b9074e18241d885670b8e28bc3518a3706da1aa4356851b0eae330464f8cb9019e19b4416862f00c6186c50081c304c515a60d583f3093628ac3168c948a370e9c304851a86db01140d583290b8e28bc351836c8a371d64398436d8c5601140d58a3706520e3c06e89490a960c240d689970b4606c448980b90ba22eac06788a106a246bc45784030dc21b8c335866d14622874516836d00c5037608481ab008a0ca40d6851b0ad203742e285c914661ba40b84109835601141d386090ee604222b4c1ab008a0ca41c7860f075a1524515870905be20940d58a370a3606c4489862b0c92280402380c10fba22a427a42df8c260ec416f451b835606c44898613076212ec25c8a3714560b7e321915a81bb0ca40d581ad008a265c2d181b112260e3c0d086130762222c2fb88cb100e1bf406e8a3722b6324c3218a0114560a6c3ae40dd865206ac0d68045132e168c0d88913071e02e430783ad074e184c304829f01ba1d6438480cf0c56100c335866d145a018c16f8a310eba470c515436d874e184c30483b104d611f431081c1079a193a16fc1ab0362244c1d383b10dce287413581b303822804023830503f903760d581ad132e0e9c30480dd02131d6451d4045836206b41948143121204244ed84bb053e06ac02281710ee20db42e5838f0172183c1d681a1074e18243b088d511ae1a7427a862b04e61d5c06785a11116152c384894884e719743994109835606b402281710ee20db40d88329028624242e5838f0172184c1d881af22b618ac2e88761019e1cb446988d711b21684660913d0212252464986430ad226ba084c1b1035a24240d083090a961c0c445874309622b744e982950d4e26f2022c1b1035a0ca40a18909017206ac02289db0d4a1a8c4de80af01121d945ef404586da06b41948143071e02e40d581af021201144a486eb0dd20b7c4e44045836206b40a18909137a022425d829f0eee172c1c781a10a96200c44588310bee207c45487e70dfa09cc27a8ba3017e18bc07c81df008a1e3a084c36d065206c40d68143121212ec3bb85cb071e068435689d30116200c28d89490dd61ba44e489d701f214fc084451b8a96146a401c1ad074e18242d0875913bd146e0d881ad121212ec14f87770c1e0684309888b106217dc454886d0dfa13d424680bf0c5618b41f380430872273a1b6c1b1035a0ca40a18909071e02e40d5838d06e606140c0836f06da05c44de89c90d4a1bac4ed894909762e9c02380450f2226bc3ff81e303b21d9462c4329835606b41948a35105e2b9c28d837306de05c43528aba8a3706b419489d9035628d44178ae70ba221541a885af035e25d428d8ae90a960c2440181b1127202e40d088b102e217543b088d711b2222c56e84b1052a22ee57086a7157522c60d88939035628d40d086a50d462aec57082950ba612c441548af91621c0a417c1af065225d428d8ae9100606b44ec81b1127206ac51a81a1074e182445d87c9853e0c241a8882f0312061c1cb87dd0f9120be1a885af09760a7c2a58309105617dc0c286fd0f91146e4018329035e25d40d689d9036224e40d58a350172183c0d083a70c12146c18282fd14f62b4c64986eb15ce05c425d87590f56215456d85af0a92019a401c329035628d40d683a70c121dcc45d451b865227c44dd851b035e25d40d689d9036224e40d58a350172183c1d681a1074e18241d88397229620bc43f91af10062b6c4578a7b008e1d6438488550c56190c2d7840303fa2b9c0d9866d04d62a9a457c32913e226ec28d88ae93e306ac51a81ad06e60db40b886eb15a526ee0d6832913b206ac51a83a70c120d4445dc75910a922be0d78975036224e430781a1072e21fc3d58ada90ff1f743ae451b836224e414d829f14f6324c5734329817206c40d581a1035a326428d8141068a246419485eb0be614fc2a4854b14b6290c52f87450dd205c440b887d15ba0a6c14f8a05100a297243ec60f03560c143d58a04902f23643b04745835606b41b2836b144e1bac0b843298356146c0a081b112320d1464c80b9075a06840d683a706522814023829b060a1d140b8881714ba1ddc25d887b06ca289c3758a5f0c5e483c06080d301ae1ed451088030e5e06cc16c487b860a0a6c0238397104f1f740604817836206ac48c81a10d461a9452a80af143212c43db83671682323a3a2cc99060a06c40d5814112320a6c023834503421dc41b58add072e23643ee80c10bda1d82194c1ab0a3605040d88919193202e40d081ad074e18243a2832907160bf41848a2714be324c52e84bb0dd605c43768a5b0b9a1d8446b888b0eb2326a194c51b028206ac05c81ad06520d941b58a2702e2174453081ab0dd6297c36c88168ba30e9c30487588653146c0a08745036206ac48c80b9034206b41d3860906520a5414f8a1914ba1a8440286a70d4a290c52a81710e6612e42e887570ec2326c58943298a3605043a281b1035624641a28c990c1e06841cb87dd0eba290c19487ab14bd0ca628d8141035632640d8891903421d141a283970fba1d74521880514ba2bb44138add119a0e9c30487590a360d140a080b9035606b41d383b11936298420187470dc619b451080630382098c1138328900b)) (q (ReplayFast.packedGroup 6 0x24641a280450cd217a435d86ff00b608dc3a480dd0d461a943db8a5480b706ac05c80a102820d1464c80450cd206b4343868500c62934129805b08ce31bc03440d9834202841a2914b01e206c40d580b90282036448c40f1836206ac05c80a1028224641a280450cd206b425a84bb00aa1bfc3428689046e1e6403140d98f021e6c05e40a1975206bc4ba88e9008a183c1d3860901e22bac3aa80a105fa0c2433687cf0b9d028602283a70c1203c457587550cae06bc4ba88e90c1e028406980d915c61444311861a814306c449c80a1154e0a640b581af12ea02e40d081270be617bc2a5805b0b9e13ec4f88396824f01141d3860901e22bac3aa8657036224e40508aa7053206bc4ba88e90172183c0d581ad0c261af456d81270be216b42d4920f00aa2b8c0218047079a29ec8ae843a824f06c449c81af12ea028455386bd15b60a640b581ab146a02e430781a100b647c43f084fb008e488453d81270f5606042e78775072d03c60d8893901422a9c14c81af12ea06ac51a80b90b5e06242e7854b061205d40698881030203c20bac1890b9e1b8457186e3158a06bc4ba8175036224e40508aa7053205ac02286690c1e0eb41d3860905b214440d983cd04a62b6c43f881a831306c449c80a1154e0a641a88ae70ee605ac0d789750172183c1d681a10e1227c4414864314f62b6c182887f072d05d60d8893901422a9c14c835115ce06bc4ba860f075a2b7c0ba85cf0e1220a432188fd14f505d60d88939096a0284553829902d606bc4ba81ab146a02e430783ad074e182437186e10a960c245628ae302ea034c16c851103660f0489741758b5e1dcc4408189034902860b581b1127206bc4ba81ab146a02e4022860f075a0e9c1a482370ee616bc050839505360a7c53d8ae710521a242e78adf0dc6152c25a8ac503820b640698175034a1f840c19221024d02861a48237036224e40d58a35008a0d44573868915be12d4050879b017a022404588ba814306c449c8045069208dc1a88ae70d122b7c33b868302d606bc4ba860f0c121f8c05080d301b22b8c139850e86a316bc3b9816b036224e40d78975035628d405c80450cd2183c1d681a1035a1f2425d85cf0e1227c43158b0d115222ac34e87dd15ba1b9c17e8a7b0cda1eac3758adb02e215242ea8882869305ac0d78975008a0e9c30486870cf61a443aa8ae715be16b41a487e302ea034c06c8ae30c12183c287873b0e650d260d8893909760a7c02286690d3a1aea0b5c0b9008a0e441c9834d069205ac1a88aa7158a2bac3438ae70e2e06c449c84bb035e25d402286690c1e030490787dd0a9622a42e786bf0c56317238bcaa7008a19ec56281b1127206bc4ba88e9075a0ec40218047009229ec56d81c122ba089211cc29f097608e2381c4bb11362c3237fc1ab035a27bc0a08a5c8dcf011c06045cf8172173c5744237817206ac0d682368d17096412145cf835606b42e7466d817206ac0d68ad31446050c4e4466b8cae1a2a324c1b1035629544a08089157d18be32a86c10d61174688887088acb195488844f5894225da1b6c29f0d750ca614f84bb113d0c0e2a58bfc84e70efc30d41c38eca09ca084d0a50881037606e87170e22298a06ec8771469011602280b9835606b40b18b7e808b183c1d681b1035606840d683a70c1206bc05c8329008a051c0a28947120a03744d28777053e12ec08481c302e209cc1b587570ec226a446a88cf0b421a7441884f50a9618ac38489a6838704240d68329008a051c0d881ab028a241406e89a509761ddc0d083a70c120db41818bab1152070c4454303865201140a3814506da04240d681b10356241406e89a509760a7c3bb81af128e02e430783ad03420e9c30483b10c561d943ab8cc1135216841a3866d1066222c031913d0e12269c184862f06060e5c4c6899306ca07044ca82f50439070e2d081c28a3706843af436d835a06ac0d789470a7e152c4d086e9134d04260d68329008a05140a381ab074e1824084834703871d644d44109808a0ca40a38145035606b42e481710b8e2674356899106ce06bc4a385c513421ba44d383090362241406e89a509760a7c3bb860f0342184c87383970c5618b43ee899907e610e402180c081bb0ca40228145028e06ac0d680dd0b92171c0b886a3133903761948045028e051408480dd035606b430983b122b617444d483470b421dcc31581b1120a06bc4a380b90342222c2fb88331196201c3e888510e8e070c4cc804908220f041b689a7192601d42b28b6e86db06ac0d781ad128e183c30483090dc204ac8dc899e838704240d581ad0c260ec48ad85d1135218ac0d88905035e251c1d683a705be20144d3898d06121b8c023829b0e5e264c09581b301a60b62084c1ab035e06b44a385490a96266416f89a681bb01140d58329028e05140d685d113520d1c3b981b1120a06bc4a380b9034217b425884b9133a266435186a705be05c44c889a706d60a541849126808b0ca405c81b1035606840d683a70c120e3c02289971226042406e89490612070c2f684bb096228dc51786a30d4e1d640b88a15019e0dc414a8351224d070e194838f01ba25242a581a1035606b402289970b4604240e181710b92222c46b80b90eb5070e194838f01ba25242a58309021206ac0d68045132e168c0d083a70c12) (q (ReplayFast.packedGroup 6 0xe3c02d80450cd217b42b385c70b8a28bc51980d90d4628dc0d581b11226183c309856906da22a4455887f04c61cfc51540d9835617b4334862b01b21afc3608a3681b318ac1c783090a96228c89e870080b7015405c80450cd2183c1d681b1035606bc02d8143028a244c4aa8a3901b21eac3848829145618ac51b8825024d036602a80b900b6050c0d58145140202e402a805b028a06bc0d5814312aa06c44898047053628e402286690c1e0eb438480d9018206ac0d88913075a183c38480d90c5606bc4aa804705360c1430487b50fba488442888a90a8a1afc5188a370c8628ac2a48411239604aa06cc4bb097228dc3218a2a80b7015405c80450cd2183c1d681b1035a0364384805b01ba0e3c4848125028212ec25c89db0c86273a0a0c1b1035a24244d780470536050405f4125836206b448489af008e0a6c18281ab132e0eb430787090c5619a40d083a702fe061436089db0eee2c3411c88a9115648048e4812503fa034c0d982c305b2270a0a0c1b1035a24244d7804705360c140d589970b960eb430787090c56068430481af0f6a1f7437e922110a222a435f89db0c8601d44e78b3d0a9210442fb812b07821674069851113a903761d6860f00aa1c2431580b9008a06ac0d68147131a037436089a481bb06ac0d781ad017201540a3894703622414023829b008a19a425d80dd1619016e05c805501b20eb430787090c560114334805b0f5605ac0d881ad071e24244ed8141139d05ae1d6860f00aa1c2431580b9008a19a40d881ab035a06bc0a38905128e26944cc8141853e049e25d8b0d0092037641388a881b306ac0d68949028e269a02dc60f075a06b402d882913b9016e02a80b90c1e0eb40d581ad028e20a44d34055808a016c02a80b9035a27640d8890f053e1bfc14c89b70d0619dc471861a817705fc0c391f9025101560d6805b00aa02ec0d589a30362243c04489c1011627a435680d8817701541d3860901761c2c3aa40bb835e06b402d894d00aa06c448780bb008e26cc02489e30086238c02283ad0762035432b915d22ce089206ac3a70c121d5205dc1ad0362016c48780d5017e1ec446787dd13b206ac4d18369035e253405c80bb0b9e2e9c07c80fb030627344f687610dde05c205dc055035a016c4ec81ab13460da44718045034202ec06e8397068626dc078c67b0d1a186a06ec1ad00b6276447180b9008a1ddc5a286ff0cae19fc30d40bb835e06b402d894d05fa273437580d880ab06b402d81ab134602e402a817101ba02ec2f489d9046e0d1c3b98369035e253447180450c1e0eb40d0876111b22b7418485cf0aca1c2202ac1ad0356016c4d181b1121e03c44f4805501121ab44e0405580b606b407889e9046e03742d389eb035602e42d580550bd227641a3877301aa268c1b481af129a06c448781a117c2273437585cf06121e041cb879b0fd602fc0c88043009203ec4f189ed07e62c12078c1ad00b608dc06e85a713d606ac05c85ab00aa17a44ec83470ee603544d18369035e25340d8890f0342022c5f089cd0dd6173c18487810f3621bc05f80430092278c5808b05087a0f9c24540bb846e06ac0d6805b134606c448789d901720c9c39c80bb13d2022c5ed8c6d051202ba06ec1ad00b6276411b83470ee603540d589a306d206bc4a681b1121e02e40d080dd0e2205c405d89e90116174c5f08303139a1bac2e740bb835606b405c823700b62764388817111c6011430783ad01761aa42e888b681bb06b402d89d9068e1dcc0d589a306d206bc4a680b9008a19a40d08749118223344678add05fa0c244e685cf0dd605c42ea876081ab06b402d89d90356268c1b481af129a06c448780b9008a19a430781a10bea17c425a84bb0962015437f89e90d121a1411b834f01761d244668add060a0bf418489b3139a173c32289e6817702e40d581ad0e220286351817080b702e40228669036206ac0508c990282246406e8b3f00b60e2c19283670e8a173c2a580f1046e326c20188c711922334910879b024e04ac131812901aa12c43d080ba824f02e40508141035606c448c8c9901ba2cfc02d80450cd20c940788c9b046e100c465887f1486232434e836714320d945138043008e28145c4862b0c8e2c3437f40f18172028464c814101ba2cfc02d87450b9e152c0d581ad06d605c41b38a1906ca289c19181b112320d14022866903421a9437f84bb01e2018c3488a4d0b5a049c45487dd10d2222c05e846509121ab452a4127836206ac48c84bb06d903c625d8251103644e43ee88a101821afc02180470c562e2450240dd836206ac05c80a10282246414a829f14321bfc35281b1035602e4050814112320a7c37f8045035a0a640318687046e1cb406e8bac80b706ac05c80a102820d1464c81a1035a0e9c304805b0bd614fc2a5854914b6173c52186e910fa05c456e88170e161d54645405b835602e405081411932011433481ad00b60bf41848a270b9e1bac0b880d9046e326c64584031182233c3b085cd0dda296a06cc045074e1824034cc210ea9016e0d881ab017202840a08919068a326402286690c1e06840d686130f022b748a583971032219c34e88cd21d2480443f8a4301e221ec06c805b1056326c2d6816d0b5201540958a590d0a010c1e686ff087618ac11c405b817202840a081ab0362) (ReplayFast.packedGroup 6 0xb9e49d83c8859b185c35786390de50b0e16d86f6853711fc13686b6852b03b488580f48503116c2028c3a835306a419440678346019a131c9371741094e0418aee84a3104c20a423981061df211bc5490d7901a614f806884430c345e1421f88de258a0fec0270c21078e32d868a834b1964627419184420eac10f41898cba252a0c3c42912f1061632a8606830719541c241818cc6230a0bac07b050105c619c869282db00cc16640bf8cce02fa088c37f022105ae2ab8c5c82af01ec623414580fa12720a0c3870bcd04ae03f898a8253156c3d54127863a157a092c4cf0ef103c6333882c81bb189c8a040d980760b9a06ac017081a0f22067c1cf000a091a060c319027102fe0418456817b0eec30d40bb880e2c6205cc0e105750286196827680d312ec05e87df06d9018e004812d106a055c089405b85ee0aea02ac5b50ea901261508290808f0a8c1be81e3052101160d581ad008a19a405c8055008e05140a3806902e2028402485e90bda171c4ce805b13520d1c3a488c90d3a06b40d881ab120a1a8c1b689a480b706ac0d680b900aa011c0a38145008a028402485670bda17a402d81af128e0c240d8890511ba1dd433481a101aa195c335861b13361a340318b9708ca213c4358b8b064602ea050c3a70c121c2c3aa8320809306ac0d680b900d205c402d8055008e05140d78147128e152c0d889050eea011433481a101420e241b38991017e01244d487491196222c25d86a513490126022805b0eea02e402a8047028a051c0d581af035a251c2a580a1071202fc024881d06460e340d889050cd2068412880630d0e0ca44d240bf835606b446e83a70c1216842cf89a9133619ac3aa40a1835606b405c805b00aa011c0a281af028e251c2a581b1120a1dd40228669014222ac05f806306860a6402485f10b42167c4d4899b0d0a1aec4d24049919a19a40d581a1035a17dc3a48049135102fe0d681b1035624140d080bf0bee12d425d899b0d12269205fc1ab035a02fa050c05b017201540238145035606bc0d68147128e0c240d889050eea01140d080bb00c6028405fc5a10b3e26a4348899a814302e40d681ab00aa011c0a381a100b61dd40a281b1120a06bc4a383090176018c46e8045014203c44d440bb86860a6456e40a180b602e402a8047028a06ac0d781ad028e251c184854b036224143ba80450cd206841a3874915ba232c14f82991116269403184b50d12266a034c05b017201540238145035606bc0d68147128e0c242a581b1120a1dd4022866903421c742e4836b00d226a42d083470e92232c466888b15ba12d425d829913362694344806280d3011c1b580550b921c7402d80b9028a06ac0d781ad028e251c18481b1120a1dd402281a100d2167c4cd86850d222694031829f0686449a034c045017201540238145028e01241b585c90e3a016c0d581af035a251c2a587750a3501260d681b10356241425a84bb13361a144d24047836206b402a80b900d2050c484838f008a02ec2d0859f0b3a033c4e889d50cf202840238049135d028602280b900aa02ec2d080cf00d2050c0d6859f13a219e41d386090eaa16744ea81b1121202844ed805b071e19a405f8089011626f44e986ad0e6501260d689d111be06c44848049018245744e740bf836206b448484bb053e0c242a5860f0c1202fc3da87dd244222a40958b0d01a618b428883cd139d03060d881ad1212183c30980430092443c4e740bb836206b402a80b900d2050c48480a113b6172c02d838f0a961dd406e8044814306c40d68055017201a40a189090b96016c1c783090a961dd402286690356068409380a1135e02ec2fb888311161bf43e88867119604944da82990182274434280d9019e0d3c387882b02e20dbc35289bc824b049c0d881ad12120e3c184854b0cd20eb41d383b10d0e033c41b89c303820b64069812b008601241128647139d03060d881ad1212183c30982990182119c02180490782273c323843a81b3049c33481ad0d121a141a78749019d02ee02a80b900d2050c0d681b11212016c1c783090eea01140d584b5096227444e98689136a1a8c14c817106e6049406c40a1808a02e402a8143024e06c40d689090b96016c1c783090a961dd40d581a1017612d425889d113a61a1406781290e1e0282094c143035a06c448481a1071e172c09380bb096a274434280cf0d120d3c023829b0cd203643a48181118e48840944127835a16842cf80cf0d0a274205dc047053602ec2fb86fd017d03660d881ad121219a40d085f1096a27443448685069e033c56e88cd0e9101a60d581b1122602e402281ad01b2209414c829500c628543448a2d096a1a9403440d980aa06ac0d689970b4606c4489805b01720e3c1848775008a19a40d080d902e2049403484b5097612c45168a37145e1a2434286a700c6033c50a834d0e920dc48904069817201540d581ad02e204942e489970b46016c1c7854b0eea011433481a1074e182444588cb080601a40674125874e182438587551555036602a81ab035a265c2d181b11226016c05c838f0a961dd4022866903420364092862b0d821c0c51b4125835606c4489860f0342184c06e8a370d461cf43528a2f106217dc50a886d0dfa098c046848d0eba010c1f384391455037633481a1065103660d580b900aa)))) (q (q (ReplayFast.packedGroup 6 0x108c15e494b85c60c5408941cd83fe09544a586170399090619c807f0481252e12a827516c125261be82a70695251e2518b489283047c00980de9273234487690f30622187c38444038a9a100a49bc65d072124762059128923316c42a685d70741244e8a883e513f61392487c30d043524262ec83a0920b45441f0854d1549209627588248adf15bc39a432383ea2cbc19181dc91eb02046da40a5814a059a3bbc6211fe9170607385c08ee3102451e41a98eee06a2033c77100cd0fe601e83f88e830ef43a0468b81061a2a38ec65f0e39060633181808c0f1994303421f8cb2087a45ec0231179201e04088068d7b020435e48e9883e0eca472c3bd23ed09e613c834a903b2074395488184da2202471c00d2225237e49d80d4894b101425248dd88fa114a46cc1f711510e3e24d917e839b07345b281ce8417082c1c748d787764612469d1070c0645ca467c21500420742466c07b048d232e36a8f0a916f41d483083ed116e0772403c663100d1af633186bc900705fc40148c98daa3fd2463c407237e168a461c40703ee017a116c1d103a607cc125822d03b923062a686f68ff31fe43c148bb8ada111245cc6c10c9d22de0f99124916301cc03782af04391a5e22d824b0d2d22be3c78bd8889305fc22448ab802e1e420a5c17f029522a686781ba91471b547f5487b9082218c43d48a182fe227e44f878a8fcf0b6c08b473582fe1f9c3c547198e6a1c6244fc7c1020d226e33184588ba7006c2e948938dae3caa447c6d51b0d1ea600d840d03f203543d48a7091171b5c36a8eee91031994124487f8ae2110a43ec4a717fd21ee230887a86cb197c1b2487b966e0f1a2f5c5eb1dd121de7f986d31fe121c67f0861d1fbd21be814861d204d21b6817861d206121ae7c88621206921a62b6885588c2423a429c5370ded214642d826d20dd20de13787a09067005c2068c3a90631c24468482f89ee1712416c4f701a920ae20284e9079120a613682db227d209e126822e904b13dc762481f88c2207a252c45b1631125e25284970741207e41f8861166e2c6240ec5b50b2d1f6e22187db0295206e3c985ab10c6144c594844490331b547ad48178a6a128c8bf48078b26115a402c6170eca0e3439484a3092a1d341d04803823a040a3f8c6d51e6d1fae36a8e9286c30d8439547e78fae052a210c525084210023f1c37d05211f7e22c87df08a91f8640a8a7e8fbf111c55689fb15211f760fc81dc8fa31b5476747cf8ada425a30ac6151f291dd636a87748f9311843dbc01b09ee32323dac6d520811ec637c89e70de11eae1bc819a8f3707dc8324799890e424a3c0c513114d1df636a90208da306242e786cb0da11de624387a08eeb3e6431090408b47101c2d147739ff218947bd44f989f232ac65491328ec300746e9475f8ebe18943138e088ebf373c3118dd88ebb3e84310904a8eb71874717475788fe214a3a8ce2f0c3e382a3a4c01b1b191d1e36a8db08e8b1b547174743802e335a39fc17f020d1cf6704801b1b391cbe706801b1b411c7e03684b700e51c760ab82890942224a37fc4ed0dfd1c5e156915a8e2313b42758d9e8e1f369c3118dae8e0737a430e8dea8e0312846c146ff89d63b1a37ed10307d91bae23f85ce8dcf088c0e546e388fe1f1235fc01d00363ae235ec59308b11aee1268c368d4b1e444098b7c8d2709345be46918df618da345c6170942055c14484590e4a1ada05ac1f70c2e1fcc3ff81bb06462a72049c0b501251a1e13686858eca1ac233dc2db023a041233cc2c1037919de30b8b308cdb07dc846466b83da07c418682248c8f1d94166462d8daa3ca230ac6d51f31184620483ec8c0f0cec12345f78daa3b7a2fac6d51a01030606080708be7145c4624137826e01b22f8c327219917be203916b017517b636990188bd71b4c77345e9a0fa2cca2f3c2f51535175600e81fb0ba7047c20680d50f52014a2e8c015003233da2e7c6170eca2cb40c445cd8032102c0fd8a708b97456c35945c98daa401a2e2cb8101a90e0e1c1819a8b5f41e441e45ab8ada169e43884dc8b47145c1f745a19cfe1b5473c459d850607c22aec2c70c2904de09b81390aba01c22b4c5f90c0614e22afc34b22c2183c29c454b8bb245222a2c2f7023114fe30b8333057e0df4124452788b211542eb85b30b31146e18a8553220d05a620681fb013905260b4814889730b840f544b58a9a144224ec20903d5123617a81ea891706fc33a888f0fe1122616c833b137d119e28986f688cb0bdc8cd442986fa012a211c7652175105630b84950d861abc38f869888230dd41bb913e825f147c5b684e2821b00ec096812f021a07bc0f882a30449100e22c8c1111e90e562fc85fb0a210e4e302860b0a210e463b28728871f00c40f7438d8c2e1abc33f8728871717740cc43898c2e1b143574387861e04e21bfc4e306fe139a1c2c1af035a03b21bfc5b10a210dce36384c50ca50dc62da875086db29ac255436b8eca1bca1b4c56d08850d9624d8459163a11521a8c63d0ded0d3e17a82ba869300f420f852708010d1e2d885b908ad0d1630b841f0c760e842ed86ae8687101c1f743298a46138a192c33b05790c8e1258b1a830316340c0891d08b10c862d883a0863b1bec46843198066108c20043058ada429a181c33905790bf629b803d0801) (ReplayFast.packedGroup 6 0x11940338113806a01f425080aa80cf06ac13a81ab035e019c28982f7022d019e03380030381019e3cb8b87035e06ac03382db022e14dc5c9879708ca06bc0d5806705b6044c1d8839f052200245b9830707e211fc11b430785b60afc18f884720e6434c5c540678f2e11940d581af05ee016c4ef88f300ce2dca11bc3bd0c260ec432f861b08aa1acc492868122b5019e307861300ce10cc21c865f176d019e1d8839f05220eb44988067089e088c22589310c1e0eb40d683a7076206bc311862704ce1c2416c80d301de0f5c183823712d223f45394307836206b40d789231266241c47d8935123e0d342d6804d0a920c248f84237835606bc04489ff140e254c5148307046d112e1de861b08960f82227c61f11ce0f82033c3bd00ce254422787ad0c3524c60d881ab12622ae40448a248f5b183c1d683a70c121884285895b05b1019e03387ac91cf0ef4225892488cb180430488e70b2e11942ca48f190b6218c83088ef8f2a23b65ec90db21a523ae00d879291cf06ac13a4235846a434a470c01d03791a6e311869a91b706b40d7850512cd10fe24388a7212210fa14ec46f05391a7e2058c508b5300540fa907e8a77105c57f44b18102057a146c1f3080a017a130c513118908b637981e78d3e192a0e0c1ab035e08b2054c7b31751019e1d683a707620e7c5a38b930812458a024c2610092019c054828c80cf019c30b86191401019e0f381c10c02184c255804904c2019c50b8a230c0206ac0d68609001a0efc2ca816080cf183c4bf861308720eb40d881ab035a0e9c30483b1073e1c2c876865d0eca062400383b9077e1e5c35b8b2b13c614344a8855f0d1223ac46d88e111ce23b447888ef0b5212c429d806683cf0124130820503ce306a0e0c049007e098417a81ef03820d3a07ec0fd15aa03ec51240fd81fa03e45204a3180f24652517c07902c128b61d683a707620e7c5f790cb17d128865b1811f17dd25464a8892918e128765da8b4b16ce2ec2024c049001a288a3e3c45b0f8d25464948c7908162d6a495c33d0b2201123f3cb7d046b418c5ec40a9801a2872024c1ab035e01240548035045b0bdc08940a9970e28845c980a903cf002c51140a9944201240f38261075a06c40d581ad074e0ec41cf80a9015609b43558235008a058418f8a1712e2280430c800707720efc2af87e7045a0adc87947e7980230645f38c5b18ce006c28b84ed0b5508d630086090fce08d42cb47e7835606b40af87b9046b0efc50041e78092288413081b10356320c0f3826d015e02a423f802d16c608d44b88bee846b002c009891d192a1884876823483cf01246268c6304c2420c406881320c207740f9897117de06c40d78b390f222d8c008802d00d903fe0d581af20ea41841f881e10a261f9a024c1e7179e2e2c626826f049608bc0f38bcf171631341378a211906180430984ab073e012413083a70762203483a906117b207740f980ff16c607e464a818504cd03fe0d881ab035e008403a806d080a00bc1f78c0701fa03fc4a841e797162884300861309560e7c0248b7303ce121c5c941e7925606bc0d5888d04962e1c5c98b7d04de203483a906103cd24ae0d8892b04de2e1a0f3c1dd03ce23f2515d0951019289e1dd8a14942f18041d38609073e285a511ca1d04c1288613083bb143b0e9c1d88267143319548b34957836206ac2538956942f0d042cd8044942b195c8b34a0184c20e9c1d8916704cd1ee630086090b2e0cf42ca4261874e0ec41304649836206ac3dc86488d1f4274117467da0e6266411842cb8d1e19f41658a008d1f0f0430986090cfa2d4c1d383b10d1e09aa502c3ad074e0ec41cf911894030f0423ac6130c1211d24fdc33b008927ce0fd81f9185917be5a88b690bde2d7a3d6c1b103561eb24f8c3bd0c3519f63048613078211d41d383b104ce19f41de916704c127761de89dc93df006c5bb49eb92e2144427249e989da32324f1c60f035a18240d7850b01dd24a66048b690812321a3d6ca170f5a24a404789148f5b06c40d587ac851b06c40d58037051a02a2283c5070a120e824efc03d152d233e31088ce93bb00b48a349db86f60d024ecc2cf05750aae3138029041a0aac03a49d7880e47024eac6ed0c99274e4e4813884d30bd4134834e8ea70bd44e645bb8ea61d642bc85bb09c927462ab84e2939f07c40188224939b07bc15181f09393154c2ac84e2850f156414349c38de625544e0c55118b926fe2a79056937b18848e349bb8a9a16ec1d0475586be1d52479c02f022516a62d685a911e5067631281ce829b05340ce49b78c4e073a4dac2a50d6905460a8914c93670a9412249af84aa08340e742ab8556073a4d4c2b709ce1394074816302ca01e44f0417b86ba05ea4d3c163134b0d7455a4995861e2652303c01d06df101c894418f86de063a214c30b0c0e10a487749a385ca0b4415d49a18f4e20fc02983c9023a267e27480f2933703b489880f293330c7c15e499784ba12ba4cac55323b5264e30f84250c9d26462d885db0741081e13d820703d510be0648217085e01d2143c0e5027109e6143827884ff199c041833304fd263625a84e4931714ac2734403868e100a4bcc0830cce09124bac2cf05ca0aea4b1c53705ee1be213ac7cd0a660bdc02d8b7118e6045a0e6c2750399255617a86f8929b)) (q (ReplayFast.packedGroup 6 0x187c31386170c020eb41d38609073e166c2cc869f11b60b6415e82bb069e0d0416d88e50106091401183d907b60f5406d826d08aa138c23f849b0a2608dc42b8b92870b24e424d8538853f0e1405441db83b60a7c05483ad074e0ec41cf8b8300322ddc46d8830853f0a7c05481b1035e10b410a8074853f2d1c009829e83b7111c0ed4475a1fe0d02223cba90f6602a431382cb877243b214fc1b31265098e31a863709760a7c40441db940a00545a3801916ee00440a2839f075a0e9c1d880a911b62e7c0d78011077206b407783d10dae43b45d64145836206bc03a81b500dd02a623a81db077a02a4492860908ea06ac0d68145010205843d6860f035e098c28580ef0022000c00f82ca84c72e3c4f78475015206ac0d6814501020584223845b04c630ea165c0a908ea111c5c7845b0c1e184c21d8c3b07fe24a20edc4750152184c304865908f9051623a83bd0152220432c8925174202a41658b8f08b620cc4858405028a2d1c0d881af116905165c780a908b620cc5a38011121610142a48b7f059606c40d780750042007c0f985ef155a18cc23f8513028a1e8441488a0828b02a423a8447059605145c7845b17622ef43cb87f3107e27dc27484e503b5242e0548b8f08b624d461d48818152184c304847c859702a4309860908fa0b2c5c9482f804226f2165c47516fe0b2c3cdc61d0cb227c2165cb8f126a11d432c80a9171e116c3c988410f9630ec5c787870faa02a422d81ad035e24a464684e90596328c276893117e90b2e23a80a9171e0b2c2a484e50ac21134223858d121632e45eb814b063e0c9c1238c688f2f2b3c5ed447588ea02a2114c1ab035a1e5a05fc47f116502a65c78935015208a4403854916fe1e6c05f808308f6112c2b0847f0ef22dca3cdc79b13622dca3cdcb8b075a0e9c1d8839f0f361634418479b8f262134022831f105d1de639a87a1063e2202114c22916fe1de41d683a707620e7c3cd8831928a2e7a3cdc0a90c1e1824288913a8ef302a449580a90c1e06ac0d68609035e142c077800523290c1e18f90d485bf2ab4148422981520eb41d383b1073e08a416f8b8b0f0e2e5c839830722321de45b990d305722e1a3bcc78720e62e5c118824d174a1e4c420860f0c12254c2b0856d17360efc27284e9079214443bc8405036206bc2e28407168e24bc5c943078c1e18243cd8b73060e254a3cdc5490c1e182439a83078ac215b44f58b9a85bf02a422582290a922dcc39a856113f508a6054831f04522e2c225892316e620c433280450f0641843008609027e165c18383ad074e0ec41cf8b9722322e1c16f826d0486092c135879b0ef315945d042df8a922a743bc87a117422e4c23f852f03121d942b283fb05be1bc2418c549008a1e4c42088630c02182409f8597060e183c1d68b9712fe09b43bc8b9316ae14bc418497f83c6446c5d24923863e3222114c31f008a00043f6879310c602a409f83070ac20eb41d383b1073e2e5c22182bd08c20b045d2822912462d1c50a9119037a07ec21b8ba084530c7c15f82db170e08a450a8b8284531e0c8308b2504520782491c2c1075a06c41d383b1073e06bc018897f223206f40f9806d003e248a33cc7f50cf115be4f185490ade32444e58cae8adf152439a856f0ada327a4f1cbdf0dae2f4a4e5c5710e6923f630083a70c120e7c258859911f926c603e8b6a92e3007c4ee4969844a12324b3c5610e69254e0d881ab0f264354431826d088a11fc0574951881244a249ac01b003a24ce5bb8971170520be3c888130cbe434c5c38231077a24cc5d2824d170625fc4b88b470c362ddc3108ba1105e2ea2499c659126611fc1de85651742126c8558b929267152422884550ac2020439a8b7e9263007c077492383660eb41d382d8924342d45be491f83c230b2258c0450c0206ac0d686090b3212c42ca490789d2423a47ec0bf068123ee18f8c368f5b06ac0d687ac84c3098427148e7890e44a2400c1ab035a01e40af47ad8b1e1e5e0408160870b009c1c2469f874e0ec4311826a8d0b0cec64445ef875a06c41d881af04460874019802100dd16b63c98561139515260338b7a88cb1414271444f8772189c889444b8676055a184c33b057d0c1e3008609077a0efc2cb41c1856e0e120cec661176d019e0d58275075a0e9c1d8839f173e0bdc03382bf067624f2089c00322a103fe40081e080cf1e5c0898067008a0c7c0d782f70382277c01a8b7317262e1c5cb80ff1715050e0d581ad145d03fe243826f21a603fc406411380ce01141d681ab035a0e9c1d8839f077a044c3cb81c10012000c01e802f02c20d043318457124a088c18389710286069431390868287183c3098439075a0ec4111845b035606b40b0839f052225440a18309033a31140fc8b5a833b184c30482cb033a11f2184cc7917ea1edc65a43078c1e070401e8613005e0ef4089800900ce01141cf83a7035606b40b083410cc6115c22c892508720eb43cb83b1044611fc22d8291060e06944a8844b0286045e08b89f318a1050e0d581ad140626c4544830902862ee2225c5ef16b50c260d881ab14ea280c0448920860f0ec430983bd022607040048067008a0e7c1d381ab035a05841a0866308ae24948ad879705221a1211bcc490d3e2d5208bc1f503f230d2089c1b10356044a033c1b10356) (q (ReplayFast.packedGroup 6 0xf341ff4045814e04ac06d8b73008a036c0ed8549172601240278b9b0a2e05145e28b96809f2e4c5c58b3f014e076c05485490c0206c40d581ad0c2606bc3d688db09562e5c5bb848702861e443c985611026218c0b18441063e4354118808911fe24340278123069a12cc4484049808a2e4c5c58b3f01b6029c09f81db0152152430081b1035606840d68613035e019c3d688db009212ac5cb8b77090e29245058143122e26743c38299069a167c87d8173012a256427d827102420e5a033c0451726036c2a480670c1e18040d58613173614e428b814509562e5c2438a52828b029c403893c809f076c2a480fb0f2621341f5404587ce01142b08145009e047e0d581ad014e0f9c022856102c62e5c2b5833d1759013e0c583e7008a15840d581ad014e058c18f81af015206c445e81db0a922e6c5c58b4711b62ddc0b0811f185600243c190d50f821e94136826f170e44fc0f682db03e6013c080418b81b62dca0a2c229014d036e0d581ad014e01e40b089b10ac2036c18f81db172e254c5c540db9002029a022c0451726036c289800922fe11fc05380810287076c0c540db8a2615240f480fb031a0a7c0d780a9036222f40ed83ad03560ec41cf8ad902860124148836d044608944db80db122227f43c9886316e602340a2429f952202a46138633007e06bc0d888bd070a02a41dc860f074d07a60d780a9036222f428983b90c1e255c0a1818d03d20db414f803f0c660e141d3c6ab22f20f5430d4385807e06bc05481b1117a0ee41d888210cd50a7e02483b1073e0a4414f436d81520ee430986090c3e105c5e6800307c2159423c429f835e02a40d888bd075a0ec41118225136e036c47c895f185e253a112c0a9014e06ac0d68003080205840af83d309c61ee20f4c049035e02a40d888bd0a260ec41cf8a91052207a427190e1044a000c1e983fc844b02a41d681b103560ec40d78223136e036c47c888d16e507a60d581ad014e057c3dc8160831b050c4ab85130152184c1d8839f0936197c3bd83fb1522105c14885ca83171e4c4318145888a2e5a022c045014e022e04087ad035a0eb40d583a707620e7c5cf919512790116053812b008a029c0d581ad14620114045818b028a2fc436a8bf8828b02a40d681af004e0514077418b9256029a045c54901a6011405381db0152019c0d881af23360b6c5b38b93117a28745ac88af05ea2d52022c08b008a2e4a0a1c12b014d0116054804511b62ddc5cb85490286047c02281db0f26218c222847f0a5e24045b94143835e02a40d888bd168d03e631189aa8117029c400831f03b6022c64189530256317a045c0a700f2255a022c0a70c0218242ca814301f2019c300860f008a14e4304859513c606c40d789030356257405488bd0a920eb41d8818d0316022c044898112da0fcc4bd86a70d5a26144c3876311aa1a745d58af90c562594223822481f318043048595014e06ac0d68161000a03e44ad814589d22e6c0ed85a681f318043048595035e02a40d880670c1e011429c88bd0356029c0a181ad02c200242a48a21028a2fdc07c864913c503e6053812b075a0ec41cf8291088e0bd411281ee81af1e1c42e8874808b18043048595035e260c2a481ab14b603e456b81ad13da011415b829f159a035c5bb41b58c4645420bac02313b9045e243844081b7045c5b48b5103ee2d52053c0db036a029c30780a9077214bc49c40a781b6197406d81b501522edc05380a90772184c87686230b9d029e0548bb703d2236c0ed83b90a92183c1d683a70c260ec423f836d0572111c876876502ea112c10e82d90c46158449c894d0f220aec8ad851309be0c7c3ff82db0d6209b4053891f145a1c6c2858a9d16ce2d520f4c58d02e906d606d80a90772019c30786010c2606d43318bb721da1d9431183850ced0706004806e836b036c30086090b2e05d605483b9074e182487689370c461d620a2c47f03b6435a06dc0db01520ee41d3839f028a11d4022414581520ee406d86010c1244d42cd40db815215241d681b1074e0e7c0d786170c4e187c06d8009000605d434f81c111b606d416c8561057a0aec1a7831f06820b6c122826d07b222f40a2802d079e0f4423d84e308fe144c0f4885717961f4c60e41e98a9230548618bc0838302a431381750d3e036c00180090c3e185c0338601075a06b41d38609073e06bc258859911fa0d0457983cf07ae09140a280ef014e0b6415d82f5093601020bac6010c12166c0ba81b58152189c30f80db00060eb41d388db09ca0b641e8834f028a0f620bac6010c12166c0228a170152189c30f80db036a000c004860f075a1c2431183b900ce06c40d583a707620e7c1ed817500721e7c2af86f705b6070415b82890a1e2bf412584bb074e18243ac81db075a06b41d8839f035e142c46c8c5518ae31640f48be28a1706b40d78cb516d22fd408b855c87b71804304859b008a0c7c28540db873e0e9c06d804506820c7c05483b907b6009c46d800f11ca01ec285c1db0ade2dfa1edc0a9075a189c1d382d905760bd40d881af07b622f41ec44bb987a1b4c61c43d98152187c1d68627076208741d382d90a9206bc1ec43db8152189c1d383b10c3e0eb416c82bb05ea08742a481af0e360f665bb8ba1170e2e0c5d48b47058e07dc08f8960846f09b449640db8152) (ReplayFast.packedGroup 6 0x279a497c61f069124ae16a8b4e84f709ec283492980fa0602298c531007a013e02784e29227244c69d492789ce1394492c529124714040c5491f804e189c48cc2d71043208415d49178daa34e2489c6d31a712446203869f0685124e2498454921b0aec479c6f7101231721f5c409002e0fac22285130ac20f2427484e08263148c09881188d2304b447944a38a9e138a223c6910ded069e25184468347069c0d185170f061efc081490b9546099a153c65d03121adc15387e2921309bc51590d2920f0af415d831f05b608d2482c2d700b5240e29b838e91fb007447e84b2827b121c09e49018da6337247fcd550da6354a47ec8db11f30b5c1a748e9841e073a46cc8d911b7006c00b8cc691b3364c0098cce91ab23546a080131d99235600d801719f522e617a88b89183230481186d72031230636986d5203522f680486d3200d22e61708c8904f6141c15d48b58daa3cfa457c6d51fc50b8617089d89123182c8964753909621843c8801112d507c64d18031069e0bd43a982bf0a0e07c2446c003110314bc0914857a2fe31042ec85b116da062a418d17f0d521be232dc52f06fd095e32d82569053176425e818a904b3434797840b1e6514ee20b861f0a5e10041fd80030a760454273454580121512410c37503a6074418681ec9013155c46048058aae23422acc9d30ab20e1c8ba480187320e9414847fd8036271a3efc33b0f5b0af43d682be8f2f2f345fb84170bbe1e5a3dcc4e509c615dc290818a865313fc19447b38546086c1cd829083b7126c0ed47ad861603c44278b4d0095184e30981dc8f431d9432e818916621b2c8574797804e0f848a884bd07091e263c4840721151e265ba8f448ec700bc5d9471b805e007c09683788dff433c0de46ad810606021bcc07300da1334218416182c20de40b246ab881a07ec4708a850c6d1a9e29986f68d3f144c87a83c88d3b138c2b089068d1300f41ff466b88c21c32325c40d03f62b221e3c1f711c10a5e425883f07da0a5c1e3434d8b1e0d34273411f8a66047c3e646098a621822324c57b18f90b2628282c88247048c27346418a0a44ea319c52f0a663c520bbc17701dd134623f84d08a37146c077434d8c2e163c040834c8aa7154c0774613811a0142307d1051cf11826273803d024518062ec80030a8e0f7c25f84ab09c615dc0b745ef89ce0d361a684e48b97056c0cb82748b4f0af44e2804a860701fc8cd834b0605167e158830d02e50d8e1b180f48b2b1d9432e86b08977043c59d43f38a9e0fcc25d456f86ea0aea2b5c3370e660e0415f455f806610641ff44598a021392229c45108a6185c00283e48237126c22c84510012046c238846b0d0245fc1ff89470a9e062a2aec37503d90d661ac81728a971864327864b05460c6c0b942b3856626d21bcc379033d15262dc84c5031514362648c528a1737446f9824d1c2903860f889cd01c20afc283c35306ee05ca127c3e5049e19da086c0f501de0b5c086851a89f71b048ac44f5800606f41e482c1133d13be27e818a897712fc21c44b3802e3322258c61d1171125e75781f91d6d11e60fb8cf488eb106c0c54447892a062a214c1f5002a1fe2208cc851f063e8427b8eb48807007483b43fd904a3f4c2778ec087f31bfc7eb43db9eb6093479b43d99c161b547024349804e1414022423d8b22466c4d48a66831b2a4462085d90315046e00690ec822b17642d884fd053e062c0c68bea809f045408d8559009d056e13a8533019a056c27341b1807a2c2411e853103620d242ec83b5188215ec0c543d58bba178c27343d383c21ff408343cd825a04521dbc4bd084a0f821cbc5df07c212f41cb43b589c6152c27343b38f1208c21d8c3bf086d0ebe1378988808b011427143ada18e07721d4c4bf099606221d3c0070c350e862be818a873f0afc15d841106a605ca022c045122509e60228278872f01144824385808a141a1b6c04513750d960228948869b0114201434b808a10a21a2c04513210c860228918862301144cb42eb808a23a2154c0450fbd0a7e0228496853301144024181808a060213bc045068909c6022836481430114050425d808a0972129c045177d09460228276845301144934225808a2792111c04504a507b602282a883d3011412841db808a2c8a025c045009506c602283f8835f01141db41ad808a0ed20d5c045076505be022816e834301141d7418d808a0ea20c5c045074105ce022834a828b42ec15e41438da63dea09ec407153e0fb2097c0d5002e2e02095c0450b620e844c885d90df21bc41fd83110c7a1c22091c04522fe176462084e3025e0c82090c557024e1c241758118823f00ec17d81ef0dee18fc18d85570e110376022811717ee438400480dc822f104c234845500120ffa06ec91908b1036e022846f049e00140018364819b0bdc15f40a980fa13d2053c029136e188406e86890c9d022e02285b10a1a14bc620890922fd022606686411365019e17b8b70809f0c3c09e404988b62ac2022c0a7008a022c5cb404580922e6c022845b014e076c21e804f00f22dcc3c9811f10c6045c5c9404f808a116c05381db035606b40274049808a116c05381db035606b43d68b970092013e0b08561214d012605480a70f5a2e5c022845b03b6002403c8b730f26218c22184410ac211fc24384e51726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43dc6ce84f70ffa174c41d8daf007a41d43d288891c2a184402886350c2601a2429c9df024e214a54bc7f91bf52a4600e87f8951307dc00e8a8592b625744d3c84d122112de71986231c150266004800500e601b404c82a5096d079e30b81e6900f09348c5906304611cb615f86ef0e5916ee2dd835f169d0bce0e18937066216ea0b2c005067a299c403859305e605922cec2f5044a43fc005859c844b0a0c30b82f5091a167415d82bf0626002419982248b87185c19e85c300f2269a4d4c2d518fd269627282bf057a05944d489a48b8708f419e85910e62170c0b24a7f869a26ba53dc513119b15843cc471b8daa1d6a194c3290e35112651d8dc3057a0b0415f82db14ba38b43118e07003a1d6c30b878320f6092c36a88cd048e090c7128d83001209b430484491b59054600480050c320b5c07982bd02a203b24d3c4e509ce0afc15e89e11352269a539c75b14ba00743c887ff10261b5452c834d1b8629cc00489871bd209bc5ec81e505b638c453aca31057529ce1a68dc30c2e06042f78e310ac20c9c39a4a7185b643da535c58d21e102e615b831f058209b452e8e2d0c46381c00e875b0466202c3f681bd14be384c05c8de903ea335c01986d511022962531c2bb057a0b6c18f9070848b185c03d8289048a1a0c3594a5f94ba38b43118e07003a297a530c6d30eb5297e3ad86d30daa38c452c8a5508fe0e362ee8765031214841c686c30359297630c861714b638b48b38dd694b7188430e8dd894b3389430e8e2694ab1e4c431844518ee2292456c79121aa1fcc18f88ad0379294e00e8790949b07d4524c01d148700043c187ed20c229040de432380021e0c3f6906106450c1e13787910ffe078416d8307057d256e86487f512b5290654a81de8eb71d6c7194a3d8dae415251dc61700fe14fc2d34a3980b60bdc5184a37803a28d63c3879310ba1946420911a86b30ddc1ac4209806a02ca06cc61701b2082438386f7060219442a785388093061402484738caa1874239450d810602a44d884a102ae0a2440a8afd0a1a02ba3fcc26f0ff128ce19989a302e527360788af3113f0c7c2b0814a811f227c3c9884d07e2023c49645cf8c2e416a1cfc61f0b9e182c49c40b9807e273405c839e94631d94517d0f3145b27043794a2b857e1cc415e835f061605ca514c92b02e60b4417182ba944b085c0b94a238dae3e9a510c49f03152876301809e942f209c61491a09417413c3699050940f3a643698e9a940b185c37786b694030ffc8bf854f07520a642e749ff8daa404211dc23b13cd27f683e8ace903b185c40e49fb863e15840e1494198561ef44a0481d902e1d9440e81c293ef1b5480e49f38daa3f5a28dc51b01e927c62bb818a8a4b14941fd49ef807e261a37fc01503ea1bfa4f6c6c90c990466004811893d716cc0bc859a935b177c4d6418d8b622db40c6482190420af22a4c0250c420b5c88a80b1057615240e9474b880e2a1c87e83ee807b00f417b82fd057614dc37b874b059e1c224f3c1fb002a06f2116c617045924e61dc893892c319844b0411b8cc6046a4e1c2f5138526fe33180bc831b00fc0c6431186ee0c423bbc7771ef504c601781308f2f187c3cb44b3803a12ca1dbc61f076d0f3601783cc935f0ef489a495f897e26fa414c021135d15761968aca8a930c342ae4421894e257a20dc5b310510d9e2aa8548865700cc2104277883609da180c6f70bc21bca162c3b9156d0a4e00e824d0fe6204c84f81bf046208bc1808293058a0d9c195404da0ea01341f749e59e821b4c79f404da0c21efc082804d03bd267e4cf8d2293c70ddc14849d99aee09346c249cf8bbe178435b49c78032006c6e744cf8932133c05545538a9a154a4dec4c10d6d26ee3b28a82899b153c266818a936f007435240ab8156255e2548956936b14940c549b39b1a09346ce499f9ad2093469a44cf899e1aba4cec1ad09cd255e24c818a892f1cc42ed872a80970ddc025447988f2255c24b49978b66175c0c5464b802e192a4c8c52f07f52626431879510b21fb41268b1e930f0d3c070c2f501c126163b289da93070c241a5c34b0649169e03f83391566169c1234831807a0eec17b88310c35260620483ee85f30be417481728a37146c271497f803e2a024bdc0170d3f10241c2c793118a210434f429d8cc61634228421f88de188c14e855507c9028e311846f0ef6087c051431580fa00e413840a39616028c25f8384850f0c54143496d849620ba4b5c20d0395259619c87ac92c30a2403d82450a1a02b24afc03907fd16962fe865f0b49257642087f5107641844adc1df0f472a5447040a7842a10b405344f5802e1e8c3f6883900a6047427a4959825a07021c1c0ab070602b21b1c3bf135506d601383df036a16fc7dc83632219255e0fa81fb1d7d254e4e7821c90cf114422a80810b31070600281c08b831b5c7c445a5893e2cc223cccfd08f233ca1fec5a50a82220c433813a87f30ff41fc8ff086bb37d470f824d1ba50bce1ae85c0807700ec1798934929f17f4305853892931f2c8de8342928f11a40c54945880e1ff248cc919222924f60fb86fe8bbb0efc46889ab126243ca2ecc003000a17642ee80b2920700f4481493581c20aea499c34d069123762c085fd0bf217bc27386590bbe237208bc48f022d24c630e86ed13a2) (ReplayFast.packedGroup 6 0x1e7437b409d9c2a33646fd840914f2027441e81f320e641b4246405580a20bd415f831f130e00dc034801d023e138c27280550a26158470a8daf19b236142048735183e3714243834d1c3d01a61e08051023e06cc27484e500aa38cc31484f705ea261c134820b1b3a0afc001851b02aa319202ac4e30a56148428984e500a206cc30e82b905ea0d3c4c38269057e0b044e18003006201541bd8225130a0d342bd81550316043436182d907560c4c0d0848d0d32116c05c864b00d2334205cce1d017237e2034c01d1291014602880691bd6378c3118ded1bc2007420386d51bce1b4c6f785dd0a264704274826080d3014423380691c2a462c07d87fe820b0cb403d825702e503ee3118a531c0101a6028846723161ffc425883f00d203ec00e891081f701a4028846723161fdc3f687ff10c21f0c42581f7036612dc56786e50c46364c08281f723161fdc3f68acf0c46364c28984e309fe139c44387ff0f5e1e9c425862b0366268c38486f705ee369c0af8ccf032210d437f840b002a014c16080fb057a2054501415f8a2607dc56786231b26138c27f862b13461c2437b82f709ce1bc41a285db003e057c1f686350d7207044ee897f048f1d948a441c188fe188c30b8d7d090e070470182bd08d61eb4359828708aa011c04c415f83ee2b3c3118d93003e144c27184ff0c56268c38486f705ee369c27386f10bb606cc30c8617080a0fa408c800f005a12ec6be81c1057a0b040748a9902be092c6dd824722f646820e0c72502bb1b4c7064119803e138c27f84e7068a176c4d186190c2e002408c80e5057a1c940ae91491412261424886c313ba20043594119801207045ca80c904390416315861916f20fc41f78ccf080a268c082870f14fa04b417b8533023104160828d7d090e380c1a6873f1b75041600f8619005a003c082811d03822e54061821c8dcb18ac3148d9d10be14142b084e30a262de41f78cd9080a2b1c290845b132e11a42218e1e80d301442338069096e18e636a84768a8b04b42a244779c0a188c7134069a3161fdc44387ed0ffe20fc0fb84071186238453c86370dca135c714405188ce1c0c028861d1c2601a452f8e1c8637102466b406980a218743118e070eb61b4c36a8e3114b206041a6807d0106360c0cb8df914e609d46d640518eb638542e98a5900a2139c0348e1f0b1a0c6a034ce2d0c3e38242e98a5909ce158427184e9003a1d6c3698e3500d216ec4b982e514aa1e4c23b83e9108229e223bc6170f3236143b288d1180a05cc31c827d0b29014670a8e2d0c3e3824289877119b2174c52c805101ee00743ad861708ee14ac29082f105ca1bbc42283f108fe245427286d31c6a16442dd81ad1b8a066c60288a102e63614064827d015d245626f84d1063518f604185ee89a3185c2dd872888cf0b6c2338703122a3854716861f1c12174c52c80690a2611dc66c898103ea256c42644779c5a187c70485d314b201a4290801d05760afc1a9875b13be13944fa86f30c7a18e438386d31c6a0cdc2c681ad02e6387c23b80c909a229524faca9b09c9277e03484df05e60c6a4e6c2d902e6140c217818a80d3187c704805101ee0aec15f835309c6139c37b86f909d20a1c404870706f601a41a28173085e336248ac75b0c3a0b6c53a873d8da638c239cc71b14b1119e16d87391bd6378c3118ded1bc2101c00e82bb0c561b546f3826109d205ac23391c08e731cf439c48a98da6386239ec2db057607dc31582c111c21fbc2238e170da628c470c4447911241d4203844706851ce631582db096e1b4c39c862314ea383239cc62b14ea38d237eccd90c46333a223c513088d19ee28990f514f114663c988c510822bc41e490fd1ba91456206884b107e035457884e91baa2444271852f1ba105360f9907e812f38b430f8e0880e704b4017895900e60abc04b821d07360c4c0a680ec8727186401089f486e3320410180988353436c0ec412780122202028ce33024e014209ec2db1151049e6d78e330da638d429980cd05ee139c39286f880d3102401e8a5d03ea257453c403d8ba6389c71981271c3e00f40c0831a807b00f466c83c10c5618a401081271c3e27746c28e3300d23854203813d07de210c41c89451b3a213486480831bf629c45ec41279c6601a470a8407027a0fbc4218839128a367442487c10ba6389c1e0862b0c5200f466c80210c3206a46c2802d001e049c2998daf05ae054433d82ba835338cc0348e15027a1b4c71a840707de210c41c89451b3a174c71381a900d2233470a41a998fa06663b285ce827b174c71380691c2a101c315803d19b2144c27184e70ac216c40938009005a00bc6c28daf0a3214541c984ff033204f470f41999b5e36147198617069a06042c08dc5033238d41b8818b02fe06a41f686fd108e09b413787d51bf612444e641a988fe115426284c70992291c52289150e7206a21c9c4e90782185c39e8393152611f423f848708aa387a093c3c11c66277c1e086290042139c2718e3309fe049c378911515371c9418dc6d31c69049e093870906360de2353c2f70d4d277e6ce873d0ffb2e043fe45d38daa38ca034c03d19b200cc719888100a31b54713403d9c66005c206803d0ffe212c41f80d515e213a471384e3122214bc70a403d881a005c0fc83c10c5618a471989f905b6)) (q (ReplayFast.packedGroup 6 0x5fc13783d284af185c85d42498c2e0cdc15f82bd070242ea11fc74d0c51080e51d87df0b3107be1ea87aa83830cb41ad82428373008412a896a831b228463b873482bf44dc51241598da638a208cc24d0371040e126880e81930cb40b9403d812e1d7c52e80c9007a37ac4f780c9012e1d7c52e803d1bd637640e08e15080e1b54713810311fa04643fe8d9c8233025c3af80c91bb2297401e88f91bd5040e170803b072632041018371006207bc4e4838705ae44541888a8e8193025c0e086190c2e459c021914281230afc15d87251459010e30c861722ce025c02180911b9502e601f818c8123025c0e082b90da63772021c0970c32185c8b38a5b0086368c2e587cd0a661a9c01a81208087025c30c861722ce07043af8a5d05863744203804309c6139428985210ac20d0c421884710721f5483989451b1a268c0488d770da602e46ee82bf12e606b449582db0dde05cc02f80ff0e561b3c06381f304da1a3415a40b9812e0b0c6e88a5d0ebe070427185130686210c41c89451b1a268c42684e514b61b4c6ee815f0af21c94495917315061e4c15b801101e9024630c861722ce024418f814b020502464d185130c2e0af415f82d505b60bc437780ff02e609b405c40438c32185c8b380970586374407b875f0782297452d84e9088e010c08c82bf0576202418f8353050e05ac37b86f30602144c26f837b13ae0d0c00889c71086363441c89a30a062a1c0b9818b08b603240ac8d77012211fc24384511ba5056630c802d230e0de4037819b0546257c0574091812e1d7c52e834310921f04423907321f6210c44384070122040e6da8a3b21a63732048c17f23421f14081809103ae0b7413141198c32185c8b380970586374427484470ebe297420382db023200240168d7702b2363427f823f128609b41378dcd04ae283c5198248847f186430b9167005a35dc004847f096e121c3408dd30d5e17bc235834482b3025c3af8a5d080e07041e081588233025c30c861722ce0b0c6e8875f14ba101c0e08119001e004428c4119812e1d7c52e86190c2e459c1618dd1080e07041e081191b1a05664e385188233186430b9167012e05646bb800509ea07cc16d82c31ba213a422380f703aa1d7c1e08a5b09fe0de408e8287057a145423f84871ba60d341788119047e0a4440089850711145604b875f14ba101c1f68943109209bc3e08dcd186628ec6da4159800a13d40f986190c2e459c04b82c31ba213a4223875f14ba101c07b81d503820f0452d807b1b9a14644e38d8d09fe140c1bc828714c609b44ab81198c32185c8b381590d661bbc630811889eb24c416d86190c2e459c04b82c31ba213a4223875f14ba101c0e0805f03be144c3ff84e70de2212c3ec883f0ac216c42ed83ed122225143a580111b1a116c25b800f09ea35dc4b8897f0bba166a27ac47f090e374c47a829d0106052c6ee83271b9912de23f8009005a11546bb84871ba5111e0e080970ebe297466484b303f2035428a883b0ffe423422342c3812e29740e0875f14b62204297803309c6332425984e903f21ea428a8d8d0ffe268c27f81df0e120b0a0e0c0970c32185c71991671bb5025e07e8097038212dc4f78ded09ea170c71488810a5e00cc2718cdb09d203522e1c9ef1bda07dc315801d0dae38dc8bb843585b629d20e0c5c30c72170c21a862301fa025c31581c113de37848788881111a14bc01984e30dfa17342e286fe8b9b0b0416382bb057a364c172829502aa45322e1c0fd012e1b5400e85c30b9a1e3c25d45cd8b8607dc00e87ef20c2462c16d82bb058241fa2e2c2db1219170e00e89ef1bce2204297803309c6332c27485c489eb20ec42090610fea12ee0fb87a3231511de00a876f0c6e0b6c44b86790575119e019841d07fe130c03a807122de007c02c44498b0215dc27784e2886b025c31581b31c6618a41e080fd0da61b5471a8e2713de22046f58009006600e40fb89830dfa36146fd80150ff1070617b8852812f070407e85d314b2025c66c82618066220204bc1c1012e09842e98a59003a1d6c07e81f51102002401c8d850da638d44c18a9684c3070407e89ef1bd507063ad81c10daa29620e0c61d01fa07046c18225807222020e0c1c10e06187407e8097003a1d6c39e87910ffe204c11288ed1bf1089619d8448838327bc07e415f8b22170a086c74f180903f602a80fd0e71025e04b861d0c46381a07ec05500a203f4086847700761c3c28b82f5126a0aec01882c10dfa05064f38ac316f1043607e805500a20074203810d1c5200ec17a8db1126a231c2d180310e22210c66d81fb09e9043602a80510daa0bd449a82bb00620b0466a81690db61aaa07ec05500a23854708862305ea385c7008935057613ac01882c102d2334207dc84b107e19ec1f740b98d8a1ac202ac05500a638543118e0080a7014402a8987006e00c41a782c1023e1c3c0d980531c12336430f8e2d13ce1fbc3f990750f4a21842e686e480a70b0417a861d0c4610d44e18e07199e05040fd89e7081600543f790750f4a0fbc029851301f901560288055013b00c44c340698dba18da02ac06900a20d3c13480550572014417a82bf063e0b042ce89db013a18744e1405580a20d3c1348055228a0bd440482bf063e261c01b8009058201a408f8a3b013a18744e18c5d0282) (q (ReplayFast.packedGroup 6 0xcc0c581a7083a0ffa2e1c4070cd511b623083ce83d311fc0f4442b885611b22d7c61b0e421ec226ccf2b0da63ca21e2c76511a2155c3d842e785ce0fbc26b84db0b5e0f12173c843108e20e442e83c509b2110a060c1df080e0b9a037c0c100dd15be2b782bc8b7f102c2068e00853f147c14f45a5a18e077a2cccec500323dd2251c63f1381123e1ea914887c3196434d41178826123c08b84a307c116266968d6103ee34822c3c7b90b021392228c65f08a21244510457d804e1194282816f07bd0f8630b83e08947000c1ff44598aaa128a22bc57708b1111e28080db0316111c27344558cbe115422b849101b513be2dc84ee8ab7139c271858509dd14d60c5855113a114a605680af006a149e8a7819a8a4b009c07a44f5898a10c2229c54d1245088e28f8529089a13d4111861708a513d628f848f124a036c27244538a52147c2268453082613d45fd44538a52147c226892501b6114a111c11701b61142101ce27040637520f6c7ad226e0cb419981ed044509fe13f81728a33008c2a7854d14391456011802d084e0314037450f8a0a12da261c4c30abd13d600183e0896f008c20c848b07be15cc04f449b849a437216fc4950cba1c9419d86af0d6e132c365842105bd124e0b982790d961aca1d9c24d0765122e2098033158e12f45fd44718a6a26d20a4c14901e911b6213818a889b11b44a34387864e0794408814a82730e1c8ba8138888f175c2ef8450882f01f42494415831606b429684e687ef218c420844309b241da1e9c8630ca10f3e297869d21e10e3e01380330832302c07288b0817343c429780b909c50dce28b879886cf432447742eb8daa1b5c7fe42a98dae3d02140cde1199e07e470342718daa336a08dc6d51ebd037636a8ea4811b023408d80cb8dae1b5471b408d877a126c06e89770cbe114400483ff098a0e3c0408af3011a0f4c8b382eb1661023604680cb093603744bb82710cbe1144004828107fd03761de82a914320aa408d80dd0102032c004838f0bae1664302849b0106197c1de861b0c4219dc175c6ef17a20baa154c11b01ba02040658009071e126c041865f05520d9c35c86af0dde1db415f8bd106810d9e6ea8df71c5638a47138dc10e6e080c33980b685530374040800901060aa43cd838f0936197c1de82eb87fe153c30d83150dde0bac3574315857e0aec4c28c5d0de50bae172836514090aa606e8009071e126c041865f062a2f4437786b713de2002138c01d1ba9080e1268df681bb023406e836704060fdc24d865f08aa16cc13880330552032c1e08315079e1624175847d07f6131c35986af0f661ba41b943f786ce0f4e32f83bd24350f3e24d865f08aa16cc154811b062a149c2cc83fb0bb61adc35786c90c861f8c37a4203879e126c32f84550b66032c08d82030b310f3e1b3849b0cbe11542d985d707f609dc4d7436781ba126c32f84550b66116c154808d0196046c18a83bd06ce3f1c74b9049079e204c1e98fef07ee25942cc43f78bb616921e9c26f104e434c7ce831f0c3644543ae87b71dc50f3e04680cb04e200cc4558d6086cf032c138803302360d9c1c5cd670da635921b3c08d0cbe126c22a845b1065037633480dc83d31f7458a83d281bb00f44d7408d8196023206dc58113e1023604689031b55023604680dd01b611bc70240db811a037408d849b0cbe11542288009071e175c43385b101b6230206ec1e901b90d1e238836683d307a432f849b001225dc22a85810aee11ac0c5851f09c507a624d865f179207a4004897708aa0d1c2c0836788d6062a0f4c49b0cbe0ffc1c7852909be0d9c228408d811a032e24d865f0196115400480dd8a5e0e3a065c49b0a5e0e3c1fd8009098a25dc2c083670f71023624d808d019625dc00483ff071e381406e81e90bc21692065c08d0936197c2d980cb0b120e2c08b83ce8717046c127c5ed2035080e2c485b3077a080c87f421f898e11f2065c08d0b66046c2cc85fd0bb6169406e847c811b389c702849b0cbe114408d845500120e3c2eb88670b6a16c430280f701020c541c5847b043e03742af824f1622032c3748d8104ca02340bf8dc0811b10540468a4b14a20fdc5274415941a284450983f78dc238a2046c66f0ce2295c48d8a65011a2cac50d43cf83d214940c543a18d0206221adc7d11d99046e24d811b0012226c2be865f08aa161c1ad818b07420fdc2ad88d08743126c1fd849b0236002444d857d0b0e197c22a89b506b7131c0c4411b8cbe126c1c7811b01ba1e6c1ff854f1a520d6c2be84510b7e24da1adc18b08fa175c228411b89360ffc1c7854f0cbe26fc08d8117079e188c59884510ece0e8208dc49b07fe26fc1de811b142a1b420edc6d51a8d046e4df849b07fe0e3c2a7827103b6197c314811b0b0e11342be818b099610543598c3106b62d3a1f2cdcf002a333a1e9c1f90c690e4e474817286f307d4470437193b235ea16ec22f049a373a10fc005000609c2089c24d1776046206ec49b082e187c06e811317ed08068b48267055a1aca06ec65f093603720ffc1ff040205ca0d2c07d08de087c0d283e5160e143a161c24d003a118424582c3058222745a182bc8587118433a42a3879646ac41e82c10cf9038600480e0852337f4104cddb049a38ca0cac07d136202a425085b310f208240ca859884c7) (ReplayFast.packedGroup 6 0x47c02982b90875082e17a898704d20afc018820b0681047e0fd89e503f6047c02982f5130e09a415f8031041616741a0420b87360e741bb8968823f047c2ce8052823f07ec02980b9023e135c6df82f5069e261c1348247057e082c16080370a260d041bb848d03e623843f79075114e337c1f7411f823e3c9226bcdbf077e159426b411f80a6047c1df8dbf05ea0d3c4c38269048e0afc1058003006e276c289852b0682342c47e8e4b0de60e6c1bb8409090e123416c863f0c36307c274864283f70ae4029411f8a66047a034c1fb0fe6225403489e68c5b15e463e45fd8e9e05ca2edc0190f211426004898280a7014c6db4471880e0fb4549884709d221745ee84e488cf418483a87650cba077c0ee82db04da43cc3ab86b6836b252c16c405380a605b636a8dc680b30cac20c816d08ce45bc23880590a122b1c0da841b126d171e36b8f4a8a6f14bc1f9834486a3009c282885f0f9a138c28d852b0c710d1629790f109c613f4030914880a736d41a28dc100a6371c0c8c6d31b9102d61238bd10a420c52030c5db0f61014e1a880b507721a740c8805300c214dc2e340619b7e16ec12682f30cba1d941f985610b0615e4395806108560c7c3e38ac68b8f36fc79782f30ac2160c2bc842b07e6144c29080610f3206b45638e4d0aeb12643d043f3878a138a029cf4700a643b21d9c8f10889064605a869d0b760d441dc819107e60ecc29bc66508ef1d942f143b38a6e16ec179865d0eca1cac18f83b31a1a201c16d8091048d0ece0fb8015076607dc79b882508ee1bec36e836b05b61bfa29bc5bb1a2607d400a865d0eca178c3958f33063e0eca1f9cf551e8e3d6c68a81f7081643b423b86fb0db2234454583f30da113ee184832509e30b6c3284345816a0d446da83451b81136619d8144868b36fc29790f114ee091c271856105b613f43d885db068a4524209872513220af423f82c1088a1bfc42d90610d0112ee63b88a686a30d4405a82cb0235100e03d908086a302d41a882cb0876187c1a486a7033a100c25d8019164a09341ed86d31eb912ee75686d31d550d4626c82cb8c3e0b2a17dc61f06920aec15f8bd105f502d61a880b502371b5c08d435186a202d44f24351816a12ec21d42fd85ee14dc17e8351106112ee25d80b509b200746df8a351eba1b4c7ad44d79e8e0a8c79744bb816a136426b84f1087600743348363097613ec0fb8a8489f729847ac44f18876030629780c089af02d430e8363087512ee7a586d31e9110ee7a986d31ea1100e79c86d31e6d030627384e3076a452442b8991179217f4019843a816b02d406088b48697135c46240c1818202d431686d5003a3d5c3c1800120c21fb425d40c1816a18b46df80c10ce22062149c561126d097e59286970211030630e84010cae187405e8dbf0fe21b542568f48816b0a4c05a8f3d1e4e097c7a187651e9a3d4406082db145e0aea060c1f7003a030436f893c84bf3d340fb8dbf0776097c7a790ed0696093484f90dd0ce5097e1dd801d0cae186c12f8f3108da3d3212fcf511e9a07dc00e825f13fa3aa212fc7651e9a268c495825f05b60bc449e817305820e2448384a71ca102d61498db508061c4c05a86291e7619a402940fb8eca17741c685130a4211fc1d684c1017709b42ca40b59b7e0a4c6da84030e2613c405d84fb146e00747a3840701f6239c05a807b1ca502ee27d8575054602ea2baca891e8d13ee51b8f5489e313c438944f385b60c22260c6170cfe13040d6872889e319a402a446d8cf20c2213ac53304e9100e1498db50a5e1c4c13090f109e211b46878015080513c6314871288db007429790f104c2100e12382db12621bc439282bd05821bfc49e8d1285271c2c6df846d1e7a3c9c6118c251ea2100c7a184f11e9e0a4c798866506762532278c61d095a100479844ad8c3a1d9436084fb0c5e11fc13688b7101a216c11989fb0889100e6128c230e1636fc1dd84371e9e14f4149834b9e620c2419d834b00122072149c461052620fc43084031632208c22184f109e612b42e3857488db36d4236871300aa36fc51b8dba88db36fc6da852f0632220400480390d56260c2368f2d1a1e393c157c24d04de0abc41346ab87623712236c01d08d9178e2dd87ba8803100418442afa1662cba039c2af0d2220d42f180728d4f0ee407c413d827a196234ec3b90c46310a34dc24b094b12c425284728d1b07dc6e14681a316344a33ec24b048519ee839831f046519e616d833b057a0b0449e42a3849a118400e82a28ce739443f98039103d19c6230801d0f260fda200c8e306950a8e4c4911705450a7e01c829f080119be160837881773cd47998f2f08c207dc4ae80ba8cd7116c325465985760afc16088fa8ca30b0437f464b849611ca2e9c91f22290bee5db82fb0ba50416050833302090bee38382d8855f25643b182af061a087208fc3bf0f9a0bec08f84e70df2186c2ed8721229113be4678bf3050e08541f1842d014e05e427784c900e9123e0128918848f139c27186f90bb6091a13ac4e709c60bdc13a90f3091d190e272851b0e4e18e62db859a8bdb0efc2f6861a8c331b240b9442f8a461054514812d085d17b65e882bf0ba71bcc391866113b5173646f89f881ab035449d87dc853f0a7c1ff4395872a45222e2c1ad124d0e7e311839e883b)))) (q (q (ReplayFast.packedGroup 6 0x375c1a1884308a220e422d8a86811f05b405180a50b1a16e42f28e5709ce144c16e8ef3086a023a16ec0a3021e05b42f280a51cae1634273851304de1e44452881308fe0b742f08f848bcb1a0405245b9814a0ef42b284478b1a0bca0b6c16d014637420b6ca6b0149043e05280a30d5a3732052c10f014605b42dc80a51e4d043e051816d0b72043c79343b7913e1caa143c02d0a19028e14380a5050e24a4051816d1b810a1e0878287014605b42f28dc11aea1634331826f1b76139c27281810852144c111854d000a36f414e844708fe0edc34683ac8bcb028c2f246ab92fa0a722f0ca3f053a148c29683468b270294087450d8a1a00d4355416d8bc202940b641658a260b6c2d240a58b261af403e83bd02ca0cf4052918689e3299c278919a8bc3043c0b6c5e102d9043e04085930d7a198c08741678a1637cc3528d7e821f043c0b345e58fbe36e20b3c33d02ce17943994167a3360cf459d816680ef09bc03b410f8102164c1de816523360cf4007810f02cd1aae2508961136119c63a48dce8cb324e41e28603026a05da323ccc900263632033c17d00cd184e0bf86e28c1b10d45ec45e181460c722dcc0a309ab375418ec6d51bb50a5e3d791a084170c7431b41a580323b020a4c4e909aa05220bac47f0c8d03f678986931c8d028e3ef80a281cb092c54c40a381ca03f40d2807d1252082c6cc81750146335410187e48417039449480fd034a198c00c87910fe62edc71281f7159e38a20d2c0fd01ca01f410581a5014613d20d2c20b01fa03940d2801909ea01f4043877b09161c020d2c20b09a603f4072807d052e004400a8cc7005a2bd40d284f4852f122c6cd420b8bc203f6072820b01fa24a470285b9003a24a403e83bd1b320a5c0718cd48b7324a44d8845b0ad71edc71440fd841619cc1f386510cc600741de8b25049a03f430d42978cc607d420482970fe61ffc520837881cb1f7c07282870ad6360c6be81f70c1a36042c6885f1ae616e46c3460d911e15ae072828704160f9c2b5860d0ce21d0407e824d0fce0aa416d861300321962309ce250c26366a338c74105521b543a846138b1a217a306c56b04de0394143820b07ce381c54e87fb20e60b7407e87408ad703942b58df903ee19446fb858d10be36446fe85b9803227f22b5c0e5050e08ac2458fd4885311a42dc846f0ad5039614386630ce2039435584290bc3198c5db4429850e09bc2148cce81cb184c14380e50d550e8678883a11d99018e17b806281cb198c183801100322edc072456b8b1a28fc2f0845281cb198c7028d930b1a060451f860d125631f42b580090a26057c2178da704c60b6c4c582bb01ca094a355c2870cc62edc6f845e18bc2263a345c01503ea1e443ff867f83be0b6c15d82c10b51184e14386128ce32edc6be46138cc62edc33942878fbe0a1c3098a4903ee07d466b4613850e082c338801d0d021e4c3c88783109a1ffc3d28d8119aa184600e81f50c22102430942878fbe082c33f82870d161aac00e86808d5700743c887ff1b0209bc54e8e248d170a1c33f801d04161a0434546978a2613a44eb468b9fde07dc2338782850f082c33f868b077a10dc331861b0d2e16342e589731316139c0c0860d09a2148400280090e761bbc19882bb02be0a1c38f83ab13991a5e1018696874329f417b83a08d2f0074592468b803a1a046fb468790261ffc47646818b1a139427484e70a262294646847f08b60a7233fca4903ee1d14338c01d0f221ffc331867f0ce20dc483d82c105762d3c16d82f105ca05cc0f086c90d0d19c63a0801d0f22204c3ff86d50ce237f233fc3bd086d19e600e86738daa382a338c26f104e2a743ad420b811a082a328c6d51bf9190e00e8e068c7f1b5474f46399f9e39dc80190050c5f07dc24d44f5936212843d043778cc60ef41bb420b8416136e36a8e16891707dc521443b83ee1fe21d0c063057d038e01680e285f7001463e807309ea1142154c1f7093600f2115c01d1be1082e105822b011a0aa474280a9136216cc25083bd0cc6186c30f861d08fa1b1c0c442a987421d04315861f10da400412689b68457198c105858d07622edc87889291afe1ab46f986ad0a1616343318e01003a09bc2dd8731063e08ac406880b20c21fb45ec8a95037d082e046820b05520bec1d0c7df1fb90dde345861a85f7198c1de861b05f63a144d884a107421e8217dc1f7093640c43118a9120010aa62c687410c1a28fc2a682a9126e262c11f85bb068e1142154c3d70a021142105c08d1c2507ee0fb840b02822a5402f41af80f60a2457e411b914a136c86b406997ca01a2029c48b035d00c6029859d03f6046c0fd803100a6082c21d423b83e61232105c2f505f6082a08fc6c10d2900c6018811f00a60ae4154403180a61674018862f003a014c17a82bb057e2f44160834106ee05360a6848c806300c43428052806318bc11d811f00a636fc018801d05ea0aec15f82c1063e1e4c83f81f3091a09b486a8f3507ef11841fb4031803a36fc32b83e70076261c2e38031006e18743c485f311ce3912317c11f03f6224a2e3c9870016186a11dc053023e08ec4f785c6847718bc00e805304761a144c3803f1e5e2c847a3423b80a618bc17a89870576002c018803f058210dc688823b1e8918be79289ef00a5135e1258b16823f) (ReplayFast.packedGroup 6 0x22c27143738d0e3c1a033c06706631e4424586871fbd0bf61c690ec80cf011c03380e58c3e1c4a033c047011e039403382938762380451a8e1483bb1e4c3c3907305261e441d881dc8533095c15e429387a61a4c7e741dd8d0e3f820b6c3bf010a29f20b2c62b077e28d47f088711885028e316802f014503960338e0e814704b4177842f0799019e297831880b318ac7ed826f0f0e41cc876882710dd011e02380591b01018e087831f08ce426202cc88f008f028c00c8059008e366400e8e0500c6199419d830912560af416d830b1c4a0b048c582790fee090c3f680e480c719945db4047811e028c02c804700c60f9c0338487059605940db856107721d94876823f14721a742b485ce82cb0f9c04785991fde1d944d1823f03ee0594541406787723f9c137865d176e40ec54e87fb20e6209c07c903c80c70f9c00a801d03aa402c7e98c4b1a82183c343884b0f5e229c8d080950a26019c788404780b2028c00a813f011e018c32e80471a662edc34e816d0936358a023c019011e0b2c02381dd010a235a0eecfdd205e07dc24d869d2061011e16580471da5018e00a8019003a04fc8008fd31d9a35041dd892b0066197429e832b0eca268c4b983a1102e207420e817302fe0c7c30283af08fe2ffc1c48b3080b3028c00c808f00b20774031856d05320dcc19882931b150a66051805900c615b40db8373011e077432e82fd119506de243826f036d018e031808f014601640ee80191b2e0a4e19d892b0d3a043a031c08f014601640ee81d500320054031826f052619745db82990eca268c54182db23620a9a198c65d05fb2edc51c42998cba2edc1dc83e71dba43b451c823f03ee1a744a786eb07590a4e1f38513047f0ee4876893911220e7a031c65d1a623b0c4d1876500c62edc11f8a831e0a0b6c30982a680c70ee40668063110908fe1dc85130a2e3c142a2888483bb00740ee833b1c0615b41b980cd1b4d06de3478445036e216c8308abc83bb00740a584870ada0ecc6f8414b803a27fa087c7650cba04060e1872b0b6a1d6202cc65d0eca016419d8401057a025c33490ba80b3023c05181010eca04fc0ea80590ada043c353814b008e0774137823f13462a0c16d82a708fe22ec347885b036e425211fc0150032075467f84790935077600a8916829728e4353876500320754457814b13462a0c153889122aa24e20a5ced50c5e3b5a087c0a3011e040402c801500320074087853d0c5215b409f81d5029609bc0ed853d0eca00cc195881d0f620a6418f8091219611fc153414b8eca258c29e813f1a5e3b047818033065624ac40e87b1062a0c7c28982db0fa5043e00e85c880b3028c00a801d027e023c08786a7029637d40238d5b0c5e3562023c3b921da28e4019832b083229dc40e83ff066e0cc402c8315008e167c2ca414ba04e3f6c3179028821f1d9409f808f201a3ffc69f8fd103ee14f44b18033065609bc0ee8f0f103a205c3ff831f083a1f6411f82930295040632e801d027e2edc080898306761004004881d1c01040600e8015020215b432e8bb7003204fc087846d0a7a0bf44f9826f090633dc6a28d031256268c4b98435142d120e0198bff103a11fc318446d8cba2edc00c801d200a3f3c764826f049a24ac4d189730d1e10d60b9847f05bb1b240c4410f8cba2edc00e84291c01040632e8bb71c05028e0878d810146023c0878e1b090e1e2c3c1848b11ce01dc3e09061080a0b747f7898306760c240028009019a0b6c78e81df02fe04040f9912302d90b764738405178a144c3c1906107ce19743b2846721e607cc16d82e505e212c40f0826d0b2a1adc36386c9095605cc2fc8b4f1f7230120a3c02700e629f203bc26f21ae01dc0a390d4837707cc34d410f821e023c0dd848b0c7d06ee3f587910ffe06ec3c98863117611fc32e81d50eca062415386b70d92278c15f410f811e028c3c887ff021e06ee332833b06120af40b3c2db058207841368434821f1e44343879310c6228c24388ba81e73a445908e6e814b2bc481540a3814a3604052810f01460b2c7138e2503ee126c2368df6814b043c05180a505961e443f98d8303ee41fc0dd82c1064a0dc2052c10f0146023c05281670f26218c3c888130ffe03cc29e80970d2622ec23f855f0ca20cec18482bd05b60b042d4893d19ad03ce70f8e1d0d2607dc0798df482cf187c29e40a5821e028c16587910ffe059c0528e1282db07540fa8588821f1a7405140f3a11a0c22052c66d0611028e1ec816d011e029405182dd1b022e6470d8b9d1c4e1e44230878b0f261fcc6468c3b0f82218c27484050a82110c22085670ac611fc241888323ae0ffc087868907f6000c1608dab0a26200c07942dd811e0eec3c9886305ba1f3c04b90ec814719a4051454d812e11461dd89aa886b19f483d4429877610da0c0c6d520890296052816d0302366405184610ad506060478e1a814b05b405286d503021e4c43187cf081f1d6c29e40a582da023c0528d9685f7023c16ec6d51c4106060fb8a4882db136c708410f8b520f1c20740a58daa388459a80a3812e14f2047c0a512520294051808f11ea0602047c08f014a163427284fd0a0210a4228408f82da0f9c08780a50b1a028c0ea808f1aee19c463e84e709ca060428984e90a9a16e416e83e505f63bcc21a826285bb)) (q (ReplayFast.packedGroup 6 0x11c02c8127012a019c07981470c5a1e4c245886319d639ec282885f0ac2160c1688442828f0efc2458a351d3a43b41f980bf0719019e03380f3828e0efc49585650e26092452a847f0312268c30c409580b2025400c8d72812b016404a848b1b050256047804700b20254079816d01ca35f20b6c04700b228d41d88d8481e70efc673879101e61ffc3328983064a0cec184800500120b6c18581e103be274c13681f302d9059e00c848a828f0efc0b380f38aca03ca093c059008e023c0db814700ee011c0478059036e049c3168147076214ec00a8be5033a1fcc1bc87130582092415e852f21e2234416f85830a69049e0a38127027e06f2093c147076214ec00a81f5024e03cc0c68b5d0f2206741e987f3159e3a820c6ce3b1c7e0a8c71c4147802a063474181d9002a0efc0d48a35028d07660fa80150f221fcc5678e8a836f01646628059008e09846bf41a99c7a24bc73b419d876239f40938b211cd506362458e86828f10dc744406789163a3a02cc04700ce01640ce818d002a00740478cd3028e0f920cec05900ce011c0c6819d0c5a0054008813f0352141427181b7061226540bb41b7869233341548cd6835300741f2419d8c5a023c00e8015125e34f40d88d03033a049c697419d876235141378a1708fe1c4c878819784ee26420c6c06700b2045600c8015198d03f6311834880ef14bc1f94073834e264202cc78320c21e943c9884d022a019c023808f00b201cc0ce8487114e01dc2898465032e184448e84fb1fa901ce3c1906100e607d433f407381461e1c83983bf00e6059c69840738d2615946ad4059808e0454033808f00e607d402c878320c2122c27d83310c1216a416082bb057a0b6c18f81d9031a09bc7834073811e011c033811500b206742458d4f0a7a049c69a80770d4a11fc1c6899e80b324bc03981f500b21e0c83084fb03ba0ec40d880fd04de06a486a40fd89f61e1c83985a905820aec15e82db063e063407e8a351e1101ce4978059125606dc1d88127043a09bc03990d4843b34bc51a8d36836f0efc69e8a350aca354202cc78720e606dc0fa878320c201640d885a905820aec15e832505b60c7c0ec818d04de3c1202cc7910fe60efc02c8fff0cde0c920dbcd4b0762356c3498d31024f049c4c14115836e011c0518114832f059c2458d34822b019c08a8047043a04fc0cb848b03ea1e0c830879104ae14c42d482c105760af419282db063e06341b942578d0e077c2798fde843b04540338047027e023c2458d4f037b14dc09141b7811e019c08a819d8f221fcc0ce81f5037a0b043c1906109160aec19282db22a63fa20cec48b1ab1045608a8047077e04fc047865d0aca09d42dd82fd0eca1eea08ac047022a14ec02381238a5e196c40284e281fb03f47814115808e0394047804700ce0a4c0ce83b1036e1e1c839852f09c6139c09180090006087430f811521c1087680789830d263f420dbc1b70f26210429784e309ce048c2748561001229e420283fb08fe1de441b8df4836f06c47538d050b520b1c78d419d9da2352c0fa8be50fe62b3c81541218cba1d944de85948117022c2978a76812700bc29987cd02422342039c31f021d019e0398067008e023c18482db012606dc00e821d1c06121c0ce864303ee169428983f2843b0c2419d83250a0a0d2411484e30dde095a0e0c5470af90676495833b077e15940874093808e01cc192830906160b6c4c18009000a0cec3328067011e07540db801d0032364c6cb848709120e641d281c106be28ac13684970af207840ce842b0ffe087403887af012506de0b3807282db2fb412141478a0a217c53d84e280e7019c023808f065618b40a3801d00e606dc0b6828d0a0a217c27185610b06144c21f82d1885632b2146c3bf1faa07dc07dd0ed01f618a20b6c487125604fc1df892f02da3c0c0bf856505e6043c2b0878c80e7051c00e80470c5a04fc0cb808f051a01cc6fa82d10a0a217c11484e30a260b74131c26305b6024216ecf170c5e3c62168c26f077e40340fb8a9d0ff641cc349900f01f643b2146c92b077e04fc497816d1fa23c3c13787130aca09248078a17120e11fc168817585ba05ca0a3c047014605d2039c3bf03aa0f3403981470a5a10aa0bac047011e05d41b54073803e0f9c1df81d5079a29f434883290a2601cc16d828c82eb24ac09f816d07120e7c38987830f0e41848398bd90d260b6c78c8175106d0e7e1df856487130efc7828565021e0bcc18f89668657019c023808f065600646cb8d91036f06dc343856110961e04273432b808e019c051832b011e0dae3c1848b20c218347f4432b80ce011c04a82fd81460efc047878b0f061f5c830856505fa2f6416d82bb17a20b64383836a85fb16ec32e8f050eca0edc17940a3890e295204ac13f011e09d40234067808e019c00e8019012a098433283091c023654282822909c61bbc2f14095812a098402340538a0a014a04ac06700320074023813f01460b346ca862d012a1414114885f0b0610ac56385470f4102561df86391f9e3c34137868702fe1ebc04a847f05f90b360478274814704fc0cb83bf03aa028c6ca892f1f9e3c3413787130aca401450b847f0eca0a9c16640a381463652033c06702cf0c94184833b0cca1e0c830816680cf011c1308066811700cc878852f0656) (q (ReplayFast.packedGroup 6 0x23c083848b024e1e0c590813b0a2e17cc2028165006201e48cd80a505b6013466b41658a2e0c142d586d508b613a43ad83dc82772c84245801f02d9049e1dc8b2101f240fa083c01f091637e2043c149010e19e42454087803e021c00e89f6810f060c28b8165003e011c043808f024e00c403c919b067a0b6c4648b210be61e443c18787114a1ffc3df804d10ba11fc24281e1020e09b40be818f016646643f4802d0ac221946a1819d0276110a093c517024e1e4c2d585f3114a068c7ea8c7b10c612142408b2107fa0da20c1c01f0c8623240c0cb2102db384c2a68e2c82cb007c04787b482931d1c0a3c01f1471049e00e814881cb01e405240bb803a006476540519aba1b546ab401f803e0c0c00f80670596014400e83d880a3049c1ec801f14ce0b045928103028d007e023844b00a2007c05d80e5008e014400e81650ba224ac4b989a3038205ca0b2c051003a0064023801f01760efc6c9892b0e261594124826502be268c0c2817281770b2c0b640518596011c225805101760efc21b814b9be22c847044051808e112c028409785ca0d92028c051017628d404b871280a3014405d83e7011e052c5908df48297015438940bb808e112c047801f00a2052c05d8fd3164212b480b40bb803e02ec0c18df681771e443ff80ba8297402c7f3879116421ffc81e80bb8d82040c16082bb05b602ec0f041038f26210483d81bb20fd01460288181008d0146028814b008e040c22581651f9e0efc2b2821c82cb0efc2b2865d02ca0a8c6a881f50eca0bcc2b090d7053622b2081c0510296007c02390011a9a040c332807b0645040e00f8d4d03ea3f7432e8765035240c41618719020506a600f8d4d1fba1b0421b861d0cba011c0ea8b250b521e4c12f824b0582210423f84a505762ebc4874051803e01440d483190a5e38120d4ce0100a3011c2258051063214bc00f8df7003e10a40c1c203164901460a5801f008e07540c18713146a01420c1c7931082218c32e862b1fba2c84592886d2062092c3608049094a1a54147827d043217f20a5c0470896023c023801f0296060c0c08d4b204a07d41df8565205204f6126813c83073f9c1128fda8297023c023887d1c1d02961dc90b8803f06dc00f82cb0306029400a801d011e011c0a581a903b5070613e81bd8d9216520d4c92b044e12b413289a312e605cc10b8185818609f436482b48307029400e84d3008e136c0d483d882eb09f40b940a580320074269865d176e0d6a00fc1b7011e00c402381bd014a05d400f41818a7a129c210863b031105d62b6892b21ae11fc4d1897302e9007e0e1865d176e24ac360856503b2002c3458d3f003e3c3c2f988f7080a11fc0c281830a9502960478031014a0524115862b16421b543ad853d207105262b681c0814b02943c98a49164221040f981810f0e1f5432b861d094a12c41d3824b080a41ec46283c9058226640a440a5814a2c840c0401f803e0772052c92b08521b042b287931082029420284b103e641fc160856f0a9616520eec12d05de28a410b80c300d906f60478031036e06f40ee8b21045619745db877c84570c1422d856d21ae11fc3c88813030a135c239421d964240120eec1bd011e06dc0ee81c39642070a0eec6a713fd076632b8429176e3ffa0e1c65d176e403a0dec08f006206dc17d856d0382023c01882fb0ada011c0e181bd09da076401c881a83b315b4276908f08b621a40ec8a4d1aa1076636a8d530c961f920dec1bd085207644348a4d19fd076601c862b09d61e4c43d840e8387023c01882fb038613b426d83190a2616aa0e1cd95085226cc59241c1833a0c141e1834a837b33e43f283050496093422d84731dad06de023844b0ca106a601c8796833b1e4c86b8873108213741f48a78831b00646cc416d803a381202ccc750b9d011e04780470062019c02c8095911e360202cc08f008e00c4533919b05b60b04033830300b2007404a81f703be1fdc3f68a9907b21a740a3c2030daa0a42093c6511bed025604780470062466c16d806700b2005400c8127012a051c321816d0fce093482486d520a505b6533919b0616075431186870ea6366c709838f19ad051e1818df8812b023c023803100b202540a382cb23360b6c137816d003a38220a3c08f008e00c41658146812b023c023803100b2195c0c68bb70852049c00e80951c01063632b808f008e00c45db8147860608aa093d19b05b60c0c00e8e1d024e051c1378e1f02db09345ea4147803a0b2c7e841278c3a4404876405980b2049c04780470062299c8cd82c105b6051c49e808f008e00c419e919b060607540b68e8e828f023c02380310606299c160919b05b624f40a3833d03aa05b63b281c3054e158406b4147a07e3fa485b8692824f023c023803123360b6c533830b067a195c3b282f10e561d3c0b986c5046e1652079c65d0eca0d840874095890e1b0430e826f116e203442d822f0cd6110202cc08f008e00c404a865d00b10256047804700620cf48cd830303aa159436082f1038616540c4858b10022e342a54067a1d61644533919b067a08f4396830b05b21d3c2dd405994ce0cf421140478d16049c02c8047012a019c00e80f30c5a0f9c0ea8d7d0a0a217c1a484e30c2e188c3b280910bc6070415340f380ce007402c8047012a24bc6be4067811e) (ReplayFast.packedGroup 6 0x7f66be801b1ae506a60d48ce1003a33920d4c015002e395a0d1cd77002a33120c7c01711fa332a0c2cd1b1ec1035e313834880ab015406b81818a5e0eec27384e3030214ec31384fd0b5d06060c0807681af015421e86090a5e22344ba888121e200cc2b08185030203040ce80d7031d067616b9115032f055414a41858a7606a20b8c18101820604446852f09c60eec30d848f1042063c0b586a90de104ae13780d480ab015403b80550a76048e389852f21e205c409184e3092a13fc0954055887a068c06080550a5e06140ce81971cad06760ce8185834610f402a81850352052a0fdc6d31d01068e02a81dd00aa14ec0c2814b9d021b4c73f4055829610f402a81a903ce06761e784610346376202ac43d029606a402a8185033906a6060852f032f065c1a481a8833b10f406080b5038610ec703414b829614ec0ce81e79f0e1b4c7c4419d8a5e10f4878856103ce0ed43c988410339079e06b8096836f138c0db84ff107a069c839809703ca00c20ddc52f077643fc05a83b502e1052e297853b21e2138c2d88561029606ec28841dd9cbe1b4c73041db876a06720eccefb0da63bf20e1cfd70da63f620a5c3bb0aca139c27185b109fe069c1fd82770f26186c4208661036e052a0e0c461182d065e29790f109c603042bd84fd07a201ca0b8d0f10a5e138c2d88196817307342ae817280ff0ce403f828502e215746014055817201520c4c6570086186a02ac05500ee06220ddc0d71791060e03390eb142a060a0dbc4e3033a06c627f81a68353139c271818f0b6213f40d3418f89ce138c1fd85b10b0a2f240c7818a834700f4228419d89c620ac1fd41898b96015421e818901830d140604189831214bc44090f109c600242b0858521ae11fc4c88bc9010e063e209837e816b198405a418983120b247df86d31f79062629790f109c6158427490d70f2611fc4208af71321061629790f109c6158427490d70f2611fc4208afb1321060e2c8833d0b761cb202ac0550a7606061dd921b0a5e1884247865b0e0a107c0f386f080ab18ac02a852f0e26139c2b0857921ae11fc13b83fa82fb1984249417b8eca0a9a031c5f900c505b6113820281b30ba406c412b864204aa048c5f90121059e305851882cb00743a4414982b609d20a3c46f07c1003e1df800e808719a4021413b89660f92093c6670c79045e25f89ac822711a408b401f8366007a083c017134103ee30584ce817b39cc3698e7480ab015405c8de8816b467c2d3837d1565015629d8055017210f41df8565016a03ec05e852f09ce138c1da83fb0ac216c42028277213643fc7d940fb877e159451a8f68817b03ec3308a3b017903ee1df8565146a3eca05ac3bf0aca015405c843d1f5a3efc7dd8661017a28ec018879310c642a443f4055817201547e586d31f91015605c843d036203ec72a8f6d1de2015405a803081f710f40d880b9016a00c429784e3076a13a487083fb01f610145c08a7881f73bfc7df80551cc502d605a847f0a5e16b427340b58a5e025e27184e707f615542c2857b08e902462da836d09c9021e0c5857b09c216f40b040638af617fc0b04055864e272a026c1f9151900e66ea801f810e0f9c01c80f7003e011c047804d00ce018c008801d0032005404b81f7020e02d407d83490c46092442f85830a0a138c316892b22e601540bb851b0a4a154c099802d08560b040d68173158e044c04884bd018e09b43bf40fb809a07dc1df801f01f502d62258d93077e331c1f9876521da148405a82ff0d3a134428a81ac820f112c6c88df10a0a0d24311862d125605dc8b989c90a4a0c5415b810e812f019c00f8e071b36217c2c183490c4614143168cd702ee10ac4e48ac708361e82031c039010e122c00f804d00c62c841f38055012d039e1c68362812f0d8c716404d808e013404b801d003200546cc892b003e00441f380f71c0a33541dc802d230e25cc4d18173018607f432e827d0cb2273c29c4097803e01342458e24810f021c01c80f7008e023c04b80670916004400e8019002a039c495862d020e45cc093850500a6146a093c01d04c20f92083c08f008e007c008801d00320054073892b00ce18b4700917319a2141442f80ef0452160c4e4842b028e062a073cd951b26331c20c84b70a020a7a04bc087009a011c245801d002a3844702810719a9021e00f808f010e018c04b8181002a190c709850f19ad025e00f80970032366a04bc01f0302018e023844b003e37e201cc0970072007c023808f01ce36b40fb812702ce04ec6c5892b0c5a0d24282885f004e188c27185830a2607ec0a48d09049a018a0a4c42b013e051e2ba83de82772a246d3412788963692073c08f012e019c13a4097809a051c6d540398072011c1128da900ce0b3201cc04d003e011c0478127077600e404b8031230e039c2108ad9094e14f4278854f1402341c2bf858b0839039e533833d00f2064c56891950afe039c0bd4097808e049c01c801f011e04fc32e8ad9094e14f450085d70b2e1d940c485b50d6e301404b8090824f01347084087803e013471240598a2a062a026c0470896013400a80190022021c0a4812707ce03dc00f8047011e09c41dc84d3005a461c36a8d9f0eca43b432c869d129e15a428c8058824f005426d8271008e041e20c8420809b021c0a4801f008e))))) (q (q (q (ReplayFast.packedGroup 6 0xd04379828b050612340f9907f003a080a141c31705b224bc4e0427b8ae21e620f5c2f5057e0ae4134834f14fe26bc1a089850516255437984a30919046e03480090236027408c81eb002a0b743538d5083d701a4141811a82330bd415f831f069e0b0404e80090592046400c801503e633e40f589a304f5046e00483050b3a046a182c2b90b3a3f92164c30b05750abe89b84b883e3262c8b8816082371b4c7f14069823601a400e82b905ea0d3c15f82c1063e08ec18c411b823607c415c86d7060907c615781f1023601a400e82b90daa1e4c42683f70b461b5c751875b0caa171a157c11b05920c8408d806905921a141578e6e86431b5c74a41f18642046c4c3803f0b3a39b208dc069003a07c408d8069055e0b2436b832283e30c8415c859d03e2261a191c2b90b3a3fb2164c2c906430abc03442c985920ae418cc59d10ed0c1601d8e4885930c1415c806906321b5416486d700763c82164c2c9135d0c6636a82b90dae16747fe430580d20abc046859d115d0b2600e8793164221342d1871a855f0074141c2f5060907c601f86d71fc902ee16481f10175093e1418661156501a603482af0572093a157c2af002a0ae404e80d8855f01a42ce82ae8607081c0b942af85ea0afc18f82bb058208ec4f941598b7e381a094c1591c5501a6034809d0252005415c838a8253005415c80d98dae0aba034c09d02520c0c2ce82b90d4e0f9c06c887706320e2c2f4840b00d2413a18cc2f520920d3c185c2bf05820c7c35d41298b3a0c2a06cc2f50c3e2edc06c8207130e000c15d82bf17a2141c0b9848d06f6255437981290c8a0e5c35a430b85ea0aec16082bf063e0ae411d82ea860b0aec15f82c1063e08ee86a907f04da08ea181c9ef1c2227bc15c86d71c310a7e53d82fe8237121c08d41098f26433486a810910c60a7c125826d08c2348c0248d2485ff1d9426842fd81823e5a17dc841134d0b46043893305a10be617c849d02e50bbe0a08e708383121c20481c085d3185c1a442df9ada102480f42dd803a005469e42d1802a334a086c65d0d6204342cf4119849a32fc08c42cd849a19d2164c01d002a34fa163c0191b290b0e00c8da0855f1b546b842a9877e0a6a0dbc083004e1414162845710be18042c081b6854f0d9c1d9884d09750a7e426886310820faa14dc07d21010a4e36b8efc8523005c4a840b3800a000c2ec852701650a3601b898684ef109422942758a56156a130c19d025d08a618b82d8844b08a415f422389fa26720f4c4e50d2e139a0edc51313ad06ee1a3845481d70ef42e587cd00b601f401a80ea834f102c0d341b788f605dc4e4844c836317bc06d84ff0b0d069e0f483ec8287050c7be419d8daa1b5c7d541978dae3df206ac0d5068504ae0958dd28303112c12f41719f2605a63698f90825f3e8c3698fa08257372c091c08f022b37743698dda81ab212c34340c1880e0e1204bcf6b0c4a3f3203bc01d1b950026112800880a733743698cda808f27e445587fe8067083485f4009811a025c029822b0012025c02380330c4205c2019c09701820f9c02981150c6601dc3048f0f1e2e3c14137888109c600cc27480d51a09045604b8115018302d4060411581ee025c03b804700a614bc446897521e203042718261033a13a432d880905b6045408988db060d044e80986d32021025e0c080468117006c6cb4081802e334a03bc05313de3edc7e1852f1102138c01984e9025e34aa004c0090a7601da023c0470102002402380810a76019c29b40818226088c22484e680ab163c04085ee808f02340298609008e396c77b8f8102463e6c4f78f6500aa14bc87881bb09c60c642b08f730b62347c1378017070e06dc045803080ab048c4f78f651f023e5c29788810182138c01980b509d2347c0958f72808f014c02a822b00a601544f7804680ab014c09189ef00aa05a400e819703b602d40d8822f011714bc44090f10116138c04b857b07ea069c404855705b60b9437886a30ca607cc10d8909074a0c7c8af422f845e3fb20edc01d0f2614bc42081da832f0eec2b28053037609da0b4c3bb0aca3edc807852f03760c647e882af1a7d0156091860900aa007406080b5032e05a4137843b110200cc6ac81f5115905a67f4852f1102138c01984e91a62045454a8168832f3c047e1852f111a220487884e3006613a469581690baa0b0475e82bd1346065a02ac1231f6e403406080b500aa09d213bcfc516423eba0d8c6490a5e138c0d8809684eb10ec7e8425f9f361b4c7cc42578da63572117c6d31fd508ae74a86d31d2504567e88d310b9a3fa202ac7611c05011e73280471cb5014e115843d00120604115843d001208ac02a80110c12014c08a808684570154008843d045608bc12b808b11b1095e304848f0c4225d48788261033a03020b1c2bf13c2058a117c18104570154130813a84530aec5e8821785b20e6c1a041238a5e138c09183c4834b139c1ca84e280e7085c03941158c5a1904282885f09c6146c0bb851f18ca01be1d1910680a7182402a8011087a00cc0298419096e13f403784c309fa1712043c1150c8d01ce0d28f6e801314ec060852f0c12220487884e3001215ec2c284fd010e104c039421d9f1200546a4418f831e378210cc9c702ca364a10bc01d00363ac2101cd2f002a3dba0c2cb910309) (ReplayFast.packedGroup 6 0x13942eb82e9004e115c499817700de27240bf80da80df05ac49981d508ae1414272802702ee272406d819700dd054e2828009004e010428e82c5010a054c272405d8a0a009c271885f0a4214ac554818b07be15ec2db808501de0174162406f9266115c2828009004e1f342c3885f0a36010430582c502ee01bc5814197884e11a41ef40bb82d6141401383b909ca0d242718a3b0bae02ec201879f0a3616dc2cd87ad065a45ca05dc16b0a0a139427185d70a260d2451d861f0ac20ba40048027007e02ec2cd86050b6612ac1ef8405032e067670c86d31c2d065e1f78843109a221c864818903061e646c1418983ee2a7458a863483074104369904282ff113420b40e5999a03946dc416b819604a20b4c2eb10ed058682586d32099053636a8a3c82871e7c28641419112418483a902d2086069c6af412f99ba07e4718411b8cca136208cc01b13d104260048fe280ef01dc6f040b985c202e2081c2c71ba103ee1de829a81d703ac0a440e9877e060a048c6050121039e1468014812f007408140438c0a03ea01fcd77007e0c7400a8f670072010a039c6d51f51010e130803f801201cc04b80671e4a134c01f80151ec6039c7b885cb0086028c04782cb047e0bcc289826281cf00fc04b8665014611da04bc073012d03861df865f0c3603842c3860b08d21152070c4fd07ae115205dc933036d027624f8af280e701cc04e803f00120efc00a812b0146045487f829f047d028e3118362813b00fc00483bf002a1a9c04e823f21da144c09588cd05fd027604e825f0076050a04ec015007e1a9c7b280091ed61b4c7b6823f14f60bca04bc00902e100fe01f81150cba1d942f183bf031100fe01f8dcc80e710f400a812a80d313fc0bb4063a1920bea01fc00900d23dfc00a803f1f1e3d8c039808f1f1611841df90ed0eca134c2e581830532010c792831f02fe018a039c00900d23e4c004816900d3005408a85cb00d200ec09540698eca00fc1df90ed05320c7c0c18ef11e4605fc03484471ec901a601f8f691ec20efc876846100c71f6c2b082fe807f0024269803f1ec63e443698f930bba039c299847f0086002413783bf03061a1c14b8f24807f0efc4d58655007e17743b280e70a26148423f84c107e21ac4423826d20e604ac3cc89fb046500fe1df89ab0cd204ac01d8f6d0da6025a01dc487054d005601d80150572077201dc03b002a0ae40ce8068807700ec00a803f00e61674031407380ce093c0a1403f8076089c01f806385ea0d3c13481eb02d500fe00a8067001205c400a806714fe097c01d834f05ea0afc19a82dd060900ee03980150076397472b80091cb202744bd8ce0807701cc00a803b007e3e0c0048f7e80873be40048ef4807f00ec0398015130e00fc7c68987007e16740f58f8b013a23f40058a351f1e010c4d5403b802a00ec15c81e6807700542ce807300763dd41df81eb013a3dcc47e8d1d090e07042388f790aca3dda01dc2f500e60054051848700c600ec15f809d063e23f405d403b87ce00ea031c01500e6028c24382f5013a0afc47e831f00c602ee1b7810880c7027447e82f5057e028c243879106de204c0318f9c814716741f380a3017607ac01d40bb8146167415c8f951f3636fc1df809d11fa17c417e856506b9028e0518a7f1ba9028e7ca809d1a3e102447e838480e7005415c85c1014601cc2ce82b9032e134c1f3803b013a23f43c9884d0b4602ea01dc2f517a20afc2ce82b90076276c1a086f312aa0e6c1ce828b0aa2123429c89530bbe191435a40bb813a23f43c8881305ea0afc18f8bd105760ae419a823304da12341898173040e288a031c20700c5028e15c803b052501ce4c3803f1ba101a600a812e80c70c7c1978335046605cc136849c802b01a41a7826905ea0afc039833502c201a400a82f5057e028c05d809d03520d3c2ce831f05820efc031856506e230da031c0690a420d3c07085cb00e6018c295818b0a26050400a82f5057e028c05d809d03520ae42ce81eb063e261c00182c104d20464164811b0d861d54074856109be055428d82d9055e09b41198813101621843f68443197606fa0a0c069002a0ae400480bd9d1a1b4c74540bb8b3a0ae405e40a380d20bd415f8073066a167418f834f0582027400a80090d4e0b7417c8513014602ec08d81a30d75046e67681411d39046667381411d1d02ee00481191d11028e73682ef19c501ce00a82b90b3a01a40f582f5057e0d3c160809d04d205ac1a081a90516053200ac2b903e20274039801d002a08743698d4680e7046c034807303e2028c11381eb05ea0afc18f834f058202ec11d41f180d20d3c17a82bf00e6089c13481eb02d60cd416e82f90a260ae4353809d023607c4101801504ae357a101c2c9208e1b4c822416b857e261412382830de501ce03482f5057e09a41a78203066a01cc289816189c61bdc18b830302d503a603184e709ca058407484b480e7046c034834f0b3a07ac101830b0632038401d87990ac213944c5816101d201cc5e243198b3a0ae4117430b80d20bd415f8203066a16740f582b9069e046c16e822f060b07c428982f991e6138a16ec2f504d20d3c5db892f0c3e081c16c82f9226e1c1c350864c83e30d3c070803b0f3215840f884e4840701a42ce81eb05ea0afc1a782c1013a0ae41348985048e)) (q (ReplayFast.packedGroup 6 0x5464ba85130c4220841698151068205cc15f820f0d9227520a8c62105e21db414782bf0bda0c7c0a84153870a1024489413586820e8c1a082d30269054631090cd114a11fc12586b50c8a073a096c39b01d9041e4c684e681f70cd44b740f58d8e264a076c2f10eda2a0a064ce0b0036367a053cd9500363802040c021042a242c41740718792101c07a406f9be2006c6c84065814e008410a882f085a2a8c231807080c70a3c0ba404d9b2a385c4168e12804b445416b82bb06ea013401282850372041c064402581f6018c0048027010222f4013806301f6123c040804d222a0b5c15d837505b60c7c1df80250386241c0a5897101c625fc0a88341025a0d540f781cb03e601940ef87fb20e608cc136806e810303ec0318009033a013407d911505ae0aec1ba82db063e018c012808106820d5c1aa80ed039604b40f9806503de077c3fd90730256241c119809f04da25c4037c0af08fe01bc1da412b9bfa03ce3698dfe810303ec16b804d091e18843128063036625fc1a68081120e027e6c386d31b11020611780810da63fdc7fd85c31ce902063b987770b8639ca026d11505ae0aec012804d050a04aa026c0fb0012009c0408e010102018c07d848f222a0b5c15d837503aa00943108221026a0d0416d8027120a0a540aa84e70a26382c3698d49009a407a040c06301f6123c312911505ae0aec1ba81d5004a1884110813506820d3416d8009004e016c14a81550102027c07988fe813f027c36990368103139427484e70a2605fc0f4801702a602042308cd882ff1d0c8e0840905be1b4c6b54135874a0d543734069826a180c0344167839e2a8c231806c829f118450f883b107a41d442e898118ee110a099c3bf243504ae196899b061e0bdc095899a820f00941d18133133501862fd85d700c103ee07d8063025103ee03180ca81a30344057409f836621ac2474063813e03ec2c68063147d03ee04f87df01f50256483809481f7027c16b82bb0b2624ac0838907004a266c110809512e203ec095c8d30529041e328812a813f042404f862d0012059c083848f0c4a009416b892b222a092415d831f044205cc0bf8183041a072c1258e0f1be608c44098861029d060e0048cd082ff123c310810702ce027c16b82bb05b6009400480f31c25027e0b3848f004a0b5c15d82db02fe03cc247802505ae24ac88a8337057608840b98625013e09c466a409f841a072c257809e81e727e407987fe82ff18843a28e2482df1dd481d4167891e1884312802502de0b5c4959115047a09244d18173133627240b341078212123c3128621020e24ac124802505ae0aec1108173047a266c4e4911502cf0aec1108149220e08340bf410782ce041c0b7848f0306101c07f82e71c51060e3108e2e82cf3884083c48f02de059c07f86210daa3894203878508fe1c346c084070c42189461d81071256268c4b986d100ae05ca0b3c6d502de123c3108625004a059c16b911503e605fe0e584af01c905be0138673004e123c88a833705ae24ac3108625004a3f4c4d1890702e6168413e80e50b2a0ac40e5416781de40ea0a9ca690685018e316848f05ae18942e786ef0575005e00b806313f1053e07f84430ac2066209fc769020104ae88a833b1bed027e2478625222a0cec495809f04cd042619d9114820f005c66a40ff88c200f207eca270776197421084a721da486c36840f58c4237e2079c1f9081a041a077c4070eca017c16d90f30de6144c37d893f0685017e0ef805f0fee144c443820a81cb1654090871681af1d9409086b7112212ac2ef87b0813f0ab42ca405d8eca197485d80f303a5009e02e801f013e0d24313892f004e1414271885f01fa00fc05dc521035a12641d487a107bd027e02e85d30072017400f85d3063901be28985a480d709741c9405d82d6035c02e816b0692188c05d806f0c3e141427184e505d2009c1dc806b06a226a44dc851b02aa053c15f82bd05b61bbc16084e50af6138c2eb856100120754072812b013e11640b7843909961aba072c13f0a26002437f80ef01ca027c202816f099a02bc13680ff0a162f5204fc3df013e116c26484bd0886214405740e58dfe0392077c2d1127a3562035c16b0a0a009c272806f09c6175c02e897f0b3616dc07a82d50692188c4f583df080a181405d861f02ce158400481d500d604ac0b8851307de0c5442386ef10ba21d433b406b804e05ac282806f0692188c272805d12fe27ac1ef84e30bae166c2db80ef00d610140b3861f13461c2405d80310a26158417480090212054c0ce83ef1086211c426888720e621748648445007a11fc1268189016e38c20a9c26503060d740fb8a6d14de1b6c710410982d6141401384e500de138c02e897f0692188c4f583df080a187c05d85130ac20ba4004822f02a604243698fe482a70fbc4218847109a221c42e90c9088a11fc0c48df880bb01bc0b580bb03aa01741a8850509c6056c290815280bb01bc0b5850509c6144c1a4861f0c4613942eb856101760ba4013805d0af610ac1ef809f08b612f4263803f001205fc0cb844310b2218c47888990f2a0dc4118803d1b121c541664197807e060c1ae81f721ba08aa0bfc22f0886216c830817f153a09b4359417f9ce21e647ef405d8692188c28284e309ca175c2cd860500b901be0b5850509c6) (q (ReplayFast.packedGroup 6 0x84c0e8401782d6003e012800f00c200cc00b833900fe27148a783d502e60954120825102b6067a019c33d2276164487589a5156a019200bc01702e900a63128032802f003c00b80250c4e00a4022815b0ab2013c03086270052208416780fb02e6011428082ab084e09d4215404f801e189c0148821004a01140ad82c109d2013c03ccd9f1b62250466d406580f2058a027c901009e2504037404f8da636ca00bc01714fe003a00bc01700ca37f200bc065010a005c1df802501922864007804f00422a04710803b146a3a82027ce210182414c0a78d6a802f003c03080fb12ea05cc10786210012009402780170d9227b4010864f0e0a10cc202837f097e144c37686e90d6a0fbc15f826d0cf6211a042ce0b00cb003c53f80850256057400786d300ca00845408e2300763622032c6d31c6a33740a78e22809f1884030800912ea03ec035817304ba008402786cd0c9a193c38284330c0a13145e3869880c30b4c63f404f838a083c63f8172802f003c012862110420b3c169800901f605cc10786c9039e27b432791690e0a0dfc37486b5022e12fc5408432801f003c3138713002e05d2026c0611315005e0078017077e189c8764017801e43e40078627002e00be1df90fe802f003c01780170c4e38841b180250052189c02284e910420b040268dfd0076361c01680290c4e208416782d3009d005e017800f002e1b4c71180650c4e0d8a027c0ed0292013a032c0290c4e208416782d3004a37fc01d8d89029200b4076804f93a605cc1068166805f003c014862710420b0402284e9004a00bc00b804d9b3e336c4a081491b6100be3138065005e13ba00bc00f0052189c41082c1008a13a43698017004a368200bccdd128205246d9400f801e0efc00b90a30cca0cec1848325059e46a408d838102e6095413c8242802f013400b8dc6809b064400bc00f00120efc0128017014e013c851866506760c2419282db059e0132027c01702e901368d4811b070205cc12a82370485005e00b8025009a382c06480c11c5d013600783bf0c4243fa00bc00f077e009400b804d21461f7c332898306760c2419282cf2352046c1c0817304aa083412180990292274a026c02500de022c0078017009a0efc010879f0036013c04187ad024e42c418f85610182360c39a8dac809f022c27b801b004a003c1df801700421e7c0268093087a0694289804f00de13dc36989d71c61022e00783bf002e00843cf8025011610f40d28513009e2f140fd404f8e5e09ec0fe404d8c42233c41482d3059e05cc199896e802f013c012800f009a005a049c1a503b6387200bc8d902a20c2416d8093198e005c6cd409391d60e1417d831a809f0134012800f009e022e70187df02b9013e46c804f032e1e0a027c43d11b200240d28513118a0564667404d804a003c0278151009901be3698da0809f0efc5ab404d83120572007c00f001237cc0078dfd009a0094007806f009e06240608df8809f003c079404d9be2003e007804d001236f2026c00f009a371a007c009001e385c007804f011600240128d948117022c0128009014e383c49483071afd022e06f81a8809f013c007c00f009a022c04980250192068a049c04d1c15022e01280c91c1638dc3c9832705f643344b68e2e809b003c02680d501160efc0a98025012602fc6cd81a71b2d02fe3c987b705f6116c70e829d017e28fa049c3bf02a6009401d80df012635ca06fc3bf0f6e03fc87640d5801e013404580d4806705cc12e803281ab062401280d502fe380a06ac0250076024c6be408b820e062400d80251b36037c0458929147e07f428980d4820f009408e8e03012316343318a3f020e02441c8411d8312037e012803b03fa024e01687130c4a0924851802112ea024c1f9852b05e605cc4e98579041a094a026c00f009a057406f879305f61cf206fc025119e085441782c105a61b4c6d083bf09ee1e2c1c287bd080a037c08e856508c601d2026c0250da61cba007c00f033206a48518025030601340c480091daa0fcc290831505b6011a026c009004a2d744208189009906a60048e00834f16340f441a3877e1e4c17d81531c5d0666007802511b2066434f879305f6062466b4199801e009446c87830312065e0ea828108cd06261df815282ff163451f81070a2615cc35541538c4243b2007c00f02a600246f94153801e009446c8152801f003c0ba404f801222a2007c02511b2003c027817f0d3e345a0bfc02511b21a7c3698d18809f003c79f800f0da63d02007c00f026a05fc01288d90f261e1c42687d50312013c34f8d70809f000c1938cdb1302144c273804f0ac22c9a0c4c79110261e4c42686871c6e07941368cdb0522260423f851309ce02cc6c3417f804a054646c83850812240209ac15d1c15003e00781490552172a007c00f010b18941b1400f804a2364004817f0012003c01288d9010a0c1c05e408591b202143c883850d0e102467886d319dd0216183814a801f003c01281d5010a197c05489b1094215dc23e860b098e0dfc357897501da1bbc09a82be810b0efc3109134801f002401281d5031205440208085001d062646c800902ff37cc0a9c153038505460a88175801206720a8c02512ea0694295851311b207540a8812d026a066c15f82bd0dde0b4c0b988d912fa055613e82b3015d) (ReplayFast.packedGroup 6 0x13c0b0861d012e012408f82c104fa0d6415e404f803a101c0fb87cb0c0e0f1c31b83c908ba117c24286dd0a8613e2023c01d003e2c8402d4019800e005c00c8046809b007c025c30700c2281a023c01f02d500e606c838a803300cc00e801f003201440a68b351115006600f82a300b5005e00b80330099005e0038017000200640398f9e8033000430a800104c2118400c892b014e0004130892b0cba00fc3b289a302e609f42ca86b70d9211fc01c87850daa101c7d2401987821044850801b0d7e1b5475a40178002001c6ec80010032005c0008dd2802f0f0451a81651256029c0088067077e00fc113813b04ca01a487682f3134618a40d6817302be005a00cc0010229001e0038019000200fc00f81348033011c003804f00b20ef4000803f0d0e006407c802700b90066000803f120e0b04013824d1242012c00c86d30dae3b9a02ec01f0bb63bb436b8ee480b3000401f865f00b1016e71a86d31c6501664838457004e007c113800100aa1d5411282db0fce08d4125824d028e38d411386d3064e0f6a027c04f000200fc00f8d88809f1b4c6c34047800e011c0278001007e007c089404f800200fc0278059003e22f202cc03b00b1013e000803f003e052a023c007008e013c0138001007e007c343805b0bb63b6a02dc6d30bb63b62027c001007e007c05e4047800e011c000803f003e013c02d86870bb6009c4458ee880b7037474d404b800200fc00f804b060e3622027c001007e007c36b804f0d0e176c01385ea809f1b4c36b8e98808f011c000803f16421e4434386a7000200fc00f8ea30da63a82023c027000200fc00f8019008e1b4c721803b1dc1011e76f803b1c81001e0038047009e016600f88c0809f011c00380011f061b540008f86806b016c0668035009d011e003804680a3007c5908a0a808f011c026404f86a6085a023c6a7004e007c000804700462c840a640238032008a023c18d008d0136000804d063a00e2023c16d164900d602d80cd006a011a026c00104c1011e0c98353036900a6016818b018a02aa012c9a301d601f446e800103aa197c05484a1136229fc0d885770c1611ac264910700ca09941c185290436000c147802502ed001e00380290002023c09a402980fa0382003c0070052007c0008dce80530efc32e90ed05961d9431182ff009a0fcc2c884df0a66148405d81ad000a000c24c81210086026c1c1402380de367a003c007026a1a9c01180470022000402781f5027a004400080291c69013e008802919b9011e0008ddd002200a2003c00700670efc018c9ab0cd200f2003c0070269009627f85030316005c0b982d513520af48a68294802f09f436580c70569001e0a48001004e005c30f8187008a140400382db00620f8c0bc8024800f0aec5e88229000d00c60138001010e1e443ff917703c207cc13680f503160f543b584a902aa0342014c6d304122c946ed40178292013401480270002005c5408031004a139427189eb0a260f7c20280010066011c025c2c31bb900ce00086d3064e082486680b7020622fc40640258ab2140427e8058802f009c00080870066009c00080870f0e21743c18617002e13a427284e30ac2144c01281410886116c1ef8405008f23140ce40258da6009401e4029809a009c0a4804509d2156428084fd031614540a48001010e00a4019cdb30da6009478f40298292005e0008087002e00a409791768053000404382db05760afc160831f21aa43340eb89b320fe250469340178002021c36987910ffe005c16d80251f52462c829402580022c846ed401785760b0403c4013850e1c72007c5810139002e1de8142800f2edc11686f7060209da000c0170002189432b80070676157412c81e3057e033c1868278800f0004003800b002d001e00080170c4a26ac3b28007214625cc006806b04ba26ec0e78b890219003616782210575002e312804f214625cc0144001802e00343ef8013002e002c006808d0cc6003c01289af0eca13d40a290a312e6024c15d82e5008e236401983f91be600046f8883900e100ce0078094802743e4006c017001a009422786650676157408080130a120334200898306120af400282db05ca071c0e48173048609b4152813711b224b2009c3810611003600b8013001718840a98007017e002c019882f0c42017419b804b037a0682005c62102a619743b2800d000e002c05f90bb0066428c19b82b702e643cc379820f0d92154432791790d5d011e0b98021041a072c18880e48027005c851810f066e024c15d82e502e6004c106802103960a840724013802e0264851809305760b6c313800f004a017c0238051004a06cc2fb801322ee07e40b7404780fe021436a835b008e3baa042c01322ee1b540fc9053166a407203fc5f50daa35bc59a8d4680bf005c04c90a301260aec16d8627001e009446a808500fe03f470d808b2002405420581f900bd02160428d40814f0cdc0534099802e026487680bf800e2082053c65d027d024e167809281330b3c16980170127043c15b89ba8117022c8188ed30f9240ca045c08b209641243e48ee2811707e407740859aca358c6ab87c919f501fe3c8917700fe07e47f786871d2d01fe699868719d1019632f80a91362128413e85b3043e1aca030c6d50dae0c1c752404f859e0842019c621059e)))) (q (q (ReplayFast.packedGroup 5 0x401f844b001610f4007814903b1003e0088001007e112c013807b014a021c330800b087a02d40ab828901ee07bc0148017015d002e018808300220004005802501c2172c008800100160754004800f002500c600880010062060401f403180760042015c5131541004e015804111c90046009801101720bb419982be803b27241bf4013806200460268de70012378c6f680391bca00440098de100a20172009c0131bd900466f680110026011a008c0391bca121c0088a550036363a008c0391bca37b424383c1077e1b4c6f78a55003a0424008401388960172008c011030a1e7c01f400b80161432007c6670026002e007800a80bb1b4c6f7403980721f7c02dc04f1bdd00e601c803080b3188404040558732029a01bc3ab0746099c557401f803e05a200ac0370029014e26f80ba80a3011c05183bf059643b414f83f2809f1b4c6f6404d8daa37b2025c2451355012616980491386012c15f4049840a0122025c8b906f607fc2464047808e39a43698e66808f011c00a911f214607fc024c8b90919011e6bc803d8002007c01f4035882a148c01a4039839a1574170827e805311fc45983b48027020c2f7858103da004c30584550356132403a85cb004a04e2009c0830bde022406d81ed08b2272403a400f805a01ec0098029051202a4250800f016602b411c803903760b8c09840398072041412d825101e100e64bc80a1109d00d611184e28063179c00a40298512055c1bb850d094202a40ca802d0fc100964d787ad065a020c29f8661134606c4248817c8047008c00f8661004a1e4c4208863025204d4139911b0079009600e8134804719845db8027003e008c52181f71c621b4c7174019800e006400f812a8033001c000803f1b9a01ec4c18114800f0064003801f0195001e0038019003e00240944019800e000400484d4800f001c00c801f0339006600380011ba1005e09286b2800f006400b80070052009400e8001011e012c03e8001011e0ef407180310071009600e8001011e00d41de83c1044e01f407180248053001c00c8017003a00040478029006b1e44343809e8053011c000808f1362116c0148119111500a625080a90cbe2774000808f044e00a43ff812900aa089416d81e104da00d405940299362116c05485b30cbe01f400e83c1044e20fc1e584e90252237402a84e3044a04442908028808f000404780530063000404783bd1362116c19f824d0062016a00cc0010246005e00b80190077007c71186d31c41006600380170032007c065801d008e013400f803b013d011e02380d30066268c00e801f0f221e4c59287f3112a218c420824b0caa) (ReplayFast.packedGroup 4 0x6b200ec03305e5005e00a8ded01d20172006c027002a003403b8b211b95003600b802113ba00b4019800b001a188402c8215006e030c0588149026d00360258015002e00846f6802d0066002c0068627006e123c16980450a0200740b980c3041a015c09b8427006a017200ec0151bda00cc02a805c801b005c010804b0016003416b82d300c600740968172803b008401680c3041a015c0368137003a257c08580ae8097005400b80211bda00cc0058009119e012c027800d00aa428c32e8173041a015c0e5845904021264218404f802a0172025c6271041005e00b80498c4e0054020cded077e43b402e4017802a005c00a80331bd6010400a8de0808300540c78a3480770bcc02e40398a4213f4271403180660bcc02983f28033002c00c400f801e3782017c015009d00a600080278016377c00ac98705ea0d3c0248014804b00246f140238122379200bcded00271b4c6f289291bdd003e00382a31bd5002e008800f0016134c011400f80120044000800f007e112c0b8400f80160044000843d016a00fc330807b0512283c0d7844b077e003c00980e3027600bc00b80290d65005e156868304d5004e0078011000202d4330803f00f60a2450781af077e086400986b3055a012c13540138022002c000843d007e112c014400f8022)) (q (ReplayFast.packedGroup 3 0x43b46f280510c51002e00a80248013000c01f8001002a0024006800b0046016a004c015000600fc0008ded0da637bc00480150006000402384870cba00cc09982f300560fca004c003007e000400a8ded001a002c01980091f823ed475d801b09ee0bcc2b08854801b000c01f80010091002e001803f000200546f680290006002c0049115091e43dc2a4831f0c2e00346f28013002e37bc06b8ac102f5005e000802e8027000400a8ded0066158401d400d802a0016019844700b9000e00c8015006637ac00a8ded002600546f6805d087a005c019800d0cba0154165801d0b06052401880390eca066c00280030086) (q (ReplayFast.packedGroup 2 0xc00880050195000e00586d3000638a2005c0030022001471540018ca2000c0058f75000200547d8400b800606cc073801f001301340018de6800b112c01e4003803200540028de5004e000c0048033001d001600a80051bd9000e00180150c3e0102001c00b006600240d9801500060efc0178def088e) (ReplayFast.packedGroup 0 0x1002a0022000c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34971 : (runProg 6 (evenMask 217) (s34971,get4 s34971 0) p34971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h70 h73 h89 h119 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34971 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3506,Z7734,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1017,Z5197,Z1017,Z1017⟩,⟨(R Z1815 u115 115),Z6246,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u112 Z2476 112),(R (R Z6992 u6 6) u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3756,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1186,Z5371,Z1186,Z1186⟩,⟨Z1978,Z6568,Z1978,Z1978⟩,⟨Z2772,Z7136,Z2772,Z2772⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4745,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5776,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2167,(R Z6761 u122 122),Z2167,Z2167⟩,⟨(R Z3077 u59 59),Z7324,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z736,Z5031,Z736,Z736⟩,⟨(R u96 Z1605 96),(R (R Z6044 u6 6) u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2332,(R (R Z6894 u6 6) u70 70),Z2332,Z2332⟩,⟨Z3317,Z7523,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R Z7760 u122 122),(R u65 Z64 65)⟩,⟨Z1039,Z5242,Z1039,Z1039⟩,⟨Z1853,Z6320,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R (R (R Z7013 u6 6) u70 70) u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z341,Z3827,Z341,Z341⟩,⟨(R u96 Z1229 96),Z5417,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2019 119),Z6628,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2817 119),(R Z7164 u122 122),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z568,Z4789,Z568,Z568⟩,⟨Z1476,Z5850,Z1476,Z1476⟩,⟨(R u123 Z2218 123),Z6799,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3145,(R Z7396 u122 122),Z3145,Z3145⟩⟩,⟨⟨Z777,Z5067,Z777,Z777⟩,⟨(R u96 Z1647 96),(R (R Z6078 u6 6) u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2351 48),(R (R Z6916 u6 6) u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,(R Z7549 u122 122),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R Z7805 u122 122),Z139⟩,⟨(R Z1089 u81 81),Z5271,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6402,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2670,(R Z7050 u122 122),Z2670,Z2670⟩⟩,⟨⟨(R Z379 u6 6),Z3873,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1307,Z5583,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z6686,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2867 119),Z7228,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z621,Z4878,Z621,Z621⟩,⟨Z1516,Z5883,Z1516,Z1516⟩,⟨(R u48 Z2253 48),Z6841,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3175,Z7452,Z3175,Z3175⟩⟩,⟨⟨Z920,Z5110,Z920,Z920⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u112 Z2389 112),(R (R Z6939 u6 6) u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3427,Z7600,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z181,Z3668,Z181,Z181⟩,⟨(R Z1142 u70 70),Z5305,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1930,Z6460,Z1930,Z1930⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7094,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z499,Z4152,Z499,Z499⟩,⟨(R u89 Z1388 89),Z5727,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2130 u121 121),Z6734,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2958,Z7271,Z2958,Z2958⟩⟩,⟨⟨(R Z666 u73 73),Z4939,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1560 96),Z5996,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,Z6863,Z2295,Z2295⟩,⟨(R Z3235 u55 55),Z7491,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5147,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1761,Z6172,Z1761,Z1761⟩,⟨(R u112 Z2433 112),(R (R Z6961 u6 6) u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3454,Z7655,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3515,Z7740,(R u65 Z24 65)⟩,⟨Z1024,Z5211,Z1024,Z1024⟩,⟨Z1822,Z6264,Z1822,Z1822⟩,⟨(R u112 Z2480 112),(R (R Z6996 u6 6) u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z308,Z3761,Z308,Z308⟩,⟨(R u119 Z1190 119),Z5377,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1992,Z6580,Z1992,Z1992⟩,⟨Z2776,Z7140,Z2776,Z2776⟩⟩,⟨⟨Z544,Z4757,Z544,Z544⟩,⟨(R u32 Z1432 32),Z5788,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,Z6774,Z2180,Z2180⟩,⟨(R Z3104 u122 122),Z7338,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z740,Z5053,Z740,Z740⟩,⟨(R u32 Z1627 32),(R (R Z6052 u6 6) u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2336,(R (R Z6900 u6 6) u70 70),Z2336,Z2336⟩,⟨Z3322,Z7530,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7771,(R u65 Z71 65)⟩,⟨Z1044,Z5255,Z1044,Z1044⟩,⟨Z1858,Z6328,Z1858,Z1858⟩,⟨(R Z2574 u122 122),(R (R (R Z7019 u6 6) u70 70) u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z347,Z3831,Z347,Z347⟩,⟨(R u96 Z1238 96),Z5476,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2023 119),(R Z6641 u122 122),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2827 119),Z7195,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z590,Z4816,Z590,Z590⟩,⟨(R Z1488 u25 25),Z5859,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2226,Z6808,Z2226,Z2226⟩,⟨(R Z3152 u121 121),(R Z7408 u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5071,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),(R (R (R Z6090 u6 6) u70 70) u122 122),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2361 48),(R (R Z6923 u6 6) u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3359,(R Z7558 u122 122),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z159,Z3647,Z7818,Z159⟩,⟨(R Z1094 u81 81),Z5277,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1901,Z6414,Z1901,Z1901⟩,⟨Z2674,Z7067,Z2674,Z2674⟩⟩,⟨⟨Z398,Z3877,Z398,Z398⟩,⟨(R Z1329 u25 25),Z5624,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2071 112),(R (R Z6717 u6 6) u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2873 119),Z7248,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4910,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),(R (R Z5956 u6 6) u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z6847,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3182,(R Z7458 u122 122),Z3182,Z3182⟩⟩,⟨⟨Z927,Z5127,Z927,Z927⟩,⟨(R (R Z1736 u33 33) u50 50),Z6132,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R (R Z6945 u6 6) u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R Z7620 u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z186,Z3677,Z186,Z186⟩,⟨(R Z1146 u70 70),Z5312,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1951,Z6470,Z1951,Z1951⟩,⟨Z2734,Z7106,Z2734,Z2734⟩⟩,⟨⟨Z504,Z4536,Z504,Z504⟩,⟨(R u123 Z1395 123),Z5744,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2136,Z6741,Z2136,Z2136⟩,⟨(R u123 Z3031 123),Z7277,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z671,Z4967,Z671,Z671⟩,⟨(R u32 Z1575 32),Z6006,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2311,Z6869,Z2311,Z2311⟩,⟨(R u119 Z3252 119),Z7496,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z979,Z5167,Z979,Z979⟩,⟨Z1770,Z6188,Z1770,Z1770⟩,⟨(R u48 Z2456 48),(R (R Z6965 u6 6) u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3462,Z7661,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3522,(R Z7745 u122 122),Z35⟩,⟨Z1029,Z5219,Z1029,Z1029⟩,⟨Z1844,(R Z6284 u122 122),Z1844,Z1844⟩,⟨(R u112 Z2484 112),(R (R Z7002 u6 6) u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3793,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1195,Z5404,Z1195,Z1195⟩,⟨(R u119 Z2006 119),Z6602,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2780,Z7147,Z2780,Z2780⟩⟩,⟨⟨Z557,Z4768,Z557,Z557⟩,⟨(R u96 Z1446 96),Z5815,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2188 u122 122),Z6784,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3109,Z7355,Z3109,Z3109⟩⟩,⟨⟨Z749,Z5059,Z749,Z749⟩,⟨(R u32 Z1632 32),(R (R Z6064 u6 6) u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2340,(R (R Z6905 u6 6) u70 70),Z2340,Z2340⟩,⟨Z3326,(R Z7536 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7777,(R u65 Z117 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5261,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1865,Z6368,Z1865,Z1865⟩,⟨Z2647,(R (R Z7026 u6 6) u70 70),Z2647,Z2647⟩⟩,⟨⟨Z351,Z3859,Z351,Z351⟩,⟨(R u96 Z1245 96),Z5480,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z6652,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7203,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z600,Z4839,Z600,Z600⟩,⟨(R u89 Z1499 89),Z5866,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2230,Z6821,Z2230,Z2230⟩,⟨(R Z3156 u121 121),Z7427,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5078,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z6102,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z6929 u6 6) u70 70) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,Z7571,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3654,Z7826,(R Z164 u3 3)⟩,⟨(R Z1119 u6 6),Z5283,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1918,Z6426,Z1918,Z1918⟩,⟨(R Z2678 u115 115),Z7075,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R Z405 u70 70),Z3881,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u89 Z1336 89),Z5652,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2079,(R (R Z6722 u6 6) u70 70),Z2079,Z2079⟩,⟨Z2892,Z7257,Z2892,Z2892⟩⟩,⟨⟨Z652,Z4923,Z652,Z652⟩,⟨(R u32 Z1535 32),Z5974,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6851,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3205 u122 122),(R Z7471 u122 122),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z933 u81 81),Z5139,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1752,Z6140,Z1752,Z1752⟩,⟨(R u48 Z2409 48),(R (R Z6950 u6 6) u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,Z7644,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z190,Z3703,Z190,Z190⟩,⟨Z1162,Z5325,Z1162,Z1162⟩,⟨Z1958,Z6534,Z1958,Z1958⟩,⟨Z2754,Z7112,Z2754,Z2754⟩⟩,⟨⟨(R Z508 u73 73),Z4588,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5748,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2150,Z6747,Z2150,Z2150⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z7307,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z694,Z4989,Z694,Z694⟩,⟨(R u32 Z1581 32),Z6028,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,(R Z6882 u122 122),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7503,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5184,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6206,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),(R (R Z6972 u6 6) u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3491,(R Z7670 u122 122),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3531,(R Z7751 u122 122),(R u1 Z43 1)⟩,⟨Z1035,Z5230,Z1035,Z1035⟩,⟨Z1848,Z6302,Z1848,Z1848⟩,⟨(R u113 Z2509 113),(R (R Z7008 u6 6) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z3810,Z329,Z329⟩,⟨(R u32 Z1215 32),Z5413,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2013 119),Z6612,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2784,(R Z7155 u122 122),Z2784,Z2784⟩⟩,⟨⟨(R Z562 u73 73),Z4779,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1456 96),Z5843,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2207,Z6792,Z2207,Z2207⟩,⟨(R u57 Z3117 57),Z7372,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z772,Z5063,Z772,Z772⟩,⟨(R u96 Z1643 96),(R (R Z6073 u6 6) u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2344,(R (R Z6910 u6 6) u70 70),Z2344,Z2344⟩,⟨Z3333,(R Z7543 u122 122),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R Z7788 u122 122),(R u65 Z127 65)⟩,⟨Z1076,Z5265,Z1076,Z1076⟩,⟨Z1869,(R Z6390 u122 122),Z1869,Z1869⟩,⟨Z2665,Z7041,Z2665,Z2665⟩⟩,⟨⟨Z372,Z3863,Z372,Z372⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5522,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),Z6670,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,(R Z7212 u122 122),Z2840,Z2840⟩⟩,⟨⟨Z614,Z4854,Z614,Z614⟩,⟨(R u89 Z1509 89),Z5871,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2237,(R Z6826 u122 122),Z2237,Z2237⟩,⟨Z3164,Z7433,Z3164,Z3164⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5100,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6110,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2385 112),(R (R Z6934 u6 6) u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,Z7590,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z174,Z3661,Z174,Z174⟩,⟨Z1128,Z5293,Z1128,Z1128⟩,⟨Z1923,Z6446,Z1923,Z1923⟩,⟨(R u113 Z2713 113),Z7086,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,⟨(R Z1359 u122 122),Z5707,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u57 Z2089 57),(R (R Z6726 u6 6) u70 70),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z7262 u122 122),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z659,Z4929,Z659,Z659⟩,⟨(R u96 Z1549 96),Z5982,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6857,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3210 u122 122),Z7478,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5143,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1757,Z6148,Z1757,Z1757⟩,⟨(R u112 Z2429 112),(R (R Z6954 u6 6) u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3447,Z7651,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3716,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u119 Z1178 119),Z5363,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z1974 u70 70),Z6546,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2768,Z7130,Z2768,Z2768⟩⟩,⟨⟨Z518,Z4735,Z518,Z518⟩,⟨(R u123 Z1404 123),Z5760,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2159,Z6755,Z2159,Z2159⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z7313,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z721 u70 70),Z5015,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1601 96),(R (R Z6036 u6 6) u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,(R (R Z6888 u6 6) u70 70),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7507,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z999,Z5192,Z999,Z999⟩,⟨Z1809,(R Z6222 u122 122),Z1809,Z1809⟩,⟨(R u112 Z2472 112),(R (R Z6976 u6 6) u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3500,(R Z7679 u122 122),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3510,Z7735,(R u65 Z19 65)⟩,⟨Z1018,Z5198,Z1018,Z1018⟩,⟨(R Z1817 u115 115),Z6248,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u112 Z2477 112),(R (R Z6993 u6 6) u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u119 Z1187 119),Z5372,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1981,Z6570,Z1981,Z1981⟩,⟨Z2773,Z7137,Z2773,Z2773⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4746,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5784,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2169,Z6769,Z2169,Z2169⟩,⟨Z3078,Z7333,Z3078,Z3078⟩⟩,⟨⟨Z737,Z5042,Z737,Z737⟩,⟨(R u96 Z1606 96),(R (R Z6046 u6 6) u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2333,(R (R Z6895 u6 6) u70 70),Z2333,Z2333⟩,⟨Z3319,Z7524,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R Z7767 u122 122),(R u65 Z65 65)⟩,⟨Z1040,Z5247,Z1040,Z1040⟩,⟨Z1854,Z6321,Z1854,Z1854⟩,⟨(R u113 Z2554 113),(R (R Z7015 u6 6) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z342,Z3828,Z342,Z342⟩,⟨(R u96 Z1232 96),Z5422,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2020 119),Z6630,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2821 119),Z7166,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z569,Z4801,Z569,Z569⟩,⟨Z1480,Z5851,Z1480,Z1480⟩,⟨Z2219,Z6800,Z2219,Z2219⟩,⟨Z3146,Z7398,Z3146,Z3146⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5068,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),(R (R Z6080 u6 6) u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2352 48),(R (R Z6918 u6 6) u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3351,Z7551,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7807,Z141⟩,⟨(R Z1090 u81 81),Z5272,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6404,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2671,Z7052,Z2671,Z2671⟩⟩,⟨⟨Z385,Z3874,Z385,Z385⟩,⟨Z1324,Z5586,Z1324,Z1324⟩,⟨(R u112 Z2065 112),(R Z6708 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2869 119),Z7230,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z622,Z4900,Z622,Z622⟩,⟨(R u32 Z1521 32),Z5930,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),Z6842,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3176,Z7454,Z3176,Z3176⟩⟩,⟨⟨Z922,Z5116,Z922,Z922⟩,⟨Z1723,Z6120,Z1723,Z1723⟩,⟨(R u112 Z2390 112),(R (R Z6940 u6 6) u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3428,Z7606,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z183,Z3670,Z183,Z183⟩,⟨Z1143,Z5306,Z1143,Z1143⟩,⟨(R Z1946 u6 6),Z6462,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u113 Z2724 113),Z7097,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z500,Z4172,Z500,Z500⟩,⟨(R u89 Z1389 89),Z5733,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6736,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2959,Z7272,Z2959,Z2959⟩⟩,⟨⟨(R Z667 u73 73),Z4942,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1561 96),Z5998,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2304,Z6864,Z2304,Z2304⟩,⟨(R (R Z3236 u55 55) u59 59),Z7492,(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨Z967,Z5152,Z967,Z967⟩,⟨Z1762,Z6182,Z1762,Z1762⟩,⟨(R u112 Z2434 112),(R (R Z6962 u6 6) u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3455,(R Z7657 u122 122),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,Z7741,(R u65 Z27 65)⟩,⟨Z1025,Z5214,Z1025,Z1025⟩,⟨Z1828,Z6272,Z1828,Z1828⟩,⟨(R u112 Z2481 112),(R (R (R Z6998 u6 6) u70 70) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z309,Z3762,Z309,Z309⟩,⟨(R u119 Z1192 119),Z5380,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1999,Z6584,Z1999,Z1999⟩,⟨Z2777,(R Z7142 u122 122),Z2777,Z2777⟩⟩,⟨⟨Z545,Z4758,Z545,Z545⟩,⟨(R u96 Z1440 96),Z5801,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u122 122),Z6779,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3105,(R Z7340 u122 122),Z3105,Z3105⟩⟩,⟨⟨Z741,Z5056,Z741,Z741⟩,⟨(R u32 Z1628 32),(R (R Z6054 u6 6) u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2337,(R (R Z6901 u6 6) u70 70),Z2337,Z2337⟩,⟨Z3323,Z7531,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3614,(R Z7773 u122 122),(R Z87 u70 70)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5258,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1859,(R Z6340 u122 122),Z1859,Z1859⟩,⟨Z2628,(R (R Z7021 u6 6) u70 70),Z2628,Z2628⟩⟩,⟨⟨Z348,Z3832,Z348,Z348⟩,⟨(R u96 Z1241 96),Z5477,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,(R Z6643 u122 122),Z2025,Z2025⟩,⟨(R u119 Z2829 119),(R Z7199 u122 122),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z591,Z4818,Z591,Z591⟩,⟨(R Z1489 u25 25),Z5862,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u123 Z2227 123),Z6810,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R Z3153 u121 121),Z7410,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5072,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),(R (R (R Z6092 u6 6) u70 70) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2362 48),(R (R Z6925 u6 6) u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,(R Z7565 u122 122),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z160,Z3649,(R Z7820 u122 122),Z160⟩,⟨Z1095,Z5278,Z1095,Z1095⟩,⟨Z1905,Z6416,Z1905,Z1905⟩,⟨(R Z2675 u115 115),Z7068,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R Z401 u70 70),Z3878,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1330 u25 25),Z5636,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2073 112),(R (R Z6718 u6 6) u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2876 119),Z7249,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4911,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5958,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z6848,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,Z7460,Z3184,Z3184⟩⟩,⟨⟨(R Z930 u81 81),Z5128,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6134,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R (R Z6946 u6 6) u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,Z7622,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z187,Z3679,Z187,Z187⟩,⟨(R Z1147 u70 70),Z5313,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1953,Z6472,Z1953,Z1953⟩,⟨Z2748,Z7108,Z2748,Z2748⟩⟩,⟨⟨Z505,Z4560,Z505,Z505⟩,⟨(R u123 Z1396 123),Z5745,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2144,Z6742,Z2144,Z2144⟩,⟨(R u123 Z3032 123),(R Z7280 u122 122),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z677,Z4971,Z677,Z677⟩,⟨(R u32 Z1576 32),Z6008,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2312,(R Z6871 u122 122),Z2312,Z2312⟩,⟨(R u123 (R u119 Z3254 119) 123),(R Z7498 u122 122),(R u123 (R u119 Z3254 119) 123),(R u123 (R u119 Z3254 119) 123)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5173,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6196,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2457 48),(R (R Z6966 u6 6) u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,(R Z7664 u122 122),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3524,Z7747,(R u1 Z37 1)⟩,⟨Z1030,Z5220,Z1030,Z1030⟩,⟨Z1845,Z6290,Z1845,Z1845⟩,⟨(R u112 Z2485 112),(R (R Z7003 u6 6) u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3794,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z5405,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,Z6604,Z2007,Z2007⟩,⟨Z2781,(R Z7149 u122 122),Z2781,Z2781⟩⟩,⟨⟨(R Z559 u73 73),Z4773,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1450 96),Z5816,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z6787,Z2189,Z2189⟩,⟨(R u57 Z3111 57),Z7357,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z761,Z5060,Z761,Z761⟩,⟨(R u32 Z1633 32),(R (R Z6066 u6 6) u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2341,(R (R Z6907 u6 6) u70 70),Z2341,Z2341⟩,⟨Z3327,Z7538,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R Z7779 u122 122),(R u65 Z118 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5262,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1866,Z6372,Z1866,Z1866⟩,⟨Z2648,(R (R (R Z7028 u6 6) u70 70) u122 122),Z2648,Z2648⟩⟩,⟨⟨Z352,Z3860,Z352,Z352⟩,⟨(R u96 Z1247 96),Z5505,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),Z6656,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7205,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z605,Z4840,Z605,Z605⟩,⟨(R u89 Z1503 89),Z5867,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u123 Z2231 123),Z6822,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R Z3157 u121 121),Z7428,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z883,Z5083,Z883,Z883⟩,⟨(R u96 Z1656 96),Z6104,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2376 112),(R (R Z6931 u6 6) u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,Z7573,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3656,(R Z7834 u122 122),(R Z165 u3 3)⟩,⟨(R Z1121 u6 6),Z5286,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1919,Z6428,Z1919,Z1919⟩,⟨(R Z2679 u115 115),Z7077,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨(R u89 Z1338 89),Z5658,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2083,(R (R Z6723 u6 6) u70 70),Z2083,Z2083⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7258,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z653,Z4925,Z653,Z653⟩,⟨(R u96 Z1546 96),Z5976,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),(R Z6853 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3206 u122 122),Z7473,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z934 u81 81),Z5140,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1753,Z6142,Z1753,Z1753⟩,⟨(R u48 Z2410 48),(R (R Z6951 u6 6) u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3443,Z7645,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z191,Z3706,Z191,Z191⟩,⟨(R Z1173 u55 55),Z5328,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1971,Z6536,Z1971,Z1971⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7115 u122 122),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z509 u73 73),Z4596,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1400 89),Z5749,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2153,Z6750,Z2153,Z2153⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z7310,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z695 u6 6),Z4992,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1582 32),(R (R Z6030 u6 6) u70 70),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2317,(R (R Z6884 u6 6) u70 70),Z2317,Z2317⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7504,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z989,Z5185,Z989,Z989⟩,⟨Z1796,Z6208,Z1796,Z1796⟩,⟨(R u48 Z2466 48),(R (R Z6973 u6 6) u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3495,Z7672,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3533,Z7753,(R u1 Z44 1)⟩,⟨Z1036,Z5233,Z1036,Z1036⟩,⟨Z1850,Z6304,Z1850,Z1850⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R Z7009 u6 6) u70 70),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩⟩,⟨⟨Z334,Z3813,Z334,Z334⟩,⟨(R u32 Z1218 32),Z5414,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2015 119),(R Z6618 u122 122),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2785,Z7157,Z2785,Z2785⟩⟩,⟨⟨(R Z564 u73 73),Z4782,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1457 96),Z5844,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2212 u59 59),Z6793,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u57 Z3118 57),(R Z7374 u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z773,Z5064,Z773,Z773⟩,⟨(R u96 Z1644 96),(R (R Z6074 u6 6) u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2345,(R (R Z6911 u6 6) u70 70),Z2345,Z2345⟩,⟨Z3335,Z7545,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7797,(R u65 Z128 65)⟩,⟨Z1077,Z5266,Z1077,Z1077⟩,⟨Z1870,(R Z6392 u122 122),Z1870,Z1870⟩,⟨Z2666,Z7043,Z2666,Z2666⟩⟩,⟨⟨(R Z374 u6 6),Z3864,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5537,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),Z6672,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2864 u55 55),Z7218,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z616,Z4860,Z616,Z616⟩,⟨(R u89 Z1510 89),Z5872,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2243 48),Z6828,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3165,Z7444,Z3165,Z3165⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5103,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6112,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2386 112),(R (R Z6936 u6 6) u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,Z7592,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z175,Z3663,Z175,Z175⟩,⟨Z1130,Z5298,Z1130,Z1130⟩,⟨Z1924,Z6454,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z7087,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z475,Z4012,Z475,Z475⟩,⟨Z1360,Z5712,Z1360,Z1360⟩,⟨(R u57 Z2095 57),(R (R (R Z6728 u6 6) u70 70) u122 122),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2949 57),Z7264,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z660,Z4931,Z660,Z660⟩,⟨(R u96 Z1556 96),Z5990,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6858,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3232 u55 55) u59 59),(R Z7480 u122 122),(R (R Z3232 u55 55) u59 59),(R (R Z3232 u55 55) u59 59)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5144,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1758,(R Z6158 u122 122),Z1758,Z1758⟩,⟨(R u112 Z2430 112),(R (R (R Z6956 u6 6) u70 70) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3449,Z7652,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3719,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u119 Z1181 119),Z5368,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1975 u70 70),Z6547,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2769,Z7131,Z2769,Z2769⟩⟩,⟨⟨Z519,Z4739,Z519,Z519⟩,⟨(R u123 Z1406 123),Z5765,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2162,Z6757,Z2162,Z2162⟩,⟨Z3052,(R Z7317 u122 122),Z3052,Z3052⟩⟩,⟨⟨(R Z723 u70 70),Z5016,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1602 96),(R (R Z6038 u6 6) u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2328,(R (R Z6889 u6 6) u70 70),Z2328,Z2328⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7509 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1005,Z5193,Z1005,Z1005⟩,⟨(R Z1812 u115 115),(R Z6224 u122 122),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2473 112),(R (R Z6977 u6 6) u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3501,Z7681,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3512,Z7736,(R u65 Z20 65)⟩,⟨Z1019,Z5203,Z1019,Z1019⟩,⟨Z1818,Z6260,Z1818,Z1818⟩,⟨(R u112 Z2478 112),(R (R Z6994 u6 6) u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z244 u70 70),Z3759,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1188,Z5375,Z1188,Z1188⟩,⟨Z1988,Z6572,Z1988,Z1988⟩,⟨Z2774,Z7138,Z2774,Z2774⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4751,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5785,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2171,Z6771,Z2171,Z2171⟩,⟨(R u123 Z3086 123),Z7335,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z738,Z5047,Z738,Z738⟩,⟨(R u96 Z1607 96),(R (R Z6048 u6 6) u70 70),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2334,(R (R Z6896 u6 6) u70 70),Z2334,Z2334⟩,⟨Z3320,Z7526,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7769,(R u65 Z69 65)⟩,⟨Z1041,Z5248,Z1041,Z1041⟩,⟨Z1856,Z6323,Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R (R Z7016 u6 6) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z344,Z3829,Z344,Z344⟩,⟨(R u96 Z1235 96),Z5455,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6632,Z2021,Z2021⟩,⟨(R u119 Z2822 119),(R Z7171 u122 122),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z586,Z4803,Z586,Z586⟩,⟨Z1482,Z5852,Z1482,Z1482⟩,⟨(R u123 Z2223 123),Z6801,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3147,Z7402,Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5069,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),(R (R Z6082 u6 6) u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2359 48),(R (R Z6920 u6 6) u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3352,(R Z7554 u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z152,Z3644,(R Z7809 u122 122),Z152⟩,⟨(R Z1091 u81 81),Z5273,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6410,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2672,Z7053,Z2672,Z2672⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨Z1325,Z5603,Z1325,Z1325⟩,⟨(R u112 Z2067 112),(R (R Z6713 u6 6) u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2870 119),Z7231,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z628,Z4903,Z628,Z628⟩,⟨(R u32 Z1522 32),Z5951,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z6843,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3180,Z7455,Z3180,Z3180⟩⟩,⟨⟨Z923,Z5117,Z923,Z923⟩,⟨(R (R Z1733 u33 33) u50 50),Z6124,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2402 48),(R (R Z6941 u6 6) u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3430,Z7607,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z184,Z3672,Z184,Z184⟩,⟨(R Z1144 u70 70),Z5308,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1948 u6 6),Z6464,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2725 113),Z7099,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z501,Z4212,Z501,Z501⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5738,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6738,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2962,Z7273,Z2962,Z2962⟩⟩,⟨⟨(R Z669 u73 73),Z4947,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1573 32),Z6000,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,(R Z6866 u122 122),Z2305,Z2305⟩,⟨(R u123 (R u119 Z3248 119) 123),Z7493,(R u123 (R u119 Z3248 119) 123),(R u123 (R u119 Z3248 119) 123)⟩⟩,⟨⟨Z968,Z5160,Z968,Z968⟩,⟨Z1763,Z6184,Z1763,Z1763⟩,⟨(R u112 Z2435 112),(R (R Z6963 u6 6) u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3456,Z7659,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3519,Z7742,(R u65 Z30 65)⟩,⟨Z1027,Z5215,Z1027,Z1027⟩,⟨Z1834,Z6274,Z1834,Z1834⟩,⟨(R u112 Z2482 112),(R (R Z7000 u6 6) u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z310,Z3763,Z310,Z310⟩,⟨(R u119 Z1193 119),Z5381,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2002 u55 55),(R Z6592 u122 122),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2778,Z7144,Z2778,Z2778⟩⟩,⟨⟨Z548,Z4760,Z548,Z548⟩,⟨(R u96 Z1444 96),Z5813,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2184,Z6781,Z2184,Z2184⟩,⟨(R u57 Z3106 57),Z7353,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z742,Z5057,Z742,Z742⟩,⟨(R u32 Z1629 32),(R (R Z6056 u6 6) u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2338,(R (R Z6903 u6 6) u70 70),Z2338,Z2338⟩,⟨Z3324,Z7532,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7775,(R u65 Z115 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5259,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1860,Z6350,Z1860,Z1860⟩,⟨Z2645,(R (R Z7022 u6 6) u70 70),Z2645,Z2645⟩⟩,⟨⟨Z349,Z3854,Z349,Z349⟩,⟨(R u96 Z1242 96),Z5478,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R Z6644 u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2833 119),Z7201,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z593,Z4821,Z593,Z593⟩,⟨(R u89 Z1497 89),Z5864,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2228,Z6811,Z2228,Z2228⟩,⟨(R Z3154 u121 121),Z7424,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5075,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),(R (R Z6098 u6 6) u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2363 48),(R (R Z6926 u6 6) u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,Z7568,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3651,Z7822,Z161⟩,⟨Z1102,Z5280,Z1102,Z1102⟩,⟨Z1906,Z6418,Z1906,Z1906⟩,⟨(R Z2676 u115 115),Z7070,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R Z403 u70 70),Z3879,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1333,Z5638,Z1333,Z1333⟩,⟨(R u112 Z2074 112),(R (R Z6719 u6 6) u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2879,Z7250,Z2879,Z2879⟩⟩,⟨⟨Z646,Z4916,Z646,Z646⟩,⟨(R u32 Z1533 32),Z5960,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z6849,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3192,Z7468,Z3192,Z3192⟩⟩,⟨⟨(R Z931 u81 81),Z5133,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1749,Z6136,Z1749,Z1749⟩,⟨(R u48 Z2407 48),(R (R Z6947 u6 6) u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,(R Z7624 u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z188,Z3680,Z188,Z188⟩,⟨Z1148,Z5320,Z1148,Z1148⟩,⟨Z1955,(R Z6482 u122 122),Z1955,Z1955⟩,⟨Z2749,Z7109,Z2749,Z2749⟩⟩,⟨⟨(R Z506 u73 73),Z4564,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1397 89),Z5746,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2145,Z6743,Z2145,Z2145⟩,⟨(R u123 Z3035 123),Z7286,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z678,Z4974,Z678,Z678⟩,⟨(R u32 Z1578 32),(R Z6020 u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,Z6873,Z2313,Z2313⟩,⟨(R u123 (R u119 Z3255 119) 123),Z7500,(R u123 (R u119 Z3255 119) 123),(R u123 (R u119 Z3255 119) 123)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5178,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6200,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R (R (R Z6968 u6 6) u70 70) u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3488,Z7666,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3525,Z7748,(R u1 Z38 1)⟩,⟨Z1031,Z5224,Z1031,Z1031⟩,⟨Z1846,Z6298,Z1846,Z1846⟩,⟨(R u112 Z2487 112),(R (R Z7004 u6 6) u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3799,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z5410,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2009 119),Z6606,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2782,Z7151,Z2782,Z2782⟩⟩,⟨⟨(R Z560 u73 73),Z4774,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1451 96),Z5834,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2198,Z6788,Z2198,Z2198⟩,⟨(R u57 Z3112 57),Z7362,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z5061,Z768,Z768⟩,⟨(R u32 Z1636 32),(R (R Z6068 u6 6) u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2342,(R (R Z6908 u6 6) u70 70),Z2342,Z2342⟩,⟨Z3328,Z7539,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R Z7784 u122 122),(R u65 Z125 65)⟩,⟨Z1070,Z5263,Z1070,Z1070⟩,⟨Z1867,Z6378,Z1867,Z1867⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7030 u6 6) u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,⟨Z1250,Z5507,Z1250,Z1250⟩,⟨(R u48 Z2045 48),(R Z6662 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7208,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z606,Z4846,Z606,Z606⟩,⟨(R u89 Z1504 89),Z5869,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u123 Z2232 123),Z6823,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3158,Z7429,Z3158,Z3158⟩⟩,⟨⟨Z894,Z5091,Z894,Z894⟩,⟨(R u96 Z1657 96),Z6106,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2377 112),(R (R Z6932 u6 6) u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7588,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z172,Z3658,(R Z7847 u122 122),Z172⟩,⟨Z1122,Z5287,Z1122,Z1122⟩,⟨Z1920,Z6430,Z1920,Z1920⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7082,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z470,Z3884,Z470,Z470⟩,⟨(R u89 Z1339 89),Z5666,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2084,(R (R Z6724 u6 6) u70 70),Z2084,Z2084⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7259,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z654,Z4926,Z654,Z654⟩,⟨(R u96 Z1547 96),Z5978,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6855,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3207 u122 122),Z7474,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z936,Z5141,Z936,Z936⟩,⟨Z1754,Z6144,Z1754,Z1754⟩,⟨(R u48 Z2411 48),(R (R Z6952 u6 6) u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3445,Z7646,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z192,Z3708,Z192,Z192⟩,⟨Z1175,Z5330,Z1175,Z1175⟩,⟨(R Z1972 u70 70),Z6540,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7117,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z510 u73 73),Z4720,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5750,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2155,Z6751,Z2155,Z2155⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7311,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R Z697 u6 6),Z5007,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1599 96),(R (R Z6032 u6 6) u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2318,(R (R Z6886 u6 6) u70 70),Z2318,Z2318⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7505,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z992,Z5186,Z992,Z992⟩,⟨Z1798,Z6210,Z1798,Z1798⟩,⟨(R u48 Z2468 48),(R (R Z6974 u6 6) u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3496,(R Z7675 u122 122),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3534,(R Z7756 u122 122),(R u1 Z45 1)⟩,⟨Z1037,Z5236,Z1037,Z1037⟩,⟨Z1851,Z6314,Z1851,Z1851⟩,⟨(R u113 Z2549 113),(R (R Z7010 u6 6) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z335,Z3817,Z335,Z335⟩,⟨(R u32 Z1219 32),Z5415,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,(R Z6620 u122 122),Z2016,Z2016⟩,⟨Z2786,Z7158,Z2786,Z2786⟩⟩,⟨⟨Z565,Z4784,Z565,Z565⟩,⟨(R u96 Z1458 96),Z5848,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2214 u59 59),Z6794,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3121,Z7377,Z3121,Z3121⟩⟩,⟨⟨Z774,Z5065,Z774,Z774⟩,⟨(R u96 Z1645 96),(R (R Z6075 u6 6) u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2349 48),(R (R Z6912 u6 6) u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,Z7546,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,Z7798,(R u65 Z129 65)⟩,⟨Z1078,Z5267,Z1078,Z1078⟩,⟨Z1871,Z6398,Z1871,Z1871⟩,⟨Z2668,Z7044,Z2668,Z2668⟩⟩,⟨⟨(R Z377 u6 6),Z3866,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5543,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),(R Z6678 u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2865 u55 55),Z7219,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z617,Z4861,Z617,Z617⟩,⟨(R u89 Z1511 89),Z5875,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2248 48),Z6839,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3166,Z7446,Z3166,Z3166⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5104,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2387 112),(R (R Z6937 u6 6) u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3417,(R Z7594 u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z176,Z3665,Z176,Z176⟩,⟨Z1134,Z5303,Z1134,Z1134⟩,⟨Z1925,Z6456,Z1925,Z1925⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7088,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z478,Z4124,Z478,Z478⟩,⟨Z1368,Z5713,Z1368,Z1368⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6730 u6 6) u70 70),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 Z2950 57),Z7266,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z664,Z4932,Z664,Z664⟩,⟨(R u96 Z1557 96),Z5992,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),(R Z6860 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3233 u55 55) u59 59),Z7482,(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5145,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1759,(R Z6160 u122 122),Z1759,Z1759⟩,⟨(R u112 Z2431 112),(R (R Z6958 u6 6) u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3451,Z7653,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3724,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1184 119),Z5369,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1976 u70 70),Z6548,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2770,Z7132,Z2770,Z2770⟩⟩,⟨⟨Z522,Z4741,Z522,Z522⟩,⟨(R u32 Z1419 32),Z5766,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z6758,Z2164,Z2164⟩,⟨(R Z3074 u59 59),Z7319,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z724,Z5028,Z724,Z724⟩,⟨(R u96 Z1603 96),(R (R Z6040 u6 6) u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2329,(R (R Z6891 u6 6) u70 70),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7511,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1015,Z5194,Z1015,Z1015⟩,⟨Z1813,Z6240,Z1813,Z1813⟩,⟨(R u112 Z2474 112),(R (R (R Z6979 u6 6) u70 70) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3503,(R Z7686 u122 122),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3514,(R Z7738 u122 122),(R u65 Z23 65)⟩,⟨Z1022,Z5210,Z1022,Z1022⟩,⟨Z1821,Z6262,Z1821,Z1821⟩,⟨(R u112 Z2479 112),(R (R Z6995 u6 6) u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z300,Z3760,Z300,Z300⟩,⟨(R u119 Z1189 119),Z5376,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1990,Z6578,Z1990,Z1990⟩,⟨Z2775,Z7139,Z2775,Z2775⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4756,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5787,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2177,Z6772,Z2177,Z2177⟩,⟨(R u123 Z3087 123),Z7337,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z739,Z5050,Z739,Z739⟩,⟨(R u96 Z1608 96),(R (R Z6050 u6 6) u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2335,(R (R (R Z6898 u6 6) u70 70) u122 122),Z2335,Z2335⟩,⟨Z3321,(R Z7528 u122 122),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7770,(R u65 Z70 65)⟩,⟨Z1042,Z5253,Z1042,Z1042⟩,⟨Z1857,Z6324,Z1857,Z1857⟩,⟨(R u113 Z2558 113),(R (R Z7017 u6 6) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z345,Z3830,Z345,Z345⟩,⟨(R u96 Z1236 96),Z5459,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2022 119),Z6636,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2823 119),Z7180,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z588,Z4804,Z588,Z588⟩,⟨Z1486,Z5857,Z1486,Z1486⟩,⟨Z2224,Z6805,Z2224,Z2224⟩,⟨Z3151,Z7404,Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5070,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),(R (R Z6084 u6 6) u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2360 48),(R (R Z6922 u6 6) u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3357,Z7556,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z158,Z3645,Z7811,Z158⟩,⟨(R Z1093 u81 81),Z5275,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1899,Z6412,Z1899,Z1899⟩,⟨Z2673,Z7058,Z2673,Z2673⟩⟩,⟨⟨Z389,Z3876,Z389,Z389⟩,⟨Z1327,Z5610,Z1327,Z1327⟩,⟨(R u112 Z2070 112),(R (R Z6714 u6 6) u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2872 119),(R Z7235 u122 122),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z634,Z4904,Z634,Z634⟩,⟨(R u32 Z1523 32),(R (R Z5954 u6 6) u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),(R Z6845 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3181,Z7456,Z3181,Z3181⟩⟩,⟨⟨Z924,Z5125,Z924,Z924⟩,⟨(R (R Z1735 u33 33) u50 50),Z6130,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R (R (R Z6943 u6 6) u70 70) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,Z7612,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z185,Z3675,Z185,Z185⟩,⟨(R Z1145 u70 70),Z5309,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1950 u6 6),Z6466,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2726 113),(R Z7104 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z502,Z4216,Z502,Z502⟩,⟨Z1394,Z5743,Z1394,Z1394⟩,⟨(R (R Z2135 u73 73) u121 121),Z6740,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2965,(R Z7275 u122 122),Z2965,Z2965⟩⟩,⟨⟨(R Z670 u73 73),Z4957,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1574 32),Z6004,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2310,Z6868,Z2310,Z2310⟩,⟨(R u119 Z3251 119),Z7494,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z970,Z5164,Z970,Z970⟩,⟨Z1765,Z6186,Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R (R Z6964 u6 6) u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3460,Z7660,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3521,Z7743,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1028,Z5217,Z1028,Z1028⟩,⟨Z1843,(R Z6282 u122 122),Z1843,Z1843⟩,⟨(R u112 Z2483 112),(R (R Z7001 u6 6) u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z320,Z3764,Z320,Z320⟩,⟨(R u119 Z1194 119),Z5389,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2004,Z6600,Z2004,Z2004⟩,⟨Z2779,Z7146,Z2779,Z2779⟩⟩,⟨⟨Z555,Z4763,Z555,Z555⟩,⟨(R u96 Z1445 96),Z5814,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2185 u122 122),Z6783,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3108,Z7354,Z3108,Z3108⟩⟩,⟨⟨Z748,Z5058,Z748,Z748⟩,⟨(R u32 Z1631 32),(R (R Z6062 u6 6) u70 70),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2339,(R (R Z6904 u6 6) u70 70),Z2339,Z2339⟩,⟨Z3325,Z7534,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7776,(R u65 Z116 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5260,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1863,Z6352,Z1863,Z1863⟩,⟨Z2646,(R (R (R Z7024 u6 6) u70 70) u122 122),Z2646,Z2646⟩⟩,⟨⟨Z350,Z3858,Z350,Z350⟩,⟨(R u96 Z1244 96),Z5479,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z6650,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7202,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z594,Z4828,Z594,Z594⟩,⟨(R u89 Z1498 89),Z5865,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u123 Z2229 123),Z6819,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3155,Z7425,Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5077,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),(R (R Z6100 u6 6) u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2364 48),(R (R Z6927 u6 6) u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3388,Z7570,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3653,(R Z7824 u122 122),(R Z162 u3 3)⟩,⟨(R Z1116 u6 6),Z5282,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1911,Z6420,Z1911,Z1911⟩,⟨(R Z2677 u115 115),Z7072,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z404,Z3880,Z404,Z404⟩,⟨(R u89 Z1335 89),Z5649,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2076 112),(R (R Z6721 u6 6) u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2882,(R Z7254 u122 122),Z2882,Z2882⟩⟩,⟨⟨Z648,Z4921,Z648,Z648⟩,⟨(R u32 Z1534 32),Z5964,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6850,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3193,Z7469,Z3193,Z3193⟩⟩,⟨⟨(R Z932 u81 81),Z5138,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1750,Z6138,Z1750,Z1750⟩,⟨(R u48 Z2408 48),(R (R Z6949 u6 6) u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,Z7643,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z189,Z3684,Z189,Z189⟩,⟨Z1160,Z5324,Z1160,Z1160⟩,⟨Z1956,Z6492,Z1956,Z1956⟩,⟨Z2750,Z7110,Z2750,Z2750⟩⟩,⟨⟨(R Z507 u73 73),Z4568,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1398 89),Z5747,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2146,(R Z6745 u122 122),Z2146,Z2146⟩,⟨(R u123 Z3044 123),(R Z7291 u122 122),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z690,Z4981,Z690,Z690⟩,⟨(R u32 Z1580 32),Z6026,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,(R Z6875 u122 122),Z2314,Z2314⟩,⟨Z3264,Z7502,Z3264,Z3264⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5183,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6202,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R (R Z6970 u6 6) u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3489,Z7667,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3528,Z7749,(R u1 Z39 1)⟩,⟨Z1034,Z5225,Z1034,Z1034⟩,⟨Z1847,Z6300,Z1847,Z1847⟩,⟨(R u113 Z2507 113),(R (R (R Z7006 u6 6) u70 70) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z328,Z3800,Z328,Z328⟩,⟨(R u32 Z1210 32),Z5411,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z6608,Z2010,Z2010⟩,⟨Z2783,Z7152,Z2783,Z2783⟩⟩,⟨⟨(R Z561 u73 73),Z4776,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1452 96),Z5837,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2204,(R Z6790 u122 122),Z2204,Z2204⟩,⟨Z3115,Z7371,Z3115,Z3115⟩⟩,⟨⟨Z771,Z5062,Z771,Z771⟩,⟨(R u32 Z1642 32),(R (R Z6070 u6 6) u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2343,(R (R Z6909 u6 6) u70 70),Z2343,Z2343⟩,⟨Z3331,Z7540,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z7786,(R u65 Z126 65)⟩,⟨Z1071,Z5264,Z1071,Z1071⟩,⟨Z1868,Z6380,Z1868,Z1868⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7035 u6 6) u70 70) u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z360,Z3862,Z360,Z360⟩,⟨(R u89 Z1281 89),Z5508,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2047 48),(R Z6664 u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7209,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z612,Z4849,Z612,Z612⟩,⟨(R u89 Z1505 89),Z5870,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u123 Z2235 123),Z6824,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3163,(R Z7431 u122 122),Z3163,Z3163⟩⟩,⟨⟨Z895,Z5097,Z895,Z895⟩,⟨(R u96 Z1658 96),Z6108,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2378 112),(R (R Z6933 u6 6) u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z7589,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z173,Z3660,Z173,Z173⟩,⟨Z1125,Z5290,Z1125,Z1125⟩,⟨Z1922,(R Z6438 u122 122),Z1922,Z1922⟩,⟨(R u113 Z2712 113),Z7085,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,⟨(R u89 Z1341 89),Z5693,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u57 Z2086 57),(R (R Z6725 u6 6) u70 70),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7260,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z658,Z4927,Z658,Z658⟩,⟨(R u96 Z1548 96),Z5980,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6856,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3208,(R Z7476 u122 122),Z3208,Z3208⟩⟩,⟨⟨Z941,Z5142,Z941,Z941⟩,⟨Z1755,Z6146,Z1755,Z1755⟩,⟨(R u112 Z2428 112),(R (R Z6953 u6 6) u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,(R Z7649 u122 122),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z193,Z3710,Z193,Z193⟩,⟨Z1177,Z5345,Z1177,Z1177⟩,⟨(R Z1973 u70 70),Z6544,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2764,Z7128,Z2764,Z2764⟩⟩,⟨⟨Z512,Z4732,Z512,Z512⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5751,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2156,Z6754,Z2156,Z2156⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z7312,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨(R Z719 u70 70),Z5014,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1600 96),(R (R Z6034 u6 6) u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,(R (R Z6887 u6 6) u70 70),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7506,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z993,Z5189,Z993,Z993⟩,⟨Z1800,Z6212,Z1800,Z1800⟩,⟨(R u48 Z2471 48),(R (R Z6975 u6 6) u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3498,Z7677,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3542,Z7758,(R u65 Z63 65)⟩,⟨Z1038,Z5237,Z1038,Z1038⟩,⟨Z1852,Z6316,Z1852,Z1852⟩,⟨(R u113 Z2551 113),(R (R Z7011 u6 6) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3823,Z340,Z340⟩,⟨(R u32 Z1221 32),Z5416,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2017 119),Z6626,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2815 119),(R Z7160 u122 122),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z567,Z4787,Z567,Z567⟩,⟨Z1466,Z5849,Z1466,Z1466⟩,⟨Z2217,Z6798,Z2217,Z2217⟩,⟨Z3134,(R Z7389 u122 122),Z3134,Z3134⟩⟩,⟨⟨Z775,Z5066,Z775,Z775⟩,⟨(R u96 Z1646 96),(R (R Z6076 u6 6) u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z6914 u6 6) u70 70) u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,Z7547,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7803,(R u65 Z130 65)⟩,⟨Z1082,Z5269,Z1082,Z1082⟩,⟨(R (R Z1893 u5 5) u33 33),Z6400,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2669,Z7048,Z2669,Z2669⟩⟩,⟨⟨Z378,Z3868,Z378,Z378⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5561,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),(R Z6680 u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2866,Z7221,Z2866,Z2866⟩⟩,⟨⟨Z618,Z4875,Z618,Z618⟩,⟨Z1512,(R (R Z5879 u6 6) u70 70),Z1512,Z1512⟩,⟨(R u48 Z2249 48),Z6840,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3167,(R Z7450 u122 122),Z3167,Z3167⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5105,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6116,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2388 112),(R (R Z6938 u6 6) u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3424,Z7596,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z177,Z3666,Z177,Z177⟩,⟨Z1139,Z5304,Z1139,Z1139⟩,⟨Z1929,Z6458,Z1929,Z1929⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7092 u122 122),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R Z483 u9 9),Z4148,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R Z1383 u25 25) u59 59),Z5720,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2110,Z6733,Z2110,Z2110⟩,⟨(R u57 Z2956 57),(R Z7269 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z665 u73 73),Z4938,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1558 96),Z5994,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z6862,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3234 u59 59),(R Z7487 u122 122),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5146,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1760,Z6166,Z1760,Z1760⟩,⟨(R u112 Z2432 112),(R (R Z6959 u6 6) u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3452,Z7654,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1185,Z5370,Z1185,Z1185⟩,⟨Z1977,(R Z6560 u122 122),Z1977,Z1977⟩,⟨Z2771,(R Z7134 u122 122),Z2771,Z2771⟩⟩,⟨⟨Z531,Z4743,Z531,Z531⟩,⟨(R u32 Z1420 32),Z5775,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2166,Z6759,Z2166,Z2166⟩,⟨(R Z3075 u59 59),Z7322,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z735,Z5030,Z735,Z735⟩,⟨(R u96 Z1604 96),(R (R Z6042 u6 6) u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2331,(R (R Z6892 u6 6) u70 70),Z2331,Z2331⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7522,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1016,Z5196,Z1016,Z1016⟩,⟨(R Z1814 u115 115),Z6244,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z6981 u6 6) u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,Z7733,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34971 ok34971)
