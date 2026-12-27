import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s20439 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 9372080991117006307372) (lf 2113546) (lf 2113546)) (node (lf 97318524510351) (lf 909824992068845618) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232641470535) (lf 111062620389426) (lf 52232641470535) (lf 52232641470535)) (lf 3490077)) (node (node (lf 113260302041231) (lf 9372081006510169096264) (lf 113260302041231) (lf 113260302041231)) (node (lf 135802505322663) (lf 9076437670186895654920) (lf 135802505322663) (lf 135802505322663)) (lf 14832853197) (lf 3260783)) (node (node (lf 50029859676187) (lf 909815644810723340) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 108861181181966) (lf 12684992669) (lf 12684992669)) (lf 69826572574799) (lf 9371864802941729341456)) (node (node (lf 98967590600869) (lf 801729254693158938) (lf 98967590600869) (lf 98967590600869)) (node (lf 13826097355) (lf 108861986488346) (lf 13826097355) (lf 13826097355)) (lf 139105067245805) (lf 7379454321087469649950))) (node (node (node (lf 11342585993) (lf 9371873826633658515502) (lf 11342585993) (lf 11342585993)) (node (lf 11879702701) (lf 14093533217) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571222) (lf 115462277578826) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227955)) (node (node (lf 7674638256168252850312) (lf 9372026969911710318676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 16375676936) (lf 12416639129) (lf 12416639129)) (lf 14967070935) (lf 3277179)) (node (node (lf 1286173) (lf 1157516373229092878) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 91269397528596) (lf 12819226783) (lf 12819226783)) (lf 2023635) (lf 7600842268271616311320)) (node (node (lf 97318121824421) (lf 97867542044722) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 11946721330) (lf 1695823) (lf 1695823)) (lf 2105473) (lf 8043618172535514284062))) (node (node (node (lf 5033517067) (lf 9150548930943806783542) (lf 5033517067) (lf 5033517067)) (node (lf 12550856883) (lf 129755660951622) (lf 12550856883) (lf 12550856883)) (node (lf 14564270233) (lf 16509747310) (lf 14564270233) (lf 14564270233)) (lf 3162439)) (node (node (lf 47832447000599) (lf 1157506477221642248) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001394393243) (lf 11007000588) (lf 138001394393243) (lf 138001394393243)) (lf 1827025) (lf 5829873768000938803216)) (node (node (lf 8117414157133615939724) (lf 1125988427059118094) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105529) (lf 747687708163620886) (lf 2105529) (lf 2105529)) (lf 66528440148023) (lf 8855148809891132719132)) (node (node (lf 11678351531) (lf 17248337958) (lf 11678351531) (lf 11678351531)) (node (lf 999913480378728590) (lf 115459727671378) (lf 999913480378728590) (lf 999913480378728590)) (lf 3326211) (lf 9372026940224896368670))) (node (node (node (lf 112711552868493) (lf 9298122885732774887482) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508531) (lf 1157560358258262098) (lf 65424767508531) (lf 65424767508531)) (lf 138003407790235) (lf 3342675)) (node (node (lf 48929945329673) (lf 141303619846152) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124085) (lf 1062960572129689612) (lf 4094124085) (lf 4094124085)) (lf 991305) (lf 7822176171160722800656)) (node (node (lf 8191210140627843104918) (lf 10805755926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453641) (lf 15838920726) (lf 44535120453641) (lf 44535120453641)) (lf 1153058410315055288) (lf 9150422815860589019164)) (node (node (lf 130304812884133) (lf 801734202965245994) (lf 130304812884133) (lf 130304812884133)) (node (lf 185823505596499) (lf 15839051814) (lf 185823505596499) (lf 185823505596499)) (lf 3457297) (lf 7896134297435675148328)))) (node (node (node (node (lf 1220749) (lf 9371765740242601426990) (lf 1220749) (lf 1220749)) (node (lf 105015105904783) (lf 141303083319346) (lf 105015105904783) (lf 105015105904783)) (node (lf 65426780905495) (lf 16376021042) (lf 65426780905495) (lf 65426780905495)) (lf 3211559)) (node (node (lf 1187857) (lf 8855401038958056620110) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 82472499068936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980353237) (lf 3482023)) (node (node (lf 10404224882845128286218) (lf 88520082178060) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341791) (lf 9530359822) (lf 4228341791) (lf 4228341791)) (lf 1648386740367253582) (lf 9372026932528314974224)) (node (node (lf 161631833489447) (lf 909815645750247450) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535388921869) (lf 10335666202) (lf 44535388921869) (lf 44535388921869)) (lf 139104127525053) (lf 7600842271570151194654))) (node (node (node (lf 13490266249) (lf 9372062977818008420398) (lf 13490266249) (lf 13490266249)) (node (lf 11879686313) (lf 2105580) (lf 11879686313) (lf 11879686313)) (node (lf 5973401685) (lf 135253487173706) (lf 5973401685) (lf 5973401685)) (lf 3391797)) (node (node (lf 46731190542357) (lf 9372026971011221946454) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 1108015259832991752) (lf 12416524441) (lf 12416524441)) (lf 17114587351) (lf 3416479)) (node (node (lf 33537051025421) (lf 10805690382) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 111060607123476) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1728691) (lf 8043600154838469885976)) (node (node (lf 101716168335497) (lf 141300533067846) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197556239) (lf 1933476) (lf 61028197556239) (lf 61028197556239)) (lf 1056881) (lf 9371783745845017919518))) (node (node (node (lf 42333143932939) (lf 9372026953419035902006) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538661834773) (lf 1157560357452955718) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033349713947) (lf 137455463252086) (lf 50033349713947) (lf 50033349713947)) (lf 3293511)) (node (node (lf 1252047979033067543) (lf 90170759118856) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 138001528610987) (lf 134151425589260) (lf 138001528610987) (lf 138001528610987)) (lf 1810641) (lf 6862891436130552741904)) (node (node (lf 34636696870935) (lf 801729254290505748) (lf 34636696870935) (lf 34636696870935)) (node (lf 9445588753034933305504) (lf 129753379160086) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1684412239320891446) (lf 7379454319987958022172)) (node (node (lf 26941055131661) (lf 1157536166049300518) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965201) (lf 15839035502) (lf 7583965201) (lf 7583965201)) (lf 3482023) (lf 7379517376979811090472))) (node (node (node (lf 918828892453732493) (lf 9298140900131284402234) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424633258023) (lf 135255769227382) (lf 65424633258023) (lf 65424633258023)) (lf 9224371956933029609626) (lf 3539287)) (node (node (lf 84122774184073) (lf 1157506477490077708) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 9076464695083194810382) (lf 4094074925) (lf 4094074925)) (lf 8121098281) (lf 7600842263873569800208)) (node (node (lf 270367) (lf 1157536164975558678) (lf 270367) (lf 270367)) (node (lf 118761216090310) (lf 137449020801046) (lf 118761216090310) (lf 118761216090310)) (lf 69827377979451) (lf 9371846795140289593372)) (node (node (lf 8707709976289488486540) (lf 11409563690) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 137450094542886) (lf 1744981) (lf 1744981)) (lf 3293463) (lf 9371909852132142661672)))) (node (node (node (node (lf 1122313) (lf 7600959373956556062766) (lf 1122313) (lf 1122313)) (node (lf 855780697969082510) (lf 1125997774183022642) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 119311441748119) (lf 1108015262651564082) (lf 119311441748119) (lf 119311441748119)) (lf 3326247)) (node (node (lf 44533509398537) (lf 8855419053356566134862) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655861) (lf 91268592222216) (lf 3825655861) (lf 3825655861)) (lf 16980353181) (lf 3309943)) (node (node (lf 120407194837147) (lf 1157560353560641548) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341879) (lf 1062960572263907342) (lf 8523341879) (lf 8523341879)) (lf 140753663525072) (lf 6862891440528599253016)) (node (node (lf 100067236446375) (lf 141303083122714) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912724082829) (lf 1126034057596977178) (lf 114912724082829) (lf 114912724082829)) (lf 69827243729007) (lf 8043591150937750011934))) (node (node (node (lf 1812045835) (lf 8043618185729653817398) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 2105588) (lf 16174686353) (lf 16174686353)) (node (lf 5973286937) (lf 16376283218) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 12147957909) (lf 9298276037806919712880) (lf 12147957909) (lf 12147957909)) (node (lf 67623924949035) (lf 7453124193896525578252) (lf 67623924949035) (lf 67623924949035)) (lf 17114587295) (lf 3506559)) (node (node (lf 85837127663781805736230924) (lf 1157536164438687758) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 16375775252) (lf 1564833) (lf 1564833)) (lf 139104933028053) (lf 9372026936926361485336)) (node (node (lf 1400875) (lf 17248977060) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 16778559610) (lf 114912858300615) (lf 114912858300615)) (lf 2105585) (lf 8043708244528061857822))) (node (node (node (lf 42334217805837) (lf 9150485882748046737466) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 111061479833674) (lf 134702322573461) (lf 134702322573461)) (lf 121510733439179) (lf 3293515)) (node (node (lf 117658348617879) (lf 9127075848) (lf 117658348617879) (lf 117658348617879)) (node (lf 138001260109979) (lf 108861046964236) (lf 138001260109979) (lf 138001260109979)) (lf 2105561) (lf 9371648630159615164432)) (node (node (lf 52231030431771) (lf 141303619944468) (lf 52231030431771) (lf 52231030431771)) (node (lf 179226167279687) (lf 1125990076863430678) (lf 179226167279687) (lf 179226167279687)) (lf 140204444672183) (lf 7600842270470639566876)) (node (node (lf 130304007577771) (lf 141303083221030) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448465) (lf 135256306122870) (lf 14027448465) (lf 14027448465)) (lf 3178761) (lf 8043618178033072422952))) (node (node (node (lf 43433863553039) (lf 9371864833728054919240) (lf 43433863553039) (lf 43433863553039)) (node (lf 101717107957927) (lf 17248977006) (lf 101717107957927) (lf 101717107957927)) (lf 6241869901) (lf 3408225)) (node (node (lf 119309428007049) (lf 747686058225090572) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107757) (lf 84671925010446) (lf 8389107757) (lf 8389107757)) (lf 139104396091565) (lf 7527091316375616405520)) (node (node (lf 1319071) (lf 141297311399958) (lf 1319071) (lf 1319071)) (node (lf 972891882211819656) (lf 11007115290) (lf 972891882211819656) (lf 972891882211819656)) (lf 1702428837122097210) (lf 8855419025868775440412)) (node (node (lf 61026184060971) (lf 945849391041364010) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311307530389) (lf 111062083518506) (lf 119311307530389) (lf 119311307530389)) (lf 3490073) (lf 9372080988917983051816)))) (node (node (node (node (lf 40134926082057) (lf 7896134300734210031662) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 13288611910) (lf 3288703017) (lf 3288703017)) (node (lf 135804116164759) (lf 13288456262) (lf 135804116164759) (lf 135804116164759)) (lf 3309867)) (node (node (lf 79724190736521) (lf 9298239990318203011150) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825541145) (lf 111059801817096) (lf 3825541145) (lf 3825541145)) (lf 6376087583) (lf 3506553)) (node (node (lf 119857371906203) (lf 725164211931660302) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325103) (lf 11007066132) (lf 12819325103) (lf 12819325103)) (lf 2056437) (lf 6715326495137909162008)) (node (node (lf 1384489) (lf 1157560354500165658) (lf 1384489) (lf 1384489)) (node (lf 1062970472298815690) (lf 11409850410) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1153061709118619870) (lf 9371765731446508404766))) (node (node (node (lf 2885804043) (lf 8855364996966898057270) (lf 2885804043) (lf 2885804043)) (node (lf 168228903354419) (lf 17249026170) (lf 168228903354419) (lf 168228903354419)) (node (lf 16711885015) (lf 1999084) (lf 16711885015) (lf 16711885015)) (lf 3473729)) (node (node (lf 954862087519273109) (lf 88520619204628) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 103916399648939) (lf 738675010679554060) (lf 103916399648939) (lf 103916399648939)) (lf 729121) (lf 6198790635077291409424)) (node (node (lf 121506572230797) (lf 141296774529038) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548449) (lf 1098989369685524500) (lf 1548449) (lf 1548449)) (lf 1135043461982617780) (lf 6862900449926877265948)) (node (node (lf 1342104577746755594) (lf 1157522971909570598) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 122609439694991) (lf 111061681160266) (lf 122609439694991) (lf 122609439694991)) (lf 3227907) (lf 8855419026968287068190))) (node (node (node (lf 9887797121271134789642) (lf 9298086856935755857978) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 9002857885867424759956) (lf 1157562556744679498) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 138003676356763) (lf 3195219)) (node (node (lf 1253401) (lf 891801246032773128) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 9396142092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9445732885817342951584) (lf 7379409277394614468624)) (node (node (lf 105014032031895) (lf 747686058896179222) (lf 105014032031895) (lf 105014032031895)) (node (lf 13826064583) (lf 97866601611286) (lf 13826064583) (lf 13826064583)) (lf 1144050661371592886) (lf 7527109337371195686940)) (node (node (lf 103915460059277) (lf 1107976778603741222) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948497) (lf 97867675353126) (lf 16174948497) (lf 16174948497)) (lf 3244301) (lf 9150485872852442087464))) (node (node (node (lf 9961593105864873598986) (lf 9371909869724328706120) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 100617327796375) (lf 6272523563778688778248) (lf 100617327796375) (lf 100617327796375)) (lf 8389369941) (lf 3514795)) (node (node (lf 7969822190145161560200) (lf 10805673996) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107357) (lf 1125990076326559758) (lf 12685107357) (lf 12685107357)) (lf 138554573168812) (lf 9371783738148436525072)) (node (node (lf 99517413531813) (lf 141298251284506) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486230763086635018) (lf 1125990077131866138) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1144052860663316666) (lf 9372026939125384740892)) (node (node (lf 61027123585067) (lf 1157562554597195818) (lf 61027123585067) (lf 61027123585067)) (node (lf 1098999269854716052) (lf 16375955498) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3293467) (lf 8855337969871575646252))))) (node (node (node (node (node (lf 1155209) (lf 7600878309163263246382) (lf 1155209) (lf 1155209)) (node (lf 97318524477583) (lf 1157536166854606898) (lf 97318524477583) (lf 97318524477583)) (node (lf 65426781003847) (lf 115460666966066) (lf 65426781003847) (lf 65426781003847)) (lf 3359007)) (node (node (lf 113261375783055) (lf 9372026965513663807564) (lf 113261375783055) (lf 113261375783055)) (node (lf 135801968320663) (lf 738671711876186120) (lf 135801968320663) (lf 135801968320663)) (lf 16980353243) (lf 3285391)) (node (node (lf 50029725442059) (lf 945844441829752844) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091053) (lf 111060204470286) (lf 16980091053) (lf 16980091053)) (lf 69826572574767) (lf 8043708236831480463376)) (node (node (lf 1368103) (lf 1157522971104264218) (lf 1368103) (lf 1368103)) (node (lf 14631403723) (lf 111061009776666) (lf 14631403723) (lf 14631403723)) (lf 139105067180221) (lf 8043537107742221467678))) (node (node (node (lf 13490069641) (lf 9150548926545760272430) (lf 13490069641) (lf 13490069641)) (node (lf 11879702697) (lf 14094180434) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 15839346762) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277107)) (node (node (lf 7674638256168252833928) (lf 9150566962934502342742) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 135249057988616) (lf 12416622761) (lf 12416622761)) (lf 14967070927) (lf 3309947)) (node (node (lf 15944730714125) (lf 765700456868823054) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 93468420816916) (lf 17114325167) (lf 17114325167)) (lf 2023603) (lf 8855247886883911794712)) (node (node (lf 101716168335525) (lf 1343649) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028331806791) (lf 13288898630) (lf 61028331806791) (lf 61028331806791)) (lf 1056895) (lf 8855274911780210950174))) (node (node (node (lf 1155085) (lf 9298122883533751631926) (lf 1155085) (lf 1155085)) (node (lf 102266796671155) (lf 141303083483206) (lf 102266796671155) (lf 102266796671155)) (node (lf 1794139) (lf 16778215534) (lf 1794139) (lf 1794139)) (lf 3211591)) (node (node (lf 47832447049751) (lf 725162012505718792) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276715) (lf 891802895568650252) (lf 105015911276715) (lf 105015911276715)) (lf 2105567) (lf 6198808649475800924176)) (node (node (lf 8117414157133615890572) (lf 1157562552718147598) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1450145) (lf 11007082518) (lf 1450145) (lf 1450145)) (lf 69826975031351) (lf 9150296715071022415900)) (node (node (lf 12483657899) (lf 891803996489564198) (lf 12483657899) (lf 12483657899)) (node (lf 999913480378695822) (lf 134154512793682) (lf 999913480378695822) (lf 999913480378695822)) (lf 3350935) (lf 7379481348182792060968))) (node (node (node (lf 13758603405) (lf 9371909862027747311674) (lf 13758603405) (lf 13758603405)) (node (lf 34638307680295) (lf 1157562557281550418) (lf 34638307680295) (lf 34638307680295)) (lf 9224371956933029675210) (lf 3391829)) (node (node (lf 84628054252200188107210772) (lf 1107974028146950152) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124077) (lf 1108015260101427212) (lf 4094124077) (lf 4094124077)) (lf 991273) (lf 8043537100045640073232)) (node (node (lf 8191210140627843104910) (lf 891801246972297238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 48933166964745) (lf 10067230742) (lf 48933166964745) (lf 48933166964745)) (lf 1153058410180837560) (lf 9297996768450533867548)) (node (node (lf 130303739076749) (lf 1157522972178006058) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410953392339) (lf 11140972582) (lf 120410953392339) (lf 120410953392339)) (lf 3490065) (lf 8855364989270316662824)))) (node (node (node (node (lf 1351821) (lf 8043618181331607306286) (lf 1351821) (lf 1351821)) (node (lf 105015105872015) (lf 141299190448178) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151126) (lf 135251876560946) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227943)) (node (node (lf 9346855575561) (lf 9150548944137946316878) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 84671522357256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832803997) (lf 3211639)) (node (node (lf 10404368998033204142090) (lf 141296640311308) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341883) (lf 16375726094) (lf 8523341883) (lf 8523341883)) (lf 1648386740367253550) (lf 5829873772398985314328)) (node (node (lf 161631833538599) (lf 1157536165243994138) (lf 161631833538599) (lf 161631833538599)) (node (lf 51132458688525) (lf 16375824410) (lf 51132458688525) (lf 51132458688525)) (lf 9445872513900345000124) (lf 8043564129339985739806))) (node (node (node (lf 110512261177481) (lf 8043618184630142189620) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 1319022) (lf 11879686289) (lf 11879686289)) (node (lf 5973401625) (lf 137452510462026) (lf 5973401625) (lf 5973401625)) (lf 3359031)) (node (node (lf 46732801155093) (lf 9372062999808240975958) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 5682236762817187397644) (lf 16711622825) (lf 16711622825)) (lf 14967038111) (lf 3506557)) (node (node (lf 51129237069837) (lf 17248141326) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 115458653700116) (lf 1564861) (lf 1564861)) (lf 1126035163149123762) (lf 7379535382582227583000)) (node (node (lf 828759099802173604) (lf 111061681578058) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 61029271330887) (lf 1343598) (lf 61029271330887) (lf 61029271330887)) (lf 2105599) (lf 7600959365160463040542))) (node (node (node (lf 24740957921293) (lf 9372062982216054931510) (lf 24740957921293) (lf 24740957921293)) (node (lf 1387141674337476628) (lf 1157562556476244038) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 67626072694811) (lf 1108015264262176842) (lf 67626072694811) (lf 67626072694811)) (lf 3342663)) (node (node (lf 1252047979033116695) (lf 747686057956655112) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001528610971) (lf 91268860657676) (lf 138001528610971) (lf 138001528610971)) (lf 2105565) (lf 7379400270195359711248)) (node (node (lf 52228882915351) (lf 10805739540) (lf 52228882915351) (lf 52228882915351)) (node (lf 1630279) (lf 90170020708374) (lf 1630279) (lf 1630279)) (lf 1684415537855774774) (lf 6862963500321660567580)) (node (node (lf 33538124898317) (lf 945847192018108454) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448525) (lf 16375906414) (lf 14027448525) (lf 14027448525)) (lf 3514795) (lf 7896026211044618059816))) (node (node (node (lf 1171471) (lf 9371927876426256826426) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 141303754883190) (lf 65424633258007) (lf 65424633258007)) (lf 9224362949183415074970) (lf 3359067)) (node (node (lf 119307280507029) (lf 725162012774154252) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074909) (lf 738672811790483470) (lf 4094074909) (lf 4094074909)) (lf 7583899689) (lf 8043564121643404345360)) (node (node (lf 270365) (lf 945844442500841494) (lf 270365) (lf 270365)) (node (lf 972891882211819656) (lf 1098989369819742230) (lf 972891882211819656) (lf 972891882211819656)) (lf 68727731871803) (lf 9371864809538799108124)) (node (node (lf 8707709976289488437388) (lf 17248370730) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972369429) (lf 97867943788586) (lf 48933972369429) (lf 48933972369429)) (lf 3326231) (lf 9298239969427482083368)))) (node (node (node (node (lf 22541666230281) (lf 8855337970971087274030) (lf 22541666230281) (lf 22541666230281)) (node (lf 855780697969049742) (lf 1157562555134066738) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 135804250415303) (lf 111063962566726) (lf 135804250415303) (lf 135804250415303)) (lf 3195179)) (node (node (lf 82209907429036952849072140) (lf 9298140911126400680014) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655833) (lf 93467615510536) (lf 3825655833) (lf 3825655833)) (lf 6376087639) (lf 3342711)) (node (node (lf 120409073885339) (lf 1125988426924900364) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 738672812193136660) (lf 4228243487) (lf 4228243487)) (lf 140753663295664) (lf 7379400274593406222360)) (node (node (lf 11678318759) (lf 141297579835418) (lf 11678318759) (lf 11678318759)) (node (lf 130306960629963) (lf 11141414950) (lf 130306960629963) (lf 130306960629963)) (lf 69826975227999) (lf 6863008537417445982238))) (node (node (node (lf 2885787659) (lf 9297996782744185028662) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 16510099574) (lf 1466419) (lf 1466419)) (node (lf 8120901657) (lf 135254024044626) (lf 8120901657) (lf 8120901657)) (lf 3375425)) (node (node (lf 14295441557) (lf 9372063014101892137072) (lf 14295441557) (lf 14295441557)) (node (lf 67623924949019) (lf 81373255860236) (lf 67623924949019) (lf 67623924949019)) (lf 778329) (lf 3539327)) (node (node (lf 86322065875085) (lf 945844441963970574) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105535) (lf 135249863294996) (lf 2105535) (lf 2105535)) (lf 139104933028021) (lf 9372062965723380514840)) (node (node (lf 25841543503883) (lf 765703206922960934) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912858300559) (lf 945864784405479494) (lf 114912858300559) (lf 114912858300559)) (lf 3162371) (lf 9371873817837565493278))) (node (node (node (lf 9887652997286160605194) (lf 8043699252721969889338) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 134702591025317) (lf 141300801060938) (lf 134702591025317) (lf 134702591025317)) (lf 121510733373595) (lf 3342667)) (node (node (lf 963870386419859607) (lf 10805641224) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001260044443) (lf 111060070252556) (lf 138001260044443) (lf 138001260044443)) (lf 1777825) (lf 6198817656675055681552)) (node (node (lf 86441664369572614550798350) (lf 1125988427461771284) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167328839) (lf 91269531746326) (lf 179226167328839) (lf 179226167328839)) (lf 136905775308983) (lf 8043591149838238384156)) (node (node (lf 103915460059301) (lf 91270270533670) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432137) (lf 137455329378426) (lf 14027432137) (lf 14027432137)) (lf 3211529) (lf 8855274917277769089064))) (node (node (node (lf 43433863667727) (lf 8855365006862502707272) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 141303753916526) (lf 101717107859607) (lf 101717107859607)) (lf 8389369947) (lf 3440993)) (node (node (lf 6789122479188201341064) (lf 765700456734605324) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107741) (lf 11007016974) (lf 8389107741) (lf 8389107741)) (lf 132507057627309) (lf 7896026197850478526480)) (node (node (lf 1319069) (lf 1107974029086474262) (lf 1319069) (lf 1319069)) (node (lf 118761216090248) (lf 909817295017689114) (lf 118761216090248) (lf 118761216090248)) (lf 1702429936633724986) (lf 9150566931048665137180)) (node (node (lf 34637770743847) (lf 93469293789226) (lf 34637770743847) (lf 34637770743847)) (node (lf 990910679573217428) (lf 115460130095146) (lf 990910679573217428) (lf 990910679573217428)) (lf 3195163) (lf 7379535393577343860780)))) (node (node (node (node (lf 1188989886728896521) (lf 8043708253324154880046) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288702993) (lf 17248600134) (lf 3288702993) (lf 3288702993)) (node (lf 135804116066455) (lf 16376184902) (lf 135804116066455) (lf 135804116066455)) (lf 3326251)) (node (node (lf 97316511015053) (lf 9372026966613175435342) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 115457848393736) (lf 8120639513) (lf 8120639513)) (lf 6376054863) (lf 3187075)) (node (node (lf 981886983952629915) (lf 1157509776159227918) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 909817294615035924) (lf 12819325087) (lf 12819325087)) (lf 2007251) (lf 6862900447727854010392)) (node (node (lf 26940786663433) (lf 1125988427864424474) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769868) (lf 945849391242690602) (lf 990906280989769868) (lf 990906280989769868)) (lf 9445881521099733975230) (lf 7527109338470707314718))) (node (node (node (lf 5033287691) (lf 9150512902146787754038) (lf 5033287691) (lf 5033287691)) (node (lf 168229171789875) (lf 1157536168196784198) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564384921) (lf 16510713974) (lf 14564384921) (lf 14564384921)) (lf 3506497)) (node (node (lf 1237015) (lf 141300532297761) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 6125012663782550487052) (lf 103916399648923) (lf 103916399648923)) (lf 106390194915959185433296928) (lf 6862873421732043227152)) (node (node (lf 121508719730843) (lf 141303619895310) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105533) (lf 9076743921558627172372) (lf 2105533) (lf 2105533)) (lf 2023543) (lf 7822131141761518780444)) (node (node (lf 1342104577880973322) (lf 11140382753) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 122609439662223) (lf 1107996570014367818) (lf 122609439662223) (lf 122609439662223)) (lf 3260675) (lf 9150566932148176764958))) (node (node (node (lf 10537279629) (lf 9371873833230728282170) (lf 10537279629) (lf 10537279629)) (node (lf 9002857885867424645268) (lf 141303083581522) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 138003407855819) (lf 3227987)) (node (node (lf 13745439023113) (lf 909815644542287880) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 16375709708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 991345) (lf 8043492064049366286352)) (node (node (lf 122606218076311) (lf 1157516373765963798) (lf 122606218076311) (lf 122606218076311)) (node (lf 14362935495) (lf 108861718052886) (lf 14362935495) (lf 14362935495)) (lf 13872528070710259286072) (lf 7822257242551085383708)) (node (node (lf 130304812884139) (lf 1157560355305472038) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728595) (lf 108862791794726) (lf 1728595) (lf 1728595)) (lf 3211535) (lf 9298059825442386935848))) (node (node (node (lf 113811198713999) (lf 9298239987019668127816) (lf 113811198713999) (lf 113811198713999)) (node (lf 135801968418983) (lf 76974940848136) (lf 135801968418983) (lf 135801968418983)) (lf 6241820701) (lf 3539297)) (node (node (lf 1269787) (lf 9396297740) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 91268994875406) (lf 16980091067) (lf 16980091067)) (lf 131957301805228) (lf 7527172381168909221904)) (node (node (lf 11611218085) (lf 747686059164614682) (lf 11611218085) (lf 11611218085)) (node (lf 1486237360156401674) (lf 91269800181786) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 2072701) (lf 9372062967922403770396)) (node (node (lf 61026049810447) (lf 11946696754) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 135251339690026) (lf 1761367) (lf 1761367)) (lf 3326235) (lf 9371864818334892130348))))) (node (node (node (node (node (lf 1220745) (lf 7896026214343152943150) (lf 1220745) (lf 1220745)) (node (lf 105015105904807) (lf 1157540564901183538) (lf 105015105904807) (lf 105015105904807)) (node (lf 47834326425623) (lf 15839150130) (lf 47834326425623) (lf 47834326425623)) (lf 3408159)) (node (node (lf 927837191354318991) (lf 9372062994310682837068) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 7010591510958326464662) (lf 81372987424776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832853149) (lf 3309935)) (node (node (lf 50031738724379) (lf 1157540562351046668) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 115458251046926) (lf 16980091037) (lf 16980091037)) (lf 62129856700463) (lf 9371873810140984098832)) (node (node (lf 30239724216359) (lf 10805788698) (lf 30239724216359) (lf 30239724216359)) (node (lf 14631420107) (lf 115459056353306) (lf 14631420107) (lf 14631420107)) (lf 139104664527069) (lf 9371720695450234617886))) (node (node (node (lf 11342651529) (lf 9371909855430677545006) (lf 11342651529) (lf 11342651529)) (node (lf 11879702673) (lf 17248698450) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061472918) (lf 13556891722) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309875)) (node (node (lf 1220629) (lf 9298140915524447191126) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 137448081276936) (lf 12416622745) (lf 12416622745)) (lf 14967070879) (lf 3342715)) (node (node (lf 33537051025429) (lf 801729253887852558) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 97866467393556) (lf 17114325151) (lf 17114325151)) (lf 2056403) (lf 7379517368183718068248)) (node (node (lf 92919941079177) (lf 2105508) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556295) (lf 13557334090) (lf 61028197556295) (lf 61028197556295)) (lf 1056893) (lf 9150422816960100646942))) (node (node (node (lf 15944059559947) (lf 9150566945342316298294) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 108862456578118) (lf 1482805) (lf 1482805)) (node (lf 67626206978075) (lf 16510779510) (lf 67626206978075) (lf 67626206978075)) (lf 3227975)) (node (node (lf 1252030385236410391) (lf 725164211529007112) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 105015911276699) (lf 945846091097194508) (lf 105015911276699) (lf 105015911276699)) (lf 1826977) (lf 6641530507245635469328)) (node (node (lf 1302559) (lf 1157509776561881108) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 909817294749253654) (lf 2105521) (lf 2105521)) (lf 1684415537923154006) (lf 9297870667660967264284)) (node (node (lf 12483674283) (lf 1157533967026012198) (lf 12483674283) (lf 12483674283)) (node (lf 5436465229) (lf 1108000968060878930) (lf 5436465229) (lf 5436465229)) (lf 3416479) (lf 8855220874082240544808))) (node (node (node (lf 13758734477) (lf 8855419042361449857082) (lf 13758734477) (lf 13758734477)) (node (lf 65425170161715) (lf 17248911470) (lf 65425170161715) (lf 65425170161715)) (lf 8191345281055680184474) (lf 3424597)) (node (node (lf 84628054252200188107210760) (lf 1157560353292206088) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 738671712278839310) (lf 4094124061) (lf 4094124061)) (lf 598057) (lf 8043555114444149587984)) (node (node (lf 8191210140627843072142) (lf 1157533965952270358) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4899528713) (lf 16375791638) (lf 4899528713) (lf 4899528713)) (lf 2056315) (lf 9371783744745506291740)) (node (node (lf 6936768500368374268044) (lf 11408850977) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698602707) (lf 16375922726) (lf 14698602707) (lf 14698602707)) (lf 3227927) (lf 9150512894450206359592)))) (node (node (node (node (lf 1351829) (lf 9297996778346138517550) (lf 1351829) (lf 1351829)) (node (lf 855780697969082534) (lf 1107983375673507890) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 103367511432038939215052822) (lf 137450899849266) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260711)) (node (node (lf 26939175837705) (lf 9298122896727891165262) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 11006967816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16980353229) (lf 3252619)) (node (node (lf 10404369013426366930954) (lf 141303619878924) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228309039) (lf 135249460641806) (lf 4228309039) (lf 4228309039)) (lf 1648386740299874350) (lf 6198808653873847435288)) (node (node (lf 100617059377319) (lf 945844442769276954) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495245659191222346) (lf 135250265948186) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 9445872513899808129212) (lf 8855220868584682405918))) (node (node (node (lf 900812294652559497) (lf 9372026952319524274228) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879653521) (lf 2105454) (lf 11879653521) (lf 11879653521)) (node (lf 8120901717) (lf 15839412306) (lf 8120901717) (lf 8120901717)) (lf 3391803)) (node (node (lf 46732801187861) (lf 9298239996915272777818) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 738668413609689100) (lf 1531963) (lf 1531963)) (lf 17114587343) (lf 3539325)) (node (node (lf 51131384569883) (lf 891801246435426318) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564857) (lf 15838904340) (lf 1564857) (lf 1564857)) (lf 16980549845) (lf 8043618169236979400728)) (node (node (lf 828759099802173576) (lf 115459728089170) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 61028197523471) (lf 1999012) (lf 61028197523471) (lf 61028197523471)) (lf 2105597) (lf 8043681222930297585694))) (node (node (node (lf 42333143965709) (lf 8043681238323460374586) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973740197) (lf 945866983227408458) (lf 101716973740197) (lf 101716973740197)) (lf 67626072629275) (lf 3195211)) (node (node (lf 118209782210711) (lf 765700456466169864) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816351084699) (lf 93467883945996) (lf 102816351084699) (lf 102816351084699)) (lf 1810593) (lf 7600761199080276983824)) (node (node (lf 34636696870927) (lf 891801246838079508) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834058006599) (lf 134151425671190) (lf 47834058006599) (lf 47834058006599)) (lf 17114800375) (lf 8043555121041219354652)) (node (node (lf 1351112876781576204) (lf 1157540564095877158) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027448521) (lf 135250937036910) (lf 14027448521) (lf 14027448521)) (lf 3547567) (lf 9371765736944066543656))) (node (node (node (lf 25840603766799) (lf 9150666026733141884986) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 137454792482938) (lf 65424633159703) (lf 65424633159703)) (lf 9224371956382669815962) (lf 3318163)) (node (node (lf 101715094462601) (lf 725164211797442572) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 82472901722126) (lf 8389107765) (lf 8389107765)) (lf 8120770601) (lf 8855220860888101011472)) (node (node (lf 270361) (lf 1157540563022135318) (lf 270361) (lf 270361)) (node (lf 114362699792520) (lf 134156257509398) (lf 114362699792520) (lf 114362699792520)) (lf 69827243499579) (lf 8043735265026314502172)) (node (node (lf 1433647) (lf 891806195512819754) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 801734199542693930) (lf 51132995624981) (lf 51132995624981)) (lf 3408153) (lf 9372026945722454507560)))) (node (node (node (node (lf 40133852274697) (lf 9150485876150976970798) (lf 40133852274697) (lf 40133852274697)) (node (lf 855780147877691534) (lf 13288128545) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 115462009143366) (lf 119311441649815) (lf 119311441649815)) (lf 3244331)) (node (node (lf 82209907429036952849072136) (lf 9371927887421373104206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 97865662087176) (lf 3825639449) (lf 3825639449)) (lf 6376087631) (lf 3408249)) (node (node (lf 120409073901723) (lf 725160913396727822) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 9076473705580984451092) (lf 8523341855) (lf 8523341855)) (lf 1153054011597390000) (lf 8043483061248158040088)) (node (node (lf 12215189671) (lf 141303619993626) (lf 12215189671) (lf 12215189671)) (node (lf 121509793849485) (lf 891803996690890790) (lf 121509793849485) (lf 121509793849485)) (lf 115457138711704186634616894) (lf 7896026205547059920926))) (node (node (node (lf 5033271307) (lf 9371846809433940754486) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 17248993398) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564384981) (lf 137453047332946) (lf 14564384981) (lf 14564384981)) (lf 3408193)) (node (node (lf 12147990677) (lf 9372081028500401651824) (lf 12147990677) (lf 12147990677)) (node (lf 67623924883483) (lf 9076464693983683182604) (lf 67623924883483) (lf 67623924883483)) (lf 761945) (lf 5756068777307456864272)) (node (node (lf 103914386186389) (lf 1157540562485264398) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548473) (lf 137448886583316) (lf 1548473) (lf 1548473)) (lf 136905641074869) (lf 6641539521041959993372)) (node (node (lf 10994520702001000833034) (lf 1157518573862993958) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 122609439695047) (lf 108862657904710) (lf 122609439695047) (lf 122609439695047)) (lf 3195139) (lf 8043735266125826129950))) (node (node (node (lf 9887797112474236461066) (lf 7896134307331279798330) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 134702859460773) (lf 1107996569813041226) (lf 134702859460773) (lf 134702859460773)) (lf 122610245066955) (lf 3391821)) (node (node (lf 117659959230615) (lf 9127862280) (lf 117659959230615) (lf 117659959230615)) (node (lf 7010609527555859234970) (lf 115458116829196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2105553) (lf 6715326490739862650896)) (node (node (lf 86441664369572614550765582) (lf 725164212468531222) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 747680008897871894) (lf 118211393167559) (lf 118211393167559)) (lf 17114783959) (lf 6863008536317934354460)) (node (node (lf 95119232770189) (lf 141298385141798) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 1126035157779693686) (lf 16174948557) (lf 16174948557)) (lf 3326217) (lf 9150422822457658785832))) (node (node (node (lf 9961448981879765196810) (lf 9150512912042392404040) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 135802102669479) (lf 141304022384750) (lf 135802102669479) (lf 135802102669479)) (lf 6241869853) (lf 3473761)) (node (node (lf 7969822190145161576596) (lf 801729253753634828) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 945846091231412238) (lf 12685107381) (lf 12685107381)) (lf 139104127393965) (lf 7896044212248988041232)) (node (node (lf 1319065) (lf 1157560354231730198) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 945846092036718618) (lf 1663051) (lf 1663051)) (lf 16980598971) (lf 9298140883638609985564)) (node (node (lf 25841409253391) (lf 1107978977626996778) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098997070630109332) (lf 15839084586) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244315) (lf 8043618180232095678508)))) (node (node (node (node (lf 1188989886728962057) (lf 8855364992568851546158) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288670225) (lf 13557309514) (lf 3288670225) (lf 3288670225)) (node (lf 9076798002144061571270) (lf 135253218738246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457325)) (node (node (lf 6493974569610265067656) (lf 9298276019115222040654) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639157) (lf 15838806024) (lf 12416639157) (lf 12416639157)) (lf 8523604055) (lf 3219847)) (node (node (lf 119859250954395) (lf 90170759168014) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819292335) (lf 945846091634065428) (lf 12819292335) (lf 12819292335)) (lf 2007219) (lf 8043492068447412797464)) (node (node (lf 31338833174537) (lf 1157562553523453978) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 93469495115818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1153061709118423230) (lf 7822257243650597011486))) (node (node (node (lf 2885902347) (lf 7896161326730020814902) (lf 2885902347) (lf 2885902347)) (node (lf 168229171806259) (lf 945864784204152902) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564368585) (lf 16779149434) (lf 14564368585) (lf 14564368585)) (lf 3522881)) (node (node (lf 30238650343447) (lf 725156514947497992) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916399583387) (lf 84671790792716) (lf 103916399583387) (lf 103916399583387)) (lf 1827037) (lf 8043465042451602014224)) (node (node (lf 6936696433977169445004) (lf 1107974028549603342) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1515697) (lf 738675011350642710) (lf 1515697) (lf 1515697)) (lf 69827109511255) (lf 7895918118056491204636)) (node (node (lf 102816082665643) (lf 11141390374) (lf 102816082665643) (lf 102816082665643)) (node (lf 999913480378728646) (lf 1126010968523882570) (lf 999913480378728646) (lf 999913480378728646)) (lf 3293443) (lf 9298140884738121613342))) (node (node (node (lf 11611021453) (lf 8043735281518988918842) (lf 11611021453) (lf 11611021453)) (node (lf 1499191) (lf 141301337931858) (lf 1499191) (lf 1499191)) (lf 120410684874907) (lf 3277139)) (node (node (lf 31337759301641) (lf 945844441561317384) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224218816401005428890) (lf 135249326424076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 925769) (lf 6715371526736136437776)) (node (node (lf 122606218076303) (lf 801729254424723478) (lf 122606218076303) (lf 122606218076303)) (node (lf 14362984647) (lf 111060741341206) (lf 14362984647) (lf 14362984647)) (lf 1153058410315284664) (lf 8043618171436002656284)) (node (node (lf 130303739125901) (lf 1125991177113255974) (lf 130303739125901) (lf 130303739125901)) (node (lf 185823237144659) (lf 111061815083046) (lf 185823237144659) (lf 185823237144659)) (lf 3244303) (lf 9371846801737359360040))) (node (node (node (lf 113811198828687) (lf 9372026963314640552008) (lf 113811198828687) (lf 113811198828687)) (node (lf 135801968418967) (lf 9076428662987640897544) (lf 135801968418967) (lf 135801968418967)) (lf 8389369885) (lf 3211631)) (node (node (lf 17044376608779) (lf 17248124940) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685058221) (lf 93468018163726) (lf 12685058221) (lf 12685058221)) (lf 138554371571884) (lf 7600959357463881646096)) (node (node (lf 12148088997) (lf 765700457674129434) (lf 12148088997) (lf 12148088997)) (node (lf 1486237360290619402) (lf 93468823470106) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 14020102025499227422780) (lf 9372080982320913285148)) (node (node (lf 61026049777679) (lf 891810593559330866) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106587207) (lf 137450362978346) (lf 48934106587207) (lf 48934106587207)) (lf 3375389) (lf 9371927868729675431980))))) (node (node (node (node (node (lf 1351817) (lf 9150404811357684154414) (lf 1351817) (lf 1351817)) (node (lf 96218744414351) (lf 129754318774322) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003799) (lf 11946278962) (lf 65426781003799) (lf 65426781003799)) (lf 3490079)) (node (node (lf 113261375897743) (lf 8043744299713359953998) (lf 113261375897743) (lf 113261375897743)) (node (lf 9076653869361651925158) (lf 9076464691784659927048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832804045) (lf 3342703)) (node (node (lf 50031738740763) (lf 141303083008012) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 15838855182) (lf 4228341815) (lf 4228341815)) (lf 69826438094895) (lf 8043744265628499492880)) (node (node (lf 161631296618535) (lf 891801247240732698) (lf 161631296618535) (lf 161631296618535)) (node (lf 1679437) (lf 15838953498) (lf 1679437) (lf 1679437)) (lf 139104664527037) (lf 7379481342685233922078))) (node (node (node (lf 13490135177) (lf 9150666020136072118318) (lf 13490135177) (lf 13490135177)) (node (lf 16174686383) (lf 1933473) (lf 16174686383) (lf 16174686383)) (node (lf 9076798001593970114710) (lf 16376217674) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326259)) (node (node (lf 29139004497941) (lf 9371927891819419615318) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 1098989368880218120) (lf 16711622837) (lf 16711622837)) (lf 14967038159) (lf 3391869)) (node (node (lf 51129237069845) (lf 1157522970298957838) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 108861583835156) (lf 516153) (lf 516153)) (lf 2056371) (lf 7896026202248525037592)) (node (node (lf 97318121824393) (lf 108862658322502) (lf 97318121824393) (lf 97318121824393)) (node (lf 43435743043599) (lf 14094205010) (lf 43435743043599) (lf 43435743043599)) (lf 1056889) (lf 9297996769550045495326))) (node (node (node (lf 42332338626571) (lf 9298140897932261146678) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339638579221) (lf 141300532625478) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626072694859) (lf 16779214970) (lf 67626072694859) (lf 67626072694859)) (lf 3260743)) (node (node (lf 1252047977422454807) (lf 1157509775756574728) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 105015911211163) (lf 90169349619724) (lf 105015911211163) (lf 105015911211163)) (lf 1810649) (lf 6715317483540607893520)) (node (node (lf 17044242358287) (lf 747686058761961492) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105505) (lf 945846091768283158) (lf 2105505) (lf 2105505)) (lf 1684415537923153974) (lf 9371657643955939688476)) (node (node (lf 1417261) (lf 909818394999078950) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 1126015366570393682) (lf 5436448785) (lf 5436448785)) (lf 3449251) (lf 9150368779262130241576))) (node (node (node (lf 112711552966797) (lf 9150566947541339553850) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 17248977132) (lf 30239992635415) (lf 30239992635415)) (lf 9224371956933029675162) (lf 3359063)) (node (node (lf 84628054252200188107194376) (lf 725157614727577612) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 81373390077966) (lf 8389107771) (lf 8389107771)) (lf 8121098313) (lf 7379481334988652527632)) (node (node (lf 1318945) (lf 909815645481811990) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 135249997512726) (lf 119310502125705) (lf 119310502125705)) (lf 69827377979483) (lf 7527172387765978988572)) (node (node (lf 8707709976289488486564) (lf 11409825834) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119861130461395) (lf 135251071254566) (lf 119861130461395) (lf 119861130461395)) (lf 3277079) (lf 9371873823335123632168)))) (node (node (node (node (lf 90169886736520) (lf 9371783754641110941742) (lf 90169886736520) (lf 90169886736520)) (node (lf 792729753094504590) (lf 1157560356110778418) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119311441748167) (lf 129754318356530) (lf 119311441748167) (lf 119311441748167)) (lf 3309863)) (node (node (lf 44531361882121) (lf 9371909873022863589454) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 945846090828759048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832738461) (lf 3277175)) (node (node (lf 10404369013426501148682) (lf 1107974028415385612) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309023) (lf 137448483930126) (lf 4228309023) (lf 4228309023)) (lf 1974385) (lf 6715317487938654404632)) (node (node (lf 100067236446375) (lf 1157540563290570778) (lf 100067236446375) (lf 100067236446375)) (node (lf 130306155323595) (lf 137449289236506) (lf 130306155323595) (lf 130306155323595)) (lf 9445872510601273245884) (lf 6862999530218191224862))) (node (node (node (lf 1006739467) (lf 7896044233139708969014) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 1999009) (lf 16174686377) (lf 16174686377)) (node (lf 5973385241) (lf 14093762642) (lf 5973385241) (lf 5973385241)) (lf 3506491)) (node (node (lf 10537345173) (lf 9372026973210245202010) (lf 10537345173) (lf 10537345173)) (node (lf 32439015923739) (lf 78074720927756) (lf 32439015923739) (lf 32439015923739)) (lf 14966972575) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 909815644944941070) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 9933013012) (lf 1564849) (lf 1564849)) (lf 16980549813) (lf 9371846792941266337816)) (node (node (lf 828759099802157192) (lf 11007172718) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 100949364644900102929465358) (lf 16510124150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105593) (lf 9150485867354883948574))) (node (node (node (lf 42334217707533) (lf 8855337977568157040698) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915996995749) (lf 1157540566511796298) (lf 103915996995749) (lf 103915996995749)) (lf 104576584825608357357895706) (lf 3244363)) (node (node (lf 100066162573463) (lf 801729253485199368) (lf 100066162573463) (lf 100066162573463)) (node (lf 138001260109995) (lf 97865930522636) (lf 138001260109995) (lf 138001260109995)) (lf 1777873) (lf 8043483056850111528976)) (node (node (lf 52228882915343) (lf 945844442366623764) (lf 52228882915343) (lf 52228882915343)) (node (lf 179225630408775) (lf 1107975678353915926) (lf 179225630408775) (lf 179225630408775)) (lf 140204444672215) (lf 9297933718055750565916)) (node (node (lf 97318390292645) (lf 129753513467942) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948559) (lf 137449960325230) (lf 16174948559) (lf 16174948559)) (lf 3383707) (lf 7379535391378320605224))) (node (node (node (lf 43432789811215) (lf 9372026955618059157562) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 141304023318650) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6241869909) (lf 3375457)) (node (node (lf 119309428007063) (lf 1157509776025010188) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094009373) (lf 738675010813771790) (lf 4094009373) (lf 4094009373)) (lf 139104396091597) (lf 7379517363785671557136)) (node (node (lf 270353) (lf 129753177833494) (lf 270353) (lf 270353)) (node (lf 118760746303624) (lf 1126034057328541718) (lf 118760746303624) (lf 118760746303624)) (lf 1702429936701104186) (lf 8043744272225569259548)) (node (node (lf 26941189349415) (lf 909820594022334506) (lf 26941189349415) (lf 26941189349415)) (node (lf 1531274456747122708) (lf 108863060230186) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 3424537) (lf 9372062974519473537064)))) (node (node (node (node (lf 40134926016521) (lf 9371846805035894243374) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719405) (lf 13288874054) (lf 3288719405) (lf 3288719405)) (node (lf 118211661586583) (lf 15839313990) (lf 118211661586583) (lf 118211661586583)) (lf 3260715)) (node (node (lf 82209907429036952849055752) (lf 9150666037728258162766) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 108860778528776) (lf 8120639541) (lf 8120639541)) (lf 8523604059) (lf 3449251)) (node (node (lf 102265185861787) (lf 725162012908371982) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325111) (lf 747687708029403156) (lf 12819325111) (lf 12819325111)) (lf 2023669) (lf 6198817661073102192664)) (node (node (lf 12215238823) (lf 1107974029354909722) (lf 12215238823) (lf 12215238823)) (node (lf 130305886871693) (lf 1107976778805067814) (lf 130305886871693) (lf 130305886871693)) (lf 115457138711701987074490430) (lf 8043600158137004769310))) (node (node (node (lf 1812062219) (lf 7896134305132256542774) (lf 1812062219) (lf 1812062219)) (node (lf 1378133375436881971) (lf 16778535034) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564384969) (lf 1933422) (lf 14564384969) (lf 14564384969)) (lf 3440961)) (node (node (lf 14295474325) (lf 9372081032898448162936) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550600218) (lf 82472767504396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1056857) (lf 5829855753602429288464)) (node (node (lf 121506572230805) (lf 88520216395790) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548465) (lf 9076689878363098628116) (lf 1548465) (lf 1548465)) (lf 139104664330421) (lf 6715326497336932417564)) (node (node (lf 1342097980676988938) (lf 801732003941990438) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 113813078204559) (lf 945866983428735050) (lf 113813078204559) (lf 113813078204559)) (lf 3219847) (lf 8043744273325080887326))) (node (node (node (lf 9887797121270329483274) (lf 8043708259921224646714) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 6936804533563976614036) (lf 1157560357721391178) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 122610245001371) (lf 3539279)) (node (node (lf 117659959279767) (lf 17248092168) (lf 117659959279767) (lf 117659959279767)) (node (lf 9224227824150620029098) (lf 15838838796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1712289) (lf 6862900443329807499280)) (node (node (lf 87421577519247) (lf 90170759233558) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570236615) (lf 93468555034646) (lf 117661570236615) (lf 117661570236615)) (lf 16577650871) (lf 7896026204447548293148)) (node (node (lf 130303739125925) (lf 141303620091942) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948553) (lf 93469628776486) (lf 16174948553) (lf 16174948553)) (lf 3178765) (lf 7600959370658021179432))) (node (node (node (lf 9961593105863934074890) (lf 9371873840927309676616) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 105015642841255) (lf 1157562559697469558) (lf 105015642841255) (lf 105015642841255)) (lf 6241820749) (lf 3490145)) (node (node (lf 7969822190145161576584) (lf 9395511308) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107373) (lf 90169483837454) (lf 12685107373) (lf 12685107373)) (lf 138554573168844) (lf 8043618164838932889616)) (node (node (lf 1319057) (lf 1125988427595989014) (lf 1319057) (lf 1319057)) (node (lf 1486237360290627659) (lf 90170289143834) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16846119099) (lf 9371927859933582409756)) (node (node (lf 61026049810471) (lf 1125993376136511530) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098999269653364884) (lf 11409408042) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277083) (lf 9371783753541599313964)))) (node (node (node (node (lf 10268844169) (lf 9150512897748741242926) (lf 10268844169) (lf 10268844169)) (node (lf 7583703057) (lf 17248632906) (lf 7583703057) (lf 7583703057)) (node (lf 8191327264458147414166) (lf 137452242026566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195187)) (node (node (lf 7674638256168252850316) (lf 9372062995410194464846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9127706632) (lf 12416639145) (lf 12416639145)) (lf 8523603999) (lf 3244411)) (node (node (lf 119859250970779) (lf 747686058359308302) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819292319) (lf 1107975678219698196) (lf 12819292319) (lf 12819292319)) (lf 2056439) (lf 6715371531134182948888)) (node (node (lf 2751782921) (lf 91270472278054) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472298815628) (lf 134151828439082) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1153061708849987774) (lf 7896044219945569435678))) (node (node (node (lf 5033385995) (lf 8855401025763917086774) (lf 5033385995) (lf 5033385995)) (node (lf 102816619602099) (lf 1157540566243360838) (lf 102816619602099) (lf 102816619602099)) (node (lf 16711885001) (lf 1998958) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 47830836387863) (lf 725157614459142152) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393259) (lf 765702106002046988) (lf 138001394393259) (lf 138001394393259)) (lf 1827033) (lf 9371630615761105649680)) (node (node (lf 8117414157133615939732) (lf 1157560353694859278) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515681) (lf 84672461881366) (lf 1515681) (lf 1515681)) (lf 69827109511223) (lf 8043492070646436053020)) (node (node (lf 102266259734699) (lf 11141128230) (lf 102266259734699) (lf 102266259734699)) (node (lf 8191291231262545068174) (lf 129756466282578) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3318163) (lf 9371927861033094037534))) (node (node (node (lf 13758505101) (lf 8043744288718243676218) (lf 13758505101) (lf 13758505101)) (node (lf 31339772796967) (lf 1108000967859552338) (lf 31339772796967) (lf 31339772796967)) (lf 138003407855771) (lf 3293523)) (node (node (lf 31337759285257) (lf 141296371875848) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 137448349712396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 925737) (lf 6862945479326081286160)) (node (node (lf 8191075032088930599054) (lf 1157522970835828758) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 115458787917846) (lf 1646665) (lf 1646665)) (lf 9445854497302812229816) (lf 8855274910680699322396)) (node (node (lf 130304007577765) (lf 1157562554328760358) (lf 130304007577765) (lf 130304007577765)) (node (lf 185823505580115) (lf 115459861659686) (lf 185823505580115) (lf 185823505580115)) (lf 3440913) (lf 9371864816135868874792))) (node (node (node (lf 95668115996815) (lf 9372062992111659581512) (lf 95668115996815) (lf 95668115996815)) (node (lf 105015642742935) (lf 78074452492296) (lf 105015642742935) (lf 105015642742935)) (lf 14832853205) (lf 3244399)) (node (node (lf 32437673631771) (lf 891801246301208588) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 97866064740366) (lf 16980091061) (lf 16980091061)) (lf 1135039063399170220) (lf 9150485859658302554128)) (node (node (lf 12148121765) (lf 1157518573057687578) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 97866870046746) (lf 120410416455883) (lf 120410416455883)) (lf 1711438235534327868) (lf 6715371534432717832222)) (node (node (lf 97318524510375) (lf 1157533967831318578) (lf 97318524510375) (lf 97318524510375)) (node (lf 65426915254343) (lf 108863597101106) (lf 65426915254343) (lf 65426915254343)) (lf 3391773) (lf 9372026947921477763116))))))
set_option maxRecDepth 524288 in
private def p20439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2362d585b10666130c14b80bb068e05843e080ff10de052c0a4816b0b5a16bc45985a109a20d0435380b3114210b404880f5011a1cc400880bd015231e44a887cd0a7614e411f8288812316ac2d785b1116610b414b80bb0b5a22d4179847d02d61a6c2d084d5068e0d141a0833b0666029400280a301ee339c38487310b8a0a6c2f686350ce2039c1948091097502ce2d585b10666130c05d834702c21f0426884cb19b602cc4604cdb8b5616c419984c301760d1c0b087c109a2132c1a080f511831cc405f88a907c6119c28f84208d4f0a5c05d85b10b56134426583470682003400380f50e6202fc454808d11420f8c1f9408d8b5616bc2d888b3068e0d0414b80bb09a203d4398829b09aa0d1434d80a30e1216b445a82f302d616846738cdb0b8a23a44608635011a0ca214bc5b10b560a5c2e286a699cf16ac2d886a78d4e16b4672c8b505e611f42d0857e99b716c42d584d1068e0d0405280a901f21cc214bc5ab0b6205ac34d85af116613542688347068a17b414b873108660a6c072801101461c24438c01506e621f214bc5ab0b620a5c41680b10b5616c42d788b309a20d1c1a08cda852f16ac2d785b1116617b414b873109a20d1c1a0887119b703e401380250fb921c61a2834106760ccc438800501ed21c62d585af0b6222cc1a2834101d2331c4384297852e05ac21980a701c51a5e0808cda8bdf1a5c2f7469b80161a6a4a8c5ab0b62134426583410676254234dc3450682000c0d7869a8c6f18dc194469b8d361fea4a8c3f904b622844a8882c8d5f05b407380970bbf17bc34b85de8c571abc3154ccf89a20d1c1a08009000603e263cc29b0ab6039c34c85f18cf217c2512ca25146927064f58a2d03ee2702438c8710fb91fb62d785ab09aa13441b588d70fda21fa46bc8d706ca286a3f6c345068221c426884d506d61f762d885ab0fba139c3f647dd8b6216ac3ee887c8bc30d141a081788b9317242f046038d5e180a345c54b0c3e1a7434540898112006a535c447199d28265048a6b06820ccc672490781461c22442c74b1451220e05885af0b5a02cc29c47ed89da1fb2438c00d035d1f7627487dc8ff716c42d785ab11661fb4276887c8fbf283c63c89da805700ac2d585af110a16c444183450682139c27488710fbe1dae01481ae8057002c01547018b5e16b426884cb0a72146c1f9402b8b5e16ac44285b1110613a43ef817b0b5616bc44285b11106139c43884e90fbe00ac380874b09960d1c19d87fb120e012c3b5800d028500ae26a8347068a00ac0514ce593a20a1c671c2690f99212e2ff86a90bd921260f184f8906b0284001809e8f9b16c42d785ab1092212c3e684e710691f3626a84d106e616ac2d888490b5e212c27480290f9933862268a4e99bf1aa43534cdd8b6216b426a84cb068a0cec0f2839b09fd336e2b5899c99b316c42d684f899af0b3412141eb801a07aa66ac33b0666321c16c4cd380760de2668ca4b074a29d2667c2b1190533361f08ccb8002197434185ba9993055c08c4cc789aa13441b9469b89aa134400183728ba31a6c2e84c5d8316182662e8608998b099c63e474f888e0f7a3a5c5b10b5a13da178c30d05220ca2171c2f105ce0b8c3a742f18e960bc43b14cc389860f0a660c3330986058a65fc223031a06b265ec64306a123f647c88fd069132ee28f82888a2b16c428a4cb98c6a0ca23d5c3e70a4a11a23c3c7ab00e201bc3c347ab8f5601b4408467b856208f22e6c5cd0cf532de0c6828480cf05cc24780670281198e35486628cef172c33b84ba996b2f1c2248bbc8c531aa43144cb384960ca431486a90c6917d634685f499630acc5f540f782ea03dc268834882f305e40d749b585fa08a41a440f382ea03ca4d9c9b3136a0d22657c6830c2d03de0ba80f68c9f193c32d4cad8bf232ae33686a29953314c32647d58d1a17723e9c2cf0389165e2d185968263169423e8329026218d435485fe8d3f196c346869e8ccf1abc33345e78d06179a030c4d5068e0d14030809e8f9f16c42d787d50f9e139c3e94c9999320d3a637c66d0c9118461be8c6f0375170e30883e10b861982653c03903ea06ea646cc8d000216e42fa4ca58b86186a2dfc6190b7b00042df85bc9947001c0f24ca186fa31bc6314c9f8b86184264ec61106a6170c32545f3828e043c03c85f30bb71a742ed4c7d98fa062a64dc44918e731cc1be4c7b84d231ec6484c998c9219b43074a25880628922dbc6430b6e19341be4c97880632561a98c9387c2190c34e86588c9f1a343274c9184d208f2644c5b10b5a3222647c031191b048c08648398a0e140c41c4c8b8806320a32fc66d0cbd013e02789069913075c27c4c878a3228c2642c1f7036d320e1f0823d0cbe19b43124c8183fa062a63fc18918fb18242db861f047925460558950846f08dc63dc18b18a6187a63cc26712e9175e34d85d698ef1a0c3114c7586f631ce000864f0b731a342dc48298a8620a2638c541113d31be30c8c6d8cda1942635c03f06f931a61d2837d06a6316432640998132020a633c41706b931962dc800098c700f40dd4c6186a6317e3218c5d8b6e316e2da800098b31a7432146158d1a185262bc99314a6112452e4891912a140c4484c5583ee313c0c5861318a71a743044c51874a0d4a627c03d03ee06ea626c1f70315) (ReplayFast.packedGroup 6 0x28a376c69d1979170e53b8a1314c609a420185c303151bae3ef826904da257a353ca7718f6284a34dc4dd0fb11a5e1d285910b9f00ac2e7889e8cfb295c51d85ab09a2130c2fe8969084a1024412466b8fc61f9427387d68ccb16bc2d587dd0fdd18d62c8850c86db16bc2d5836c8c0316c42d7881f103a139c40845ff913e00ac27388768a83223c281888886db0db42a0853f0a7a20122a0c5ab0b5e0db43e68541104917f60ab80868bdb16fc0dd45e38d3a19f22eecc9d0315173e273836910ed172e1348a048b8f22942b488a68b8b22c43f584ed10f516e626a84d106d115ae2d687cd1062159c419412f8ada15ac09745a18aae22542b488928aaf16b42d5885710b6159c42c41e78016079a27fc5010dda01bc3c644958a0e141401544799326113453a407180e21b6c03986ea80e301bc038878a889f204443b850310e510b63c386fc87e7051c03c80010b7217721b7c16b01520a64073436d900e20a441142f186da133c1b7429787a6120426c414382e6050a10bc2f30af902ce17685a5042e0bc405985a508f215fa128c2070389050633c85e28127087c1e48092825f16ac2d685af116e00ac26a84d1025e0dcc216412f8b5616b42d788b70056139c274888100521fc207ac41701a1023604685b10b5a04bc27f8a28811b0d1419d808d014b07940068296811b023407d84d509a2050405280f5000a220c1b9802b0b5e16ac128873309ce1cba128c02b0b5e16b42d585a102da0fcc12888b7085b139c44043f3805616bc2d5877b09ce1da2128c47d05e609421cec37306ad0a5e0bf8700828305040eb8a2882831474090c3410676095c38040b399be18d2046c51906660cec05984cb06760d1c0a085ad0b56023428c8297038622140908111133a25e40eb839d0efa1ddc2b58764822304443bb8765020e1d1a090c4d509960d1c090439d8a320a5c44285ab09aa132c1a3839d03d633044c8811182221ea4080886a852f132c2618296811b132c261808d0a320a5e28d8466825f13542658cd9073d023628c851d0119048666081eb07350236265833b068e05042d584d5068a0a5c097886b011a027c66086f90f520404477891b0096022c0908ca3118d023604681eb876e0e12097c12f03d60acc15a89e2852f16b42d5877d0eee1d942b5812f03d727e41578a12825f25fc4ce82b1130504862d685ab10021e143fe86970fed044608280ff0f7d03de15a81b8811b1354265839b110900ae2d885ab09960d1c19d869b011a1de40a180050d3603dc015890c81ef1a6c2d585b1011a1de419d84cb068e050c07ac5af0b5a02d405b8538805700ac2d585b109aa0d141a3869b01461c24265833b011a1de40a084d111c2022c49d80f50e62005443e839b06d60edc1c28111010103d634d85ab0b6202343bc804f8676132c1a380af028500ae2d585b109aa0d141a3869b01461c24015874b09961a6c19d83470b5616c4046877902860d140f5402b80561a6c2d885ad0b561ffc27f804e811b221426a869b011a0306265839a811b0a5c05d85ad0b5616c445a82f308fa16bc45984d1068e0d0404680fb01ee004406088a102421cc42e580f4824310b40b5829b0152039c425812e818302342d885ab018222bc22e80fb0b5a22d4179847d02d6168426884cb0aae0fca07bc5b10b56023407b88a1068a0d0406088af08ba13442658cc70ff606bc00683f281ef16ac2d785b111660d14199833b06820a5c05d80f70e620a6c21984d5068e1a6c051870902d613440548ce70b8a17b443880e6818316c42d580c1092622a414b80bb09a2130c24a889b06660d1c24c87c102ca0edc20f852108490306221808d02420474221808d01f60a5c05d85b10b56134426583470682030422785cb01ea171c39880a9114214741fc45cb811a03ec2d685ab0b6222d4179847d02d6029409786010b961aac2d685ab0b623392227c08d01f60a5c05d812109860d1c19d833305ae0e141c1844f0b8e04640b283b7000a1fb22e3c29701761a6c2d885ab09a20d1c1a080f511d217fc398444f852e02ec34d85b10b56135426884cb068e0d0419d80a501ea1cc4053882d04ae32241cf40c1811a03ec1ba8297017616b42d585b1116a0bcc23e816b09a2130c1a3834106661594168844f0cd6147c29285cf051210842fe87cd115204bc06080a501ea1cc2046c375052e02ec34d85b10b5a16ac261834706820ccc0b087c1011a22bc080849911de171c39880bd0f9a17fc053882d0cca26742bc823f197519962d685ab0b6222d419d83330aca15ac437823f05b117fe2d585af0b6222cc14d84330b5a22d4179847d02d61a6c2d084d5068e0d1409785ff0b8a17b433880e70976004404789068b8f16ac2d8833309860a5c05d834702c21f0424c81010b5a22d4179847d02d613441a0833b01ea029409789950bfa173c335844f0aca15ac43780b38a3a0b62046c297017616b42d585b1116a0bcc23e816b0b4213441a38341011a02cc39880f50aaf0294128c12f0c02172c355857e816702342d585b10666130c14b80bb068e05843e085ad116a16bc45984d1017e02f445487cd0166155c45040b3853610cc179847d02d616bc2d685a106820ccc1f480a9132a04bc4a2853904a217fc05982888aaf0f8c2ab84208167171429d86950ab502462e3866507dd)) (q (ReplayFast.packedGroup 6 0x19f21b6c4cb0986159423184d1083a1f0c4e483a50ff5013e01284d1098610742b2806713aa29745058a731052013c1b685c7038a070c221820714ca0f8449c81dd0cba242c341802f0b750db650584d509860d0419d8333055a0b641b6825d0512320c22183850786081c37c436d855a282c26a84c30aae0f0c1c28443022a320c06b8836809f29742b285af0b56132c261846314a6171c22382ad11461de4453402590220db402784d1098610742b284d50a3a15ac0e281c3040e0f0c2d0877704f203540ca8243004a17822d0c56512760eb441c456b89aa132c26182cd0482119c1c283c30aaf081c0cb404f89a2130c20e8565068e135426583bd08c6155c3bb8279032e035c06a820719820b34027811c8aaf132c261856508c616ac3fd85c7074a0b3452b88190b22229a1b6c0670a3a275a033c86300cd04be26584c30aca118c26a83bd025e1d941d28a0312621c0426584c30aca118c2d5881913162014159850110d504be2ab812f0b5a16ac2d0406780ce146c430406789a2130c20e8183036216b41a2834106660db4438828700ce03ec0e281ed042601ac39786eb0eee1f340c5882f1086183c185856905ce19b415b85e90c5a1aa4302856b148e292445d89650b26054c065456b83061bac0c5860f0cda19241998341050e1344261841d0b5e1ddc42085b1107e139c1a8406783060ccc1a0828709a2130c20e84cb0676321c2338731038a07b40e1856b14261fc44ce8a770d4e1f1c2e1838304d2041403387568ad7130c2658c8708ce060c1998341050e16c42d785c70ad6172c4cc8a610fca283a1b6c4d1098610740c185b1068a0d041998871050e335416987310fba0db40f682130e5e1bac3bb87ef109d0db60c18cd505a61344261841d0e621f741998341050e0ab43f58807070a04543ec8495075a0db43998a0f0e5e1bac3e047d983061cc426884c3083a1f74403833306820a1c3ec80d70eed201e0c1833306820a1c26884c3083a16c426a83a119861cbc3758777109e1f34281883e8fd7060c26884c3083a1cc43ee833306820a1c26a83bd0fd6284c53b82690f811fae26584c308c6060c3ee833306820a1c3f5880706da1f3424a85cb0fb121c628e886090df022c03b486d98b2187a431c51710c326c46448a6690b70b4c2bc43e9938a16b42d589cd0f860d4c321869d0c3e19641f083dd08860fa411d82ad025e15e44ef43e987d216bc2d682450a72275a42cc2ad18f9214651283528b97100c2e5484f8dd61ddc2ee483b88860ab4641483588960f7a3efc51913ad1f6e20483528f67112c1f047058f6601b438245438b5e16ac2a18c710f99150e29e854310751ebe1a384d5068a20d237fc5c50cca16bc2d686ff0fbe13a42b487da8dff1ebc03786fe8cd716c4335884f09da13a4439484f8b6216bc44b84eb10e9212e0cf8188908f11741c2468f8d061a3a350c6830d4121162d785ab104214f440f483794e6282c1358970905b16c42d78889111613a43f0478d8f1a223a414c82714e51f662d785ad0b56223c445888d0a8229cc5058a5d14ea14fc3ec48258a8220e453a47478b5e1d1a335c5b10b5e19aa3efc5af0fbe1f3a3e3ca4b105229da3e1c83713b51d964168825148d1d1e3a387650f8e139c3e148398b5a16ac26584c3111e22343fd856908ce0b3442a4837938a100c4e6483386a63164309482d87520eb451d48298806298a413ca4708062972412c3a714a5208e5398a471416322c52e481d85121be60ab80d10df201fa403c59113aa282c52e8a5304d2201a40cc81919c2263a40cc44b088e262a408c51d14e11cce39989428ad715ac0978810902b112c43548118b5a1f342b58569108d201e3e685af0b5a111c42388450ad214f464148058b6216b401588ad0ad22192400c5b10b5a00ac2b388988fff290c64489a88ffb0e8404344df89be1712227c5b10b56113a3fdc5ad0b5622344478567110d171e2d685ab0b8e04bc431856710c1191632283528cff1a3433f47eb8b6216ac5398a5714c20e9422387ea8fe31fc46688a588fef00d463947f194ee298c4ce8a590892325a3f7c7cd0a0220fa34dc5910ae5137e26d84df0d351fb6226837c8fd7224440d45c78b5a16ac2e3885e8df3333c1a384d5068a1be2027cccf009d1fa61d083848fcb112c15988650fc7136c43347478b6216bc3a347df89d221423eec33306820a1c2d68a7513aa29cc5058a5d04d2100c3e688430ad21f662b38c828e630ccc1a08287148e292c52489c50e6227fa322c6450faf16443c5c68d0cfe14323c2ca73081225c23bbc7770f1629223bbc7850eed1f062d887c08f8b140c44b45418b6216ac2a088188f8331f441c87cc8f7f07b463e47a98b5e16ac01588ab09ce21e23c6c8370a7e222a3c5ca3f080e25923c2c403081225b22ddc5bb00011df60208ca08ef7101463047798a7e320a375c6eb12b61f7c13589b88b8b19942d885af0b8a15a43e7886d09da213a2e2c5b10b5e16b42e2477794c210144ba476989c21522332c5af0b5600ac3ee866509d621fa34fc5730d3e0f823b2c4e909d620523a3c8270f8a13b4409473386660d041438939124224fc49387318b22338a397c15701ad1c262d785ab005622ac27487e88e03055c08f46fd8b2228d230dc61b0ae618c435245b58c861a742da46f9803e) (q (ReplayFast.packedGroup 6 0x64a2f0c6770d6117663768c5a8bab1124157837d047a1714329450788920f8227fc50709fd05ae01289c0826305ac09845d3804a27aa1b7c42f06dd085e2d282168b9f0a8c4da45cd853e32da2cac5a30b29156e2d3855a812f05bc04b40e782da039a071c16d01c503960b680e48aff16942bf457d8b4a15f22e5c6790c0d158631885608b8b18c431345c18c6217ea2dcc6310bd516de31885d48b6719b42fc45a18cda17a22cfc6890c39167635486548b371a0c2fb45998d1a17622c7c69d0ba512ee33a84ba8b1b19cc25d458b8ce212ea2b5c66f09750ca631d83288ac718e419440018b6600022b0c5c10001054e0b48152812b05bc04a415582d20552049c16f0125028e0bb80a2813b05dc04e40a182ee028209fc173027d027e0bb809e827b05cc09e416582e205920b0c17102c1144e2d885128a2316c428840f982ea03e22afc5ad0b1d15762d785628a8716ac2cf45418b5e158229ec5af0abd13ae2d7855c82bf05c40af416382e2058a273c5ab0b390fce2d5859a87d316ac2cc436d8b5a16321a3c5ad0b150d0619484bb0b9a18f210ac6330651083e194863f0c7904be11e81bb195e188a066c1570101019e1be864f07c100ae201802a80c3083c197821480bb00dc1f94025804a1ffa027c207010d00ae2238c94804b218c0278525009e0184015802500ce135426884c306760ccc53b8a7513be03344ce82d9038a081c1e18943075a00dc1b4805d07f63182037c3ad192d013e015812f070a110c0278025068201bc230836d068e0eb428c893a868f00ac09783850886013c012834100de11841b684c306660d1c0b184d1083a0fa45308c950eee15dc0e285c501ad0fa62dc805c86db2974414899312720f8401b8cca80df01bc53a4341804a019c1b689de809f00ac097838509a2130c20e8061004a019c1a0836d0aee013a1b6c0670fbd0d061a089de825f018426884c3083a13541e183a1025e150c1a0c207038a0cec199836d05b104be030806707d226e2030c52900ce009429389df14ea00ac26a84c300c20f0c037c943075a13aa030c527040e15ac0e2402b804a019c26a84c3077a018403783410056139c09785250b41017602e85b10b5e19ac2db818d0a82180429e87c48b4329644a185a119a60e1c3a58a6e89cf0cec19984e7009e171e29282d88b8b134426a818d06d219aa015c02509aa130c1de806700c201bc015812f09d6150e28c886089d71344261841d0b6216bc53b87c700ba222c2a0888909d206343f0402b89aa130c1de8347068a081c0418193005607021a0c529004a149c53b806f00ce018426a84c3077a134420e8341025e1f1c412805d031a20b21a0c4d10986107426a83bd040e1f4c52c87c719a22092037c067004a018453a852514e6149c2d685ab104e297403789390eca3254221885b18ad01be26a84c3077a081c2ab84e7038a097462b82ad1045018626a84c3077a13441a0833313aa276c4e489df074a149c143805d0a4a107202ec5430b5e16ac3c6402589aa130c19d83330aca0094030806f09d6017406682d9038a081c1e184d109aa0da42e283ad1255171637e85b78b5e16ac2ff44eb80ce135426883450682276c2c889d1191206ac1b4866480df018403384d509860ef403785b7009e13aa2dbc05d00ce018426a84c3077a01bc2b2833b06660b6427384eb825e16bc2d684eb0b22295c49f803b0b420df4400856709b622722dac57319561942275c5af0b56135426885ce88f307740e1412f8eca0e94498406f8b5e16ac26a84d113b61a5c4e44061804a159403384d509860cec19989d500ba11e406682d9038a081c1e1838507ca019c4ea802500ba11e42b2833b0666033416c81c5040e070c26184d507860e04030834702c624e45058993056601bc3c280d7031a16e43e785c50cd613ac37f406f8f3e215403786f4819b1354261834506820ccc42383c3040e155c1b681c103260a24066817b025d11e650585650b5e132c261833b0666294c2da846905b2264c23c82b30fc620122daca5309aa130c1de84e712721d942d08cd3070e1d2c53245a18b6216bc326869d0c860d3c27084dd112d139e1a083330aae170c144412f835e008403f405d8a520092027c34709aa0d141038083037e064c015c05d0042028a012c04f004a1354261802b025e139c2d081c50386081c1e183810b7201942da85910806199449a818d075a150a2d0c025009e04bc273877700561344261841d0aca135419d833305b20db41e183850f5e16e408a80d701a2333c2d085b5927e24441d6802f000216d442845a18b5616442018665126a06341d687051089139e012804f025e00ac26884c3083a139c2e381c50886081c2d084d509a20da43d444e789a2130c20e856509aa0cec19982ad05b20db41e183850886139c2d0c59114c224fc1d68c9489cf16ac44783ad0d3e24d21b6c3410666081c40e8556825f1344261841d00ce0d141a089db0f8616445048709191206aa015c04f004a1344261841d0aca019c2d785ab09aa132c1a2834106760ccc1de846306da16843bb812f05b2170c2db8591080600ac52783a514b6227c64484e909ce1f9c3b588768b6f298452b893f074a111c01d85b710a1170e10385fc8b43135426183bd0aca0cec19987fb0b8e1d9424a83a505b224c452b82070b22) (ReplayFast.packedGroup 6 0x1f74167846890d700fc01a833f06720d0c19888f10cde23b407a88eb06ee1f7432688f518a6099c0c5486383da05c40b98a4d138e03d44b38863120200c44c481170fba0ab46628a0090c7002c4d540f582e205d407a4861998a23d242dc0410066240242ac8f3006a27ba428c4d3098a135c26686ec909f17bc31b484980da24723e4c17702ea0664009802d11791c961d080808ddf05dc0ba87c90e4a004c3774845867e0ce41a1833111fa210e00589a2808f05dc0b9804700921b2a151c2a10329027e1e8809e81e306a4078802c853b0a8c14e8194907f0b7c15d82889073055c38085df822e16362428142884f271c136896681cb0a6c21980e50bbe0252211c427097e108a23bc3c708ee163241bc29f197d10d621e843506b520be25e84c9078120b60f081df05bd20a61db83808cb70f5c32d8512886f0d641ae843706e5209e11387a907ae0d62412c1d50385208e1b9835a903b0f440514819838607140e981cf102f081416f4813879e1ea40e081cf03ae1452408c1d709f5027e112807b013d203e25e839e8fc30c743f0480d8af214642af429787020e141ac835d09420a5a37ac1d709f912ae25586f4900f18042be4805891e050a400c08b00351ffe1c084f9071e144a1ebc3d70a251fee0e981c28fe3111c1f047ef895a139a3f5c4ad0a851fa615480ce8fcf036c00e4067888e019a14bc437052d1f961d4837c827f12041cd411383ba11e403482f90226002409f4229838a064c0e08317053e08a217bc1c5038208a611482f705bd1f8e0c787e1862e07123efc97b0246251a1bcc17102ea0de23eec17102e60b3408b47d982ee05c43e647cf859e119a3e6c20700fd1f1e01c85608f8b101464a47c385ae045a3e0c4f909f60bfc3d7c48d068d1ea61e782270a251e3627e878589f21de61ea85128eef032c1a9876b8b72192a3b2c4a706911d2e62c858f18a60d4400e818907f61d1e06c825d01a91cde13387338c120622341c0a3044a070225cc4b5096e12e42b4830b0d050aae155855c846308c4051473188360d72338c45b070518160e083190385009601286708273009409c45cf804a181214bc025052d136601285ce8693009426c42df804a0d2216ec2dd06560b7a288c5130a22089c0e8c1d103811c2622187e88d3f110c1c2466b84ce07f463e465589961ef231fc1010ec5186e01785bc8c23192411e45f3901a203c2b3880a818b16ec2f380c48b63127c18a83408b5f1cdc05f870e88bf117c08c45ad85a6070a26fc1ed0ca9135615a81ba89a3106c14344cb90d203fc3ba44c3856204ba1bcc279019d01de01c8076868b164434f433b806e17ca199c45d070500960128a28811b16442a24025934a0234012412180821842060c3a10bb90296020863f06f102362d885ad1091009601285b10b5a0302032c3b70b55015e30d81ba804b1c2451885b10b5a0d1419d8cd909ee0e5c02b80250149015e26f85ad0b6213dc1cb85170a36159426884c3011a0d641ae842100ca16bc399859100ad019626a84cb09860d141c2846702ae19ac04040578a3a16b42d884f7070e33640e38065068a0ccc1088939191200bc02b873102411cce28b851d0b5a16c427b838719b2071c03283450666084449f8c89005e015c3a3812089bf16b42d884f7072e0e1c28b851d19b2071c26f802519120edc090808d0b5e1ccc2c8893f005e015c3a3c00511c91cce49c802f00ae1cc600288de8b5f242c2c8891089bf01941a2833309be0edc10844df8b5a16c427b856506760ccc28e82d7072e33641a281e50b5e1354268836902f6137a384ca310a3228e2382c1fd030d1bf60ee81c08cd7008c051460199be162a2e9c1f718b9026626d854680cb28c451680990b6216b427c84f700ca146428b86fd14710196032808c8b6f0b4c0e2449586fe118a227c02f00ad069616681c4818313dc26a80c082d716dc325409994361c145168a1f074a134426a836909861c141de8a2d089e235c01284950c0205ac04c84d109aa130c51685d3099607ec3764099834a026466e45ab872e0e0224ac747092a19aa227c5b10b56113c24a88130a02205a382c33b004a16c42d684f9068a13dc1cb81e502f6064c26884d506d205ac3a346ff80fa1bd237cc0610422088c0ca46f58642058a376c92912561362375cc5f069d1aa604380810d4f089405145f983da17e234ec3a506f11a5e14e82888c7b0abc31e468d880e18c2344c0cf087710ec07c46838afa337c65c467d8b7e06e233cc26b047919d62dd859b021519ce0b080868ce30bf411083488cdf241448183488cdb16fc0db4665819e10ec20e465d88060d4232dc3cf06b1194620386508c7f18fc3294655832e097411e465184d618c2327c3a50fb5192663b85ba851f0c74108428b851e0cb41454139823205cc09c84d88c8709b40c5463f994a06da31ec269025d172e2e583288c5f172c317463b83ea062a2a4c2ad022d13b62a484ed031118e60fa81b68c670d941a8463181b618b606485e70b75189e2de86250471188e32983788c3b055c03f4607853e0a22302c2c10c090f7611c80ab07b9181616583488bff124418281428bf706840c945f984ba065a2fbc3fb07420d722f5c0410892141c157865b1906185412e81bb03da065a02bc08b18ca166402b45d5808217522f4c19903da)))) (q (q (ReplayFast.packedGroup 6 0x16543588677031a18ae299855e8aa3134c19f85408a9b134c19f85510a81039e0b8817301ce0c2c08884c50662150c28f84e681cf02e407f817702e21b6c0738309843e1532073c0b901fe17840b882e5012a134c0b3820f0d5a039c3c883090f760aac299818d0bdf15f43de4309817203fc0b880dd09b61ee2073c167017203fc2f082e50c6e17bc0aa80a70612039a301c123012d17860b885a90a9b03743dc4309817205c407f815502ee1b6c00a87ad0022134c26b8372817305540bb817102ce05cc19c84cd02ea1cfc36783090a9a1dd42af85e10a6614c43a980b90eda0b8414a80ab117203743b8821f196517ce009821d109e039a2f0c1730bc115360b9854d0bc31dcc0b9834309ae145426d87708a9b15ec04a854d0bbb15e4536454d89a6131419f83310a9a0fcc2e5c5190a79025626283310aca139c04a45c9817a25ba25dc1670975165e0bb81710dae087c3d1456982e205cc3d281010ec1140e0b881730c7d14060b8817302ea1c44080871a897719dc34c855a8863024c09180e288531dcc07f87ba831b03fc23e87bc82ab05c40b981750e3a03fc38a4095899a0ce42b2836d02ee05c40b984d7068604442b485670dee02540aa821f04dd05560b9875d099a0ce42b2836d10d211f417981710f42127c18a85a302ce135c1a18155041e1acc2cb853b031a09be28a8864831b059c0ba872d02ee1bdc269833f07920d04219854110cd05560b887a1093e0c540ba872d02ee1bdc2d184d3067e059c149829b052a20c4433882b01ba21941e48541054e14ec2a9885d0b2e217c21485e081bb135c1a18514812b133419c856506da05c40b981110ad2159c3ae886908fa0bcc3d0849f062a05d439681770dee168c262816709ae0d0c28a88650a06087c1e485010be6215c0c6826f077a0f040358431097615ac1a085c90c06025406e8154886310ac218885f06aa21320c6c1750e5a05dc37b81710f42059c1a18331041a084403585cb106206343e88013053202542e4856284df133419c856506da15a42b384d706861454432850102ee1bdc10f85030b2205c43d081730eba21a423e82f3093e0c540ba872d0b46059c19885dd0426060c3f687d1031a20c405e8293042b0854315826e8fdb087c14c820f0d5a15fa2eec1770dee135c1a1851510ca087c0b9875d05e605d439681710f42059c0358879040e172c4188a4114d2273c63e85dd140e02fc13e896e8b9702f414985cb02a915a60b881730ada15a432a456782e205cc2b3863f8c7e1e9a31ec1f70c7916d601f82b3089a1fb42c885b490ab10d41a44823879a208a31cc0390c7121461038192854f0a9c29a855c845708ac0514767806e158237dc03d0ac1104601d8410879b0d6c1e6835c8ddb0e0c1e583848c5f0e3c19943cf879e144a208c3a918e50fc616681c2873b082410082de873312fc260839c856f0ab40e1415387e210441f3404986120adc3178152808f13340b98171098a011c1ed804908ca118c1cc86ed10a90e660b881730dda002c4f380411355079e0bb81730672135c26683430732079a376c2d3022d16be106807e8093012443583a1008e05c40ba8443192a0fec20280d112c1012602485af0dda2142378c1ed0c691bb60bb817110f21f3443845af8b5e21e450b45af89a6133426284d70dda0124435803706fe05cc0bb8003001601a40b88343066216bc42d82108b5f0cfc1a181af032501264de8a1710d60dfc4148049126e00bc484800b135d0126435837f10520d0c1988213008e0cfc0bb817102e605d422188430ece071415688730fba1bec43a88e709a2245c1428267190616bc02480450de1134619f8171066205d406784d101a121d60b88175005e07f463e8c7b04ba099c48788eb0836034a439c873005e00dc476487391ce00c448c487193da00cc47f486b90f621ac428c851005e23e20d5c1ab005921ae2d5800b1751079e0f380688ecf1d9c479803911cd218e1fd80d08f03100c20289728ecf00cc01789228df723d4017892486ef075c0e0404790860ddc269817702e2135c3c0886b005e21d443c887106e21bec3b38863008d1d9e43f845d06ca231237dc8731479011e0bb8173008e1bec022876690ff0d9446e487182ee05c443883770f02210c435802f10ea1f3443c887d867e0d0c1b44781908621c41bb833f02ee05c41a180370062239c43c87cd0f020da61b481ab800e06aa1b4c4d302ee135c0ba836900591e0601888f111fe134c19f817102e6135c1a188bd035a0dc40cf83650e9203f43c0487b82ee05c4040487982ee05c443bc3b7010121d6499845d123121ce22e898690e3279c019884490d70cfc19c8343066219bc22e88ec90c70dfc040486190c2010401d892290c327bc01c892e86ef28741bb80350076239c005891c86ef13140bb817109ae0ddc1de808086ef0ddc435833f02ee05c40b9833906860cc403f87d903da218c01a803f10e223c433788ed01ea23ac08b87dd055a2182438c17702e205cc034885b837a045c4c2437786ee21aa42ac85b10a921ae50e804113cd0dde0bb817101020e8403f81ed070e131426b84430fb20ef4431886b10e203d41bb4871801626b21bbc177001605c43ec808107420e1c22183770c9a314c4cf817702e201fc0f6818b0016131426b84cd073211e44ab82671342) (ReplayFast.packedGroup 6 0x87e20d835a843b0fdc26383f4843701040dc40e7855a039a10bc39506910736233804a831b168c2d84179862e20fa0b6c03d0c79055610287e282a308ac341414f8452065a0a6c31d0b99052e1ec8230826306540cb81a30342205a096c2550301044623684bd08d5025e2048350812b0a0c0cb409385f615d41a3409182da0a5465c404b812e02540bb817102ce05cc0ba8a2f0a32052c0a781310b4e05540a687a10e5a1bdc0a884330222127c02582ef05d604b409282f30fea20ac434853709ea2174429809108ed012e0a78171029a1e840b98097145e14640a88111062a052c09881750e5a0a6c0bb86f702aa169c0b380930fea086c02581498ac6167c0e64093829e05340b3809702e21e840bb86f702aa05d4396814b0262169c14d8173012a28bc28c815102220c54219809310ca127c27884f30292214c23e857f078e18020a6c14b029e04c40a6809682ab05cc04b814f0eba052c098814d89ae0d0c26d851302990546262833109cd053e5178519012e13140b881730662053c0a8856d09ce04420a7ca2f0a3228dc0b88173029e1ce424c81770d92025c280814b0ad210cc2d38167089a11140aa8759078e162c2ce838c82ab025c222817102e6053c39c849902ee1b24280814b0ad210cc2d3809502ce055434a869919be19dc1e4875f09de13cc28182e30afd05560a780970a02052c2b4829b086602545178519098a05c40b983310ab614ec26d83f30ebe0444277856682a328bc28c8a36829f05c404b8101029615a426b834309b6144c3d1414d82e205cc3b880ff0f71052e269833f0a82145c5174131812e04c44334149812e05c40b9865482831124666413182e205cc214412b82e205d406841298af2147c3f5411b83da0212082c17702e61b94026874c81cf07b40e240e583ae070a071c17702e21ec4381806d103503762c8854a81730e5c1c140a7875207ec0524095812a025e0b881730236261204ac09506721334071855f0bba05cc04b80a7020e05c408284cd0672157c3a282e708e602e40bb86c101ba1d041e485a9012a059c403817302e205d4385842b08661cf40c6874281c702e40b98097014e041c0bb8171020a1b0406e87410792087c2d481750e1602540b380e30e8a11cc173857d0d5619dc217842b08661cec39e87430a6a063439a8111052a12e2071c4cd067214641b640b9812e029c083817302e2041426283310926125c39e80e30221029e26b83430a2a05c405c8097014e15a426d87a281c715542a140a781ca05c405c809702e6039c05380e30926125c3cf818d022103960b880b909ae0d0c2d480e4814f05c405c81730e72025c28084d3067e10bc215879d0f3e063408880dd0b2e04a42a0855d054e154c298878f0f26140c17680a7052a0c44098412982e205dc36b81730e72135c2668043009a0e7c3cd40e782e205dc36b84d706860f2407240e3812e05c40b980b90e7211d40b386770b161aac33180e281cb14543d140e3812e05c40b980b90e7211d4280809502e205cc39c8339099a085c3d3855f0a621e7405483ee81730ce426680b901c620341b640e3817202542ee40b982e6025c08084d7068602e428a875e8173025c08084c50662150c29d80e30ad202e404b850108660a6c0bb817302021b241e485a9093212ea071c173020214040b881750a9a06343aa80d30b9102e60b98339099a11cc23787630eb614b42af4097812e135c1a1826f02ea025c39680b910ce10cc14d80e702e61d740bb86f702e21e8419f81670686087c1e480e301260bac1778125025220ac3fa86af0022004c0bc87d081c705d439681770dee05c43d0814d02920c4c18780e5101620c40088013106e1f42049c14b0792087c1a08329024e04ac0a085f10126051c071414b843e05440a7814b065205042f884308173039c04b81750e5a05cc0bb86f702e21e8404a84d3043a02e414c8293052a1f44418882b01ba153443281110792127c15581750e5a05cc3ae81710f42059c29a853310ba132c23d842f100d039e04b84d7068616a413740b9812e0b9410e80b902ea1cb40b9875d02ee1bdc0b887a1012a134c19f8167065232e42f88cdf02aa1f44009836f10ba039c2ae4155812e0b9410e80b902ee1bdc04a80dd02aa0f2443242e582e21e840b98315061e04442a68830843b05cc04b875d02e21e8419c84cd05d60bcc415862b099505560ba872d02e61d740b887a109a6059c1948cb90be2337c15580e710ba11ec21780a90682052c07140e78a62132c23e857c817305dc37b821f01ba219204bc09502ee05c40b3817302aa02e407f82e50db6025c25984b7096a10bc21584330f6a1edc3dd80e7031a044410e83070612083a183c4d302e20a6414a87830f2214d4155421d89a60cfc0b886b30d5a165429d853d0a6217ba0c6c4d3067e153c2a040e782e205cc183830b0f2e1534088409782e202e407f81770db60b940aa816702e6039c3c18097022203743dc85a90792063418387970a9a13a43dd418d8532087400983290be60504301409782aa0a640bb817101fe1b6c10e801305ca059c26b83430b460c2c2f983290246050404b83c90a2a1ee2073c171017203fc0bb86db02aa02540b38173067213342f080e7064e0a4c14d82950f2e1eec3c880dd0f720f242a681110aa214ec2a987b7093a)) (q (ReplayFast.packedGroup 6 0x21844918311123d01c6038852301790b4608b846485330cc4262817102e60ce426684630096046416d40bd836a147c038c4d7068601c428980bc836b13140b881730672133419882d70532012a038c0e3098a135c03583c110c20d0c198820d038e05c40ba80f5019e134412e80d107f6109c15684ff00e214fc16881b51902271c4e5844713b906d6305860d0c2a1a3c0da89f501ba27da29fc0e300d6218429f818b0c1618540da89ef13e211244be453f938e272c224897a89ff1314266846505a2118a213c4c5099a012c2938462817b0cc4262854301c6135c03583c106860834269833f02e205d414684270e421e244108803017a25cc29f8591103e172c4bb40e3867e0ce41a1833101c5109e19f8331051a05dc0b883a909fe2954213880881c707ec0fe89b280e305dc0b8807101c51a761d283a912591a061a183390d02079234cc3a914551a5e262817102e6133408c811705a6118a2a8c2d50aa11a562028ccc8d17067c4cf407382ee05c40394677822e119a216c04b09a613140b8833909ae0cc433b40738f0e10b437380730db110b60bb817108591a0e22182ad00951a0634084c502e205cc19c84cd06621a0c345852505ae0a62345c4c502e205cc266846508c615dc08b468389a613140b8833909ae0cc4025813905a91a0626984c502e20ce426b84cd0662149c2948463009619de09c82da814b19dc49b891f03ee0e940524677874e029c05281f513a519b60d181948ccf129c21043218922065c19082de8cc71dac1a84491832a088c0cb430589220c14293834684b708b40514257865a0cac12d851d04ad195618f80d502bd0bfe17f83468c9b08fc34b463f87aa0e6a31ec03318b518ee0fb81868bf7080c2fd46038c6a1644301410f806e043a31bc6370c7318e4224844b185518e661a844d184118de5c78b85088e2e0a315c62b16f22dd42238b728c5732d4226844b176d181e42a83c285870b0c10281c48833106413e80d68c0715cc35086808be317c408846018c9a17ce2f1863486030c0408b45f188ce12041c0444580fe111404143f385860b3c1f944f7839e07fc0e04489882a03e4067430389f613dc1818489068d17be1b286ea8bd72fdc0fe8bd68bc3112c25942f3805e1572110c22105e517760fa81fd17d917563ea886e8ba71bb4247839e8b6300bc55f4457872e044c05c42f3823e0c841094217842e115c179407980f2110c1568145023d0f26221811e842f0bcc2298216871b155c428825107920c5c303402180420e32279c7d909e5008e01188768793081c3ec83c90b6117362258ccc8b93182413384770a9916c642882070b3a0bda2d4c1d7038613ec27c83930125169e1db835c8b03160427e45a584d218ea2cfc1d70b591676140820b032d165e2d185a50add165622383a50f890d1620183448b1715b423c80b90907120c049456d83ba15b2296c26b080e14b207bc03d01ed076e0ed82bd038512a625483e88afb112c15a81fb00af164402b449d893a070a193c3270ae515ee17d84f88aeb1924648456d872e13f22b4c2ad1921159e1588c7a864b0c942a1456383ba0e5c27d455f83f613522aec6091901156e1b383568aab09a464044978566112c1a243e1888e037424b83e08aa7036c064455188ca012a2a7c2670ba5043e0a3810e8a9b099c308454183f606ea1d8c3b1076a14d41a4447b84ce11ea29ec0410562184223dc2b108f514ee22382b1024114de2bd84fc881b199c20644e7856200e427341cd8662133419c82d9039914d61c98453070514ce22384108a6315ec27c44d5807a1352296c037028e140e28185ba87df00e41f7451588960acc259c037028e12cc2dd45038bce032a277c44309dd140601a8aba886f0f4c21b4025853a009227ac48d073d13ce103814e89e30abc1338c5489df0e1c1c1432386461fba274c2af089217ac1fd835d074217542fc877c89cf16fc65344cb83aa127441244998dfa126423c418d831a0a7412b44bb8c121c12217c42f047912e622486610ca6141c1fd835d074231aa25bc461070512d60188ab087df16f41f744b38b36043a24ec1c109330ab43df44978cbe1a42249c2af189d0bce1c282f3070511fe1db8879052d11f61338c8087eb183c31283f5031511ee0fb8c7c88ef039c0c5447584d60372237c36501b6067c00e446d833e061a061c0c3021d0fde01e83f688d7194c34e4445895e0582219c02f15dd0fde2de82af07ed04f609e82f906030c040e14431806216f2217c10f0b661892215c40904d61dda214c1ed0742017203ac5db00e90fe6230838487ef18640dc43f581ce08f21f7c6190c710f665fe8b8f055e30321e4c275032d0f1e325866104610c2e2028c9306150e561038094871b064c0cb829f035d0dbe135868a86530a0c0ca43278b8a1a92189c40506a50c460fb866c861f0c840b0430b880a0d42184c35f07420d62183c41706b5085e10b834907620e0217ec38507021284240846685e70ed410b42ef89920f0a0c6c2fd05ea070a0b4c1690319085e1c8821685db065c303819285d70c5c18c819685cf0e14376876485cb09cc3f4819485c712f425f83f8855706a40ca42a786420592050c22501410a6e19184e68533045c234429588fe121c1c14293807e1582137c0d9003908c61a9870907c108a6224803f18e9) (q (ReplayFast.packedGroup 6 0x29c0c44019839a0de4268801780a607341bc83110fba00644bd806d0152005a036c1cd06f201b400c899e815303d41b289c280db07341bc83110fba006400880530016003447887df01be040200cc311039a1f744c2801100a605c40ba806d01ea033c12e801701be0404054801500321c5a080c17702e605d436180150e19037e0e6837903d102a603680f5002e05c40ba81cd019e09740088379067e05dc1a18019035a1b4a00cc0fd0e65005e0298311039a1f74262817702e205cc2668175002e006435a86b7020203fc35e87cf0d7501b60298311039a1f74262817702e205cc266817500da005c0ce801903361ad435b810101fe1af435d82cf08ce10641f986bf093e0c5405489a7001600342a140a98b46014c0b3836306c202a4069c27b129502a60938125068101b600881cd06f20cfc1a181ad00a601b406f85bd0c1e02a41b289a6815313142668311039a1f740bb81710da605cc36180ff0dbe0b3c08086e308ce05d435c800d0312097406983e30dc202a44a5406d80a605c40b98175002a1c3438b80fd0206002c006854301fa1544210806d11ce048c48a4103934e1544210884881bf011c0bb81730d86040c371405380a600242d7401b877a006a053c4310c1d014e0e683110fba05c40ba8843014e03d406883fb00a6037c4398933123215843308ccd0f66110c4a082cf0095037e2bb80a680a705c40ba81cd014e033c06883fb01ea210c18887dd00d621cc029898d199a110c120804a80a7210c18881cd0fba01ac439817502e2029c06883fb01ea014c4a78ccd0886112c02582cf12a5014e4218311039a1f74035887302e205d405380cf04ba03441fd80f506f20cfc19c83430662014c33788f10b7a3334307818b089607b43e9891280a7171c0b88175039a033c068807301ea0c443ee84c502ee05cc266808b02461b0435a86cb0002037c07083550ba2175c366801b00a601541e28219070e0e04232804b0d9e0fcc11f84710da2079c1748168814f210c05381cd06221f7447f8987129a048c0e683790b8e004405381e28b8f16bc0058003119116be2d780a7142d16be0e683110fba13140b884cd02ea03d406883fb0aee21cc2d7804b0a4e119a2d7c1cd06220b3c5118311039a1f744c285cd146d15de0b88175039a033c07a8879048206d213dc00d1345029e0e68379014e09ec0b881750aee247c01b88630bb115de13d817102ea21ec06883a107f631841f2c0311089029e1f283510c96029c0e683110fba15dc48e800b10e615822bbc3510c961d9c13dc1cd06221f744c240a782e205d413d80a68aa318240c34543929a048c47f43118622012c0b8854302ea090406745438622012c0b8817306720cc408c82d4862305dc0b88343066207341bc85af039a14a4188453f86ca1762268c8cb000e267a188c17102ea218c268800b062226b2268c1cd06f2134429f8047088633344f8453f82e205d4067825d067e0ce41a18331062224cc33781f50316186c30744ff88863332268c047088633344e5442182e205d4067825d01a20fec053c17702e201fc053808087cb0fec09541cd839a27ea16dc3390662116c02582db05a90dc6269833f09ae0d0c1b881ad0ddd07360e6842107ca04aa210c1cd06620ce4119804b0b8e0fbe0b88173023106ae19f8177068605d40d541cd945e288c0b88175019e03441fd825d046605c40b981cd022e20ec08c431188860b460238ccc8533192411d427b84ba033a0f3c17702e6022c09186c4839b146426281cc836b13140b88173099a0b44025407382e205d40f3404d80e60134290851f09a1013602680730d0209ec1f7407382ee05c40b98073036a02f404081190742110c0238c7302e205cc03981b5017a04640238443022e0ab40bb807f03da27bc52a8c2b00ae29420dac5250622149c14c4073809a134c26284d7036a0de403984ff08420f041ae44ff8a5206d2213c3a903f618d21b5c4050812297a039c681036a0134262886109ae0efc1bc800d000e134c26b8343066205ec1b5819504ba08440718073125a245c49e8409084d038e0718a16884f245c45f8631122906d60da8525062306d40b881730622045c2bb811887df05ec0ca43bd8b1e316a13ec26704da28320f4c33f068606b20f3c27d019d078e269833f02ee05cc26b834302ea06b41b888d90d961c4c009874881c70d9446940a5898a1334052804a8183099c50640a783da0302052c52908c901c60b88173022d01360388681098a0cfc0bb833909ae0d0c19883bd041a21ec0f381e3009a27bc4f989b3124623cc34e81fd0dd2022c00388cc809b1a040f381e3098a135c03883bd10f621841a18331041a071c0bb817303d202940538a4513a624dc48483a703ea0132053c0a506860cc4106817702e61a74053891f11ce07dc026c751009a1ba2053c343066208340bb817302ea038c0db87510e421ba4309804d18b2314c47888ff030e1f241af834e814b029449680a7148907a64e383ef125d02f62628339099a0cc405e407180e2109c03889d300e2071c27f41e786720d0c0f381e889ff0fbc4f944d1898a0ce4266833105ae118c025442782ee05c41a18331041a01fc49b4311898a0ce426683310aa10b6e0b8817306720cc422f87c2817b0b6c234804a80e3071c0388343066208340bb817100fe) (ReplayFast.packedGroup 6 0x13450e4015808e0e1c31180130886134c262817109ae0a4c0384013908a005c51184cd09ae011c021839b0032261401885bd0c3201142948017144600644c2804702ee05c419c833113f6004c4f382d505b602a40258a37002a0dfc08d84d48027005c511801906720cc40e182ad05b2004c00a4045899a135c0238043073600644c28031070e00042eb81c700b2048c06940178092133426b8047108a010c1cd808510f2285c2028017098a0f6c269841f008a0b441c24085808e133426b884500860e6c05e837f010a24a205ec04b055a0fbc00a4045809210140bb817307420dfc630876f008a1c1a042c845005e012466683fb080a0d7450b407182722612026c047072e289a023c04d008e110c1c14047817a27ec0428929008e013425b89850092005415789e707020e8403840bd8a4e011a042c04d008e012443c887b070619c450b83a108861f145114069809216ec2cd806880a30144086404d809a011c5138581145d013602689a303ae289a038c4b301ce0172034c14702121a0c0604047808e02fc03884c5099a279c3ee884311f201a41c1852908cd01a64c28031146e13140bb8171099a2874234844d009600542b08c650ca617d41be837b021a0e840288085037a0412023c0bf02ee05cc0d880bd11f201a421681c7008d02f60d880bf02ee05c407b80bd143a03f407189288203111c07fc407199903f605f80fc81ef01c405f80f7125203f601985ed03f628aa07bc033009221e450b817702e2020403f83a103da06ec3098c590fb6148c51940e387de020403f8443074207b40904047808e19f205fc2ad00e214a405f40c387421f6a060c1470ce902fe02584c502e205cc266867680e3030c02489fb017e26f40608071055a1532060c17102e6011c08c40bf8182287406180bf02ee05c43e6892914560ea401d80e281eb0e8463940e387de110c63940c193f602fc06183830702117422180470742288c060892901c607b407a89bd038a0ab40cb825d0c2103d60fe8a2a81c70e04061838308ba110c02383a11446030449489a30016001c47c88d301bf175463240c1809221e406040c3817e0124262817702e20ce4266833105b2012c2218469070207141d081ed13f6261451b82b3067624a43e68cc5137903063e28a16817f0ce419882d702e205cc08b884506720cc416b804b008e110c05f8a1113c2260415a8c8d129200344d040bf817a012c0238443009205dc0b880bf13ee25f415984b3124621e44f680810b7a0e8463286250bea08f40618c60817f2614054804b008e110c51b80bf0182289c29b8570818316f435140bf80860ce41a181c703ca03dc0068619129616cc64740a9855e0ac44cd40a583da1542029c3a1108d006622e83ee802b005c4c2892909662582009c52502ee05c43e68015002626f403f81ed002e258443c826710b206d2009c01302ee05c43e6887c802b004c0bb81710f9a0cfc1a1836910f206d416789fa802705dc0b8801310f21f34029899f02ee05c43e68019002621e404080530d160cfc1a181ad015200544fd88790fba0b3c0524015802e0cfc0bb8171066205d41198267050a1c7c3bf86dd017e00543e583550ddd02a600b8956814f183c039c0350b79014e26b83430a26289c00584d7099a075c1cd84fa8093005c4b040138a3e0064029817702e21f3400b84d3098a1094039860f0c4a1a4405380130a4e09f44db826b13b1004e05385650a4e05dc0b887cd067e0cc400b828d00d606c40b98013055a07140f6818b136e27644e984090a9608e43ca87570b260b8407f804880270cfc1988017051a004c11e8a0c802705dc0ba84090cf21bcc39389b700260622053c17702e21f3400b897312b2029c0c581ed0fa607142b4895c814f05dc0b887cd0a4e029a039c17702e21f3400c8c6f00e602a43928352815302a429480a7081203044ec40a7802e25cc4ac826912b901ce637817702e21f3419f8331002e0a34039817702ea1bcc393801506a101ce637817702e21f3419f8331002e0a340b980a908be029c0398725069d02a600b878106d625aa053c01712aa10244cb407382e205cc0ba80730e1e1c6407e85bc80e705dc0b88173002a16f436380fd0da9014e00c817702e21f3400b833f0662014c14289fd002e258c4e1826701c60dc2029c17702e21f344e182cf0fa6012c0f68047005b16f4307846c803305dc0b887cd02e6232c016845f118a014c167804b003201ca029c017118605c40b9802d08be23140bb87cd1196233c133805300e7110c22d88db02ee05c4040807f074207b40c58ca918d5014e00b88c302ee05c43e688cb119e099c02582ad0f7e01fa016c017118605dc0b887cd11960cfc198817511ba00b402582ad059e0b4c14288cf118a099c11e85c500a6236c43c88d900db10141e34053847a189432f803f0892141c21780bf0e5100b601684610d2d00b646e84c5099a119400b88c310f22364202817702e2011c3928c608033005c461826d04ce238c29188ce802f0734039812b07f6006400b805306be073418887dd02ee05c40ba80cf04ba029c4cb88e3005a000c0cc806d121d029e0538017015222f400588c88153014c1af81cd06f206aa053c17102ea0734067825d00a60d7c1bc81ab0622006400b8053039a1f7446280310b7a183c34884ec80db))))) (q (q (q (ReplayFast.packedGroup 6 0x81415c4237897e08da098c4a102610f1601a83c4868700f41a141e583ca0d2210fca9f165e18c45b140278836087c09583cd004d0be601f8c9a80a301440dc40c98c8e31642f380c8816f02dc17c448b8e96316a05bc0b719910be6664848b05f115fe28c8bf88aef106c397445988b2057408c456b80622b4a2b4c403080a2d9a2b2c03b005e2b4a2b1c0390c1216921e4c1450791155e2ef811e84430b4c2db82210b5911de64f85c508ed152e134849888ef09a423b8c90896b00fc01b84b48a87022c1b2819f003515060318cc88a6f05140504439807210e2283c23107b913d60188037155908c632f8c6f080608c2276c519175913662b0839a89af100c66644bb806e12ea269c03709a316f41ee44cd8082153a1c6c8510aae0a7c3f08288835f0a8c0d7408590a20e342ab820704e609fc0424431812a0a0c3988431095e1bfa262c44718e512ce01d845f88be31ca258c5f70fe108b615880410a7a17e42f640218f9a081c428822d004112b61358626895707dc0208014893f0104665874e88d71584235402b874a00aa24ac7d70c15122606784ab01a909be06a819904dd028e05180dc82d7101406d816a890f075c24e4471874a11a60fb843c88cb0e0c37684f488bf17dc66644518a4a14a41f3845d03d110fe1b28ad087eb0ac414c4127824e047a197c32f066e0b5a17ac2f505ad0f4e1e98bdc87d312b41f443bf894e0fd41df416982d2034221ec365193211b221cc1fb0bd910ce02081ba841b0c6410644318836035a216c33704250ece159823a82370ecc08d4045808a035a171c3e70a360b8a212c1fd18f510861618048883f2dac55380db1671028e34885a10aa5020604080a30d4e0cbc3394419981a1644603440d85620cc21fac41500950fce565819f14f50fbe15a85e086c311541b0439387260e3c02543d987b20fbc15a82b116fd0fbe6588b7c87cb00e401e8aee87c706840d1804887bb09a41fa4027804e11041b943d797b211b454a43d397d2111c5ef43c5807e00ec55542b983fe0ae402443b183ee2b621cec3ad10660b7a1cdc403078d0e66230811e83cf0c640f3437984e2012208dc3b90095032608d80c886e3067c31d436f8bf219ea151c2a905450dae19681ae844b099c112436984ea034a19cc19f0e0907d60fa833915f507d62f581f503f62f8a1b1c1e903850d86228804a86ab122406b43218506035a11bc43f046d042601d8108808f130402342e786420b9a1a9c041036d0c5e18b864c86a30ae43fd42e789020b9a0dac43d03690c96258832483a307fc0e84349904e064a0b5c365033e05ac319422584d62f9a030c061044a18141094167807a0abc0b38c6286870abc2f6433986722c2219fc26904d62d5219cc1f715f90b86206856a82eb05d45414135898e133c1cd40b184f2055c17280cf026a02c4162804905c2080c116807e816302c41214135826a0aec08b42818892104213ac28104ea0122193c3270cf10cc616f81fb0be6184a164c2c900910c3e15480f283b30cd40ec828c810302041878082864312fc2638494827306040068138852711341be82930ca50c6e1d98380862b0d6c3338358854f12bc03e82a681d303a406742f999921c0417c814280f70f4403d4191834609d40c8431184e219b2180c03b0b790bde01d87e485d300c464642e789460f2c02542e18406063a16fc0390a810b6e1d3834e85ab1bf42b187a90b550b463ed886d0cf10b3e25788468143047c08c82f9100901ee03d80a0854309a4425429b86b6041406880eb06e505ae0b5801c852f01fc0ce8086839b04640e6811c851b070c0e082c7057a0a3214ac3a107f10a360ff8048850b128c22983b3009509f60ad811884f700c42dd42418fb61024323868f08e90136121804d038508e613c8196846f133c21c835b0785086619583370421085e25183c083d30b6416e83190381079e17d804883cb08bc1eb41e3983e0ac45f741cd863605920dac48707a6012a0d5c4730afd06a617a83190091069e27b8049058e02fa0cec3d104b5066e018843283131bb420b83b7076a0f9c14a80f882f30dbc33c417782ae033a0bac19f162d05ce1b28bfe82e3099c1348b1482d319540b141678c3216cc086414f8cae0eba09cc337067a0962098c4a3073104ae0ab80d0824f046417c82d6824b0a0c20d802882430af4180402986b6065c0ca8029104612fc21f851f0536156208dc61f0cb20f72084c3a90c020df2082c0e901a1040e1348236804b069c0d480488027004c01240fd80260b9a07cc0130c0d03de009832081cf004c10b40e380260ec2069c013026103060098178817f004c40c40bd802620b2054c0130739021600982f680e3004c14b40698026053a02cc0130b9d013600984d88097004c1a4404980260b7a023c15d0d51011606882a101f1010e2b08653074e0df200cc1f70bd9005e2de86250cf1005615885ec80270054009844302e205cc1f281191309005600a83a1002e287443d86991251005e00a83a10d3e004a00ac4cd09ae011c00a839b11f2004c221817102e6158432589a3002e288c08c8049003224a443c8313142d00660218984802f268c26684d7008e00541cd88f90032261400b8929008701a4091800d1295005e26684d7008e00541cd85610c96012443c8a170fb614845194015802a) (ReplayFast.packedGroup 6 0x2ec4084802115e504262238581021100861c68157004103b60768007174903b60038ba1000e03d4076810f097217145d68b930a32145c5d882b319222eba087c4e909e62e6207ac007009503b6003801709da18e407680f515e61d9c25c40f5807e005c61a8b0518062f7c2868c33021e2d7c07a8730821f00fc133821681db005c276863901f62ec45d38ba115e60acc25c85c1021e2d0c2188baf17560ea42da404b974e005e00b84170096169c0af8494803f055c095872f01da007c143831d00fd057e0af837503e909b628d8be483eb005c20b804b06ba0d6c41183bb098e10d4220812b0f55057e00383c0802f148400b40f9808200d456640a78a3a2f92040c1ed0ff9005e29480171816005c07c8c010096057c040801709e6002c5ec800716b22b3c54a826d014e212a040cba1002f057c00b808103ea2d9c07c8267090e312c005800715c600d41338c5b18a6212c554422584ce12720fac017175d020600b804b02be13cc5f3401782be005c134808103ea121c5b041f59686020600b826902be0ddc24c8081093a075c2e481e9958200d45d240178096057c1c68b530096057c0f4808109e6005c5ee408180960edc4238080802f012c0af81e909e62e4c00580e515960ab401a801683d3012c0af84f317c105a625483e906b9057e246816916c605a45b3816902be146c5ab81f70a4a159c5b7415f82d2057c5a9416982f2057c0f48169009614940fa83b7108d07a628d815f02d207a45f284f108f62e420f4c22517ca13c40f44081870207ac2d5838f08aa0d84040840f0ab5089602583b708b60e120fac1f508f6133461541f58a7a2f720f4c4cd170507960038b92836b001c5cc415f82be05e628d8c3e82bf057c28d8b6482bf123429280f902be001c0b48179189208b46144179831216441588179064e0fec221848f1045062628d8c4682d3146c5fc415f86ee14945cc8baf00962ec42c882b100a60c9c1fd844306ba0d6c1f383bb03ca146c0da830281f311fc0254099801a2cd2025c5290095024e28c8b0a8097012c2c940538b2205e2025c1f50312057c025852100a6024c5f18c0718820cfc26583dd0c362b62049c15f0a42014c0498b6717ce302c133800b05e62b72049c16902be024c5a9855516b1024e0b4859103ea012c0af809301322f645bf81fd0c86211c30583a10f1502660fa852100a6089404c8b7b17c2211c317853503ae038c0ed83b501f2070c2078450813316440fe84770d0e1a4c04c416982be1484292805317d231245b48c4304da002c1798ade82bf012c29280530a360d1a049c1f50a42062404940bb8382070c18c842d03d1024e049804b01762f8c60384d3188102ee049828b0a4a07d405d815f18162d6423e8bd882bf0acc0af8be70cd62d9a0afc2b30b22057c2128b5282bf0acc07d8147044a0c9c2218385076a0fa40af879881772fa4624847d16d1024e0fa804b00a6149403480710a3607b41d0809300ba2db2025c0bb02d207d40c4804b167d05a607d85250a4202ec0b48c0717d610bc606416981f602ec0fa80530986105c1e68c67060e001c1b983b502d1130e5ab84af16c502ee29080bb0096130c5fd8c41181612bc5c644c381761494261804b809607d2261c3d9098600dc00b855c89872df45c784c316fd15762ae8c068a1b0acc2ba40998132142a1b7c2b10b7a17b4312836e83eb07d424ac51b184d11f601b849480a714a40298ba0885310a4038405388fa014c584447d80a614840fa8bb9179a11f40c48b4a88fb07d45dc8525179e02ec23e8b770097117419980710dda0ed4025405395e6014c28685a08aab07f413485550c16183433f868f0c6a17dc06e450d83122d0a029c5a10a4a14340298bb08a1b16842908baf172614945d88591084e2e64034807103da0e8428d850d1752162c34285bd005e2b222d0c1f51749062620b83cd060e319c1da818908ba05a41b0448f886a0f9a025c1cd091e03e4025840f07cd11f601b82b3002d014e0fe847d04ce182c63e867f0a420acc5d78b7100a618d22aecbeb07b210e2217cb5907b2302c2178c6689870ac401c8016885310a403444af855e10e2217c3a10661109e158843886d712440ca836b0df1085e0a382b3089a10ba0fac1f5006a085c25783c083eb14842948525042e157458682170782109c0c18b0f15fe09a424381f509862bf22aec217160d12be0058aae853700d455742178a4a14a4290829b06ea085a1bbc51b18710a6e1bb8b5906ee109c5b18b6705362da21bbc521084e12bc1e083010c1e15741bb826d1815157621384af0aba09b4608455d8076109c2ae8c0e86ef062c0f683770bb912be01d84270782099c2ae8737000e067c54f449584da15721e0c51b17590a6e1d481fd092a155210bc417079a319c10b83c1095e0a6a213c529084d05a62208168884f149429084270b27146c585429b85360b8a213c427091b146c6044427884e146c2468c47045a2fe2246c593068f30e4049c4f703ae196c27c84fb091a024c3fd83468b27146c2c98bd3045a2e7a2c9cbd306021a145e583a917a218d42c0c1ed00d1109e57d8521084e150e28c8be4884f2e4c180868517c22f9c5f48be3084e0ea431a8bd703da0dda213cbe917ce109c5f1453d97d2089429e429b879a0a6a20dc02f0a8506260c48c668573)) (q (ReplayFast.packedGroup 6 0x1545628109017607745df410996ea2bd40348071040a0ed42148163168e0b941aa4055806e048c0458c8f09de015202fc0af0336003c02f8bb101e20434084807b15e50436159844b00d201c40f683a10c062bcc2f0807b163e10c4589407b806e0acc22587670b7a16ec33086250b3601ec41a410995ca2c5c0ba84ba81e3003c5b8405f80be02be0cd800f015e18ac5b8804b174a00fc22f40af876e07ac09885f0815b323c656869a80f701ec086409f8896157c0fd86190c2e059c32f8c7707be01ee05683b2801f2e84084800f0336027c00f807b175214d40308b9315822bcc1798269015d039e560861b15e501ee5d482d500f5027e23f801e80f7076c034807103a2081404f80e300920d9c078400f9742066c03d804b1762111c546841115e601ec0cd804b0212003c0c68bb117521bf423c81dd03da0ab4095810f01ce31ec0a9412b8362009c095418d80962ec4279811b888e12cc57940e7962e2d040df8b9680f7066c5d2810900f6046c00780e7098e01845d4411b876e046c007407b80d201c40c6807b001e01c4034832303fe13cc07381d9098e08dc21a845706da14e4295827508261562114c2a3082a09cc06a40d181a22a32076c0ed023d07961d080b6821304240f28ba117622e642558b9282132e840f281091731083602080f483cb06bc02fc05f173106be5d2847f0337044c5d1415b845a17f205cc10708ba02e208cc1db108e1174199862f100a046416783c282a72d3c1128b9682670f440a8412b83ca2e4a089c3c10005041e22e884706661bb41e184bd059e129c08c839f02660b8a051c409014503f627a819b1571018605c81dd072e1bf4030811281d70e0c1c286ed101e0f0a001cbab00060a2a046c4050119037e26384bf08c5037624881af0911000e087800281a302dc56040c981420e0a05bc02f01bd025625182ef08cd000e0018095016e03445d78ba5074a0322068c519178503263e2842b05a2041c1568b710f8a0f2421540b78192101405b826b17620f845d240c9978e2f145db83a5048102de5ea8595177502562768003174e04ac5d78bb1011b11d41188690800713b40014063874a0be2001c003174e04ac5d78b43176200ac5d285071726018c24b8b7080c72ebc5d3802b174a1644095834b04621a1434880dd011a09740318af3075a136c28440638b860ee40314067874a1312029c40900a5005600a806708ba055c050833280f30eb4198406788ba02dc664815307ce04dc07e405b8a2e2eba001c3c10005005622e85410665000e5d58ba7173200540018b430b2a0b7a001c05b002a000a00cc3f900fa0092001cba51686000c2028018802b2e9c10b8b99002a019c1d28ba1172607dc03c406780ce02540f68015074a2e8403cc53b05bd019e00a83a5008204ac03382de802b2e945cc805b002a148c095800300332b040198078802b2e6400a8ba517422dc4157803d019200645c940c9855e00f42b085ed03da025409583c6802b00545d04025896e1184050401580b6000c5608033004a2e4c27681f7002a2ec2012c05b174a000c560803300f204ac11480950652055c0ac8219004901e62b083c680b72eac5cc805b00f201041d28ba70ef62d0a03cc05b074a2e9c183805b01922bcc02083010ac2316c30c86530bb601e2064ca8d008203242388b928193055c1d2828480b7016c0648ba516e22d0c5d384050df60f1a064c05b01910336141826f065103265468b71007a16f430c80cd0a460322066c03d17420d0c24981ed17260254064c12b0a7d016e5d2805b042e2e9c5d08b43080a03341fc83c707420c4c2b0851f00662ebc560826b0012032458c40cd974e2d0c2028ba117620ac402980af821e2eba04dc4030c89016e10b805a80c7055c332872e80b7016c1a5809b015e017c25b84610722018c13e83c2815f0fe402f409b8696003c02f83f9096e11841e583c302b6129c08c80af01a1017e5d08bb1084e2bca02dc05f01d6016c1d08b9308d22a3202dc157010e033402d809b041a045a075c0eb00662b0202fc05f1759046e2d58ba880bf046c0198ac1064e017c5d383a106420c0a193c4b708c21502190c1ed07422ec428b812b0c8a2eba181c157012a01fc095805b192a110c664405f819a017c1c0411b81d6055c08d83a1050b3184114c3fb064204ae5d38403175d046e0ab8087019a07b402d85490bd903ae007815701d6021c02380cd0d4e1324267811b175103ae1d08c6107f604ac05780eb050a3322028c449008209ec2de82290b36186402840b181620c0a183c2f916e10c0e13c81570e5e0b9434442e185660b82051c26b0145037620180dc85ef0eb401c86ea85c3112c17442df89da2ec2145c217174108b635380cc842f14745d6411b82360e4c1c041f58e6e0b820dfc26b080e028a059c0b30ae1057e01a804114f103b615e8143023101e602082f7075207ec03c82de80430af40df401f800e2e840038ba5004203b40af81f5000e010400b8183174e085c5d882b10a9a2d0c013801f175e0fec1348a6a842f2ec42738af283eb001c087802100062ebc5cc81e909a107965cc8baf0a962ea20afc00709d903b6076800716e100860f280070042043e28b8bac81eb111c22f402181ea001c0108bad0a3204261168bb0804303b40038b71175e2e645d58bad0a32) (q (ReplayFast.packedGroup 6 0x11fc19c8afc803b27a45fe8acd13ca2fc407c8447098a15842de8ccd09361984329860f0e9e0dec1f583ed0712067c15081f48037006c00e8adf09ce11fc557401d806601f40808c4280370034090801b15be2acc47b88fb056201fa00dc121003601f462180f51849006e00b8081185d00060008bf515ae00cc2de860f06e230da000c01b17d62b3c0198bff001a2c9400085bd0ba2183c0b9819f0a7e11bc425801d07f61d1c5ac4081806601f200dc51900362b34006818315be2acc47b88fb15a20ac42738aaf00fe00f40908abd07e6043c55b813307420ec421e407f8bda0a6433e81ef03e6091c12481488037003400d8b2317de2ff4073807f0a362fca03fc365033e05ac1708b5716fa055c040803517e204cc1d0834f087a19040f685d1011201fa040c19f0bde02042a8401b8066006c2de860f033e0dc439b8b630b7a183c150819f011e0d94245408f8a42307200dc0330b7a183c00085d10ac21a9407083750282067c20d85ef0a7e212c1b883650e6e126c1fd825d003600740b7808f01b20ebc06a8657028e02420a0c3711831038601985bd0c1e00042e885610d4a05040ad819f083617bc29f82a108de212c1b8836507f6097400d801d02de036407080d50936023c0a38163029d035606a8b6882c7158435286610562051c14c866901561d3c20541418b7a183c2b086a5182a304c0a081e3183e2854236884b088e0a64059867c828f16f431282b10cf617b42cb814682b700cc2b086a50cc200345958b29166a1fc4262834d0121051e14c826304be07bc124820e82833054609849f183d04de0cc8245030104ce0998380812300cc62d858f0b7a1894158867b0b2e0a642f6867d04c6097c0f781850396092c00e8629012104ce1c7815a825700f414c4121808200cc569410f84ce31fa086c1d71871041625a83c5170503763e085130ef2132417f86f4815302a406e4087810e04cc03f40dd838a03740e0410189ce11fc58440478e02055c0ce813708c61284082804681ff0dd42b2829a81fb07fc0d28aae81d303a401c8033155d03a6566802f15f9039e57e8acd08362a4a06ec1cf058e012205ac017062901d608981dc80bb001c002403783360012001c0030009004e5798037002501362508462806f13b40788bad006e1474087800917422ebc07383dc806f2eb428e8bb11732139c5d040139726001600283c1174d0016002852307b62bcc5d581fd02262e8c5d38bab000a00dc026800f0012004c293810d0201004e0098ba8809b001401b812100ba01345d3405d821a0012026cbab175e0484007800900ba01345a1405d807216c2026c00f01fe16f42218619173207ec0dd82ad02c6047412e80b5048500de002804d16e201745e08bb7075200dc1498527178d0176002805d04f208e406e819480bb01345b88037000a01745a58bcd02822ee202ecb7100ea149c315803701fe017203ac281177501761408b44809b001402e804d01d101765d58005001e002407e805d173207ec0958b75168e2b145478147011601d462d412b800a0744293812a83a3149c5b883ef17610176293851d169a01c41d0806903da01720a9c4c1073d013613c819504720b0c0a9804d09120a8c15c41a580622bc208cc4a502c9004e16681db034a070c0e88205002601241388cd680bb316c02e85e317122e3c31a8b8c81d30014086823904f20aac10c811901ee03a2002c113000907fe01b802f1579046e01d83a709890346202853e800b2e8c0028ba080970ac4020811a800b001400480f0800b03c400282df0096034208dc23703fd03460688af7158e2e74017836e81a32bcc2138b9880970b7c068811b009503465d28af300e20e8403481ed01a108de2238c6d0cbe12c41be422f8a2e2c3210bc02f042d08b641783be842f022c00d420d88c212dc2e9811c83ff189430c84df086507f6002800e83bb003c5da419d82ae045a0cdc3c1000713b400140f1801e2eaa001c19b0096066c001404f840e11140ce825b01e2013a0ecc03f0ad5066e0cd81d9001211fc0ee8bb082032e945a18baf176207a4080400380062eca0eecba503d203d2023c4a3008d07660018ba282c30584027419b89e6066a062c0db0189066e0cd804b0336003c5e78b9d08fe08345dc41bf807e16f202bc44b056a00f402b418d8cc6154a0bac2d70aad059e25e84c7083a01120b1c4070a060f2407f412182a601a416183f100e207fc00982a719ae04841bc4153859a09e411c8195040a01320a0c407028104c607a8bb082570f945a88aeb167a15f45a7400f842e003a08cc27904721be417582570485043613c836b04710426156869a820f112c05640f18982058205cc349045e196a057c44905d101f62de860f06e1003e276800e80bf01f4050405b802e02e408c8106801f044c0078023802e2e8a007cba101e2008c5d8800f15e60acc5c98bad03fa31f4134805a801f03c45d880230336017c00f800f015e01a403881ed07422e9c159844b0c062bcc19d8baf08622d0a057c0f11762008c5d38b1915e6027c5cc40238336017c00f800f076e0e1417e85f106ae1294011405f974202bc0cd800f00be2dc4025810915e60a0403d8b1a82132be41408bbc80bf02bc0cd800f00be2c745e38a8f15ea2dd401b82b3095e16ec6328b9b0b3631dc2cc823d04ba) (ReplayFast.packedGroup 6 0x78407380ed032a068c0b541198a32306a07bc32b063e03da050c4fd09f20f5409f4093807e140203ec1fb00f9017608e8119022d00ae0898b94800b2c2c28d8b0501262c3c002800d15ce2c2c28e8aff000a024c050800b01d200ac02e40a182520012015cafd056200aa02ec05d14fe2c2c5768651045d00ae015816d000a2c2405c800d01262c2c28e800b024a05a4586859102de2c0c050807109f60b7457882e7102905be11b84470d461a6a0acc1d7029e0a32050c07109f613e417380a10a5e161c0ac83e3030100ae580809300560014005812901d100ae585851702de2c145878b09160600ac586416f960a2c2c28b84d9161905b600281df02f6064c147819482c7058c0ca416b81ee0d520b1c00503260c7410881df0271056e0c0829d0a4609620a8c43706b1053e0d1829d0301052606d872a828f1024135818c82830e942f740d7840e0702067c00b006d017e06780d708760a9402f4137906e0a5a076c27301d904b62fe881d0c3904ae27b835106221082094c4f703ae07040e1811503ce068c0c0825301b904560eb87850de9040e56c802f1611040627b80bf057e0b22076c27f0179039e00b8007000503965ae8b5715120e9402085ee8063007c000837501ca00240f484d10a3e00c2072c001001e000428f8bcd04d212642688035158d02a60008112814b00045d14087975a00045f2408187f20b4c2db82a707310196099815707421bc40434063959600bc57d40618b16019403085850ad900f60008ba1005b1474016403180022eba016c0011759007e5d4800180160004072803d03ae070c156801f0062070401681830632020428c80a90426088c0c082450a2e08ec30f8c530c4a07b40038103030e067c073402d830600340408031000200f407281d70a36007c080800700c60454016849d04d22cdc0528b3a805b14640eb8007005a04cc0ab8535102603b41bf8810822b05c424e4101800200f407281d70062001c28d8519003e018c11281c103da12741348add183a2a8c5b38089087a106c1d081331619007e018803d01ca060c040851903ae070c15681c103da001c28b801e8153075c00381c303d620a40168115071e054443b401f9816301c6068419003e327c1eb40a5800200342838ab5150e106c574403d95ae0004031803d025230dc23f8c3b04d20bcc583403d807a305a044cc33171a0b84624403d8256000409480e500c630ec2838c2c805b07041b182010111000600080a5007a00b41348486805b02040168c00814b00b40188517185100f60168c228003002c000401f8d0e1a94285856f0a1e14c2000c03d0102007c000402d801600b401a80a5010200f400f80310002075c28b81c303820ab40f68acf18f62b72016c00b014a020401e801f006200040eb8517038207b4054802d09a22a8a054c081005a2a52052c00b014a00d456b40a5825202942de860f00620a8428b8c3a814b00f4040801f1539018e28b8030807b002c0318c130152018c0408ad1006a00f40528c168153018c0408bfe81130cd4044406380c60404040803d025a07645c185651606308c01881d7090e076c112825d01522d740bb825300bd04b60318101010200f40528c228203020460080638102018c096803d0202020401e81d715b20e9400381c114f607b421e412d8102018c60383a501ca075c0e0800703da10f454a4063825a020401e818315ae00d461b83a500c6019c3bd8c73170e30f45b0812f88860b4c3808220825b30b4095c51b006104a60408c04820300d4052403180162b6c61c81010256075c0e1808118120294018812909060bec1c187af0b5a2e2a094c1d703821bd427c82270ef102ee16983f908c216dc23280eb041204a202fc2a90301016e0eb81c30382149402d80bb06c6204c2bd405b80b61174199805f108d02ee1c281d70382070c05d848304021ffa052c1d7025a09140c08199014a0702096c1d7056e0a62095cc27001604040958c3903ae070c0e082ad03da2b6c01a8551026e0a62095c0811811040600580e5807a020629380808123147461c40818a3a020461c81d7001603940e081c303da040404881810332061c30783f101fa16f2048c24d01221f02080c1d7038208042d485110ef20c6a072c0811872075c1f8800b0a52003407282ad0c6e2e2c0808ada821f02b4551410185d22cc2073ca7d0c362a02070c39b1889035628e80d48103020428e8bf881031474005800715b62a840408c3e81ab14a46184091844e06a2047c43f14f502260d6812c80ff2b340188b7c807b001c0004027855e04aa000c001152a0004549803d0a4a00f40008a9b14f600cc006807f152e147c54f8aa303ee153c2b1816d151229fc5458a7b0066060c0ab8027154609a409782ad10720cac19a828706a901fe019863d0b7a314c30c807f15322a7c249863b09ca2a2c14a86ea80ff00cc2de86190c7a314c2b0864b11a2235454f846b190a314462683890716072c0e483fd0802098c12f8340807b000453d8a93154a00cc15885ed03ee2a7a00dc1210035007601e80331579006e07c8bf08003006c0008bf88037000400d803315b5006e00085bd0c1e0dc461f40018a32000400d8beb0002006c5678081180d006e00d801c80fb0ea405b401d801a2c8c00b8bf30696007403e860f0b7a11fc074407d97ee)))) (q (q (ReplayFast.packedGroup 6 0x5c5f7405980aa013c00b8c1e80ab146c043404380462d5c0218037001614945b48ab7009f0ac4019802e80872d4c0008b42807f19f45eb403b807a2f6201ac2af005f16ec63b84df0bd9008e0108001022600840008022805709cc13f8048804300ac28d8020805730e4010802b006a13dc0eb81150382070c0f381a30302094c292803a804300bc015803509ee00840eb81150382070c0a781e6807700d40eb802b09ee0372017c02b025600d2010c0210a3230e2010c05500b200fc01d8c2d180a010c0158207006a001c005802f16c2194461d809d0b3a2144010804e808700ac1038055006a13dc01d800700160e540968c05170e30f461d8ad7186e0acc021405580aa308a02ccb07185a30f42998c36807f00d40038a9c80772cb40068035806e00aa017c02b006e002c0158035005e13dc02a8069020900d601a802f0056015419683350622002c16c8251020900d6017802b00aa040419681a30016001c08280d7040e063c1398445045613041e88160805f00ac01780d700aa0a340d1818104a6309c01d8b0a805f00ac017817b10a100be0ea81d700aa03fc588802f15c100ae015807b006a00fc02d805900aa2f745f183a50ef6019c3fb8b53025e2fa201ac05517ba00d403d403f819601545ee8061007e024c0058b7080c3016c02a8bdd00b2111c5f28ccd0806019202dc26d17bd01660d880e680ab018402a8be100c201545c9806100aa002c00680590a52146c02d405980c22f7c02ac03700c604a402c801900a9018e1bb8c2c80c3018c030406981ae05ec0e981550091018e1ed800300c604a4034812b010a2c1a034c3db0006018c09480cf00d201ac02a80eb015600342218453065a0cd40d1814300de145c194815b032206f402e406f80de158461d839b182d01be035802f02062b440378adc80c70f6c001812b0202021428c806301020154585406987b6000c23f806901f601540028b0680d30f6c001806908fe0154578406980160034034807101560cd4031814f054e06f42ab4063866a09cc0694061814e2f640d8806117b600ac0038a9117ca00ac0068b2100162b2c5f1806316f60b8428c8be880c7018c032c51717cd018e015800b069602ec5f48365001a2c842018231028e14fc3428b5300c601945f0402b8362018401540e780c22f6a023c009008d02ee00c80ba81c716ac099407f803a01fa070c017185d03662a7803c81830cb407b40b580022dc2030cbd7016a03042218385070607ac1d0838715f62e4c0038a9101b207040f680b700c22b2a06cc1c703aa113c56540c1818201860308be081830304065c54317d1030623f8afb1726001c548806315962f8c0608be700e20e8405b856103da1a9408481c48183145c5f240bf826e017a05ac01717be2f745c9800b159600d422f854307a502b60018b948157069c15e80be814300645bd409d89ee0da2010c1d3004102561de87e680f7002c565405983ae035c002405580aa1494094837680ab002c003812b00aa01c403483a103da003402c81010a3204340a7405980b22a9454a8a8b153629ec54f8a850566145454484310896043a02cc0b7159e2b5456f8abd00f62aca02ac06b0016015409480eb012a0e042f8848102a5015602a800b00d603f42b0851f0a32038461840558016001c080800d027a147c03580fd09ee02740958b81152e2ffc60a8ad1183a2c9c045827b0a5a048c632859b16b6306c2cc827304a6015436382350d89010e22680ac8033146400c402582ca12f40a140198a3e2eb40068bad0002149c60480b517ca0064071834b004a0284585859f17f200e402c80ab088611840218c2681572eb40008be50a4e038c60480b506960064012811c80b32eb40008be50a4e038c60480b506960064012800b0bfe01642bc8325023d01662ff846100b21632050c00b0e02055c230819d001a155c2ff805983c20282012c00b0b3e016416582c1001a09cc0d18525031e0844003872f02ee055c0778167083a050c22c4019804a2d942938c09175a000405a8be501c6167c5fc801904ba147c62280cb01560ab40608317047a0b4414f81810c420e840e3861507f2086c61340cb96ca3114204844308c2309c0208c69187d02ae5b28bad0002149c60480b517ca009400c851f188a102412e859f17f2047c0a2831f0856032c14482ed074217940a781ed07f218540e38353184d00965d680010a4e302405a834b0a3e1494211401996ca2eb4000800b016a006461383f90a3e0e840068c45085605140124019975a000405a8b650b3e2fe4020801901b202ac28f8c4481571024135862c80332d9400c80aa81c7077c07140ab975a167c5fc8041000202d428f8c4509d610241358841081213842ec4019975a000405a8b650a4a2f94005859f065a0cf400681a30a3e2cc410e818f188a10241358211107a1c9c00380190156036c20f815f0959038e0d08138816b146408c8be501da005c00180b5066e07842c18784816b005c001851f001605a4073815102b214642938805016a118423f80e3076a04740b181cd0452068402c40b582a20f2c09a813f06e602d44118cc9045905a600b8125801a000a076c0170006003407680b909f503b6076801700061464005851f02b2039c09280f9186231145988aa10ca22d92092c4b70a32309a076c0170006) (q (ReplayFast.packedGroup 6 0x1bc26b8c44803f005400780178a3230c2007c0150026003c28e8c31188e2e2c00a800906ea18dc02081bf0c3213540f6819704f200ec00480410d2a2d92007c00700260034005801b002a0f641ba8637001e2e1459582e915a9003e00d800907b2003c567805116fd003e00a801b002e0b741ec8375022218dc007806f05e221340478365150a02bc54540178036005400483d9186a2e3c0288ade8027004c175801b0012006400b8013065e0ab400582f505ae0cd40f08181004a01640024013801a005c00c800700160dd400f8021048a004c0028029002a00241228007008200bc01e83f5180500a60ab8028805f05f40c9829d00b6095462340218012005c00c80070016008419a81e103020094002802f00622a9456f807d188500c608d8447096601ba017c0150012078419b8c03186a0ac402c402980360054093811701be12140268044804b001c01281570045009600480150332003400380f3006200946018c35009e2b52012c009000e010401e8c0d154a02645b48025012a036c03784dd017200a401782350e4500a6346863118920fec014403d80360dd401e8b5916c6003c072806e807b002422380410d2a00ee07a806e80630024003804104ba053414b8145005a01bc0188009002a01041b780f5180500c60038aa5013203145b4402d80120054012836f18062a540688b58804b005461a8aa501a22da2010c00b001a007c1f18181038e064c004804103da16fc1a9401f865603042ab40178016005c03a83750016005c188800d017a06041f182bb00ee007c02e85ff027613f431f84f8803f00541ba800b002e0c4405e8181000e0f8c15d8243106e068400c851d052e057400f84f9060a1624231811c803f052c1e78082802f1474188800d003205fc0be824f002e012400f8279047e17ec2ab802500b9007e0c782270f81005e13b81948027002400a801700de1f1c32580670236004a00bc0090082005c6068aa515be189c12e8036802f002400a804101ea004e0298c02801f012c00440018006007c0058001001e004c053803a8027002415882af01422fa2007c00f002600ea007c009003600045658033007e0004565800f002a00245ee803313762f7c03980510c4a1a8c5bd85ed053208f400c8be907a602cc24f400f802a00240008acb006626fc4dd8bdf00262f64007801700de16f42b085ed0cfa0a64312806d0396072411e839b061a0a4410a4017801200040098bd9001e2f8c21c847f15f5004e00080a6801f002415682b1055e005c5f44003802a000c00981af001200f401082b1055e02d4007806300322f22007c00906ea00f401082af016a0ac4156811300de010406c800f0062006400480d903ee00f462d8c5303160974134802c80630054009804716a100b60098b490aee2eba010c009008200840fb8baa804317b4004401b8362002600d8021000203c400a801b004200045d3802d1742004c004807b00de11fc5d281e9006204c2016c01b005a008203dc01b01520082032c47f00e20794002401b802a2fcc032806f173200045eb801b036a2a4c1b280d116ae316c2ec858f07f6100c0668bfa80372e640038b9900162fe45fa806500de006c074807f17ee006428e851717fa2fac5fd84030462164404686850d2215145ab84db01c60e842844065973200045eb800700ca2fc40058acd17ee2a4c5fa8bf90afe11fc002851717fa03a45fd8591006e158462d825d0d26163c2a384e109c62002032cb99001603e407a806480ef09e41278242802f005c5bd406f802a029403780ac80eb09dc162824280df306c037851d17fd01be0378bef1836002c08c806f183e078c5688a151432145c0198c1d001a30642b085ed0cfa0a6459385910d4a07e40f881cb048e15cc2b7820f0d5a06aa037c0a50041000e0018b9280d7110c0ab80c880d3022c1ad835d06be0e8440085e900ed01962bf8bfc80c700045e74055802a049201bc1950332065c0f680b70612085a00bc0190419005600b8037002a149461e403780aa14a401b800b02f2018c00a8c0515ae148415880331876001c54e85ef0b7a0e841d286a318461a7c34d401f803e2f82030c5970b221a6c2b7850908e60eac1a040158a52005202cc4390f1a161c61f402782ae00340c7805f041607840ba4023801a05ec05f4015802a005e00b851b18350056292848d00b200dc0318065000a062403080230016009c00a807f06dd018600580070a362a840308c3e80cf2a941b282da80cb016401b800700b200dc005848d0a42018c292851b187e07ec1d68aa1016e2b7c2068adc80c7146c0118bf880c3008c00d8141184d0166054826c80a700e41fa402780aa00dc00580268087316c62c85bd0d220162013c52100a6009c0214059881209ac3b480968087010c02c8c5b18b2146c61f8c270c9e3112013c0550466016401b85210086316c62c85bd0c4a008c00b806100c62fec5c682af07ee009c0e38007001a1494122818105e22a8c1878b3305ba0d940a44063808608cc01186790a4a0f62030c51b108e030c62240538a4a014c019805500b200dc0218023000e2ff4549800d17ee2c8c29080a317f5014e02980231599014e02c80430a4a2b7c56c82b100a6148456e405980b2005c568800b00b2005c561800900e9016e101820b00910166292802300b2) (ReplayFast.packedGroup 4 0x1e0018007003e009454a401f8012000c0078a99001629ec0198001002e01bc009801f000a003454f8a8500422a941588aa10a2e2a8c0838043068a2a2c0358a88803f0024037801f154a147c00c8aa31516100c157839d153d007e00482b1153e002403c8aa30a2e2a8200bc01b0012004c00380171532002c23f80e9000a0034542801f15160064552802506de2a52012c51d1541007e0048a9f03f6009454a85230a4e007a012c009153e027c55280218a322a8200fcaa300ae2a9200bc01b000e004c00f851d00aa309c005847f01d2005c56d401f8012004c00f8c0100160484010801906de30aa010c0090026007c0058121180200d45c1401f801a006c004847f000a002c0748007002e2b6456784af084e2af400c8ade802f002423f800518b6163c63287d500d20fec27f800907f611fc002803704ba01c40328383076a07ec1c98415043d004e00a80091842002c56a80071536035400980e108fe01940fd80048027002400a8c0300162b5401980130a3e0dbc61a4013802a001c54d800b15aa300c6198013002e30d2009c009002a00cc03785bd0d461a14312861914420ac433d81b90376098413281c9039617bc29f8c2f074614141ff8060801f000c0008013001e147c00f85190042149c6044021801201045c5844909d2))) (q (ReplayFast.packedGroup 3 0x5c0378c5b0b1e31942fa85610c9600340088013003e1bac2ec865d07420fec01080150a4603340164015802a005c0378013166615a46148add188a038c28e80891815008628f8019166630a456e8b8d070a0e040918443071e042c0a286a8803f005c010401b802e01bc00983650012006c005800d002201bc178801f006600740908ab300322b7c0138ab70162055c0128acf0046017c158818104fe0bd43f9402781b61014036830b0b72110c06385370705009600d817b03c2077c00c800b016200ac013401f8012002c00885bd0c3206dc0f6801f02f6064a010c36500dd007e0f686eb07421414041814b0ff1) (q (ReplayFast.packedGroup 2 0x400780070012002c0068005002e01bc0098011003e0bda008c0090072309456c836501a21f1c10b8b63073606641948c40801b00340058015001200cc56c400d8012005c009801b002a00cc0d9800b003a0484005801915be0034559806f0022023c0138ab702ae038c01183a10652026c56e40158016) (ReplayFast.packedGroup 0 0x3000200140488c051872002c28c8ad70012013c61e40058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20439 : (runProg 6 (evenMask 217) (s20439,get4 s20439 0) p20439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h98 h116 h117 h119 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u34 := (R u52 (R u50 (R u49 Z2525 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have good : Claims4 f s20439 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z5508,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1177,Z6502,Z1177,Z1177⟩,⟨Z2200,(R (R Z7689 u34 34) u98 98),Z2200,Z2200⟩,Z3456⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5788,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1404,Z6746,Z1404,Z1404⟩,(R u112 Z2376 112),Z3822⟩,⟨⟨Z622,Z6070,Z622,Z622⟩,⟨(R u96 Z1559 96),(R (R Z7128 u34 34) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2795,Z4875⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6306,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z7444 u34 34) u98 98),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3189,Z5198⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5565,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u96 Z1229 96),(R (R Z6541 u34 34) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2238,(R (R Z7741 u34 34) u98 98),Z2238,Z2238⟩,Z3557⟩,⟨⟨Z404,Z5849,Z404,Z404⟩,⟨(R u96 Z1445 96),(R (R (R Z6845 u34 34) u58 58) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2428 112),Z3870⟩,⟨⟨Z671,Z6120,Z671,Z671⟩,⟨(R u96 Z1606 96),(R (R Z7217 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u121 (R u113 Z2933 113) 121),Z4971⟩,⟨⟨Z1016,(R Z6358 u18 18),Z1016,Z1016⟩,⟨Z1977,(R (R (R Z7512 u18 18) u34 34) u98 98),Z1977,Z1977⟩,Z3264,Z5263⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5695,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u121 Z1293 121),(R Z6582 u54 54),(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨(R u112 Z2286 112),(R (R (R Z7764 u34 34) u98 98) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3642⟩,⟨⟨Z522,Z5964,Z522,Z522⟩,⟨Z1502,(R (R (R Z6949 u18 18) u34 34) u98 98),Z1502,Z1502⟩,(R u112 Z2474 112),Z4751⟩,⟨⟨Z721,Z6166,Z721,Z721⟩,⟨(R u96 Z1654 96),(R Z7307 u18 18),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3009,Z5069⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R Z6412 u34 34) u98 98),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R Z2027 u119 119),(R (R Z7548 u18 18) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3327,Z5309⟩⟩,⟨⟨⟨Z289,Z5741,Z289,Z289⟩,⟨Z1364,Z6648,Z1364,Z1364⟩,Z2341,Z3706⟩,⟨⟨Z580,(R Z6020 u58 58),Z580,Z580⟩,⟨(R u32 Z1520 32),(R Z7011 u54 54),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u52 (R u50 Z2642 50) 52),Z4792⟩,⟨⟨Z773,(R (R Z6254 u34 34) u98 98),Z773,Z773⟩,⟨Z1825,(R (R (R Z7357 u34 34) u54 54) u98 98),Z1825,Z1825⟩,(R Z3103 u116 116),Z5145⟩,⟨⟨Z1139,Z6450,Z1139,Z1139⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7592 u34 34) u54 54) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3395,Z5391⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5531,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1188,(R Z6516 u54 54),Z1188,Z1188⟩,⟨Z2209,(R (R (R Z7694 u34 34) u58 58) u98 98),Z2209,Z2209⟩,Z3500⟩,⟨⟨Z353,Z5824,Z353,Z353⟩,⟨Z1409,(R (R Z6769 u34 34) u98 98),Z1409,Z1409⟩,(R u112 Z2386 112),Z3830⟩,⟨⟨(R Z639 u9 9),(R Z6086 u119 119),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1575 32),(R (R (R Z7133 u34 34) u98 98) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2808 u51 51) u53 53),Z4900⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6318,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1928,(R (R (R Z7449 u34 34) u98 98) u119 119),Z1928,Z1928⟩,Z3204,Z5227⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5585,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u96 Z1238 96),(R (R (R Z6552 u34 34) u54 54) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2243 48),(R (R Z7746 u34 34) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3564⟩,⟨⟨Z472,Z5859,Z472,Z472⟩,⟨(R u96 Z1456 96),(R Z6876 u54 54),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2433 112),Z3875⟩,⟨⟨Z679,(R (R Z6130 u34 34) u98 98),Z679,Z679⟩,⟨(R u32 Z1642 32),(R (R Z7249 u34 34) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u121 (R u113 Z2939 113) 121),Z4997⟩,⟨⟨Z1023,(R Z6368 u18 18),Z1023,Z1023⟩,⟨Z1993,(R (R (R (R Z7526 u18 18) u34 34) u54 54) u98 98),Z1993,Z1993⟩,(R u48 (R u32 Z3284 32) 48),Z5267⟩⟩,⟨⟨⟨Z256,Z5704,Z256,Z256⟩,⟨Z1313,Z6596,Z1313,Z1313⟩,⟨Z2313,(R (R Z7768 u34 34) u98 98),Z2313,Z2313⟩,Z3649⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5974 u18 18),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1507,(R (R Z6956 u18 18) u58 58),Z1507,Z1507⟩,(R u112 Z2478 112),Z4757⟩,⟨⟨Z736,Z6190,Z736,Z736⟩,⟨(R u96 Z1658 96),(R (R Z7315 u18 18) u54 54),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z3023 u51 51) u57 57),Z5078⟩,⟨⟨Z1098,Z6420,Z1098,Z1098⟩,⟨(R u48 Z2050 48),(R (R (R Z7557 u18 18) u54 54) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3335,Z5353⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5745,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1375,(R Z6682 u54 54),Z1375,Z1375⟩,Z2345,Z3724⟩,⟨⟨Z593,Z6036,Z593,Z593⟩,⟨(R u32 Z1530 32),Z7051,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u52 Z2646 52),Z4818⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6264,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z7361 u34 34) u98 98),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z3109,Z5156⟩,⟨⟨Z1145,(R (R Z6455 u34 34) u98 98),Z1145,Z1145⟩,⟨Z2136,(R (R Z7596 u34 34) u98 98),Z2136,Z2136⟩,Z3428,Z5407⟩⟩⟩,⟨⟨⟨⟨Z141,Z5543,Z141,Z141⟩,⟨(R Z1198 u119 119),Z6530,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2219,(R Z7725 u54 54),Z2219,Z2219⟩,Z3506⟩,⟨⟨Z372,Z5828,Z372,Z372⟩,⟨(R u32 Z1414 32),(R (R Z6808 u34 34) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2390 112),Z3856⟩,⟨⟨Z648,Z6096,Z648,Z648⟩,⟨(R u32 Z1579 32),(R Z7147 u54 54),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2887 u116 116) u119 119),Z4910⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6332 u54 54),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1954,(R Z7487 u58 58),Z1954,Z1954⟩,Z3222,Z5242⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5658,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1247 96),(R (R (R Z6560 u34 34) u58 58) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z7751 u34 34) u58 58) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3613⟩,⟨⟨(R u66 Z499 66),Z5869,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1484,Z6893,Z1484,Z1484⟩,(R u112 Z2437 112),Z3885⟩,⟨⟨Z697,Z6140,Z697,Z697⟩,⟨(R u96 Z1646 96),(R (R (R Z7254 u34 34) u58 58) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2984,Z5053⟩,⟨⟨Z1042,(R (R Z6392 u18 18) u58 58),Z1042,Z1042⟩,⟨Z2004,(R (R (R Z7530 u18 18) u34 34) u98 98),Z2004,Z2004⟩,(R u112 (R u96 Z3310 96) 112),Z5287⟩⟩,⟨⟨⟨Z267,Z5714,Z267,Z267⟩,⟨Z1343,(R Z6614 u119 119),Z1343,Z1343⟩,Z2326,Z3668⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z5989 u34 34) u98 98),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1511,(R (R Z6992 u34 34) u98 98),Z1511,Z1511⟩,(R u112 Z2482 112),Z4767⟩,⟨⟨Z740,(R Z6224 u58 58),Z740,Z740⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7319 u18 18),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3032,Z5107⟩,⟨⟨Z1125,(R Z6432 u54 54),Z1125,Z1125⟩,⟨(R u112 Z2065 112),(R (R Z7564 u18 18) u58 58),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3351,Z5368⟩⟩,⟨⟨⟨Z310,Z5760,Z310,Z310⟩,⟨Z1388,(R (R Z6692 u58 58) u119 119),Z1388,Z1388⟩,(R u48 Z2350 48),Z3759⟩,⟨⟨Z611,Z6050,Z611,Z611⟩,⟨(R u32 Z1534 32),(R (R Z7072 u34 34) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2775,Z4840⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6280 u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1869 u116 116),(R (R (R Z7401 u18 18) u34 34) u98 98),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z3130 u53 53) u57 57),Z5183⟩,⟨⟨Z1152,Z6466,Z1152,Z1152⟩,⟨Z2166,(R (R Z7644 u34 34) u98 98),Z2166,Z2166⟩,Z3437,Z5417⟩⟩⟩,⟨⟨⟨⟨Z161,Z5560,Z161,Z161⟩,⟨(R u32 Z1212 32),(R (R Z6535 u34 34) u98 98),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2231,(R (R (R Z7737 u34 34) u98 98) u119 119),Z2231,Z2231⟩,Z3524⟩,⟨⟨Z380,Z5833,Z380,Z380⟩,⟨(R u32 Z1430 32),(R (R Z6840 u34 34) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2405 48),Z3863⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6110,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),(R (R (R Z7205 u18 18) u34 34) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u121 (R u113 Z2924 113) 121),Z4925⟩,⟨⟨Z989,Z6344,Z989,Z989⟩,⟨(R Z1971 u98 98),(R (R (R Z7502 u18 18) u34 34) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R Z3258 u119 119),Z5257⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5683,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6568 u34 34) u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2274 112),(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3617⟩,⟨⟨(R Z508 u73 73),Z5887,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1497,(R Z6932 u18 18),Z1497,Z1497⟩,(R u48 Z2467 48),Z4735⟩,⟨⟨Z706,(R Z6156 u119 119),Z706,Z706⟩,⟨(R u96 Z1650 96),(R Z7269 u58 58),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2998 u114 114),Z5062⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z6408,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2018,(R (R Z7542 u18 18) u119 119),Z2018,Z2018⟩,Z3321,Z5303⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5730,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1356,Z6628,Z1356,Z1356⟩,Z2337,Z3699⟩,⟨⟨Z565,Z5994,Z565,Z565⟩,⟨Z1515,(R (R (R Z6997 u34 34) u98 98) u119 119),Z1515,Z1515⟩,(R u112 Z2487 112),Z4774⟩,⟨⟨Z762,Z6242,Z762,Z762⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7343 u34 34) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z3050 u115 115),Z5139⟩,⟨⟨Z1129,Z6442,Z1129,Z1129⟩,⟨(R u112 Z2076 112),(R (R Z7578 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3375,Z5379⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5778,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1400,Z6719,Z1400,Z1400⟩,(R u48 Z2360 48),Z3763⟩,⟨⟨Z617,(R (R Z6062 u34 34) u98 98),Z617,Z617⟩,⟨(R u96 Z1548 96),(R Z7094 u18 18),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R Z2782 u114 114) u117 117),Z4858⟩,⟨⟨Z920,(R Z6296 u18 18),Z920,Z920⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7410 u18 18),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R Z3155 u117 117),Z5189⟩,⟨⟨Z1163,Z6492,Z1163,Z1163⟩,⟨(R Z2188 u98 98),(R (R (R Z7649 u34 34) u58 58) u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3447,Z5469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5524,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1180,Z6504,Z1180,Z1180⟩,⟨Z2203,(R (R Z7690 u34 34) u98 98),Z2203,Z2203⟩,Z3460⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5813,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1406,(R Z6750 u18 18),Z1406,Z1406⟩,(R u112 Z2377 112),Z3823⟩,⟨⟨Z627,Z6074,Z627,Z627⟩,⟨(R u96 Z1560 96),(R (R Z7129 u34 34) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2796,Z4878⟩,⟨⟨Z936,Z6308,Z936,Z936⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7445 u34 34) u98 98),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3193,Z5203⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5574,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u96 Z1232 96),(R (R Z6542 u34 34) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2239,(R (R (R Z7743 u34 34) u54 54) u98 98),Z2239,Z2239⟩,Z3559⟩,⟨⟨Z405,Z5854,Z405,Z405⟩,⟨(R u96 Z1450 96),(R (R Z6846 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2429 112),Z3871⟩,⟨⟨Z676,Z6122,Z676,Z676⟩,⟨(R u96 Z1607 96),(R (R Z7228 u34 34) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u121 (R u113 Z2934 113) 121),Z4987⟩,⟨⟨Z1017,(R (R (R Z6362 u18 18) u34 34) u98 98),Z1017,Z1017⟩,⟨Z1983,(R (R (R Z7522 u18 18) u34 34) u98 98),Z1983,Z1983⟩,(R u48 (R u32 Z3274 32) 48),Z5264⟩⟩,⟨⟨⟨Z247,Z5696,Z247,Z247⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z6584 u54 54),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2295,(R (R (R Z7765 u34 34) u98 98) u119 119),Z2295,Z2295⟩,Z3644⟩,⟨⟨Z531,Z5966,Z531,Z531⟩,⟨Z1503,(R Z6950 u18 18),Z1503,Z1503⟩,(R u112 Z2475 112),Z4752⟩,⟨⟨Z723,Z6168,Z723,Z723⟩,⟨(R u96 Z1655 96),(R (R (R Z7310 u18 18) u34 34) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3018,Z5070⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z6414,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R Z2028 u119 119),(R (R Z7549 u18 18) u58 58),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3328,Z5330⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5742,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1371,Z6652,Z1371,Z1371⟩,Z2342,Z3708⟩,⟨⟨Z588,Z6022,Z588,Z588⟩,⟨(R u32 Z1521 32),(R Z7029 u54 54),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u52 (R u50 Z2643 50) 52),Z4794⟩,⟨⟨Z774,Z6258,Z774,Z774⟩,⟨Z1827,(R (R (R Z7358 u34 34) u98 98) u119 119),Z1827,Z1827⟩,(R Z3104 u116 116),Z5146⟩,⟨⟨Z1140,Z6452,Z1140,Z1140⟩,⟨Z2110,(R (R (R Z7593 u34 34) u98 98) u119 119),Z2110,Z2110⟩,Z3397,Z5393⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5537,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1191,(R Z6520 u119 119),Z1191,Z1191⟩,⟨Z2212,(R (R Z7695 u34 34) u98 98),Z2212,Z2212⟩,Z3501⟩,⟨⟨Z354,Z5825,Z354,Z354⟩,⟨Z1410,(R (R Z6783 u34 34) u98 98),Z1410,Z1410⟩,(R u112 Z2387 112),Z3852⟩,⟨⟨(R Z640 u9 9),(R Z6088 u119 119),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1576 32),(R (R (R Z7134 u34 34) u58 58) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2809 u51 51) u53 53),Z4904⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6320,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1933,(R (R (R Z7450 u34 34) u58 58) u98 98),Z1933,Z1933⟩,Z3207,Z5230⟩⟩,⟨⟨⟨Z186,Z5603,Z186,Z186⟩,⟨(R u96 Z1241 96),(R (R (R Z6554 u34 34) u98 98) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2249 48),(R (R Z7747 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3572⟩,⟨⟨Z475,Z5861,Z475,Z475⟩,⟨(R u96 Z1457 96),Z6886,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2434 112),Z3878⟩,⟨⟨Z680,(R (R Z6132 u34 34) u98 98),Z680,Z680⟩,⟨(R u96 Z1643 96),(R (R Z7250 u34 34) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u121 Z2942 121),Z5002⟩,⟨⟨(R Z1037 u116 116),(R Z6370 u18 18),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1994,(R (R (R (R Z7527 u18 18) u34 34) u98 98) u119 119),Z1994,Z1994⟩,(R u112 (R u96 Z3300 96) 112),Z5269⟩⟩,⟨⟨⟨Z261,Z5706,Z261,Z261⟩,⟨(R (R Z1333 u18 18) u58 58),Z6600,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2314,(R Z7810 u54 54),Z2314,Z2314⟩,Z3651⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5978,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1508,(R (R Z6961 u34 34) u98 98),Z1508,Z1508⟩,(R u112 Z2479 112),Z4758⟩,⟨⟨Z737,(R (R Z6194 u34 34) u98 98),Z737,Z737⟩,⟨Z1765,(R (R Z7316 u18 18) u119 119),Z1765,Z1765⟩,(R (R Z3025 u51 51) u57 57),Z5091⟩,⟨⟨Z1103,Z6422,Z1103,Z1103⟩,⟨(R u112 Z2058 112),(R (R (R Z7561 u18 18) u58 58) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3337,Z5357⟩⟩,⟨⟨⟨Z300,Z5746,Z300,Z300⟩,⟨Z1376,(R Z6684 u54 54),Z1376,Z1376⟩,Z2346,Z3733⟩,⟨⟨Z595,Z6038,Z595,Z595⟩,⟨(R u32 Z1531 32),(R Z7054 u18 18),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u52 Z2647 52),Z4821⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6266,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1866 u98 98),(R Z7374 u58 58),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3115,Z5164⟩,⟨⟨Z1147,(R (R Z6456 u34 34) u98 98),Z1147,Z1147⟩,⟨Z2140,(R (R Z7633 u34 34) u98 98),Z2140,Z2140⟩,Z3430,Z5413⟩⟩⟩,⟨⟨⟨⟨Z158,Z5547,Z158,Z158⟩,⟨(R Z1199 u119 119),Z6532,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2223,(R (R Z7733 u34 34) u98 98),Z2223,Z2223⟩,Z3519⟩,⟨⟨Z377,Z5830,Z377,Z377⟩,⟨(R u32 Z1419 32),(R (R Z6819 u34 34) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2402 48),Z3857⟩,⟨⟨Z654,Z6098,Z654,Z654⟩,⟨(R u32 Z1580 32),(R Z7174 u18 18),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2891 u116 116) u119 119),Z4911⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6336 u119 119),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1958,(R (R (R Z7491 u18 18) u34 34) u98 98),Z1958,Z1958⟩,Z3228,Z5247⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5661,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,(R (R Z6562 u34 34) u98 98),Z1254,Z1254⟩,⟨(R u48 Z2261 48),(R (R Z7752 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3614⟩,⟨⟨(R u66 Z500 66),Z5870,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨Z1485,(R (R Z6907 u34 34) u98 98),Z1485,Z1485⟩,(R u48 Z2457 48),Z3886⟩,⟨⟨Z702,Z6142,Z702,Z702⟩,⟨(R u96 Z1647 96),(R (R Z7255 u34 34) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2985,Z5055⟩,⟨⟨Z1045,Z6402,Z1045,Z1045⟩,⟨Z2007,(R Z7532 u18 18),Z2007,Z2007⟩,Z3317,Z5291⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5720,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1348,(R Z6616 u119 119),Z1348,Z1348⟩,Z2330,Z3670⟩,⟨⟨(R Z561 u73 73),(R (R Z5990 u34 34) u98 98),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1512,(R (R Z6993 u34 34) u98 98),Z1512,Z1512⟩,(R u112 Z2483 112),Z4768⟩,⟨⟨Z748,Z6230,Z748,Z748⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7322 u34 34) u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3035,Z5122⟩,⟨⟨Z1126,(R Z6434 u119 119),Z1126,Z1126⟩,⟨(R u112 Z2067 112),(R (R Z7565 u18 18) u58 58),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3352,Z5369⟩⟩,⟨⟨⟨Z320,Z5764,Z320,Z320⟩,⟨Z1394,(R Z6696 u119 119),Z1394,Z1394⟩,(R u48 Z2351 48),Z3760⟩,⟨⟨Z612,Z6054,Z612,Z612⟩,⟨(R u32 Z1535 32),(R (R (R Z7085 u18 18) u34 34) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2776,Z4843⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6286,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z7403 u18 18),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R (R Z3131 u53 53) u57 57),Z5184⟩,⟨⟨Z1159,(R Z6478 u119 119),Z1159,Z1159⟩,⟨(R Z2184 u98 98),(R (R Z7645 u34 34) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3443,Z5454⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5561,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),(R (R Z6536 u34 34) u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2235,(R (R (R Z7738 u34 34) u58 58) u98 98),Z2235,Z2235⟩,Z3525⟩,⟨⟨Z382,Z5834,Z382,Z382⟩,⟨(R u32 Z1432 32),(R (R Z6841 u34 34) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2406 48),Z3866⟩,⟨⟨(R Z668 u69 69),Z6112,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),(R Z7207 u18 18),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u121 (R u113 Z2927 113) 121),Z4926⟩,⟨⟨Z995,Z6346,Z995,Z995⟩,⟨(R Z1972 u98 98),(R Z7505 u18 18),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3260,Z5259⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5684,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6572,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2275 112),(R (R (R Z7761 u34 34) u54 54) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3618⟩,⟨⟨Z512,Z5918,Z512,Z512⟩,⟨Z1498,Z6933,Z1498,Z1498⟩,(R u48 Z2471 48),Z4740⟩,⟨⟨Z707,(R Z6160 u58 58),Z707,Z707⟩,⟨(R u96 Z1651 96),Z7276,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2999,Z5066⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R (R Z6409 u34 34) u98 98),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2021,(R Z7544 u18 18),Z2021,Z2021⟩,Z3323,Z5304⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5731,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1359,(R Z6636 u54 54),Z1359,Z1359⟩,Z2338,Z3701⟩,⟨⟨Z567,Z5998,Z567,Z567⟩,⟨Z1516,(R (R (R Z6998 u34 34) u58 58) u98 98),Z1516,Z1516⟩,(R u52 (R u50 Z2639 50) 52),Z4779⟩,⟨⟨Z763,Z6244,Z763,Z763⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7353 u34 34) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R Z3075 u58 58),Z5141⟩,⟨⟨Z1130,Z6444,Z1130,Z1130⟩,⟨Z2083,(R (R Z7588 u34 34) u98 98),Z2083,Z2083⟩,Z3384,Z5380⟩⟩,⟨⟨⟨Z336,Z5784,Z336,Z336⟩,⟨Z1401,(R (R Z6721 u34 34) u98 98),Z1401,Z1401⟩,(R u48 Z2361 48),Z3764⟩,⟨⟨Z618,(R (R Z6063 u34 34) u98 98),Z618,Z618⟩,⟨(R u96 Z1549 96),(R (R Z7097 u34 34) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z2783 u114 114) u117 117),Z4859⟩,⟨⟨(R u66 Z921 66),Z6298,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7413 u34 34) u98 98),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3158,Z5191⟩,⟨⟨Z1164,(R (R Z6494 u34 34) u98 98),Z1164,Z1164⟩,⟨Z2189,(R (R Z7650 u34 34) u98 98),Z2189,Z2189⟩,Z3449,Z5480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5526,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1185,Z6508,Z1185,Z1185⟩,⟨Z2204,(R (R (R Z7692 u34 34) u54 54) u98 98),Z2204,Z2204⟩,Z3462⟩,⟨⟨(R Z350 u69 69),Z5815,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1407,(R (R Z6754 u34 34) u98 98),Z1407,Z1407⟩,(R u112 Z2378 112),Z3824⟩,⟨⟨Z628,Z6076,Z628,Z628⟩,⟨(R u96 Z1561 96),(R (R Z7130 u34 34) u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2797,Z4882⟩,⟨⟨Z941,(R (R Z6310 u34 34) u98 98),Z941,Z941⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7446 u34 34) u98 98),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3201,Z5221⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5576,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u96 Z1235 96),(R (R Z6544 u34 34) u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2240,(R (R (R Z7744 u34 34) u98 98) u119 119),Z2240,Z2240⟩,Z3560⟩,⟨⟨Z459,Z5855,Z459,Z459⟩,⟨(R u96 Z1451 96),(R (R Z6847 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2431 112),Z3872⟩,⟨⟨Z677,Z6126,Z677,Z677⟩,⟨(R u96 Z1608 96),(R (R Z7238 u34 34) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u121 (R u113 Z2936 113) 121),Z4992⟩,⟨⟨Z1018,(R (R (R Z6364 u18 18) u34 34) u98 98),Z1018,Z1018⟩,⟨Z1989,(R (R (R Z7523 u18 18) u34 34) u98 98),Z1989,Z1989⟩,(R u48 (R u32 Z3280 32) 48),Z5265⟩⟩,⟨⟨⟨Z249,Z5699,Z249,Z249⟩,⟨Z1307,(R Z6586 u119 119),Z1307,Z1307⟩,⟨Z2305,(R (R (R Z7766 u34 34) u58 58) u98 98),Z2305,Z2305⟩,Z3645⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5970,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1504,(R Z6952 u18 18),Z1504,Z1504⟩,(R u112 Z2476 112),Z4755⟩,⟨⟨Z724,Z6176,Z724,Z724⟩,⟨(R u96 Z1656 96),(R Z7312 u18 18),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z3020 u51 51) u57 57),Z5071⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z6416,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u48 Z2032 48),(R Z7550 u18 18),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3331,Z5336⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5743,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1373,(R (R Z6676 u54 54) u119 119),Z1373,Z1373⟩,Z2343,Z3710⟩,⟨⟨Z590,Z6024,Z590,Z590⟩,⟨(R u32 Z1522 32),(R Z7039 u18 18),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u52 (R u50 Z2644 50) 52),Z4808⟩,⟨⟨Z775,Z6260,Z775,Z775⟩,⟨(R u52 Z1828 52),(R (R (R Z7359 u34 34) u58 58) u98 98),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3105,Z5147⟩,⟨⟨Z1142,(R (R Z6453 u34 34) u98 98),Z1142,Z1142⟩,⟨(R u121 Z2121 121),(R (R (R Z7594 u34 34) u58 58) u98 98),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3425,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5540,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R Z1196 u119 119),Z6526,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2214,(R (R Z7696 u34 34) u98 98),Z2214,Z2214⟩,Z3503⟩,⟨⟨Z365,Z5826,Z365,Z365⟩,⟨Z1411,(R (R (R Z6796 u18 18) u34 34) u98 98),Z1411,Z1411⟩,(R u112 Z2388 112),Z3854⟩,⟨⟨(R Z643 u9 9),(R Z6092 u58 58),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1577 32),(R (R Z7135 u34 34) u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2813 u51 51) u53 53),Z4905⟩,⟨⟨Z967,Z6322,Z967,Z967⟩,⟨(R (R Z1945 u34 34) u54 54),(R (R Z7451 u34 34) u98 98),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,Z3208,Z5231⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5649,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1244 96),(R (R (R Z6556 u34 34) u98 98) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7749 u34 34) u54 54) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3591⟩,⟨⟨Z478,Z5864,Z478,Z478⟩,⟨Z1466,(R Z6887 u18 18),Z1466,Z1466⟩,(R u112 Z2435 112),Z3879⟩,⟨⟨Z681,Z6134,Z681,Z681⟩,⟨(R u96 Z1644 96),(R (R (R Z7252 u34 34) u54 54) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u121 Z2978 121),Z5007⟩,⟨⟨(R Z1040 u116 116),(R Z6374 u18 18),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1996,(R (R (R (R Z7528 u18 18) u34 34) u58 58) u98 98),Z1996,Z1996⟩,(R u112 (R u96 Z3306 96) 112),Z5272⟩⟩,⟨⟨⟨Z262,Z5712,Z262,Z262⟩,⟨Z1335,Z6602,Z1335,Z1335⟩,Z2315,Z3663⟩,⟨⟨Z557,Z5982,Z557,Z557⟩,⟨Z1509,(R (R Z6972 u34 34) u98 98),Z1509,Z1509⟩,(R u112 Z2480 112),Z4760⟩,⟨⟨Z738,Z6198,Z738,Z738⟩,⟨Z1770,(R (R Z7317 u18 18) u58 58),Z1770,Z1770⟩,(R u121 Z3026 121),Z5097⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z6424,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u112 Z2061 112),(R (R Z7562 u18 18) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3339,Z5362⟩⟩,⟨⟨⟨Z308,Z5747,Z308,Z308⟩,⟨Z1380,(R Z6686 u54 54),Z1380,Z1380⟩,Z2347,Z3756⟩,⟨⟨Z599,Z6042,Z599,Z599⟩,⟨(R u32 Z1532 32),(R (R Z7058 u34 34) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u52 Z2648 52),Z4822⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6268,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z7389 u54 54) u58 58),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,Z3121,Z5173⟩,⟨⟨Z1148,Z6458,Z1148,Z1148⟩,⟨Z2143,(R Z7639 u119 119),Z2143,Z2143⟩,Z3433,Z5414⟩⟩⟩,⟨⟨⟨⟨Z159,Z5548,Z159,Z159⟩,⟨(R Z1200 u119 119),(R (R Z6533 u34 34) u98 98),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2224,(R (R Z7734 u34 34) u98 98),Z2224,Z2224⟩,Z3521⟩,⟨⟨Z378,Z5831,Z378,Z378⟩,⟨(R u32 Z1425 32),(R (R Z6829 u34 34) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2403 48),Z3859⟩,⟨⟨Z660,Z6102,Z660,Z660⟩,⟨(R u32 Z1582 32),Z7186,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2892 u116 116),Z4916⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6340 u58 58),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1959,(R Z7492 u18 18),Z1959,Z1959⟩,Z3234,Z5252⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5671,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1255,(R (R Z6564 u34 34) u98 98),Z1255,Z1255⟩,⟨(R u112 Z2269 112),(R (R Z7753 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3615⟩,⟨⟨(R u66 Z502 66),Z5871,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1486,Z6915,Z1486,Z1486⟩,(R u48 Z2461 48),Z4733⟩,⟨⟨Z703,Z6144,Z703,Z703⟩,⟨(R u96 Z1648 96),(R (R Z7256 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2988,Z5060⟩,⟨⟨(R Z1063 u17 17),Z6404,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z2014,(R (R Z7535 u18 18) u119 119),Z2014,Z2014⟩,Z3319,Z5293⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5726,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1351,Z6622,Z1351,Z1351⟩,Z2332,Z3672⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z5991 u34 34) u98 98),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1513,(R (R Z6994 u34 34) u98 98),Z1513,Z1513⟩,(R u112 Z2484 112),Z4772⟩,⟨⟨Z749,Z6234,Z749,Z749⟩,⟨Z1796,(R Z7328 u119 119),Z1796,Z1796⟩,(R u121 Z3037 121),Z5127⟩,⟨⟨Z1127,(R Z6436 u119 119),Z1127,Z1127⟩,⟨(R u112 Z2070 112),(R Z7566 u18 18),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3359,Z5370⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5765,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1395,(R Z6700 u119 119),Z1395,Z1395⟩,(R u48 Z2352 48),Z3761⟩,⟨⟨Z614,Z6058,Z614,Z614⟩,⟨(R u96 Z1546 96),(R Z7088 u18 18),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2780,Z4853⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6288,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,(R Z7404 u18 18),Z1871,Z1871⟩,(R u121 Z3138 121),Z5185⟩,⟨⟨Z1160,Z6486,Z1160,Z1160⟩,⟨(R Z2186 u98 98),(R (R (R Z7647 u34 34) u54 54) u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3445,Z5459⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5562,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),(R (R Z6538 u34 34) u98 98),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2236,(R (R Z7739 u34 34) u98 98),Z2236,Z2236⟩,Z3531⟩,⟨⟨Z400,Z5835,Z400,Z400⟩,⟨(R u96 Z1440 96),(R (R (R Z6843 u34 34) u54 54) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2407 48),Z3868⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6114 u18 18),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),(R Z7208 u18 18),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u121 (R u113 Z2928 113) 121),Z4932⟩,⟨⟨Z997,Z6348,Z997,Z997⟩,⟨Z1974,(R (R Z7508 u18 18) u119 119),Z1974,Z1974⟩,(R Z3261 u119 119),Z5261⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5687,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6574,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2279 112),(R (R (R Z7762 u34 34) u54 54) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3619⟩,⟨⟨Z518,Z5954,Z518,Z518⟩,⟨Z1500,(R (R Z6936 u34 34) u98 98),Z1500,Z1500⟩,(R u112 Z2472 112),Z4746⟩,⟨⟨Z718,Z6162,Z718,Z718⟩,⟨(R u96 Z1652 96),(R Z7293 u18 18),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3005,Z5067⟩,⟨⟨Z1070,(R (R Z6410 u34 34) u98 98),Z1070,Z1070⟩,⟨(R Z2024 u119 119),(R Z7545 u18 18),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3325,Z5305⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5733,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1360,(R Z6640 u119 119),Z1360,Z1360⟩,Z2339,Z3703⟩,⟨⟨Z573,Z6002,Z573,Z573⟩,⟨Z1517,(R (R Z6999 u34 34) u98 98),Z1517,Z1517⟩,(R u52 (R u50 Z2640 50) 52),Z4787⟩,⟨⟨Z765,Z6250,Z765,Z765⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7354 u34 34) u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R Z3100 u116 116),Z5143⟩,⟨⟨Z1131,Z6446,Z1131,Z1131⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7589 u34 34) u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3385,Z5381⟩⟩,⟨⟨⟨Z346,Z5785,Z346,Z346⟩,⟨Z1402,Z6729,Z1402,Z1402⟩,(R u48 Z2364 48),Z3820⟩,⟨⟨Z620,(R (R Z6064 u34 34) u98 98),Z620,Z620⟩,⟨(R u96 Z1556 96),(R (R Z7108 u34 34) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2785 u114 114) u117 117),Z4860⟩,⟨⟨(R u66 Z923 66),Z6302,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7424 u34 34) u98 98),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R Z3182 u54 54),Z5192⟩,⟨⟨Z1167,Z6498,Z1167,Z1167⟩,⟨Z2191,(R (R Z7651 u34 34) u98 98),Z2191,Z2191⟩,Z3451,Z5502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5529,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1186,(R Z6514 u54 54),Z1186,Z1186⟩,⟨Z2205,(R (R (R Z7693 u34 34) u98 98) u119 119),Z2205,Z2205⟩,Z3465⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5823,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1408,Z6762,Z1408,Z1408⟩,(R u112 Z2385 112),Z3825⟩,⟨⟨Z634,(R Z6084 u54 54),Z634,Z634⟩,⟨(R u32 Z1573 32),(R (R (R Z7132 u34 34) u54 54) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2807,Z4889⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6314,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R (R (R Z7448 u34 34) u54 54) u98 98),Z1924,Z1924⟩,Z3202,Z5225⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5581,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u96 Z1236 96),(R (R (R Z6550 u34 34) u54 54) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2241,(R (R (R Z7745 u34 34) u58 58) u98 98),Z2241,Z2241⟩,Z3561⟩,⟨⟨Z471,Z5856,Z471,Z471⟩,⟨(R u96 Z1452 96),(R Z6860 u58 58),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2432 112),Z3874⟩,⟨⟨Z678,Z6128,Z678,Z678⟩,⟨(R u32 Z1628 32),(R (R Z7248 u34 34) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u121 (R u113 Z2937 113) 121),Z4996⟩,⟨⟨Z1021,(R Z6366 u18 18),Z1021,Z1021⟩,⟨Z1990,(R (R (R Z7524 u18 18) u34 34) u98 98),Z1990,Z1990⟩,(R u48 (R u32 Z3283 32) 48),Z5266⟩⟩,⟨⟨⟨Z251,Z5700,Z251,Z251⟩,⟨Z1310,(R Z6588 u119 119),Z1310,Z1310⟩,⟨Z2312,(R (R (R Z7767 u34 34) u58 58) u98 98),Z2312,Z2312⟩,Z3647⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5972,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1506,(R (R Z6955 u18 18) u119 119),Z1506,Z1506⟩,(R u112 Z2477 112),Z4756⟩,⟨⟨Z735,Z6182,Z735,Z735⟩,⟨(R u96 Z1657 96),(R Z7313 u18 18),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z3021 u51 51) u57 57),Z5072⟩,⟨⟨Z1095,Z6418,Z1095,Z1095⟩,⟨(R u48 Z2045 48),(R Z7551 u18 18),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3333,Z5337⟩⟩,⟨⟨⟨Z293,Z5744,Z293,Z293⟩,⟨Z1374,(R (R Z6680 u54 54) u58 58),Z1374,Z1374⟩,Z2344,Z3716⟩,⟨⟨Z591,Z6030,Z591,Z591⟩,⟨(R u32 Z1523 32),(R (R Z7043 u34 34) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u52 Z2645 52),Z4816⟩,⟨⟨Z777,Z6262,Z777,Z777⟩,⟨Z1853,(R (R Z7360 u34 34) u98 98),Z1853,Z1853⟩,Z3108,Z5148⟩,⟨⟨Z1143,(R (R Z6454 u34 34) u98 98),Z1143,Z1143⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7595 u34 34) u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3427,Z5396⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z5541,(R (R u66 Z87 66) u98 98),(R (R u66 Z87 66) u98 98)⟩,⟨(R Z1197 u119 119),Z6528,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2217,(R (R Z7723 u54 54) u119 119),Z2217,Z2217⟩,Z3505⟩,⟨⟨Z366,Z5827,Z366,Z366⟩,⟨Z1412,(R Z6799 u18 18),Z1412,Z1412⟩,(R u112 Z2389 112),Z3855⟩,⟨⟨(R Z644 u9 9),Z6094,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z7136 u34 34) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2840,Z4909⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6324,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1953,(R (R Z7452 u34 34) u98 98),Z1953,Z1953⟩,Z3210,Z5236⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5657,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1245 96),(R (R (R Z6558 u34 34) u58 58) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z7750 u34 34) u98 98) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3595⟩,⟨⟨(R u66 Z496 66),Z5865,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1483,(R (R Z6891 u34 34) u98 98),Z1483,Z1483⟩,(R u112 Z2436 112),Z3881⟩,⟨⟨Z694,Z6138,Z694,Z694⟩,⟨(R u96 Z1645 96),(R (R (R Z7253 u34 34) u98 98) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u121 Z2979 121),Z5020⟩,⟨⟨(R Z1041 u116 116),(R (R Z6386 u18 18) u119 119),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2001,(R (R (R Z7529 u18 18) u34 34) u98 98),Z2001,Z2001⟩,(R u112 (R u96 Z3309 96) 112),Z5274⟩⟩,⟨⟨⟨Z263,Z5713,Z263,Z263⟩,⟨Z1338,Z6604,Z1338,Z1338⟩,Z2319,Z3665⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5986,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1510,(R (R Z6982 u34 34) u98 98),Z1510,Z1510⟩,(R u112 Z2481 112),Z4763⟩,⟨⟨Z739,Z6206,Z739,Z739⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7318 u18 18),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3031,Z5100⟩,⟨⟨Z1122,(R Z6430 u54 54),Z1122,Z1122⟩,⟨(R u112 Z2064 112),(R (R Z7563 u18 18) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3341,Z5363⟩⟩,⟨⟨⟨Z309,Z5749,Z309,Z309⟩,⟨Z1385,(R Z6688 u54 54),Z1385,Z1385⟩,(R u48 Z2349 48),Z3758⟩,⟨⟨Z601,Z6044,Z601,Z601⟩,⟨(R u32 Z1533 32),(R Z7068 u18 18),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2774,Z4839⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6274 u54 54),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z7396 u58 58),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R (R Z3127 u53 53) u57 57),Z5178⟩,⟨⟨Z1149,Z6462,Z1149,Z1149⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R Z7643 u34 34) u98 98),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,Z3434,Z5416⟩⟩⟩,⟨⟨⟨⟨Z160,Z5550,Z160,Z160⟩,⟨(R u32 Z1203 32),(R (R Z6534 u34 34) u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2230,(R (R (R Z7736 u34 34) u54 54) u98 98),Z2230,Z2230⟩,Z3522⟩,⟨⟨Z379,Z5832,Z379,Z379⟩,⟨(R u32 Z1426 32),(R (R Z6839 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2404 48),Z3861⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6106,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),(R Z7202 u18 18),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u121 (R u113 Z2921 113) 121),Z4921⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6342,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1960,(R Z7499 u18 18),Z1960,Z1960⟩,Z3236,Z5253⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5681,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6566 u34 34) u98 98),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2273 112),(R (R (R (R Z7759 u34 34) u54 54) u98 98) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3616⟩,⟨⟨(R u66 Z503 66),Z5872,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1490,(R (R Z6922 u34 34) u98 98),Z1490,Z1490⟩,(R u48 Z2466 48),Z4734⟩,⟨⟨Z704,(R Z6154 u119 119),Z704,Z704⟩,⟨(R u96 Z1649 96),Z7263,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2991,Z5061⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z6406,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2016,(R Z7539 u18 18),Z2016,Z2016⟩,Z3320,Z5298⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5727,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1354,Z6624,Z1354,Z1354⟩,Z2336,Z3688⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z5992 u34 34) u98 98),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1514,(R (R (R Z6996 u34 34) u54 54) u98 98),Z1514,Z1514⟩,(R u112 Z2485 112),Z4773⟩,⟨⟨Z761,(R Z6238 u18 18),Z761,Z761⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7333 u34 34) u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u121 Z3041 121),Z5132⟩,⟨⟨Z1128,(R Z6440 u58 58),Z1128,Z1128⟩,⟨(R u112 Z2073 112),(R (R Z7568 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3372,Z5374⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5767,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1397,Z6712,Z1397,Z1397⟩,(R u48 Z2359 48),Z3762⟩,⟨⟨Z616,(R (R Z6061 u34 34) u98 98),Z616,Z616⟩,⟨(R u96 Z1547 96),(R (R Z7091 u18 18) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2781 u114 114) u117 117),Z4854⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6290,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7407 u18 18) u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u121 Z3150 121),Z5186⟩,⟨⟨Z1161,Z6490,Z1161,Z1161⟩,⟨(R Z2187 u98 98),(R (R (R Z7648 u34 34) u98 98) u119 119),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3446,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z5563,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u32 Z1221 32),(R (R Z6540 u34 34) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2237,(R (R Z7740 u34 34) u98 98),Z2237,Z2237⟩,Z3555⟩,⟨⟨Z403,Z5836,Z403,Z403⟩,⟨(R u96 Z1444 96),(R (R (R Z6844 u34 34) u98 98) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2411 48),Z3869⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6118,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),(R Z7213 u18 18),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u121 (R u113 Z2930 113) 121),Z4940⟩,⟨⟨(R u52 Z999 52),(R Z6350 u18 18),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1976 u98 98),(R (R Z7509 u18 18) u58 58),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R Z3262 u119 119),Z5262⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5694,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1281,Z6576,Z1281,Z1281⟩,⟨(R u112 Z2285 112),(R (R (R (R Z7763 u34 34) u58 58) u98 98) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3620⟩,⟨⟨Z519,Z5958,Z519,Z519⟩,⟨Z1501,(R Z6947 u18 18),Z1501,Z1501⟩,(R u112 Z2473 112),Z4750⟩,⟨⟨Z720,Z6164,Z720,Z720⟩,⟨(R u96 Z1653 96),(R (R Z7297 u34 34) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3006,Z5068⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z6411 u34 34) u98 98),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2025,(R (R Z7547 u18 18) u54 54),Z2025,Z2025⟩,Z3326,Z5306⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5738,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1362,Z6646,Z1362,Z1362⟩,Z2340,Z3704⟩,⟨⟨Z579,(R Z6016 u119 119),Z579,Z579⟩,⟨Z1518,(R (R Z7000 u34 34) u98 98),Z1518,Z1518⟩,(R u52 (R u50 Z2641 50) 52),Z4788⟩,⟨⟨Z772,Z6252,Z772,Z772⟩,⟨Z1818,(R (R Z7355 u34 34) u98 98),Z1818,Z1818⟩,Z3101,Z5144⟩,⟨⟨Z1134,Z6448,Z1134,Z1134⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7590 u34 34) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3394,Z5389⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5787,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1403,(R (R Z6738 u34 34) u98 98),Z1403,Z1403⟩,(R u112 Z2375 112),Z3821⟩,⟨⟨Z621,Z6066,Z621,Z621⟩,⟨(R u96 Z1558 96),(R (R Z7118 u34 34) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2786 u114 114),Z4865⟩,⟨⟨(R u66 Z926 66),Z6304,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1899,(R (R Z7434 u34 34) u98 98),Z1899,Z1899⟩,(R (R Z3184 u54 54) u58 58),Z5196⟩,⟨⟨Z1175,Z6500,Z1175,Z1175⟩,⟨Z2197,(R (R Z7688 u34 34) u98 98),Z2197,Z2197⟩,Z3452,Z5505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20439 ok20439)
