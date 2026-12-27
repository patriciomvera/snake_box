import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s37031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 882803388063301680) (lf 57349)) (node (lf 319523) (lf 819747500822282280) (lf 319523) (lf 319523)) (node (lf 127556637982856) (lf 1135043453861691468) (lf 127556637982856) (lf 127556637982856)) (node (lf 132506789404841) (lf 1099005865245966440) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11342520455) (lf 3408207) (lf 107764488110136) (lf 11342520455)) (node (lf 10994520702000933650442) (lf 1117005966950203470) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1513271053890756686) (lf 76972189581324) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722695761) (lf 76971182948364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 3449251) (lf 945866977925791818) (lf 10134659219)) (node (lf 31339772796967) (lf 8264925063722461151272) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 12819152934) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 882786896194338836) (lf 16712130775) (lf 16712130775))) (node (node (lf 828750302635278472) (lf 1008913530189774888) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564735) (lf 837769591349788726) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 14966882372) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 990902974870536228) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597575) (lf 3309861) (lf 491568) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 927837190414254126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 9298122900026426048596) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742795) (lf 9127100424) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3359063) (lf 127555697705016) (lf 11476770955)) (node (lf 15839084684) (lf 1080987065535823968) (lf 15839084684) (lf 15839084684)) (node (lf 133605092909203) (lf 105013292859412) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541480) (lf 9395732492) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1243039678253408260) (lf 3539327) (lf 15570108496) (lf 1243039678253408260)) (node (lf 9076653869361651925142) (lf 8265006128515753967656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 105015708942384) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710259515448) (lf 9002956945263654748180) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805747853) (lf 102265520750650) (lf 10805747853) (lf 10805747853)) (node (lf 96718788228421268019740704) (lf 954865381221695546) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990819) (lf 1044943972181205062) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 1099005860212703268) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630683653) (lf 3277107) (lf 1062960569982206000) (lf 4630683653)) (node (lf 1384489) (lf 1116992772810670134) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 12818571324) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 1062924286098276360) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155211) (lf 3473761) (lf 15838576700) (lf 1155211)) (node (lf 62126769446959) (lf 8855193843688383250456) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045589) (lf 1062930883168428052) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 120955675049996) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 113260637585486) (lf 129757942218856) (lf 1237015)) (node (lf 12416639129) (lf 9298086847040151207976) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 891817741525762098) (lf 14832853205) (lf 14832853205)) (node (lf 1153058410180968632) (lf 93463857414180) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 188431) (lf 113262784528460) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 778320) (lf 16443613413) (lf 16443613413)) (node (lf 8658067569) (lf 7453367402570055188518) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 1062977062656868400) (lf 11208302727)) (node (lf 57727112224777) (lf 1008911879311720512) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717255) (lf 909801897895477256) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 1062924286098538504) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 9002956971651933814852) (lf 7600842263877932630150)) (node (lf 16308986035) (lf 9298023787849274884120) (lf 16308986035) (lf 16308986035)) (node (lf 1098999269653364884) (lf 115455096930340) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028069) (lf 828743699055116308) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1253401) (lf 837759151089598488) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 14966784056) (lf 1843297) (lf 1843297)) (node (lf 68727732084829) (lf 101160438923300) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8191210140627507527822) (lf 1135043456478969976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 1135020364117164108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 14967079004) (lf 16577781959) (lf 16577781959)) (node (lf 17248952545) (lf 115459861659686) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 891813885987192880) (lf 90119)) (node (lf 1400995) (lf 927833891879370792) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 8265105228598277226574) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803301) (lf 7231754255613330292744) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10268778629) (lf 3211601) (lf 108863999754296) (lf 10268778629)) (node (lf 12550791339) (lf 1080980468466057300) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222141603906) (lf 860288693293219852) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184976) (lf 882782497342357516) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013723795) (lf 3219847) (lf 1062960569982255178) (lf 12013723795)) (node (lf 65424633258023) (lf 6863008542915004121128) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 93464864096298) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781975) (lf 8560172037099036901396) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269907) (lf 1116999921246863400) (lf 1269907) (lf 1269907)) (node (lf 516143) (lf 9150449851752004452406) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1062957277017636932) (lf 1925349) (lf 1925349)) (node (lf 1153060609606910172) (lf 655396) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1335443) (lf 3309863) (lf 134148203708464) (lf 1335443)) (node (lf 100616656707719) (lf 1008901983707070510) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 8265123247394833252438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 6789149491433807593480) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3359067) (lf 8707908139066776682552) (lf 11476885643)) (node (lf 61026049810471) (lf 1135039057157390448) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929188018558074372242) (lf 81370236190740) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 8117450174931155845132) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220755) (lf 92369916657704) (lf 1098999263142838352) (lf 1220755)) (node (lf 35737953558569) (lf 954855485617045544) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 12818448432) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775554793) (lf 134150351650836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87971266199692) (lf 1135009369000796218) (lf 87971266199692) (lf 87971266199692)) (node (lf 1153027620231119008) (lf 8265069188806141919290) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 111063492853834) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 882796790993518630) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 127550328799280) (lf 13221568645)) (node (lf 57727112241189) (lf 927843787484020794) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 129755190755423) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590604) (lf 101164197019656) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155205) (lf 3162467) (lf 909834882237677636) (lf 1155205)) (node (lf 1369155863667154984) (lf 7084369463003828371480) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 121510330785989) (lf 6375735332) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 8707854071681992327180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838659603) (lf 117660831580246) (lf 9003074085033454960744) (lf 5838659603)) (node (lf 136901614297257) (lf 8855392010868080934952) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980386013) (lf 122607492530226) (lf 16980386013) (lf 16980386013)) (node (lf 8255135803) (lf 4026925092) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 131948912148547) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 8265105220901695832128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 14966997074) (lf 1892455) (lf 1892455)) (node (lf 8658034785) (lf 8560172046994641551398) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 97861904072754) (lf 11208417415)) (node (lf 57728185999369) (lf 113259361976396) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998051014) (lf 12818907144) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 120955406614536) (lf 16175194287) (lf 16175194287))) (node (node (lf 720655664502898824) (lf 3408241) (lf 134153572876356) (lf 720655664502898824)) (node (lf 133603213598867) (lf 1116976278525280280) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 1826852) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 945837291111579668) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428896601853558792) (lf 954870333587488792) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 32439015923739) (lf 9297996778346138517550) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095471648) (lf 108864469516348) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727329235005) (lf 5369200676) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6510092321) (lf 837753103238774808) (lf 6510092321) (lf 6510092321)) (node (lf 15503909063) (lf 1135023662652096588) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 15571083368) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 129753513033766) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 12348489776) (lf 1106053)) (node (lf 10773348921001831055364) (lf 1008898685172187176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99739700883462732043010058) (lf 9150566958536455831630) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835899561) (lf 7748299118475156291592) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11342651529) (lf 3162451) (lf 12348686392) (lf 11342651529)) (node (lf 15772115115) (lf 1008923973939626070) (lf 15772115115) (lf 15772115115)) (node (lf 120410953392339) (lf 909832137485139980) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 1098955282677366796) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161436819) (lf 3441021) (lf 127556905664586) (lf 14161436819)) (node (lf 101717107957927) (lf 8264961092519480180776) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 909832139498405930) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 111060607123476) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1080959579020197934) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 8855392018564662329398) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 909835989198389318) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 134148203872292) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3359023) (lf 990899676335603760) (lf 872488965)) (node (lf 127005875364007) (lf 837769595913191478) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 8855446079352376918102) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3490139) (lf 13556596796) (lf 1155085)) (node (lf 131403384971431) (lf 6862945483724127797272) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 909808494965243924) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 111060070252556) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253525) (lf 100066498052150) (lf 127557442535506) (lf 1253525)) (node (lf 66524279136297) (lf 1080956277062467624) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057741) (lf 1826864) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956283577) (lf 828753594659684388) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 120956615032972) (lf 954870336271843392) (lf 120956615032972) (lf 120956615032972)) (node (lf 565315) (lf 9298167921729048674362) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 14966931530) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 1044926379994775590) (lf 2056383) (lf 2056383)))) (node (node (node (lf 882786900221427845) (lf 3350935) (lf 990907372917112880) (lf 882786900221427845)) (node (lf 31338833174537) (lf 1080966174814896186) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625468941) (lf 105012487553032) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175177957) (lf 7748515291257270468616) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956871) (lf 3342691) (lf 945863679390908484) (lf 9731956871)) (node (lf 11289668611578869858322) (lf 9150404799263056248856) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 117112149942421) (lf 12818284580) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798484) (lf 9932406804) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282175639) (lf 123158389719136) (lf 12282175639) (lf 12282175639)) (node (lf 16711688377) (lf 8265105207707556298792) (lf 16711688377) (lf 16711688377)) (node (lf 794719) (lf 1062954527366152242) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 393252) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269911) (lf 1008919579315667022) (lf 1269911) (lf 1269911)) (node (lf 15369543813) (lf 9150666030031676768320) (lf 15369543813) (lf 15369543813)) (node (lf 7986798663) (lf 1044950569250971730) (lf 7986798663) (lf 7986798663)) (node (lf 8657838145) (lf 108862791794726) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1122313) (lf 3227975) (lf 115460666966066) (lf 1122313)) (node (lf 128105521160329) (lf 123154966773836) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092016033906830) (lf 990866691188293640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 8707908112678497615880) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662154376) (lf 3539313) (lf 8707908145663846449220) (lf 87970662154376)) (node (lf 16443138197) (lf 9150539907251877609496) (lf 16443138197) (lf 16443138197)) (node (lf 135804116164807) (lf 127550328922148) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 1062930883168043028) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094462601) (lf 1134996726496591896) (lf 101715094462601) (lf 101715094462601)) (node (lf 855786745484361882) (lf 8265006131814288850990) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 891820491177246788) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672658288700) (lf 13153894436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1843361) (lf 954846693550620696) (lf 1843361) (lf 1843361)) (node (lf 8486466157489704943750) (lf 1008926169741606988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 16376127604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3285391) (lf 882798990016774186) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 107756703416368) (lf 1597573)) (node (lf 30239724216359) (lf 819750799357165614) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 9298167932724164952142) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145129) (lf 74770012209160) (lf 16175145129) (lf 16175145129))) (node (node (lf 5033271307) (lf 3293523) (lf 115461069619256) (lf 5033271307)) (node (lf 1392780) (lf 1008926172962881626) (lf 1392780) (lf 1392780)) (node (lf 120410819158163) (lf 1044940126306500620) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 828739302619283468) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1243006692703223812) (lf 3383707) (lf 8707908148962381332554) (lf 1243006692703223812)) (node (lf 100617327796375) (lf 7896044225443127574568) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 14966669354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528306077753) (lf 1062930883168305172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698373275) (lf 1080963977066709046) (lf 14698373275) (lf 14698373275)) (node (lf 70922862567473) (lf 9150593966940080570422) (lf 70922862567473) (lf 70922862567473)) (node (lf 1990891) (lf 13289119814) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 15838576676) (lf 974959) (lf 974959)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 13288128560) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 963870385479794742) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59929625469003) (lf 9298276023513268551766) (lf 59929625469003) (lf 59929625469003)) (node (lf 15772246187) (lf 909801896485978120) (lf 15772246187) (lf 15772246187))) (node (node (lf 1207006482449645572) (lf 3318163) (lf 129749620490300) (lf 1207006482449645572)) (node (lf 1071961176664227982) (lf 7822176175558769311768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 14966489108) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 9395896332) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295441557) (lf 105564056191040) (lf 9003002015344788996178) (lf 14295441557)) (node (lf 66524816023577) (lf 7896134297435675148328) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890978005) (lf 134153237332016) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445854497302812360888) (lf 11140382756) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778273) (lf 1080969474624847936) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 1080969471202000960) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1062960569982378058) (lf 6778560549) (lf 6778560549)) (node (lf 1958079) (lf 101166210285606) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 15838576688) (lf 2617434119)) (node (lf 26940786647049) (lf 927847086018904128) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523139599) (lf 860288693024784392) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 891787498379329544) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3309929) (lf 1062957271447371844) (lf 13892706443)) (node (lf 12550856883) (lf 7822284261949826400280) (lf 12550856883) (lf 12550856883)) (node (lf 134705007206549) (lf 111063492804644) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114419) (lf 7748380189865518874644) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159239) (lf 136352529252472) (lf 12282159239) (lf 12282159239)) (node (lf 106115288604825) (lf 8265123222106065813544) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843423) (lf 105015709139000) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 97861903990820) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 1008926174237950042) (lf 1237135) (lf 1237135)) (node (lf 56630687883271) (lf 981897974504865868) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257863) (lf 1098993770618060882) (lf 15638257863) (lf 15638257863)) (node (lf 17249050817) (lf 11140726822) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 92918464454791) (lf 3195211) (lf 909828284765143096) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 954876380364570702) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192781) (lf 1098983321566609416) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 76969035464716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422740499) (lf 3342709) (lf 13288210502) (lf 3422740499)) (node (lf 134152768077972) (lf 9150593950447406153752) (lf 134152768077972) (lf 134152768077972)) (node (lf 1108007568553951382) (lf 134153237332004) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 8707691946493453205524) (lf 8121147447) (lf 8121147447))) (node (node (lf 6789122479188201341064) (lf 927833893154439208) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227823600260169882) (lf 8265105211006091182126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 945863680263340100) (lf 876645) (lf 876645)) (node (lf 139105067180253) (lf 1098986069003108388) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12953329809) (lf 1080947483117223960) (lf 12953329809) (lf 12953329809)) (node (lf 15637979273) (lf 1117015860944044108) (lf 15637979273) (lf 15637979273)) (node (lf 13282196226605860044840) (lf 1062970471157170268) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178761) (lf 107763548586026) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 11945787440) (lf 90117)) (node (lf 352291) (lf 837761899331797032) (lf 352291) (lf 352291)) (node (lf 15570878600) (lf 7896161339924160348238) (lf 15570878600) (lf 15570878600)) (node (lf 16712016103) (lf 1099008066416705644) (lf 16712016103) (lf 16712016103))) (node (node (lf 92918464454789) (lf 3457359) (lf 8117450199120411656248) (lf 92918464454789)) (node (lf 10994736881380318601250) (lf 1135020365459718222) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 860280996711710732) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 9395535884) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403094675) (lf 3506553) (lf 13556645962) (lf 10403094675)) (node (lf 31339772796951) (lf 8855220874082240544808) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978131) (lf 11140849702) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130743) (lf 7748515297854340235284) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302635262088) (lf 1080956280485314600) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 532543) (lf 864791189114060854) (lf 532543) (lf 532543)) (node (lf 942147) (lf 990899676537126980) (lf 942147) (lf 942147)) (node (lf 9445872513900345131228) (lf 1044946171204288548) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1204363) (lf 3326245) (lf 120952453562416) (lf 1204363)) (node (lf 100617059377319) (lf 954858788178526254) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 8265123246295321624660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742763) (lf 1044909887320260616) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3408215) (lf 129754720993336) (lf 13624254603)) (node (lf 1933452) (lf 1117015862554853472) (lf 1933452) (lf 1933452)) (node (lf 133605361344659) (lf 81370236092436) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663525096) (lf 7453367388276404027404) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10268876947) (lf 107215269134371) (lf 15838576720) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 8855301938875533361192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817037) (lf 107764957872176) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872496543863466164280) (lf 120956211920916) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832378005) (lf 954865386523361338) (lf 14832378005) (lf 14832378005)) (node (lf 141300197695649) (lf 1008908577555447866) (lf 141300197695649) (lf 141300197695649)) (node (lf 8929278100447367282850) (lf 1062958376529264710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 1099008059235991588) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 115454224498736) (lf 4630814725)) (node (lf 26940786663461) (lf 1135007171320184886) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 107764958093380) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314408036) (lf 1098953083654111240) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940485) (lf 3490145) (lf 16375513148) (lf 9731940485)) (node (lf 62126769446953) (lf 9150341748868272947224) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 105014769303588) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 127552744914956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 113262785069134) (lf 134155988795496) (lf 1677910023)) (node (lf 16711622839) (lf 7896161319033439420456) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 1004411580500721714) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 11408850980) (lf 2056315) (lf 2056315))) (node (node (lf 778263) (lf 117658683621452) (lf 778263) (lf 778263)) (node (lf 11953940565911115702338) (lf 8855392024062220468288) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906676933) (lf 1826896) (lf 15906676933) (lf 15906676933)) (node (lf 8658067553) (lf 882796791798988838) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 1099005860212703280) (lf 13355786375)) (node (lf 31339370061833) (lf 1080969473349779520) (lf 31339370061833) (lf 31339370061833)) (node (lf 113813078204559) (lf 945860934235734024) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 1098953083654373384) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 3309933) (lf 120959433146436) (lf 79724190736521)) (node (lf 16308920467) (lf 927825091357147160) (lf 16308920467) (lf 16308920467)) (node (lf 1098995421161226388) (lf 516132) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980582645) (lf 882786895388868628) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143619751945) (lf 864780748853870616) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487979) (lf 9150666016837537234984) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695248) (lf 1062954527768805432) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 68727732084797) (lf 12348489764) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1318945) (lf 756688309945958424) (lf 1318945) (lf 1318945)) (node (lf 14430101703) (lf 963886874261880908) (lf 14430101703) (lf 14430101703)) (node (lf 16577781927) (lf 15570108479) (lf 16577781927) (lf 16577781927)) (node (lf 17248952513) (lf 9002956955159259398182) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 909828284765110320) (lf 155655)) (node (lf 1466531) (lf 954855489643642920) (lf 1466531) (lf 1466531)) (node (lf 58829174317131) (lf 9150548944137946316878) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175145189) (lf 666607514057605128) (lf 16175145189) (lf 16175145189))) (node (node (lf 11342520453) (lf 3244369) (lf 909828285167910968) (lf 11342520453)) (node (lf 11745452171) (lf 1117009265485086804) (lf 11745452171) (lf 11745452171)) (node (lf 102158438002440724053245970) (lf 882810539720867852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991999184944) (lf 76971183046668) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14161207443) (lf 3375485) (lf 1098989367538090058) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 7084369471799921393704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139091) (lf 1004400584847409194) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781943) (lf 8707745989688981749780) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 1134999476013858856) (lf 1269899) (lf 1269899)) (node (lf 1581247) (lf 1116992771199696950) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 1062957271447494724) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 120952453726244) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597587) (lf 3162411) (lf 909834881834975280) (lf 1597587)) (node (lf 127005875314855) (lf 1080959577745129518) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921925) (lf 8855419057754612645974) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846266603) (lf 7231871349203642138632) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3391835) (lf 107757508788284) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 1135043455203901560) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206032956583854226) (lf 882786897200971796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 8560172032700990390284) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408787) (lf 107213659177000) (lf 1062977062656868432) (lf 14295408787)) (node (lf 35737953558553) (lf 963862685006004264) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 115461539381296) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775554745) (lf 9003001981259928535060) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990879889287708812) (lf 105564055633984) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140750441922720) (lf 8265096210403906191418) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047258181) (lf 1004418179181199434) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 909818389160394790) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 129749620490288) (lf 10000375941)) (node (lf 31339370061863) (lf 954865385248292922) (lf 31339370061863) (lf 31339370061863)) (node (lf 59929625468997) (lf 860264503768612872) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314358860) (lf 8560117987306438590472) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1171471) (lf 3195235) (lf 111063828348996) (lf 1171471)) (node (lf 1466419) (lf 819738700165857304) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 14965669924) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329300565) (lf 8707908114877520871436) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5838921751) (lf 119857707352154) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297241) (lf 9150539916047970631720) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353237) (lf 12819251250) (lf 16980353237) (lf 16980353237)) (node (lf 16980599027) (lf 107756703318052) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 138549404860492) (lf 1319055) (lf 1319055)) (node (lf 97926681115943859833552900) (lf 8855446067257749012544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 990907379560972370) (lf 7449944167) (lf 7449944167)) (node (lf 8658034753) (lf 8707745999584586399782) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 107764085456946) (lf 13355901063)) (node (lf 101716168335497) (lf 116557896908876) (lf 101716168335497) (lf 101716168335497)) (node (lf 999912930287337614) (lf 9127583752) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 127552476479496) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724123619464) (lf 3457393) (lf 8560280149878373056580) (lf 79724123619464)) (node (lf 8929061901273685835922) (lf 1134990677303197720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 120959097602084) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461525) (lf 9932505108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428900450345598984) (lf 1008895936929988632) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67623924949035) (lf 864786791067549742) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450596896) (lf 122609640030268) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68726792364093) (lf 491556) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319065) (lf 864774701003046936) (lf 1319065) (lf 1319065)) (node (lf 14430036103) (lf 981902372551442508) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642341) (lf 15839256684) (lf 66528037642341) (lf 66528037642341)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 990893079265738800) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1080956279210246184) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291179273090748661770) (lf 9298140911126400680014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241449) (lf 81372987424776) (lf 15638241449) (lf 15638241449))) (node (node (lf 6198790635083801870468) (lf 3195219) (lf 990893079265935416) (lf 6198790635083801870468)) (node (lf 15771984011) (lf 1080981567977685078) (lf 15771984011) (lf 15771984011)) (node (lf 133605092925651) (lf 12818939916) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279994892218925104) (lf 828739301277106188) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 129755928952906) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 8855256902879259574312) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 1004418177033715754) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440393833) (lf 945837291111841812) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111123) (lf 1116988376039227438) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 8043744286519220420662) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 909835982755938374) (lf 1990887) (lf 1990887)) (node (lf 1056863) (lf 14093533220) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1044942872669356080) (lf 1409359877)) (node (lf 127005338427527) (lf 864791193677463606) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458688581) (lf 9150593984532266614870) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943787) (lf 828737101985349640) (lf 16040943787) (lf 16040943787))) (node (node (lf 147335430619140) (lf 3244381) (lf 655420) (lf 147335430619140)) (node (lf 855780147877691534) (lf 7084306412609045069848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045651) (lf 945837291984273428) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 8117477196528920117260) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295441557) (lf 107214598701110) (lf 129756465823826) (lf 14295441557)) (node (lf 66524279136281) (lf 1116985074618302504) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556749) (lf 120959097602096) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905641238713) (lf 882796790993436708) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120957017686156) (lf 981891934036115520) (lf 120957017686156) (lf 120957017686156)) (node (lf 581699) (lf 927847081589702720) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 990902975072010314) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 1098969576328527910) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1098993765584617520) (lf 1105927)) (node (lf 57728185999399) (lf 1116994971833925690) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 74773166325768) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980517101) (lf 107761266884616) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 3178857) (lf 13153992772) (lf 11745239183)) (node (lf 11289920815357227327522) (lf 837753098675372056) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134704470319253) (lf 107764957872164) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250566740) (lf 747678905225494548) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429659287) (lf 131952335257712) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 8855401018067335692328) (lf 12416524441) (lf 12416524441)) (node (lf 778331) (lf 1062972119552196658) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 127550328537124) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269903) (lf 1008922875703066708) (lf 1269903) (lf 1269903)) (node (lf 1026937276495052932) (lf 9298239982621621616704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 1062964973599031378) (lf 6912794663) (lf 6912794663)) (node (lf 17249050873) (lf 909818389563260966) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9740061028098481635332) (lf 3260743) (lf 127555295051826) (lf 9740061028098481635332)) (node (lf 101166412513416) (lf 131951059927116) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750412365) (lf 1044940126038065160) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 9003056017858387312648) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3178869) (lf 9003056050843736145988) (lf 1204243)) (node (lf 16443187349) (lf 8043744270026546003992) (lf 16443187349) (lf 16443187349)) (node (lf 118211661586583) (lf 129755190755364) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513108) (lf 1098959680723877908) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88520954912905) (lf 878301994170105896) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078634) (lf 1080959575597350958) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564941984) (lf 891820484734795844) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672121417788) (lf 990899676335603748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10805780625) (lf 963853892805378072) (lf 10805780625) (lf 10805780625)) (node (lf 15637995717) (lf 1080983764853276748) (lf 15637995717) (lf 15637995717)) (node (lf 108807751488355205487820840) (lf 16375513183) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293443) (lf 11408900138) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 108856349261872) (lf 1138823)) (node (lf 30239724199943) (lf 837765197866680366) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 8043744303011894837332) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712016041) (lf 828737101985251336) (lf 16712016041) (lf 16712016041))) (node (node (lf 5033517067) (lf 3342675) (lf 8707809059874974351416) (lf 5033517067)) (node (lf 1933482) (lf 1080983767000940634) (lf 1933482) (lf 1933482)) (node (lf 133604958691475) (lf 1044912086343999500) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 101164465455116) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1243039678253408274) (lf 3441023) (lf 14093533264) (lf 1243039678253408274)) (node (lf 135801968418983) (lf 864783492532666408) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1062942977796333610) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926621024313) (lf 1098959680724140052) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10403094669) (lf 1116992774085738550) (lf 10403094669) (lf 10403094669)) (node (lf 96718788228421268288241712) (lf 9150666024534118629430) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925315) (lf 13288333382) (lf 1925315) (lf 1925315)) (node (lf 974943) (lf 16375513124) (lf 974943) (lf 974943)))) (node (node (node (lf 2483134469) (lf 3326257) (lf 111056043720752) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 981884783989309494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458688525) (lf 9298240000213807661152) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941613) (lf 74772159791112) (lf 1941613) (lf 1941613))) (node (node (lf 147339658502148) (lf 3375457) (lf 134148203872316) (lf 147339658502148)) (node (lf 8781505959233624260750) (lf 7895963151853741735960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 1044940126843371540) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1044912086343876620) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220741) (lf 107215269789760) (lf 127558113624156) (lf 1220741)) (node (lf 66524279021593) (lf 8265069178910537269288) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218715) (lf 860288695843356722) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284664) (lf 1044926379994693668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 221207) (lf 1080971125838446656) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1116998268757835840) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1062972121162809418) (lf 15906709733) (lf 15906709733)) (node (lf 9445859000902036996286) (lf 8560118003799113007142) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 16375513136) (lf 4765048839)) (node (lf 57727649128485) (lf 954868683783176256) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465414) (lf 882810539452432392) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211051) (lf 111059801817096) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 3342697) (lf 1098986069003206724) (lf 11745222791)) (node (lf 12282388627) (lf 8265006119719660945432) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 111057050353700) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 91269397528596) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 138549405024380) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184553) (lf 9150566937645734903848) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827035) (lf 12348547128) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 11945787428) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 1008926176385433690) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 1008919572671742028) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 1099000918718709842) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 1044926379995037734) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9731907719) (lf 3244363) (lf 12348522552) (lf 9731907719)) (node (lf 1044936279962468488) (lf 963883579619328078) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12396716473473078771788) (lf 1099000913752653832) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946225) (lf 828739301008506892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5570224147) (lf 3252619) (lf 127556637229126) (lf 5570224147)) (node (lf 16376021140) (lf 9150666008041444212760) (lf 16376021140) (lf 16376021140)) (node (lf 1108007568553853078) (lf 828753597277077542) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 81369229656084) (lf 7986667575) (lf 7986667575))) (node (node (lf 720660063086346376) (lf 927848736896958504) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311931) (lf 8265123225404600696878) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 13153894463) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 13288128548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15100813457) (lf 1116976280136253464) (lf 15100813457) (lf 15100813457)) (node (lf 15570878660) (lf 1135030259721961548) (lf 15570878660) (lf 15570878660)) (node (lf 13282196226605860028456) (lf 1062970465587028060) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211529) (lf 8560172049193664806954) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 101159096746032) (lf 155653)) (node (lf 417827) (lf 864783497096069160) (lf 417827) (lf 417827)) (node (lf 15570862216) (lf 8043735292514105196622) (lf 15570862216) (lf 15570862216)) (node (lf 136904835915945) (lf 5460866824533992112136) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731907717) (lf 3490127) (lf 8560172056890246201400) (lf 9731907717)) (node (lf 10994736874783047434250) (lf 963886878154211412) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618231379) (lf 105012756086796) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722499121) (lf 6789149493632830849036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 3539321) (lf 990902974870585418) (lf 12013707411)) (node (lf 65424767508531) (lf 9150368779262130241576) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357961242) (lf 14966636582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 107762072190996) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 1080971124227833896) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 8265006136212335362102) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 1044942878508122180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975724) (lf 1062960569982205988) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335435) (lf 3162407) (lf 127550328635440) (lf 1335435)) (node (lf 96218610196615) (lf 963865987433283630) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 8855446078252865290324) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255266859) (lf 1062924286098178056) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476787339) (lf 3424599) (lf 134152767569976) (lf 11476787339)) (node (lf 1433647) (lf 1135030261064368224) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 860280997248581652) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 882782498147827724) (lf 1990771) (lf 1990771))) (node (node (lf 10268876947) (lf 89620399390744) (lf 16375513168) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 9150449844055423057960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 111063492804656) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259417144) (lf 127553281785876) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14832377997) (lf 1008908582051905594) (lf 14832377997) (lf 14832377997)) (node (lf 106115624272032) (lf 1080966172667117626) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876069) (lf 1062958370959122502) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 828753594659766310) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 655408) (lf 9463472261)) (node (lf 31338833174565) (lf 864793392700719162) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625501773) (lf 108864469721158) (lf 59929625501773) (lf 59929625501773)) (node (lf 13429734148749317144652) (lf 801715505831755784) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731940485) (lf 3514795) (lf 1062977062656868412) (lf 9731940485)) (node (lf 11216124835161333678120) (lf 9297915701458217795608) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12544308434414017740820) (lf 122606955348004) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 116559172468820) (lf 134156257230956) (lf 3691192343)) (node (lf 106115288719529) (lf 8043735271623384268840) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103322218709) (lf 909832140035276850) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615707) (lf 97859890708516) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614215221262) (lf 119857706909772) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953868503918561476612) (lf 9150539929242110165056) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443547845) (lf 14094426194) (lf 16443547845) (lf 16443547845)) (node (lf 8658067521) (lf 7748515307749944885286) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 1099008059235991600) (lf 11208351879)) (node (lf 57728186064937) (lf 1116998270368809024) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532717199) (lf 945830694914506760) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 115457848393736) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417976457) (lf 3342701) (lf 127556503011396) (lf 88520417976457)) (node (lf 102816619585683) (lf 1008889885857775640) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002017000365523092) (lf 1564708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 909808493555744788) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 31337759285257) (lf 878307490654584856) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487963) (lf 9298239969427482083368) (lf 33539064487963) (lf 33539064487963)) (node (lf 12986944728738600452128) (lf 1098983324787834936) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 68727329366109) (lf 990893079265738788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346521) (lf 783709907710230552) (lf 4362346521) (lf 4362346521)) (node (lf 15503843527) (lf 981901273039798348) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 15570821224) (lf 15503777959) (lf 15503777959)) (node (lf 17248821441) (lf 120957419880486) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 101160438923312) (lf 155659)) (node (lf 1315073083908046852) (lf 963862688898400296) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 43435877294091) (lf 9298122896727891165262) (lf 43435877294091) (lf 43435877294091)) (node (lf 132506789388457) (lf 7231790284410349322248) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10268844169) (lf 3293521) (lf 111063023042616) (lf 10268844169)) (node (lf 15772016811) (lf 1135023663994601556) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020455122562727954) (lf 882782499154460684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225344864161882050265136) (lf 9395634188) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013756563) (lf 3391869) (lf 115462277578826) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 819747496258879528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 882810541734133802) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577650871) (lf 9002893894868871446548) (lf 16577650871) (lf 16577650871))) (node (node (lf 1532059) (lf 878307492130979886) (lf 1532059) (lf 1532059)) (node (lf 1564859) (lf 1135007169977614390) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 1062972120760156228) (lf 1876163) (lf 1876163)) (node (lf 1153060609204256988) (lf 127550328799268) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 107757508788272) (lf 7158066364012550996100)) (node (lf 127004935774343) (lf 1116988374764159022) (lf 127004935774343) (lf 127004935774343)) (node (lf 51132727140427) (lf 9150566962934502342742) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906726091) (lf 747672310303211528) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3440987) (lf 13153894460) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 6420223625954293252120) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 891817739512496148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 8707745985290935238668) (lf 8255332435) (lf 8255332435))) (node (node (lf 14295408787) (lf 95668451541038) (lf 1099008059235991632) (lf 14295408787)) (node (lf 66524816023607) (lf 981877083783921704) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767885) (lf 1564720) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775456441) (lf 8707908119275567382548) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120957017735316) (lf 107215269232704) (lf 120957017735316) (lf 120957017735316)) (node (lf 1153027620231119008) (lf 8043744288718243676218) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 13557555274) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 91264834207782) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 134148203872304) (lf 13221601413)) (node (lf 26940786663433) (lf 963872584503050298) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 860268901815189512) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177963) (lf 9127297032) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301985295) (lf 3260771) (lf 8560199085085080240196) (lf 5301985295)) (node (lf 63225610002451) (lf 8264961083723387158552) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510330785941) (lf 105015306240036) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681444) (lf 81367081975828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893331) (lf 119859854835802) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 9298113868637915480104) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232520916) (lf 14966734898) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599019) (lf 111055640854564) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564833) (lf 138546787221571) (lf 1564833) (lf 1564833)) (node (lf 15369674949) (lf 9150593972437638709312) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 1004423677276291154) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 9002893904764476096550) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 945853783786258482) (lf 13356032135)) (node (lf 128105521160359) (lf 117657408553036) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998050958) (lf 14966390792) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 129751499767816) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170764) (lf 3482023) (lf 8707854102468317904964) (lf 87970662170764)) (node (lf 12416606357) (lf 8265069170114444247064) (lf 12416606357) (lf 12416606357)) (node (lf 12618104422856248672278) (lf 120952655151140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549861) (lf 990873288056373268) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428900450345582600) (lf 1080953530968047640) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 102816351084699) (lf 7600923345159537033262) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668572) (lf 1564732) (lf 140752589668572) (lf 140752589668572)) (node (lf 114852675792889672658419804) (lf 909834881834975268) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319057) (lf 83572548010008) (lf 1319057) (lf 1319057)) (node (lf 15503777927) (lf 1008923970718318668) (lf 15503777927) (lf 15503777927)) (node (lf 66527500738601) (lf 15838576735) (lf 66527500738601) (lf 66527500738601)) (node (lf 3219847) (lf 828755793683021866) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1044936275599491120) (lf 1204357)) (node (lf 1315106069256880132) (lf 1116985076229275688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233316286277107722) (lf 8855446074954330406990) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712081641) (lf 9002677715489687502856) (lf 16712081641) (lf 16712081641))) (node (node (lf 1138699) (lf 3227987) (lf 1044936275599687736) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1117010364996714582) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211795902611) (lf 9396019212) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 7231952416195958210572) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 3539325) (lf 134153975529546) (lf 1220629)) (node (lf 101717107859607) (lf 9150404808059149271080) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 12819185706) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440295481) (lf 9932767252) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 35738222010417) (lf 8265105215404137693238) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892547) (lf 945864786217418822) (lf 1892547) (lf 1892547)) (node (lf 1007735) (lf 14764703780) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 1062957271447273520) (lf 2483101701)) (node (lf 127005875298439) (lf 100065222426678) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551710789) (lf 9298167937122211463254) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250187) (lf 74770817613832) (lf 16846250187) (lf 16846250187))) (node (node (lf 1207006482449645572) (lf 3277149) (lf 120952453726268) (lf 1207006482449645572)) (node (lf 1071961176664260774) (lf 756688305382555672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 12819005460) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 8707773006888699510796) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268876933) (lf 102265521307706) (lf 134154512400466) (lf 10268876933)) (node (lf 35737953443865) (lf 1134999473396219944) (lf 35737953443865) (lf 35737953443865)) (node (lf 105181121531399715726983244) (lf 129749620613168) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141303956185273) (lf 909818389160312868) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270359) (lf 1008911880586788928) (lf 270359) (lf 270359)) (node (lf 614467) (lf 954868679756578880) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1044946171204460618) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 7231952430489609371686) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 14764703792) (lf 2617319431)) (node (lf 57727112241161) (lf 1135009370343440442) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 860280996443275272) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 8560172030501967134728) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892722831) (lf 3211625) (lf 990899676335702084) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 9297996766251510611992) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134705007206597) (lf 108864469516324) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028083) (lf 7231871355800711905300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 131954482741360) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 9150548923247225389096) (lf 16711622825) (lf 16711622825)) (node (lf 778327) (lf 882810542673657912) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 129749620228132) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 1008923975214694486) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 954876376337989708) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1062964968028889170) (lf 16040927463) (lf 16040927463)) (node (lf 17249050865) (lf 8560199068592405823526) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1188972292462395396) (lf 3293511) (lf 129754318340146) (lf 1188972292462395396)) (node (lf 127555698237606) (lf 136349106503756) (lf 127555698237606) (lf 127555698237606)) (node (lf 62127843434573) (lf 1062954524547579912) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855513644349823500462) (lf 666609713080860684) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3277173) (lf 9003074065242245660740) (lf 3422724115)) (node (lf 12349489300) (lf 8265105198911463276568) (lf 12349489300) (lf 12349489300)) (node (lf 1108007568553951430) (lf 129749620613156) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 801722102901522452) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 837761900606865448) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998078618) (lf 8855364992568851546158) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589668512) (lf 909834889686761540) (lf 140752589668512) (lf 140752589668512)) (node (lf 139105067245805) (lf 1044942872669356068) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12953329817) (lf 981868291314892824) (lf 12953329817) (lf 12953329817)) (node (lf 13356277897) (lf 1135026961187029068) (lf 13356277897) (lf 13356277897)) (node (lf 13282160193960349040680) (lf 16376389748) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3318163) (lf 101166478721066) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 111055640952880) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 864786795630952494) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129206509461643) (lf 8265105231896812109908) (lf 129206509461643) (lf 129206509461643)) (node (lf 9150666052579048063144) (lf 882780298319003656) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9597722763) (lf 3375445) (lf 9002956965054864048184) (lf 9597722763)) (node (lf 15839084684) (lf 1117012564019970138) (lf 15839084684) (lf 15839084684)) (node (lf 133605361377491) (lf 1062926485121916940) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990184) (lf 8560117989505461846028) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10182981044251920580612) (lf 3473791) (lf 1062964968028782672) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 7822284270745919422504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1099000916034355242) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515496) (lf 115458653700116) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14832328853) (lf 1135007172595253302) (lf 14832328853) (lf 14832328853)) (node (lf 96718788228421268288241696) (lf 8043645209526441345082) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925283) (lf 14966898758) (lf 1925283) (lf 1925283)) (node (lf 909407) (lf 1062970465587003428) (lf 909407) (lf 909407)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 13556596784) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 1008906381753581622) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710733) (lf 9298276037806919712880) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 9127198728) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731940491) (lf 3408225) (lf 14093533244) (lf 9731940491)) (node (lf 35737416622121) (lf 8043537104443686584344) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 1044916484390510612) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 1062926485121794060) (lf 16846315731) (lf 16846315731))) (node (node (lf 1745045) (lf 10939924556) (lf 129757136912476) (lf 1745045)) (node (lf 12953526455) (lf 8855364989270316662824) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 122607492366386) (lf 15101305051) (lf 15101305051)) (node (lf 1121531563521933496) (lf 93461709930532) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 221199) (lf 1116998271643877440) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 8265069192104676802624) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1099000918181838922) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 91264834306086) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 1062970465587003440) (lf 9597689991)) (node (lf 31338833158153) (lf 963875883037933632) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 891817738707189768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 9127460872) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3178861) (lf 115461874925636) (lf 13892706439)) (node (lf 16308953267) (lf 8855301930079440338968) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 122609103093796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549875) (lf 9002758786880050085908) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 756694357796782104) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184537) (lf 8855446054063609479208) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827031) (lf 12819300408) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 101159096746020) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564815) (lf 1080987066810892384) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 1080977167783411788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 14765514844) (lf 16040911047) (lf 16040911047)) (node (lf 17249018081) (lf 1062940778772955174) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 92919001325703) (lf 3440973) (lf 7453367412465659838520) (lf 92919001325703)) (node (lf 127555698237576) (lf 1008919575893114958) (lf 127555698237576) (lf 127555698237576)) (node (lf 1513262256791076940) (lf 860268902083624972) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 62129856913457) (lf 882782497342259212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570256915) (lf 3375481) (lf 129755660517446) (lf 5570256915)) (node (lf 16376070292) (lf 783718699239850024) (lf 16376070292) (lf 16376070292)) (node (lf 9076798001593970114710) (lf 91265840939046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 9932603412) (lf 16712130803) (lf 16712130803))) (node (node (lf 828750302635278484) (lf 981877088682983464) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 173731159187514) (lf 8855446057362144362542) (lf 173731159187514) (lf 173731159187514)) (node (lf 876647) (lf 13154902084) (lf 876647) (lf 876647)) (node (lf 141304224719069) (lf 111056043720740) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15101075617) (lf 1134990678645768216) (lf 15101075617) (lf 15101075617)) (node (lf 13289160840) (lf 1117024657037197388) (lf 13289160840) (lf 13289160840)) (node (lf 136905372803303) (lf 1099000919389798492) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260681) (lf 11409162282) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 882806686598234160) (lf 286725)) (node (lf 1368227) (lf 92368641032232) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 8265096221399022469198) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 630578717038575624) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001325701) (lf 3178833) (lf 8707746009480191049784) (lf 92919001325701)) (node (lf 10994736881380117200906) (lf 1008922874427998292) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 63227757764691) (lf 860285394758287372) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129454063665) (lf 828739301008605196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 3187075) (lf 1044946171204337738) (lf 14161191059)) (node (lf 30239992635415) (lf 9297942731852075089960) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 105014769352746) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 8117450179329202356244) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 1116985077504344104) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 8855301946572114755638) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 1044942872669577284) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975708) (lf 115454224498724) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1597579) (lf 3227943) (lf 129749620326448) (lf 1597579)) (node (lf 127005338443943) (lf 981880385942798382) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 9298167936022699835476) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 1098953083654012936) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3490135) (lf 8707854095871248138296) (lf 13624270987)) (node (lf 26941189349415) (lf 1117024658647875696) (lf 26941189349415) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 105013292957716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986913395) (lf 107761535320076) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235091) (lf 107212585435160) (lf 1062970465587003472) (lf 117108257235091)) (node (lf 1515577) (lf 927833887450169384) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 122609103093808) (lf 51133398294605) (lf 51133398294605)) (node (lf 13872528070710125199416) (lf 129752305074196) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14832279693) (lf 1116994973108994106) (lf 14832279693) (lf 14832279693)) (node (lf 140750441922744) (lf 1116994970222952506) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 1098987173548294214) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 91263492030502) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 120952453726256) (lf 10000343173)) (node (lf 22542605918217) (lf 102264245682234) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140365) (lf 127556167467103) (lf 51132727140365) (lf 51132727140365)) (node (lf 13429788193594314408012) (lf 828737103596027912) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1187981) (lf 3539297) (lf 108864805060676) (lf 1187981)) (node (lf 1369155862660497448) (lf 8264925054926368129048) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 12544308438262509764628) (lf 12818186276) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528306159701) (lf 134149814779916) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838675991) (lf 116561319952468) (lf 9003056064037875679324) (lf 5838675991)) (node (lf 101717107875993) (lf 8265096200508301541416) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101305045) (lf 1004413779524010034) (lf 15101305045) (lf 15101305045)) (node (lf 8389615675) (lf 101158828245028) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319067) (lf 123156241842252) (lf 1319067) (lf 1319067)) (node (lf 11953940561512599404548) (lf 8043744292016778559552) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008067021611204) (lf 14093639762) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034801) (lf 107763280150566) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 101167015591986) (lf 13355835527)) (node (lf 57727649128457) (lf 1135012668878323776) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532684431) (lf 1004418174752014344) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 9002956938666584981512) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3285391) (lf 129755526299716) (lf 720655664502898824)) (node (lf 133602945163411) (lf 1080947480969445400) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269653250196) (lf 778276) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712114405) (lf 81369229557780) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428900450345598996) (lf 954852741401444376) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67624059232307) (lf 9298275998224501112872) (lf 67624059232307) (lf 67624059232307)) (node (lf 12987084341976450695200) (lf 107764957872188) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 1044936275599491108) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830169) (lf 819738704729260056) (lf 6509830169) (lf 6509830169)) (node (lf 13893165191) (lf 1008922871206674508) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 15570108511) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482761497348356702400) (lf 127554489745446) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 945857082320945200) (lf 77978150488493595035746308)) (node (lf 1315106069458231330) (lf 981877087407915048) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 99740291233317385855918146) (lf 8265123242996786741326) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712016101) (lf 666607517010395144) (lf 16712016101) (lf 16712016101))) (node (node (lf 11342585993) (lf 3342673) (lf 8707773031077955321912) (lf 11342585993)) (node (lf 12550758539) (lf 981902376175353942) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 891817738975625228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991998988336) (lf 1062926485121531916) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161240211) (lf 3416479) (lf 120959835799626) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 7896026211044618059816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 891817740988891178) (lf 121510733373595) (lf 121510733373595)) (node (lf 9150697582724241866934) (lf 909808493958610964) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1794203) (lf 1008901984982138926) (lf 1794203) (lf 1794203)) (node (lf 1564855) (lf 8265069186607118663734) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 1098986074036666436) (lf 1876131) (lf 1876131)) (node (lf 1056887) (lf 129749620490276) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3260715) (lf 13153894448) (lf 1089541)) (node (lf 100617059360903) (lf 1135002773273673774) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162635) (lf 9298140915524447191126) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726059) (lf 91268592222216) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 111056043720764) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 6715371531134182948888) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 909832138022010900) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 909804095912099852) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876933) (lf 107214061830190) (lf 120960372670546) (lf 10268876933)) (node (lf 31339772715033) (lf 1008898681950797864) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057749) (lf 778288) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283625) (lf 91262686642212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 120957017735308) (lf 927848738507571264) (lf 120957017735308) (lf 120957017735308)) (node (lf 1597507) (lf 8265105217603160948794) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 13556768842) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 11140464678) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 14093533232) (lf 13221666949)) (node (lf 57727649128487) (lf 1008908580776837178) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551661581) (lf 666607518017028104) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484331) (lf 882780299124572168) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731956875) (lf 3309923) (lf 8707773037675025088580) (lf 9731956875)) (node (lf 63225878437907) (lf 8855256894083166552088) (lf 63225878437907) (lf 63225878437907)) (node (lf 134704470319301) (lf 122607492284452) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724918087124272316500) (lf 81369229459476) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893319) (lf 123156242235488) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 8043744278822639026216) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 1044940128856637490) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 5369102372) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826977) (lf 1008919577168183374) (lf 1826977) (lf 1826977)) (node (lf 14295801989) (lf 9298167925027583557696) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 1044950575089516626) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 891803991053746214) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 11946033202) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 119856431841356) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998018190) (lf 990896930509520904) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 134149546344456) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170760) (lf 3506545) (lf 9003002007648207601732) (lf 87970662170760)) (node (lf 16443187379) (lf 8855364980474223640600) (lf 16443187379) (lf 16443187379)) (node (lf 12618104422856248573974) (lf 127556167467044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549845) (lf 1044916484390125588) (lf 16980549845) (lf 16980549845))) (node (node (lf 84122774184073) (lf 1116982327987077144) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 7822284274044454305838) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709958095008) (lf 778300) (lf 123709958095008) (lf 123709958095008)) (node (lf 114852675792889672658419772) (lf 107757508788260) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1581217) (lf 927825095786348568) (lf 1581217) (lf 1581217)) (node (lf 127008023109831) (lf 1117010363385823308) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 15839518828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3252619) (lf 93462515286058) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1098979471933243440) (lf 1335429)) (node (lf 1368103) (lf 1134999474738790440) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9150593980134220103758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803241) (lf 747672307484622856) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3277139) (lf 1062950674377605176) (lf 2885787659)) (node (lf 15906201741) (lf 1135024763506229334) (lf 15906201741) (lf 15906201741)) (node (lf 133605361361107) (lf 14966423564) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303419347177) (lf 7453313345080875483148) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46730922074131) (lf 3359103) (lf 8707854105766852788298) (lf 46730922074131)) (node (lf 135802102669479) (lf 7822257249148155150376) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 11409285162) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926621122665) (lf 1044916484390387732) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111115) (lf 1008906383028650038) (lf 14698111115) (lf 14698111115)) (node (lf 35738221944865) (lf 8265123229802647207990) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892515) (lf 1004418178912763974) (lf 1892515) (lf 1892515)) (node (lf 1007711) (lf 15570108452) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 1098986069003108400) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 927841588460765238) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 9150666042126304673878) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 882780298319101960) (lf 16846250155) (lf 16846250155))) (node (node (lf 147339658502154) (lf 3293533) (lf 127550328799292) (lf 147339658502154)) (node (lf 1071961176664260750) (lf 7600815246673852039192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 9932890132) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 945832893065330700) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235077) (lf 107214867136570) (lf 8560280157574954451026) (lf 117108257235077)) (node (lf 66524816023593) (lf 7822347321140702724136) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043788) (lf 129757338239024) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1153058410315284712) (lf 91264834125860) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 270351) (lf 1008913531800387648) (lf 270351) (lf 270351)) (node (lf 680003) (lf 1008911876090331200) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1062960575552520266) (lf 7852564517) (lf 7852564517)) (node (lf 1958111) (lf 828753596270444582) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 15570108464) (lf 4764803079)) (node (lf 31339370061861) (lf 105562780565568) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523139655) (lf 860285394489851912) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135039063399416036) (lf 9002893888271801679880) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745222795) (lf 3228009) (lf 1044942872669454404) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 864774696439644184) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510330671253) (lf 108858027065380) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320661) (lf 747678907372978196) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642899) (lf 136350381768824) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 9298122875837170237480) (lf 16711622809) (lf 16711622809)) (node (lf 778319) (lf 882806688410271800) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 134148203610148) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826971) (lf 1008923977362178134) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 963883575726948428) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 1062972121699680338) (lf 16577798375) (lf 16577798375)) (node (lf 17249050849) (lf 8707773021182350671910) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 882806686598266936) (lf 9740061028098481635332)) (node (lf 127554691580040) (lf 138548129792076) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192783) (lf 1062924286098661384) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 666609716033650700) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3309941) (lf 111063962566726) (lf 5570207763)) (node (lf 16376070322) (lf 8855446045267516456984) (lf 16376070322) (lf 16376070322)) (node (lf 999917328870719638) (lf 129757338239012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 101165002326036) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715631349897) (lf 92369916100648) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998013082) (lf 8855392014166615818286) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 909834883244310596) (lf 843877) (lf 843877)) (node (lf 139105067245789) (lf 1062957271447273508) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15100813465) (lf 1008889889079164952) (lf 15100813465) (lf 15100813465)) (node (lf 15637995657) (lf 1080987063388209228) (lf 15637995657) (lf 15637995657)) (node (lf 13282196222757368004648) (lf 1044956066809110620) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3350935) (lf 93463857561642) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 5369200688) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 95667175915566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768011) (lf 8855401042256591503444) (lf 129207314768011) (lf 129207314768011)) (node (lf 1925227) (lf 74772159692808) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3391829) (lf 120958627840056) (lf 10403029131)) (node (lf 15839084684) (lf 1135026962529484890) (lf 15839084684) (lf 15839084684)) (node (lf 120410953375891) (lf 1062972117002059788) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541484) (lf 76971183144972) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1243039678052057092) (lf 3506559) (lf 14764703824) (lf 1243039678052057092)) (node (lf 9076653869361651925158) (lf 7896071247040891846696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 105015306240048) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 8117513229723985657876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14832328845) (lf 878307492936286266) (lf 14832328845) (lf 14832328845)) (node (lf 96718788228421268288176160) (lf 9298023806540972556346) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990851) (lf 990900782491205702) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 1062977062656868388) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 990902974870536240) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1080963975791640630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140421) (lf 12818571300) (lf 51132727140421) (lf 51132727140421)) (node (lf 68726792478797) (lf 1044909887320358920) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731940491) (lf 3440993) (lf 15570108476) (lf 9731940491)) (node (lf 62125695688745) (lf 8264898033328603856920) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995510293) (lf 1062954525352886292) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 1098955282677628940) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 13087408204) (lf 134155183489116) (lf 14295408773)) (node (lf 12416639145) (lf 9150512894450206359592) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766869) (lf 882810542271004722) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315186360) (lf 882798990016725028) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 516123) (lf 1135014321366990912) (lf 516123) (lf 516123)) (node (lf 1728707) (lf 8855365002464456196160) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1564752) (lf 15638241477) (lf 15638241477)) (node (lf 8658067577) (lf 11140562982) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 1098999263142838320) (lf 10134560903)) (node (lf 57728185999397) (lf 981890281547448384) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 909832137216704520) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 1044909887320621064) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3244397) (lf 8117513256112264724548) (lf 13892968591)) (node (lf 12550824083) (lf 9150449835259330035736) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 115461539381284) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662549) (lf 765693305882492948) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026202252887867526) (lf 878294296514854936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9150449853405433495704) (lf 9150593959243499175976) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1827023) (lf 12348809272) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 882806686598234148) (lf 2072701) (lf 2072701))) (node (node (lf 1826959) (lf 1117024659922944112) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 1117005965339246668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 14764728412) (lf 16040911015) (lf 16040911015)) (node (lf 17249018049) (lf 1098969576328790054) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10268778631) (lf 3359055) (lf 882806687403638840) (lf 10268778631)) (node (lf 1400875) (lf 1080977169931173966) (lf 1400875) (lf 1400875)) (node (lf 1513271052884099148) (lf 105012755988492) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129856716849) (lf 909804095509135372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570453523) (lf 3424633) (lf 8707854103567829532742) (lf 5570453523)) (node (lf 1499191) (lf 7895990182247599030312) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1004418176765280294) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 7453367392674450538516) (lf 16712130791) (lf 16712130791))) (node (node (lf 828746454143238280) (lf 1008898686447255592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 173731159212093) (lf 9298167915131978907694) (lf 173731159212093) (lf 173731159212093)) (node (lf 942183) (lf 13154115652) (lf 942183) (lf 942183)) (node (lf 141304224653533) (lf 13556596772) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 303139) (lf 783718703803252776) (lf 303139) (lf 303139)) (node (lf 127556637982856) (lf 1135039055815114828) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145191) (lf 1062977062656868447) (lf 16175145191) (lf 16175145191)) (node (lf 3293449) (lf 134151828045866) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p37031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc422480b486c31fac84085c31ec6428c41283610fd642042e190a3236e429441a86a92132160c2c08095004616942c6858b079a12ac84884ff085e1a0420a916d0c891fae3f5909f06c2472c1e0906710d91fae8db90a5106a160c2c08361004616943f5908d014646fc74d90910886419c1e190a310ca1a043f788df0c891fae8e18361236e429441a86a92132160c2c08095004616942c6858b2372218443487eb0fea21dc410841509fe12ac2668ef7008247447b1486da36e17a42e3483586c220d485185c32102469c8e5886d213d472e2268433239521b62d28835214621b47b19011230e20843fa88690b8642041d88361004646dc85291cf211a46fc1e451cf906a428c8d385c32102470e2159090a37f16342c584af096e470a8d3c83520ce428a8c3c25b22ad419e2d291b7214a170c84091b910d21fd44108f6303fe21b48ea48359ec618ec8db85e90b4a07fc2e38825076a18841fa9091211210bc34085cd0c8a161446e8907119120961b0908d01463a6c0568ff50c4607fc2d291bf103a1fbc80888df0d061914224909086c33d8c8e78f6306c23bdc01f81ff0b4a084c40e87ef11be206c3f688d5234e42042e190a3236e42942d2907b20221d9c341918686c320942c7858d236e42947b191a72102012401680f30b86428c0ff85a50b12041483386ab23c6083c40c881b0fd61fb441e883505ae0d848f28ff5052a0a948088683058d47967b181ff236e4294412858f0b1a469c8408049005a041483386ab0b4a170c85191e3041e20643f58107213223241db86230b0a17341fa9088841f07fc10751e3a39e3d8a8dec1ff2379475e3108644a34f478c8db90a50b1a16248eb88190fd622448f28045008e3a6c77b8437089a130c846909f234e109a8f2d1d710421fd44348f6300860ec441291b7214a16942c7858d005a479477b84c30791479e21b908ca3cb20843fa8869076246dc85285a5020e426425b83c8a3af475c7b151e39ec6010c1d881ff236e42942d291e3008e3bdc8f291b2a3c73d8c02181ff104a46dc85285a50b1e163401691e323cb21a43fa882123a9478e1d891b307963bdc25b8107213147863118644a3a707ac0be480990ce1fc4404811e90db170c7b180432101209641280611f7208042d28f630492010c84085c32146474c1074825904a21b47b151df878e19248eec86523b723ec46f486d80c23ee410085a50492084a412cf6300a6018c84488190fd620940308fb904021734124821f10da3fd4153901090db018c84485cd10321fac02988210fea21a443683b30b4a474c85185c3052e420474d83df078e115421b86a32119474e0308fb9049216948e951d98ece1b428e9c81b0fda235403190890b9a46ec2fa51b78b82428c8e991b71ec6171484091d7808616948e851d5a39e084a8e9cf630b8a420402183b10b82428c2d291cd078e3d8c2e290810086169443487f5104247468ab91cf84b640428e6c435089e472e84680a31d3546de41087f510d23d8c2e2908100860ec42d291cb1dee0f1c225844f236d472e41087f510d23d8c2e2908100860ec42d291cb211a10d41e351cb8b8a42042c68589239a472c21351cd9ec617148408043076216941e451cb897212fc84f8509213147263f888f50da1471e386815d064147160ff8214a387426428484aaa38321dc4838860a37f3d8c8dec03b042946ee3419010842300f410185b9042146e61d891b31dee0f0c1e384bd007a46de84f81a71d3546d60b9816f03c146ce2da804109860f2a8d8c59f0b160f4a8d7c6970d2a1eea8d6c4bb01ee047a8d5c5b7042946a6386815d09f1469e27f8509213246961db86a901ee12328d1c11f2343207c8cfc8e710114676394872f0f75466e0a386f702d61c948ccc813118a240a8cbc1cb03920ae43d98322a32b19a415c5193870e051437c830f0e4a4646423891911f9463e3a78518a31715642ba46a3877a462a325c5db04da0c54034823c8c8f192c2bc86468d3b1a743d286a2a31b188421c8648a31718e40568424a313168c33a86b30f75461e32191858afa17d2080c103020207828bbd1771049460e339846c9ceb0e4433982b8856f0e4415b478d8336068406081e1020239d23c5c78b0f421e3273ac207005a066c0d08e74a30305441a08178a2ff157c2364875917221d28bec90710ed45ee3f5886ca2f3001c00085cf043d45de48388d2a2d70ee48b5482b920e20aa8bac86f10f145ce00380030c460a1244bc7f1112d45c62e683dea2df1fb446a48418fe22102437c7ed10dd45b643b890711b945ae2e284db07a50ace1c882b2907f241c412482d907e23ec416516982ae056c016516782b2055401651658ab60354068802d0932146428b86350849458e0a7814d00590eae1c583aaa2c31d3c0c78518873f01b411e408387060e7a03cc079010600b28afc7a90f4a0a2c15b50a98d0e1a14854515d839207440d7515b8316063c21351598396074c0d7509d897a12c484e515783fe08428aac7a90f4206341ba5151927645444aa51538582286a862d0c50d0a1a0481250c5a04e1a1c8625151858224ba8a7c0651ceb01a40f04e0b858228b2703c04d07a538167038e05006200d473a4e059c0e382c01d8e049c0f00cc01c803f1c0d45368a68ec5089a44f28a6c44f08963b028a5c1e90739) (ReplayFast.packedGroup 6 0x484e08f92130791229e46288a690932404424528980ca0782943c6690d354a160c681a8a5071b3c76ec3c910d223da76cced91db94a060f783aaa4ff07d41d5527d831e153293dc80b11ed49e60329271047549de2e183d2a4eb01840368400a4e701b42f283f0a4e3036c06b802c87930ec41e4526f8b2a008411d526d871e1c0c0a88320a4d715443e885668ae315142b851b988f246e2934d269097612dc78252699e3a130c86e52678e9e150c3c344a9877e12a27e2cfc709863b6a76cd2671db2130c7e25267897612dc76a52658722034c8ca526382a63f3286fc4bb21bd49863a883728ad715442b5525f8cca198c2d1525d871e054418e525b8aa21f242b3871d24b322fc47fc90111fd2b26564925915660cb4557525986720ccc5854ac986760cc419b8ac8a4af031c0d852558bb61872929c0612273011c04950ef9e5643bc25c913895bf0ec4020811d24260f22254c6c109512b4656f8ad0a0a7062c06081a89fc71f5432987849f9b157438483e909f53b7676e8fe309723f32779d0371de612e482944a9822212a2928c3bd0c72168a927c55903ee1f5c2b84375871a0dd25c4c1c703a205e258ac4ab094a055c27d4adf95be0cd41958b1495bf2c941978b8895a32b44561832915bd493691c81eb03a206b2925c1070955492600c80210125491e91d923ea48b007404952439f2612c47b85241832a0dda91fc061047948f62ad855d094948ee2f185df0f750b5610282d4a47307ac0bc5237872a299291ac3bf020e12a2919c75106e90ea63ec83a8a4630efc25447ff91721ffa917c2070bb608e21bbc38d06ed48b61c6875106ed48ae0c681aea45307b406380ec85730e4415c5227871607bc1d252238b5617da764c2b51d6719c433685a2878b0ec41e245758fc215d2754ceb324463aa421a8ec8a4473acc91184331d5948962d583c8a44710e4759ceb51d66112c7514bf78f561e8439f4bf397e62ffc2928bf6a443054c27c521f871a1acc35b8378a1db10ec21b90eca43b071c0e8817aa437080c04d8286a43316c41e54869917221a290bc1c703a2060290ac0f7007e12ec8d591a10239202e45c880aa42721ac406c851101948462c885930eb90e7e2f2839e88db156406a846ca41f0e2c3f281fd075148363ec878891d3243448788e8a417034c07652098fb20eaa903c7c5073948160fc83aa8f1b03043c680650059480e1d884410b620f1a900c5af006a47128ffc82b103147f63a687d30f7547ee1dd855f0aba0fc28fac7e523e947e639687350f7520f604d828481e3241c41e40eb81e2072c07551f7857e0b0c50e51f58ab207f42ba51f381aa03a287ad1f30b6e16cc87a51f39eee16bc7bc51f184b2093479951ef9e96091c7d451eda3da43642da912ca3db16bc2d890da8307168c36a865682ff05fc0e48182a3d70444256430d870e0c328f4c41510c521de1c18876a3cb00dc1e351e38776019c06f83f0a3ab0c441cf51d1a1a6112c88f51cf805a459c1738320a39b434c2278eb8a397028c21151bf831e062c21151bb8aba45a4016818903c146e623b8a68a36f214c418c91910611d363a6874b0b4508ee103823a9d7b028c212439f840e0e7a757d04b086a40ea752ceaf21b23a948644eaf9d5e10dc21a8ebc9d5f44242278eae875b0e2c1d651a78b7a1ccc30e4ea5887a10d475251838cbe0afc348516d8abe037c8c150678146109a4e6c3bb057211b403683f09393150c3c548df8aa207a443b856911ab216c461c8c5118521de0f483a0904b012c080802c8ff70e343ac86630f751fde2ac85470ae106ce2ad838d0eb61eea0d8c1b1038e06ca3fac4c301ea047a109c5ad04251fc62e9805b07c11fbe12387eda2ae1fae03a87839036105648487fa86c319a434f40318b4a00c485085bf1ec642040ff8043042a41ec41087f510d2207c3f888f5103a1fbc46f8031214216fc84083b11ec6010c2de90a50b76428c2d2876706c20f2c32484150c4242321b0c031214216f485285bf210216ec85185a50b1a162421a91cd0896423484f8415084e476428486a9213100c61b08e491ec609843c18031211a16943f585c3214618848ab881d0fde237c3f691bb0c851fb63f585c3214646dc852876720f51fae1b08e491ec609840ff87830b4a084c1b08e49210246dc3c18031211a0ed485285a510421fd443483c7079210dc21984c31d36427c0d38ef68e8307fc40c82128e7b1d043d1873c8f0700d47b14031806246dc852858d0b121fac1d883b7210242642e190a3084e1424288909f21221d942228681139a27243ea87828fd700c41b08e490b4a16342c488252102170c7b190a304c210943f58e9b009a455c41187f711364244340858d0b1200c421384ff236e42942d2858f103620743f687ef11aa237c2fa85fb0afa15fc2e685cf21123ee4036802d01e61914222909f0a12426424686c90c851fae22a826122ae206c3f68889212211243f5486da3b6207241ac8a11232203a412c361078217a420247eb8d0211fa20ac4c3097a12dc77b909f2132041c8df403186c239248db90a50b4a008c0518e9b0062105484083b10fd646e41e491cb237e427a3f5c3611c92028c74d80310b4a21a43fa88211ec6160e1309156882b0d8472480a31d3600c404a85a50b863d8c851826122ae20743f788012122)) (q (ReplayFast.packedGroup 6 0xeac0e381cb261d4ce645088bb0ad54cde3f19204a5831f5c960522d851248b2061c0c323754cd60c4818b00594cce0a984faa66307e4904488191562202997c18d24594cb60c4812b03594cae2b5928d02d94ca63d187ab0f114c9e38287baa64b1024991c66108b94c863aa83750d771aec3dd531f83de4c763f183aaa63717dc98cd16f10354c5e42d88c30ad54c5631b8294a6271d641bb418183d60602972c28925ca074c916531185121e843d2837703a64b92987d2e50f5a0dda986c7e10ae54c2e3f186a0a6131dcc983c8f510a94c16097812300594c0e099817ea60315ac946816aa5ff01c410b8276a5fb208c43552fb8e92102428352af873a4abc0b552f9a2ce0c8a97bc08f01d54bd63ad851ca5e71864350435983ea0d641d652f18ca2168a062c0c5017e00b2977d16706394bb637d92eb829613ba974c15106414b9e06992e585120ada971c1870a0d4b860699228a5bf072c0ec817aa5bb054419152db87ca168a96cc0610475491e9238568a5af176c11d52d583e2462a969c18f0a354b460e980e8a59f1d1428352cd90a2244a965c1eb026606aa964c1990eb6146a963c3e308d51e461f1846f0d271ecc27d468d8d261e4434652c58f9e020a961c0d3056d4b062a4856ca57f1f4404152bd91aa15a295dc15102f94ae64758690a56f110474452b58e9e146a478c85d11e14ace0fd918aa5634aac2b552af9026216a956c65d0d214aae46188eea553034c14492a78cd20ada952c673056d3bce9348ef2a547225c43352a18e8a1412941c4371edd49e60ec8180a48f1dcc912c8f5117948664348814a42b233445d520780ba017c0f051f18b7618728f7c1c511a1479600d8092a3bf16d4941458591ce16128e7c5bb24a946ae3338698a32f0f8c27d51938cd20ad23c6c04b0f1927361c889cca30f16d43a05165819e459258ac3bf162945c61c791ce830717040c1514b8762477a764c3911d9143b610392468fdf00d43f74ad1840e49e2564d26921d124868f891ee8acf1f242b348df8706237a48fc333232515c62ac8570923b10f4876491b806e48921e9c3bd07a524665648ad0921f0e0c903490d83fe4852484c3b12431241e1d891e4907b189c41e49018fc61a7a47dc1cd232d23b61d99170918b00fc8d548b98b6e4712109c1ff04251fd602087f4916316b48c342d1840a0b42106c1ff04190e861c183a085570e24155428384060a0a143c203050d0a161018284882f0ed420b45698aa215a21edc3b307b50f861d983e0861f0e1c18742218402088210ec2010439087e100821e88270ed4209430b870e0c2a156c38905590a06101828085af081416b42d3840a0b4a42fc38322950e761c1839c87370e0c1cd43c787620f1a1e1c3b107850f2e1d883ca89170edc24543dd87660f721efc3b307bd12261db8488891f0edc24745078aa6141a22ec55708b9217642f885c909b217c42641c5918a0712442c8c51109214646288b090272314409483b90a220ea411c851104520164288804908b2144422400f9172003a45bc8b9116d223645c888c900722e4401489991722262475c8ed11d5220e4768882914b240445248f5921e2432455c90f1155227e487889e919b246446647f392321fca454c9191151228648c88a090ff246443f48479232211a473c8e711e922d647388b4909f239c42748b391f622ca445c8fb111521ee47d887a906f23ec41b480191f62002444c9091111232648388c88fd3241c3f44891920e22423cfc91d0f3d245e490879e91a3247c3cf48cf92361e7a466c9170f3d161646685849197232c2c248c99192161240bc8d10b0920564678584838b205c0e247f3902a0712007c7f3001d1fa63f4800e842b07fc2d78214a53f013c26b92948a0b154c28244ed8aaa13b2277c55509dd116e2ab845a88bf155c22f4411876a1042207c3b5081d12361db848ca53b15442b345638aa2158a2b2c5510ac949de1dc9276a4d707a49355261871a49828c7c55b231d15d62ac857487530e2c1d4523f840e48fa703c3b91c0d48862ae9220a4a308249285233871a48ca925c3bf249547562f291d4a5371f4443b521b8c4e486a905c1f9241546fe1de91bea3970ef48e551eb8d8247aa833c3bd20cd46ce1d891b2a53316cc8de47f783e21fda75ec3bd1d791fc61d987f0a36301348d85195872246528b0c54322c10ad61c882b485770e4415d44718abe11c294bc3bd1c0d14562ad8514a52b0ee41e94429877a10a2211c3bd084510861de842088d7157c23544698abe11a2237c55f08dd0c7e1c7831e86470e3c1914325871e0c92252c3bf09490de61c6837886e70e341b94371871a0dc211ec207047908e61038238847f081c11f44ad877e12b2253c3bf094d08de103823689fb157427e44fb8aba13ea27cc55d09f10c761c7831c86430e3c190515f81ae457a175c20b05d50a56104829487e30eec1f84425877a1092213c3bd084d12ae1df84aa89eb157427a44f78aba13da1d3c38b074d0e961c583a48a3b156c28e45198ab6146228bc55b0a2d146e2ad851aa2b70ef48ad456f8ab215ba2b6c5590ad915ce2ac8572a4e70eec939526d869649b291ec3bf24794a4e0f79208a35315748d451c7871e471a325c2070c9545ae027916aa52319a4350528f82ce4a3645f881192022042945c0410791) (q (ReplayFast.packedGroup 6 0x90411f8061071a162400d82950b1600741758c7300a637946cc838d07220a5468a8ce5006a37c410185cd076651d4109881928f345ec46488ed0c4e188c22a84251b6d51d63558d4a98e731e463a8c5d18e6314462a8c570c460ecc2e681ff0d56232440c820ea8d74c642fa54658c46232263ec5f711b6208c6484bf3a8ca31f45f98d009b7f189c2094bf38f721ea40e68c69283601241fc826b1a5a4a546f28091231636fc35094750dde1a1c26a946b17e63772a32cc7d28ca3402a3bc011252951d63d487b50e6e0e3c1c58d5d28c651ce57493f7a7ee2e2aa38c823042551be00a9294a8cb0734038946903ba0e3c1c8838b080648bc30c80ef1a5a517652b8a1f058229ca9fbc32b06662eea98dc59305d531f663e8d009a8b225c4394d118b5a4c6c1094c99a8d23662648c035042531f663e8dbe990f279c19689ea823b03d408e4c839132208263ed469071a1ee40ee838f072211bc9fb92950022004c00a802f009e01240268237047e09042c885930c0e0a5421282eb18fa10c46578d911a22317c66c8d450766080c04b805701ea516ca034c7d993231f46478c871922312c63f8c830766081407a80570136084ca2dc00f10414fdea34838d071e0e44a2e945b27ee517ca359465245e176c136823f00360074212859905d60be2a35c7b103aa133c26a8518a7ef4fdca358ddca8db11cc53f546b885a36b2a34c38f0722519e2f2806d047d4fdea2d945d03b60e3c3da839109aa132427c927328ca48bc1fc85db04da08fc0298df118d232d46ae8ce502ca4fdaa32c7a9039a462ca2e87b50e6e100ca0d808f04d64eaca31cd5d1be21c646f2545ba8ba1ec40ea929f09a21464a2f945b1bb9518630a8736a8b7111c216946128b63242a30c445085a36daa2fc38f072210842118591003608faa2ec7b903ba0e3c1c8846f07ca0f9c11f545b885a07543d885191b5a51663169066a8af16cc8e2886d231951562df929ea8a74cf48e254518b9a0f6aa27c50920cd51362e688c8a88f1714a23544b9096204c0b346cd903e239c36654498d6a1bcaa23c4d51c0d51161c6838f2887044436082eaa88318b432b543f8b7e381aa1ec20d2877200405a543980060014143882d05ad50de3af865697a32f441998b86a86b169ca19c6830c8950c604b80b89003200440e542fa2fe0fc2a16c5c32841047608e91a1042550ae02b83e0a85300fc08e91a122ad509e2e69222a84b1ea43da873a8d9f4714367942391ce207aa10c0492529507e35a924aa83b1ea43da8736a8370e3c1c8941980c208daa0bc3850e8e2332a0ac84710a5504e97e9156a823082410382b4a81f128427e540d8fb6185c34d46bb8d7e1aeaa05c7470ee55026016927126e1501e01f820ca80b0adc15c828d044e168aa01d29d24b21c9a991c0cd26454b6e8bf846f08324b6aa00c15302f54ffe3e48720a7fb1e8c3d9869aa7f71bdc0a384eea7f307d41d253f7806a09742db93f580ee1e0c8ab53f383321d6c28c53878f864e1a9f8c7dd0e75034606780d100594fbe3ee856ca7db1c2c19253eb8a4610242399104a7d31bec0a5830ea7cf051c37b84eca7cb1e8c9e653e385961b1417d479f8d1223ac3cf4e71a0c239c412c8f9ea7c307e41d253df84ba3d4a9eec5b907914f6e1a893d98fbe0eb29ebd3d727b23d9c12c9014a7b3099c1308f46a7af38cc725825b1c354f5645f88c111fe23ac39287990d114f4e063920aa7a315ac8a6884d118d4f3e19e83a4a79b459c01682db06414f2e15c87a507554f2616f8374a78f45a427d48258142082441253bb86664eea9e2d16909f1453619981451d531be4187491d9d5224748a690caa55b17bc95653c3870a1d1c32e88cca783057427e53bf83ce05aa9dec6f70e414eee0a293aea77306240d4410b821e042c0f053b7828e4eba9dad1131d8a10dc87353b3892213d29d8c13d03514ebe3e4930183ce4c029d6c1f10a8e15ba9d5caa308e62a029d4c38d031a07829a2c0dd0cce4d129d3c18d06ed4e96099817a875307bc1a683a8a74719cc06f846ea6fb0fd41f98276a36f052c9be42aba36e0aaa95fc1e9257d4b8e3a492e2a743186434e539f95462a9c23c8a74a73b15240f8922aa45b0634916413781b608bc15c4127824e04dc016539b892213e29ccc05504414e063399380a72f0acc9cac1d906494e4e3f28572a72305ac409884aa71f1eac383870d246a14629c6c88311814e2e29781e7270d4e260ae84faa70f4a749128770a48f1f0c9235385a4e20ae29c1c3bf077a145a9c0c0df05714dfe0c681aca6fb1bec186537b832607829bcc7a10f4a4dde28d937583a645fa9b9c345075a4da63d187a526d14dc614582b6a6df054c8cb536d83a6146a9b5c223056a0acc3d99366a6d3088c15c936783b20c8a9b1c49123514a9606f92a4900b20144355159a2de218a074c1b122b206bc9b180e8a6cb1ec43c4530d83e24c329b1c04700f64cd29b0c1f10ae94d7e0269276a6bb1d641488376a6430e34990535b808e481c0165359a1863bf426190aca6af05d40239355a40e024a9a9c1d301dd4d46408885707414d3e0fd8574a69b194c34f534b87ce11aa9a4c18f0a7a06ba9a3c19906e93abe757902ca68b0f9c237534387c60fea9a0c8ab11794cfe2c49066a67b4bf41e4533b8396462a987d3110512) (ReplayFast.packedGroup 6 0xec40ff838d071e0e441208261046e08e4a0d863d2912006c2c88c57052a1aac62a91c5103245ec464862711d9313617e8d5105ed003e6808bf319ca081400784af189a31e6021945298df21ac41191c4989b2fcc6808d8f0b821bbc1f0824104c2506c62d43e19a0251a45f98d710b9a0e3c1c8820f1042206c3ff916f0bea19dc32b8591047e014c0308c5b006a01d2007cd0117e6339410283e1001e236c206c823041d0f861c783910716090412f82610472506c31e8c5918f2161c2c98c5b18ae0bcc1af86f3189a05843c080f518de12fc56f400f801e05220e0c5c10de6166432b414997e635f2007cd0117e6339410294690086455c410881f10d2213c1e483c7001e369c31f8d0f029232b41788ca11a8235a46cf83630a660df20a4c5c1097212fc6ca8d9f0d6a3212007cd0117e63394021820522ae208443483c7079220648bd83b103fe0e3c1c885cd119617d433b8d33022a12e425f8c99064e0b34007805300ae08fc63c8c6f0b0e16443c08656801f1f1c1ef83e10cba11d437b93bd1206229c44284ed0382052422e840d001d326633b8d0117e608141c783911932161c2c8865705fa0bd43c094451b9534ce6808bf3040a33940219157104221a41e383c90ffe20648bd8d1f196a34cc16682f318f134ce699838f0722018411f85931aa20bdc65094691a7e37726a8c38d071e353e08282ea9a7f12c40ed87b509f648d46e24d3398f23284637843304fa23b268fc05700e933ce8cc816699ab1da43684cc38c5a3af2650c5c1071e0e4417987810de6164c64cc239047e018413e4c8f8b8232163c086f29197010c465915698eb015c03b4c4b872a0dfa31fc29728f6323c21b8d90890f1ad408384d324610b36135941a840b0b34a3482051ae236146698d890b9a18fc62d8261006a121c8ab463fa8d235c42e6941b04d609046918d550d061c641edc20f263217ca102c2cd0c7e32646f283db19e6010c1028c75283609ac1208d6322ae1c64465c81b22de509a102c0430b9a1aac10283b100ae0984a3e947122f623241e483c707be12f425b8455081637e46e98db70a12517a1edcde519ca1aac1c6838f07220f6c1208261046e08e4a0d88cb00361644311829518a918fe166863f19de353c02194450c7a373c1208c848c7f0ec4a348c4b19aa35046d181ff0086511431e8d9504821aa425b91571032208440f886911ce246c48486d1291218fc4644c4b9a3e511431e8241189633cc6e98043190b12dc62fd33d22ad312e31e8241288a17341d8838d071e0e441ed8cdf0d5212dc625823f0b22164c1758023020a0a546508cc30082080c31192190791312e1d8838d071e0e44029801b003a01841758c510b32246c14a88611986080c6cc463d871a0e3c1c882370472007498d43db808607fc2e683b122ae461c410881b10d245bc1e483c7284e17d4363863d11910b36a34838d071e0e441668c851a3e0f6c00e806105d6164c35b82391b1e369c63c8cf9048200dc69943db9a3e0e3c1c88237047e09042e483db19a636241078487903645bc2fa86831a450f6e1c6838f072208fc2c982eb020a08dc120944528d2312c1ed8cd51b2a121c6564c4b99e6374c65f84878086084c25c933c87b70e341c78391047e164c1758105004617242c88237048251141ed8cdf194212e402083c910c645bc2fa8683198d0f6e1d881ff0086084c40c8821103651fc8bd886922de521c1e483c70bea317c31e84251896232422a848707b5347ea34838f072234fc6a08ccd1aa2010c70082370482084c12085cd103645bc2fa86831a3d3806021806118ae0984699d47f22ad341e14a829a990b36146778e011a9e010ca2282f11b9e32ec25c9452859b0b346f242cf81420a52166c2cd059e35f46f580432912521c62f947b190a188c62a941b1a0e1a0c1208d25a8d64712642d48718be232c35286af1909317e021948918be506c1208d24990b010c1c783911896090411b8239283623b400d859118c645ec21388610a120f1c2258c6e9897010c1c78391190a318c8ab882110d20f1c1e4844b089e12bc6379485189532160219489071e0e44030823f0b22455c410881b10d245bc2fa86831a560f1c225844f1a66513c64248cba90e010c1d89489040a232c40b886f104623b4120821291db51a41c78391046e08e4a0d80530036164462e8c5f084a11544765489a8d20e3c1c885c90b9a08fc0308c5ca90f10d4a40c04323af471466cc82110d20f1a167c2cd28d20e3c1c88cd318a2335467c8cf3283601842e68241198e08fc34185930bea234c46b91db059e336421a91d6859f0ec4102947b1986188c46482cf0c890b361029469071a0e3c1c894810482098411b823919a6335467c8cf300a6006c2c885930b920ec401b82951986188c1668cd9084a1154476917b10de21844658907059f1abca438cde859b188c1d88205071a0e3c21a809b078e218446487e9059e0b345c05481993252046725487871e0e44225844f19d631fc26594858a12028c2558427003a520e2c8823ea8ff00dca3f5471806a51c2a40c035042651fe02b87eaa8fb00d440c8212a8f70e341c894798c7202b414a4d25a2ae206c692916f28eb1a0c2fa5471a8e221aa6ccc5cd076651e2639c42f0c892fce680946917e616942df85c50b860e441c785870472)))) (q (q (ReplayFast.packedGroup 6 0x16c2e983de9b231aa46c891ac9c03496439247f5901a1fd26fcc7af0f4e15642ad87850a993766253923d1ba7162ca374dcf899e35a26bac5590ab635d26e5c7810ab2156c26c854c9b6f170c94f43cb886e0f2a6d3c5590ab615326d1c55b0abe02b431c842895df156c2af84230842004c2c4929495cf11cc23b8ae695c72b8c23c8aee9b3f23fc3924d998aba156c6b24d958086504c1e54d91a4f61b426c7c13d03593626190832305ba21de11585a285571f4443b80cd0cc20aaa6c2c5590aba157c5488a6d08e629ea42cc3a1257221626bac7810a9935c62ae855b1acd35a635a923c9acf041c2534d65877e47aa6b1c55b0abe350631684209a7f1d6c0cc837698ab18842d88c549a7714c4390925925390d760fa835d075934e610382749a67154429786c90ace49643904d2b8fb61cfa691d1590be9347e0e392d09a1f016c10f4d0d8cee50da680c5db195d201e08f848d1122201a67cc50117c933be8d191c499d718b42124cdf83fe231266cc5910475334e31c842699a34c648ab4ccd90464a62663c4490d02191265fc2671ead32ee0c7851c992309846484c738c421a046394ca5813218846524c51987e314447b4caf862208f2656c5cf2731329e2e685f6994b10f42094ca18f561e8c64cc6ed0f09322e38693c0990b0fc4031840498df00ec01a8e08832b0a3c0ca8370908303fc16b8c6f23890036420857b041e206441580f10019210616994391082207c106482f807e0d8c07a8287105e20ac420881905ae15ec8e24827843e0b1c41b882685a31424925400d85a60b442c0800d050d0a066728d7d050216e402184af28a531fe16a8c6f81e22062622c02305292fce63783ca923716e463c42838b72010c8e242819ada324c67283811afa0bd417d8d4b008616e48e2881d23b62064078882b17e60a04652947b123631146578cbf0c3e16242cc8ca7086a1924a19875f19761ccc379428186c631fc14182810b02003416b4c7f98fe003a5f9c0430b72471440c80f11056003c07a8bf306c60b5c2c08283054e34b25f9c0430b72471440e91db1a2a51ec48d8c450c3e16242cc8deb190a1d7c37987331a5a36b45f98de4990b192421a8dac98ff0a9c6534c7d8f961c84631c3a118bf217448248e191ce2382422c2d7108a205a62ec63b0535316e2c485990de50e061c08ce498b320fc10f4381870216e46be4c55879647743224381870232d462c8d7d288a315425c8dc498ab003c0218c548cb703cc32d4c599afa0e0462c8cb51aba511417780431be2371462b915698b3003c1218ca7001e090c62c8d3905de348262cc00f0486010ca2291c51a56315e4108c51901646b261fc4bb0d5247621c0c00f05e235442cc858b05da0e046458d55048a083c40c881d105620dc6918c451a1a359c00782010f520a9c1ca829b107a31446ba867728b2499c32b438185da0bc4a2282cb187e0e04021933d11710e06021800f070231561228c5e98a30a9c1624c45871a0e441674c3f9be212dc6e24bf3886a50ca48dc38d072218bc167491780460baa476c20f10db21b432248cb8d0e17d2426c5cd0be91c5e8ba84128be71daca2b43819aca0bc469d4305871a0e44166420599b2455a007cd01071e0e445f9800f245e09bc0a482050be635f41828043006e3142182c38f072248bc1378717198e33e41788ccd19a20e54182838f072248bc13785db047e33446288053048201d43fe884f018e0e023cfc6b50b450e061c58a57034e04f41bf8ceb0a66296a182ccc7072a30fc2f4838d03ba0e040e6838f07220e2c0738c7f146628745228a57060a186430d8367089e110c91b8a630f8e197c3cf47178b720e3c1c8922f0482455c41087ff0e2e0e3c1c8922f04de31a238bc38f0722176c11f8053245e090403a46c78b320a522f9c1490be635f232dc0f70cb517ce1c78391245e09bc2ed823f00a609046728cb50be60594634465b871a0e3ca2282eb0d6e37622f9c0430b72455c41087ff00ee31a2102cd7d071e0e442ed823f00a648bc120826d04de08142da85f318a218fe01b83c923d201d22f9c5b507c3010c62f42058b6a1b1425b82050086455c41087ff00ea321463142cd85460a643178294840b321466f4149871e0e44917826d1ab903e64158286801f2fcc00780f90b5a16ac66940f99b0a16e4677400f9bca34045f98ce5040a1ea43da800f0e22052439c85c10dc60b341f082cd071e0e4402191571196206c8b785f300e203e42e4827d047117cea34838f0722522462e85f300c219dc11f86258b22195a166c24104be0984a0d8c58829334045f981490e220e3c1c882cd06aa08e42e4862501f2098463440f9808603e2312c3911a020e3c1aa82390b0e0b345f98d8f18b61b8c13083e082931c443d4838f0f6a0e443628739059a0d5411c85c90292316c1308c7c8293010c47680f9a2ae206c8b79222801f34045f98ce503fe081400781490762010c47691571032208440d80f10ffe21a48b78c55120e246c26184b718ae326491185f50e261c5c36388c90cb6347c1938d0128d20e04622863f195a343c17686251a8235a448b8363109a0b5c16980f9061d32661c783910b9208fc029807498af1b14a348c570b9a3654642d44505ed315e362946324453156362838f072231a403082cd047e164c62648ed8086) (q (ReplayFast.packedGroup 6 0x46643905391828a4e42a76c15d064553ae1a6920ea9d3010c8ab4c5998b220628b9c6ed0b8d191631191730c8908160218204a2e72374472882b104645cc8ab4d0f8ba6343a187c847061d326601d80b71002455a0b6c7ad0f4a32620b4c16d036a05a2a73d27323c60acaa72c26504963cea957c7cb255d538e5098a0908ee2842854d0a9212e1a0c84a54df967a537c5ae54e180d208f27cecac116460cac5894bbf97722f2c2398bbe817702ec7c28f7708663e72a6fc47316615376036823aa9b7385c1278e22a99301a4a6454d99c42093479c54bb81ae52ea9ccc5cf273245de8bb85f4a82b1f2c0f29414a9af29fc550847314e5534e37c8d329e2f534c78b54d5a2421a0c89154d38d0e1a147964f179e321a0c78b4d9f873a367c42b54d18f4a1ecc39f54cf9f2e093c79c54cd80c2017c19254cb8f92079c2b5487588e652f2414c14526011fc641488750fe1532618a823ca98f21249f454c583ee462aa0ad14d282a0e72a61c145284d4abe0f292aea9833e5c3418f98a97f01c40b554bd83ca52daa5dc0a105654a3e947856aa973076407348d5a4d6235442f54b78fa24c5c42f5215a53a1d2490a4f818f4a1ecc39b4f738df21c9205dc0bb1ee610e47b640bb886a112c7c040b78176000c05b54b585da06a28f4c03700ea47a448354b3831a0dd2a58c0d3056552be46088eb0d1152b61588674a95711042248e7ca9533dbc2278e80a94f07b40d454358afa50d2a52c5cf0bea234c46c883f10d245e41e354a39a460f1aa50c6212295527e2c58587062232bc00e82eaa8130624089478d840e1e324e6d1e3139945960e991649b2312ec6c848ed8b6623b2420c6af10815016a089408a6573acca02523d83ce4caa58ad23d162945c62cf9170a29716c48a554898e0a522210ec24f043933be01d8cee9a671efc6994cc78b4e331a62ac43518a9047601f811ca7171f0c9c550eda83643b2a2bc5d528ad2fce2dc8bf2a93b00fc8ab528b8b564a2a639c5a718e54c960669324a5f7061c97d45678aa2159aa4dc7c9123d52562dc9494a8770564a1d4cad84aa32b2a4cc66708dd31be0218c6ea81f1c14a07534983e24d2242fc7d110bd507e269941ea92f1f6493f51618ab64582a4ac043078d524e0e381d301d952462e685cf1f9d523e2dc84bf17e5329625d8ca4a91b4f5ca45c25704ca388aa44c5a10b3e45a401683eb09f5521e290926a81d307b407448458b56010c42253898e1a4e22a42c5d50bae1eeaa37c54128dd0c3637c830ca8ff14f4986547d8142027415b54718ad24e3422f546f89225192280d111227614048985465831e1462a31c1f10add4e960f593a4a8bf1ecc3d686c324bd515e31485bb0b45514e03381e0a87708a419153df84c609a49ef543986860d5411c543781ea31ea10fc5cf043d50ce2af80d503c1509e0f28166a84722cc44a53938aa21554619537b8c7202b42a18426a67319ac2d152238f5a45fa46fc7d111bd07f60fe9392a3ff1adc3794bf380862fca6fec7d30e6d37e62ad937a86bb1f7c1ae4ddb8dd21cf26ecc35702f92be6196832b15f1374e3e493bc97bb10bc22b8bdc9b9f15742ad8de10992376268ecdd3094d329601f8d90918b36f46d18d1c87971f240f3933927cd06ae0e781d70bd232944628c97079604548ac81aa918b32946e78dc9288e37848c38db10a0249ec2ad855f1b86115c4624dcda39636c2214c61f0c4210a46d84d698d6a12b2652d27b07aa17a41fd4c7b807e468c8ab4c758b5a17d2633d3bd15df228447e48c5885a2f6241ed35f1bf1160e0ff88c523fe20f220ac4751675045e08b84151b02130c6fa4415882a12bc9114415822e12e46c04117822e12bc2c5923d0b8a37342e18df8822f12bc93d8117009249dc7038aef19d216b46d88c971b8632946f74117895e49ec2ae855b1ad2381c08b946f094d045e08b8c670976456463d4117822a38142578aef19d2015c1d985ad04c2045c63a84151036160a08bc2610b5a07fc08b915710321fa46d88099192d37366ed8dfd097637326edc4c1096a376aa09c875104135a625794131ad237842608df4a827378425a8dc8a7eb12bc98dc5c51c0d47ae2d6825b19a2232a6e5d42322ad211612f91568e8307fc42288c9000a1d026d3c26b247d33e6258843319f1363602a93f4919716b412d88ca8853156c2af80a30851080e10185a728c908762e782a70602087269bc4cb1ad11fbe46484d98b9e173493d443d80aa1fba1e5c3cb1ac60f2c6d180b105390f2e6f491eb197233a42d6803b1b9634dc458882110060f2c21e8dbb0f5e1e9c04c8da70f0a02e48ac8d8c887b37a401d88b1087a36c21e5c82110d24c6c26b84d9079534de8f58cb919d2372c01d8d271a6e46f694c843d887a0264a1d4dcb807637a42d68dcb10d6208c8de4dcb9b6e4c6c6e583ca916300ec4584e0988ae38229e0c0f105a53296639845711ba45f465253998b9e015412a821e9b1b10dc6c6533d8b560f1a98dc4cd1ae14b460f487d10742235493543cb9b0236c46fa8dc9096e0f2a402c805078d4ae640788a109dd4aae41f8220a4f715742af8d0524e6367291bc04f24ed488e6b48dc8a4334aac34751eb8162073c0eb81aea37b16b48de51d990120f128c3c55b0abe472a8bac71d11fe233a8acd447039e075c8b581a89c13) (ReplayFast.packedGroup 6 0x11e452b40758f92079c2a8919b0dee051cab28725120623f446188a71026233494e84ef02ce140c35684b500ae045407b848d00e95846b088aa0952729741608a929c17382c553561586a6584e4fc89eb05822792b08ca2905822982705ce0b14c9560e3d995832671583e27d93b303b2419c235560d85360eac05081c72a35582e8699123086a440aaebce5d2bae4242b04c6872935554609481a8a9231eb43d9955087b752442d683daac0f02fcacd56058c1a194434e48ed8c4223b23b1c76311992f3e3df8bceaa8700ecaa15603811e57ca413c3671199016e02d882680f30a64ac9949300f248caa5ac18d296a0dd2b00c145255d01e6105828f05be01e2affc5c10cad57f636e82dd05ed57ee05495dcabf3079ca7849bd808600fc782499393be26f41608992abef1f2c1ce55938776564aafac7b32ae613e492f84a1291157ce06380ea8a7f1eb43d2853f2be31bbc3c355ef8bba0fc2923c641248d57b62158204ab270ef4ac995eb81aa11aaaf4c7c90f962f2aab2c6f72aca4f9a6cfc7cb1b3d546e3d683752bb901d603a803500663b423f6c0350fd92b3e567832d15b92f46a8d8bd0abcf082414d47eb806a1fac10655e59cba448c7c490910b6610f41368fd8abc701a4add54d5a9aa1a1c3429140abc31eb414d93c92bb9577ea1d93ccabbb18cc14a55db815e00b2aecc4410409575e0b28f1481cf07b406380e6a9730724a5c55d584ee09f419f95baaba718cc14d4f199e1e3c6421a8f00aba310d41025585a17e3dacac28e4cab9f1b747f15171a87645c29e3d573278d56760e4959c98ab010c62a4fd18b9e3f42adbc6b72b6d5736104829cab97440c869911b19f2447a5dfc5d50bbe09da5d9cbbf17662ef423a8bb6976711dc23c8bb2ab9316c48f455938b2a564aae2c7b90f5a1edc3d295c4ab771ee43d687b70f4a56eaae3c6310849571613e8277068e56eaae1c7b90f6e570604f809d03c156fe5048473140d56f6008801301c156ee91d823ea49b07ac0988353249a06b4043807d0312062c016820b05e94d4e0e39352ab73074419055b7a6e6138a24dc49b022556d64db89ad08e626baad9c7bf0a624a72acdc1c92b352db623b8b6cab6311e450f4cf399e61c92ad7c6c92a692e1e1998339170d56b66fc802ca9670b84a59557b8a8255ea3fcc6dd0d85123624688910ff13806a9986f71c014e5e104820704164e5a642cc8507f556ae7c482431fb156a63d287b328c14c0e0489302ab4f0d3c90755a586824722ad1c2591c5d56862c985990ce954d60a286f92a69567e19f9562aa2f1bbca8b534785c24d1a0acc321063e056411d559d83b203baacdc1d901d9124e24984f8ab33071c1d5530386a64c0aacbc13102fd5656371873aab27166c33a528da51a4a72ac8c18d2b1f0b641ba558d840e082c18f558ba4b21c8aac4c7ad0f4a1e12ac3c5d50c39561601a87eb1921560e1f1955ea67319bc99c55818d8a138a0a5c1e90fa20cb42b5814b117d55fe1708374aafb1efc3648720aaf7125ca3255798d06439aa13d199284d55de0c69232829723fc0a586c5277955d69398402aae70efc1dd84f4aae3057419291a926e7082c1df86c10b451a4e0e4869291f70d149b9822311f555be30d873e875b0d341d6556d869a0e9aab1c2dd064154b62a4878682971bec0a587ad0f6622944249562a3930b7497447fd83ce54cca9688be87af54cc45f88ff1176154437b83d7277a1c9446687fd0b521d8c8e4556ba14255a612d8f62aacf1e943d986d906861cea282c749030e1412ab2c8a111fa1c92aa1c5b322ad533e104820729614ebeaa194ce87af079ca9988bf114a204437b814709de4ebc0b383d7006601d2aa1c25b2a85558e27691b709060b2c361554384863f9a3c7d54322851c9e24992208e471c9c3c78722aac31bdc392555f892613d2a46d48d04c64f5aaaec1f70ae9556e008823eaaab1f0caaa555986a609f2aabc0e103c155562988562aaa70234075551189f6544427a538da71a4c92440d2fb11024c92aa8c51d03a213f2aa7c47328e155362e08736a97b0ce4a5e554b84b6090c7185549828e1f0c98055478e324482aa0c0f718f53f6eaa08fdaaa8b09647cb4fdb9f1a090c7ed554384b63e6aaa0c25b049e3cdaa9fc267049a096479d553d8d9244929c5c1e71a661b243ca938aaa7729642398a56aa630cfca9855398a864b4a524ca4f08e629229d5d3ab14e954de5108473145154d66798720aa671f242b5553185b2471aa97c15d064951ae2e7946b050554b60a2881111fe05ac1338f72aa574bfc9dd5529828e2c3aa93c22304e954960f38a10aa47018c23547f18fe2343aa90c1450f8e4eec9df86871026240c7b9551f85b20beaa8ec48509d9546e19c832b173554660f69432906b20d40b555178a961e1aa8ac33f05f9544e0f394fcaa23055c255550f8446543619f8274aa170b649194e559eea096472a550985b254249194e5f9cbe099c12d8e1eaa130744192430d828a0c3295ec51b0a2a064c9184e5f9f1a096472f485f8fa24af442f55078f924f42a82c5c11f014f460f393d0aa071f342b5430f861e203a0afc10102bd54061b681e0a9ff1be41998724a9fb1f34a57856aa9f70f3437885c6a9f339ac3418e6ca9ef0f8c33a54f5821a0782a79c477277553c63e494ef82d6))) (q (ReplayFast.packedGroup 6 0x4a04705961300ea0e14b08934903e2544c14c82090546583c8a886592b62585c1c386f90ec657ec8a993b110ea16ec0c2837b177d061652d8a5f2afa154c0c288fc8ec71eb4a5a94b328ae54aa1c2c7a52502544c15187ad0ec656441c28a6314a20ce41bd938b11aa2a2428f92af827a06c21c2c7ad0f4a4a0415187632b220cfca899153070a0ce48b8c37b20f50e163d292812a261eb415187632b22454c3a38385053208248b8858b10e945c63d9833f2876079c2a886290c76583c8a8865928ae5434aea822b00e2168c2e086ad0a061234a8a95b3022a22ec91e871511991d8e32c95b12c2e0e1c37c917114c61d8c5155171ab621ab443a84790b764f428a9d1531489367e37c83331b3e17a45dfc14506662efa5cec6dd05f501d6b1187a525aa01d20a5c53d25a501d60a5960313ee580c03a80c90182052c4a88b9d067e55925ced60302961e949408aa322e2199c03a87ad0cb22e7414b8653274e54ac1938852979f1b7c17182fa90a72f3c5308a7d154a28f452781e50aae1be41bd941710a657da5ced2af2c06052c4a891710cca01d404080c101922e74b0a81c70b1e578401652af80ea09dcb0e95ba979f1f2c5e752898f721edcae195569ab7051448f8f73042e240c6ad82768d5b1ab450f5171ac06052c3d292812c221e9496a4bbfa82a4bfc9574b9daaca0cfc3dc87b705360824aee818d2bc200b49038277177e4a2253fca7f14b52a0eaa3912494ff2a241608a2290eb18a432b414b8f4a55b40a543d7950611cc53b4185919a505c3a28b9c829729fc333818500ea580c3d687b3029634e41eb869d2c0a0a5c329953b04fa54ac048804501824e9c8b88a4924be249c4a1893f067221d21ebd6230296061403a9603019203041eb53a58062168a1ebd56504fa54ac1df83bb124e24ec0388c8b06720f5a0a5ca7f00ea58140a580912b8a09dc008814f00da4e9494a83fe8297580c53f8667029601d4a9d869d0ca606140f48327052e1eb49d38a492bee215c47f885311aa0e0c3e485510cb20cfcb1286f92b0a233439080710ec258044fe5585848257540299584ac4b28dc2398a3494932924523837b14ed29262b0847314920dec541414b86a6052aa5bc1532be9466e50e8a5914ae4c9452f43d7a76e25220a5c0c101920c9c53f86650cc606143e480752c060cfc1eb81e90ad622fc47f814b01021a7432893a9233624949e88930a75324cc9e88926a33700b42d182e30252062417d86c50d6a1c849de81130df2055c51c414b867e0c9c33382410f66575413b919b0042007c036865107fe497c9af955f095e052cb1243d793d64f44519414b8d4a1f2432c838303d252dc0a589e707ae28da8cdc2772baa019403480210cc6199c06084250cca1eb43db87b323360a6c2c594fb059e06349d48375034a146c3f8957589f255d2b12c9f327a228e253fca7f2c4701d4aac5513aa26299a53fc7a52ada01d453f960322a203240609564ac4318a4b0fc6550b45559669c87b32bbe54ae13e827500c256ea53fc33f14fd485647a876c94ff0c9cb01961303ce06148a887c90aa201d43d687a50cb256c41c386f927a25594af2848d05821d8c539847314fe19ac337952b052e19549d385a314a21b743c392671537147c90a8a9aaa571eb40b6919a8ec7079c3e485512a260b0453995b30a6234ec45d876311a912362468a62a7a31f24a9593d0830b01d40c2955981225562944c7b90f6e578c944823e830b580c0c289faac3b01b42014185ac061e94ab68e0b0cca01d43d98959145a255c0c2827d04ea0114030823f0182577a0c2c95912ae586c5558667150203343d2956d14ca1f441c481e70cc615842a887ad0cb21ecc193833f1482051406480c1084a4eac53a85310ad251c445d88c707aa21fc3f9885d264a06141ce8a9d06f6147428d8a530a820dd49e384a8ac371eb4ae7865302da497a700c7c91c012a4e1f193888fe3044425540758f4a55b45498075012209cc10396030c32454430985d50f66586c8e487f0ac37578c0c0561982620bf2ae9c7ad0f6656e616c95b906e901d6b01861922a2184c03a85d52c2a186430986292582195aa5fc6f9065a367a6adc813297d1fc62d194572ba501d6b0186192c2658440f38e0b22a2184c54985d50bd219643f880750672298c52b85030c8218ec8c48a6680eb580c30c96131c16584412086590bd2356c7b18075114e4e241f983e3210242448dc8a7f0b7211cc10247f18c32584cb0886130baa17a41209619052e18a433a96170cb21ecc6ad8075114e3fd48cb83e32bc642247dc82a70fe158668a885d52c2b1eb4ae9919aab6328ccad88a3e990f5854643961786720ccc519561594ca27ec1958a40a8e31f0ca3854fd929e254492f4503a9fa140cab2560f8f961f1c53155e592a60b0449c51898f721eb43db87a50f660a6c3c282090dba4ce43199188ab630b0450c4a938c322a4a8cdd19b05352a4eb0187a525022a4cb0a5565ab6228aaa89ca2f05822aa2549d6030f4a4a045498a6314ae544c96a9610aa2709c419385e90cb211e4a89863b2bc92a4eb0187a52502382c0648271064e17542f482410cb20e0c96a96110c2601d44538a930f6619ac1f1960f252a0ff28cdc209059e52cc2d14a938cea18cc314829a914f2a4c51246ad8582295a281c2c1091b) (q (ReplayFast.packedGroup 6 0x1b4a812d57d2049537ea6f8415aa8e11e420a4b77857a0b0c5bb557d9e9209247d34b75857a2dd2a9fc1fb23e52e66a9f8329066e2e62aa5d0a1049e3ee297ed54b06bd23c647890b696fb2e141978ada96e32dc415e82c316f915963e6856497974bf45e54b0196022c82ab6cac115660b04556468f8d1e42daab2c0d301cd52be3e694af0ad152b62ef94ac9f8b3f147f5554b85de0c92720ce4104c23d52aa3cb2f08ee2c9a0f9c1f3297205ea478c8f10d154b1634792c4aa7f2f341988b84aa7b2c84588832d16bd1a3e478868e9b7f026c6df54db86c6210297ed53f2a96536a3c1c783041946269348f9a9c37386c1af514984b21faa7ebc2ef2a360a6a7cfcab516660ce458d4f3b9232404256fc0f709722b7a725c28325fa5252718c5df05360ac493791889c470bf470dc31105f5385e3c294470f1138562d6914884d309a470a8e231c2e094c70d4e159c2a097c1228e309c2b385472542699f3e09a4128825d1e753e7e7cf8f3104aa3d9a7cfc261048e3eea2d8c5b10b563e7a733c5ad0b6616e48784e5788563f5a728c5df047538a67c784351ef938561248e289a2309246884e118caa05b2706ce511c1a384425b8e149ca3394426184b91ccd394672b84bb1ca13ba6817905b09863baa71fce3f04be3862772cee51dda3b8c67c8ee8aa771aa43685535a382104aa99ce3d1f5e091c7a8519b8ce6466a5e5ce3d20ae09547d74b7197960afc5b84b0196ba0b04580552b85ba0beaa8bc42b1e99543608080c4a9fb38f47a8826120ad53de7248f63048e3ee2a5ac6ed296952f63d687a50f0a05b4a5ac6dd24bd51b672e8f89048e3f62a1dd46d296a50ec70f54b584a2097479b546d9f6e3d841238e46a89b19ac83395eaa877091471653d19f72428412a8e48a7631b8c6fe53a98f4a1eccaca539d9da205947b1538b8082130c8ef47f18d821fc29c3c09728794c8e01f8e0ca62f16c487a4fcf80ae01547e7407980f24bfe06382a2a59b10bc220902aa433026c417521786722b928e4c7ad0f4a1e228cdc16d2311454e19995348d5b1f2c35683a09e3f16cc21e4af983d207944b5418595f2061419c8acc9e0f3c7c25b8f068ff31eb43d987f880f30e1403c50b78f9e0e82857ce8d205e40f47a890ab886e41e62dc820495970cb419c8aca86171be4185468f8f9e1a3a03cc65300f13a7e3d687a52a2d3a4e82a902f207a33e48274d89a62e4a6a5dfd01120ae1c6482d40798c5248a406380cf01d60a6403c82948acb48642b2468b8f9e1a2a54dc33f2b1a362243bc33f2b1a0574a76956310ed29461dd83b9080129261dd83b907f924fe14580bf0539216e17582ed10a7044427142ad8a560ab21edc28905350d6633883590dba58821c2c0d3011e039a1acc7ad0f4a1e140b686dd1d650d1e14493a6830b2be45cc405b8ba6016a03ac76300ea1a541c24075ac061e940c283590ec601d43d983472b1a45448e494572ab101d61ed807490631774a7b4075830a01d41a9809104e656ec00d95dd05310f6e0c283db068e574a1edd6030f4a06141ac91510ec601d43d6835307b6117ca2b809105c2485c1ba43db86a654aa1ebc7b90f6e18cc14a95fb014a07821e5c6c90a5e4e1a1c2d559030b1e9496a8184855b1f141bd92fb259a502a0c2c1850ec6194432987a52502199c33286632c061eb415689ed13fa27ac4fb892713ca27ec4f789250a621efc0f484730b4615a445d887f26464c9420389f5197655ec35a953d13e10ab60c287630ca21e9494086670cca198cb0187ad055a298450e8a591276299449c81e72a7654cc2d188bb10fe466c99184071976120c24e83cb14b90ab60c287630ca2194c3d292810cce199433180752c061eb432c829908be1a8c15693ab06720e145528a7129fa52cc527885306f60cfc83c84311d250e1619c86a30f5a0f5c1c285a3296657ec52488d50a3e1494298851b14dd0e164a18473127d0ab603a845f053207940c287630ca2194cb018241055a0f6c19c838487b7079433387ad154a29f4a7e83db06f652cc527438583ca194432986950cce199433187b32a6652f49e888bf102220c4aee801b004e57542d18071277e0504acf838506f628c2418c7ad296656449d4925e855b117c33386650cc61eb432c895915462aac5408a2d14ea168c3e180cd0a6252cca38856914a60f5445d837b10620ab23b1c07505451ab662f872288bf082414c43db8cce19dc32c82a305321a543288209216e3a7c7b486a30b5a07fc01d88b1215e2064410881d076a02644018837016a0b1c164840b086e033419c890f2156216c1dc888524be117c352944c855b19dc32c82a305321a5413f90b71ed20ab410b83da8a0751e414e438587ae4f445214185ac061e94940961322a2382c03a82a3053208240c286550a0656c41c2961103e24e742a495fb035d140e3dc87ad0f6e1e9419f95fd2c42515c91d950c870b079c2a8863b2c1e45443d687a50cb20e1c37c838514e6140c36e94b324ce1e1c54d8a508a07515c99c946d27a10e160f386ad0a0611e42f493d0830b01d414c82090546580c3d292812c2645447059513070a58440f88bbf2b621d8c0c28a6314a207941bd8d9e977f07c403a82a30c520a643dc87ad0f6e0cfcac882952bf602949d881e110ea07042dd82f7063254320c2c7a52c06) (ReplayFast.packedGroup 6 0x169401b8c471127224c66b966a814f029c6f94211899a492a053c0a708820844430949519cd08464488211096e1222108c0a7088245f4b38858b0b4a084416883c31952219a168c4af097a377c6e382d11b5d32a645a886f1bbe371c6d784cd05a1084605384410aae15441088ca32366218c444847b0d0a3322437c5530aa259e2108c0a70882593c342949510d6208c66f8ca8814f21bc2d288930086311c66b949510c221ac8be882322f6379c2dd8dd51b42029c66f8cc0814f31242c7858d0aae154c2a78047020e00b404a84111b72028c05580ad014e327468d91b5042209040494da18aae1554029806307ba369266bc43f1ba1311e25b92a291275434678486f8aae1554623805300c6335c21f84411ba212dc244889310de0f746d085bb1b49335e2ab85550aa259ac23e888722f60f7466b4c47acfa12f425b8c47088259ac6734c478b4a155c2a88c471ba259a41e34dd1888610ac6e8567d8b4a32f4221843f088210ac6238dd125470f2495184889ba31624b3e85bb193637dc6da944f1ba159f66fd8c9d1b72513c6ea44898aa615543548488988f010c623950d8b7633d265ec5570aa211f4b2683c2988f010401e858f0b1a153c6238c9b197a0394071950ca8470394a1945358aa6155435484b30a6a508c24445358aa615443b284b30a6959ee051802cacef028401649098aa6155425b86a92cee2422b3cc7650a6959de9518488aceb11046f6566d8aaa1544a318c3113aa59b2b39c09d014645fab38c5570aa6188420754518aae1554a28566f81321042686c107005922ce2ab85530aaa15445f88bd917d615bc1f181c909ed22562ab85530aa2224c44a8889116611ec6868534acdb4d14016566b8aae1544a4a9669ac9a11f2240c4812ccf222c40e564f8aae1544b2756658d5e0b52b31c7d9074d59862588bf2acbf208c64853c18f9a15a2006c2450602083400688190b024f0242fc1e910bd59761c787030f754bc632692f099a702b4669565b83ee15bab2cc1cb08dd453e8a7823eab774ebcadd56578e1213ea367c5b70d9d595606d823caca71af435c87baaca3035c15b564fa92a11ecb26c88b10c9592e35986b10f75592683387590c720ddab23c7450a521db2b22c129027649c25d7cc3506f62eba6b0c37502261d6c3aa84a49abb35846ae81e0ac87194c34e56418dfe1bf42d1561f8c9e587ab1fc61b06aa09f2b1ec7df06a20e9a2a2c5450ad958ee3808736ac730f8c8cb963783b211bab1ac7330e6a17a419391f90f0a196431d88f0ac670f8c2014d598c06183c3a64d55804a109a644cd591912110c6aa562f8daa37f2867c00f19ca09246f24f9f8e0213ea251c4a30a393cbeb178a1284a73e7c867825f04a63cbab18c5e10f7558be50282c113fd58b63ee8572825f04bc091839124e207840c59304ac575044016927100c20ae27ddc24304ae3eea15dc207057535a62738d6909bd468601f91570233468408c56298d6a1292828c2fd05ea1adc1754f9fa02a3e7c7a34eeda062414425c8eecac4f072c0e980c7294e554409d80d0ac4b152c3c556238bfe182c3a65617859e0a6a6c4c1e91b111e0e3d687a10d3d1806300860d0e9906ae0d58de882431f748c540738f0601ca08dc121000a046ab0ac5bb0b2218ac8fc861ca8b707fc123805528b60832b07c4090cba1f04320852b0e8a1a244778851110a141c0dec1bd08b958162e186569d4b0eec7525585815a51e49e4802c959b0cd41948acc97a70ac4ac24b718f9a1f0c5e94b6d857e2db2580cb71160157a6261891a964b2c141608b24994b16dc6524c3f8b5e30fa920c28f248152b631994ac8b6316e42d853178c764c5a249c7050925573e3e395e8ab271d2cae755638e0e558a186c33306194d1e3ad9346aabf1c14aaf457183ee15c241ed447107955ee3ee92b2aa731c1cad254ed8ea655eaa59c755296553763a795388e4f1c14393540f8e1a53b29d4c5e529b94bfe0ab940e9a771efc69d50cf9f6209147a94f9f84923e92578c335066e2bc2756c2c305822bf203cc07925fd3a962ee85a29d473a945ddcead088211242178ea295d33e7c8678ae91775433e19b833b15ad3ad633983bd2c0a571a0b6c42f20f901e6af9865300f205b49d486552b0e021475a86ef252a433c1fd52fda2ba0c8a8cdd0e31d8210dc88750cf9d6a1b741dd85dd2c423f5e063845e9d6b1e943d6878702da0bf46db82f7020a082c32980792be64ea432a9587010a0fec1dd80d124512ba619a8ae882db01e4af9816d0cd2561499b87ad0f6602343298fe305360a8c37192fd014207447eb4e31887e10b481545d589ea1424a88416d8baa05b433995930cde466a0b6d5f300f602342ea91c900f21eb43d287b3266205b471887850dc64bf4ac3835f02ba57bc1fd9447054518c631884209d5b3ab42188443219d3ab6756842b1d6958160128eb2ac07434cb00c44d1d7157f67c48fd904924482afdc17103c1571675c9103086e434a74fcf4f123640b22eace9f0baa575431495c4abc302b414c55d3896e413a74fd5f3010a574c1fd8e9f24ed574e31495d32bab035491455d38bba57169708674ab773d4482b82491f5d567e2a1924a96e70af45b9558580c23942abec7ad0f6613f40e885189cff3a042158e7eaa8f01040218ece8da716d402084c31dba))))) (q (q (q (ReplayFast.packedGroup 6 0x37cc60b86c90f0e306263cc5570aa227444e7855518120fd40248c47252931de3648c16988f1244aaf93b309ee1eac38481d122d2168c20f851c987f4ce4234846f08320764b2b85a2984b07440ec92230a39306eb3a8d7e9823074c231851c980b13dc27a81d90f6611ba437c33310dd2fae984839c96b335542d143d38aa615545ac83d317d64b046174beb96b215542a983d31be64b543ee8c2d0d924eb460d43d396b237cc5f583e3180a30441e98c1383e20482608d2c116b115163eb8544980b4eb45ac4beba75a07c4090918b0f461e943eb84fb2c6e0f4a5cbc2111bcd0f4e2ab855307a630125bdc0d515312d662a885530aae303c63b93a316f615546149389172e2a6406a846f0f66513427d94b92bc6023c5ac82191a05241e4838d79098632ca483c4b7120d2f86234846b0f662f5e0ec84fc97ab11a423587ad03a614724e2c5550aa257ac5484907897632aa479c46908d61eb49b645178a2a145c3d693749167066497a489b9aee10fc6d94897885610b46c148959b6a10ac6c343d38aae154c1e9488fa92211a23abc7530eae168a445c66722fd221e2db84b30ed254ea439c4c30982360a437c79b0372070c3c98cf28a6b0354237448980ae12246a283dc89032a5c3648a9488fb02ac213447b8f66118427e44118bae1c142d143d398221b2460942118422104434085e9014e155c2a8847d090214d44398ddf07a65144438888b08f611244378d7e87a735cc6c984c907a6012420148738d02155c2a8844508f6221c8bd8c248a6b37cc10884111afe14d44398dde88fb37cc108841108fa35fc4478ddf0a6b111429a8dc6911f11f4439c211014e37cc6e3929f196e12ec244889111e630fc6b7447d842210440538d7f08fa11142248ddf10df32542648e0688fb08442088d7f08fa0fd4635447d8422223c67344118d021104b278ce6842308446f6886f08224d7c64a44119be611f426484af0822371c24483f51136241c635447d895e0ee40538df3112a01241fa8ddf192a366ca28887310e2225c43d84891b8e22cc14b8d17082e36bca2c80a30932124423e966c916722cc2168cc31b5d22ce2ab855311662f624e1c0dd005922561dc85e9014e37cc2aa85511bbe3254635804d080622542688c83085a36bca2c80a319d6126424883e7005a4eb44ea4895895e311c6e3486f842237b443783b9014e37cc024929507ea12bc44a89c31bbe1324208cd9b0822371a4e1c0a70aae154c2aa85510a3e111c27088b3138a2f645f58bf12b0659642b748b38aae15542a884970922270c5f68bd70ade4ce4b2c4895814e012494a84af1be64a7c44a486f842237b40538df310de4a7c91b84af112b13446ef84471166224c44a84891b8d224e315862d0a2921be1088ded18f217a46f98cb110de12bc6358ddf19ce132464888931b8d21be2f482111bda31e465880a7252a21bc218801317aa33ac6d74bd59bbe02c42aa855107c62f545efca9103da47ca5eac5530aaa54fc29e8a8e90df37cc2a985550aa221bc5f68beb0a7a377a437c5570aa615441f18bdb17aa2f646ef853b17c21b244378bde99630ee40538df30aae155428f8447190632a45f1963317a932a62608cb69907155c2a985550aa2138464189c317da2f5c5f5856d07ca125c9bc8ca38c5a168a641c5570aa60f8c2488bd898f317a42014c478912226c483d65f19cd224e6418488882351446a28488842335fc6f68df30b5208446d78411088610fc64a8893188e130c1088daf112618b46ef81a7120d311e6238c7919d9311e316944f18f23382449c5a9188e010c0208ced034e328a208cdf3042236bc3168411008600f42d485570aa23324640868708f6222443183c3112612dca278ce0882337cc2d485570aa20f1c431888908fa11ea108c5a90aae15442158211052e10441e3886110c645f4444841708f61a1c68444118856155c2a985510006010c2088cc910f21a1c444847a842316a42158c95007a08448e083c6882f155c2a9809b0c4e105a63bc5570aa615542a88c2907c6303a627c2a528cd223e34085570aa211ecb2f888e8903155c2a8842f2ce211ec4448878814f029c6f98481189d31c63ed869898cb1f6cb1d486f8fba58ea240c5a50b1216fc2e1848118ca21bc6974c25a8a2366a437c6810d3a339c12d886f0aae154423d8445085e377c6d79067289e15046e3853d034e309425d8cb698cb170c6f64c618d0e34d2629c449192912066738c950b86120469a85570aa21a04224847b199a223a627c0a70b7e379a484c53d28c512062ab85510d0e1204458486facce083a053c0a71afd0b462ab85530aa21a1c23d8887111a45f446c840f0afa232a053c0a705a221ba45ac5570aa21104340847a90df21bc21f8dde912752541e184bd19d921be673964f08fb1a1c69742d199ce37cc23e886f085616940218c470b16162463c84c3192a0b44483486f8b4a520223ec4432cd508462ab85532cdd029e6f9858b014e379c2dd88b510c221ac437917d104611f463b8c53088259c4021890918c23194284821119be313a23ec863111216942ab8551006e311c449844108f9241e658944f196522d62d288b5006e241c623920319ad22d663b8c530086480a437c867116a32a463b8c71088212f44374ca9995212f46ef4ca98b4a32a42208cbc9953) (ReplayFast.packedGroup 6 0x11ba057c04f015e0b4420f86b508db0f8c602441f8f6612bc1f1951088230ef42e08ca2815f02bc168c3e308dd08461de86b50a12168c2b689c6815f013c05785c50b7a0b4423083fa815f013c10886b50f6655cc335866f015e168a168c04f0b8a16f420782d11afe1044b388db519b61a04b274411a2fa218443c8889116a525467842d1881e013c2de85c11b7237fc67a82d11a69103e02785c10b8a0f4e20b832f9b7210ac6c542118f66301427c8461184902be335866f0f6612bc00b82072ae24a5496a82070ce6199c33787b3009e15444c7899707c64dbc1fd894f07fa25ac04791a712fe0cbc10c8cfa809f02bc96a804f015e0f4c1088df30aae1e8c3d0840f0822107c2b781c7039207ec28d84fb14f231dc439441f87a614f40574417885e11046bb44118a724e6c0e4856e881f013c1eec7a50f4658e2053c5930b2e0fbc61f404f815e029c2ab8555009e0f743d287dd0fc21f5c6058c39186e2fbc320841115290f7696a80ae809f02bc1e980a71be6155c2aa840f082e1b241ee856d231614ec0e58c0d009e45fa1eecdf3082e1b2420780af07a6029c2ab85550fae30341ee846d009f013c4394417815e0f4c2ab8555082e300c29c856f03f629ea20bc0af07a6105c20dc53928c5105e057840f014e15545f192d50fc21f5c60f8c210c822a14208c46d288237b2207c0af07a637cc2aa87a50ada4acc29d8539150a0f763888480815f0f4c10880a71be615542a880af07ba10446f38873082e0efc20d83e307ca27543ab841f22fe4ce42448c330d9230d403c840e89130f8c3d287b310e645b439d861b275215542a8866718622de430d8b51057e1ee42a781b92ace0d445ca8bc9268e0864b1a8baf19f9107e05383d3015e105c1df80d5081d106e0578df307a60f74208887308d211ac3d981d9232e271220bcdf307a60f742088873015e2f546f983d307ba104443980af120e08446f380a70aaa15441dd83e307ce0f941fb89d50eae14740cb8193005a012c68f8a9088230f7405783d30aaa1544208841b07c6105c60e441b882202bc2aa8551180a30741e983dd082f150426e441187ba02bc1e980a70a9e15542a883bf08220ff420b89d5183a126424b933908d211bc20d85130a12072c0ee935b09cd10461df80af07a6029c2aa855107c60f944ea8c1d0eae125c99c85a3083245fc0e985410a350f7605783d3014e15542a883b907ba104420f83e307ce275460e8499092e0f3c0169339083603648bf441f877215542a8841713aa307424c8497079e132499c88f308de106c4e14417893a12444e98c3e88230f741088df30aae15542088de707e631ac6e384891b3510461fc8de687bb0f746f980a707a602bc02783b90422379c1f995eb081f15542a8894f15220f8c24e8c3e87bb37cc05383d3015e013c1ee929f0a2d013e2579295009e32a46ef850907bb32dc25d8dc6815f0f4c10880a70aae15542a88c09139e2744057841119060f74703886e87bb10445cb83f30aae1544053821107a6155460489cf13a202bc20f85530eae301c24e85a30c3e366c6358daf00ae0f74438887b081e105c2178d170c5e37b2655c04f2529301e28e81d118ee13da20fc4110aae15444e889cf0aaa30241e98211014e107c6038c83879e311c63bc3f31bcd305e0c9802c883f08446f380a7082212bc94b80af0aae15444e889cf0aaa30241e98df3182e21bca3b841e90df15542a88557181221bc7e64c17814e10441f984af252e02bc2ab85510aaa302427b886fa97229f220fc49f093a14242d1841f005a013c6548dde882302bc2a8855707a6029c6f9840507fa17642088c0710de21ce6bf84b7097a371c2848dde90df155c2a88df3014e0f4c057840507fa17642aa8c090822301c43784f110e631dc60c86c9182e185430d8c15167631e45768c8306a22ef41618ee89907155c2a8873b0fbe2ef419a8d5e98f30d5c0bf4c779be621cc2ab8551014e0f4c057840507fa17642088c07195232ac6ef48738aae15444e880af07fa10142ec89cf014e155460483d310de12746f984110eae084443981970a3631dcacf8c1898ef155c2a88c070d92305c30a861b182a2cec098879d0aae06e42a88aed2c7a2f6c5de8641066a225616188f090e7155c2a889d1015e0ff44e7855518120f4c437849f07d604ec016486f8aae15446f980a707a602bc20283fd0bb215546048411180e273c4e887570a2a14740e884f90e02305c3648cab183110462a88557139e27443ab855528de3022057c5570aa227444e7855518120f4c10880a718f202bc24884e3008e2f6c62383f71b0e225422084431bfe330c64d40af9be6029c10883d318f2155c2a889d1139e1554604854f180e379c1fb8c77015e13dc27a890703a207240ed81570822147420f935a815f15442ab80af010a29f2057cdf3014e0f4c2ab8551180e084463c83fb18ee15546049389171e12744e889cf190607440a9916915da02bc439851b083e168c301886f182d31de2ab855113a2273c3a787571832180c63b40af8aaa15442ab8c0913a2273c6038c8322d2054c0ad81d903a237cc05383d318f20fec24e8509195630643648c170c06186c2d18093017a2f6c751862f015d32ae2a183d2990737cc1e985550aa2155c60484fb1f3e1e8c3d58c170d9230642a185570aa2)) (q (ReplayFast.packedGroup 6 0x154c2a88c0f0a76063c05785570aa2029c4e889cf0aa6303c0278bdb092e225c0d985911d7a226a0d9c7570822146a057c0af009e16f42e085c50b12029c2ab85511d7a06cc5ed804f0b82171424441b3993a326c6408481191902be05385570aa2103c5ed40a7814e0f741688555042215444ea89d7036602bc05387a51522035496d432f8fb61f5437942d1842215542a8804f0b82171460d8bec842324240d9c211275a029c10887d705a21c44057804f0de6013c2de85c5014e08443f281b305a2154c2aa83dd178e270c19b840501222d3a108c0a70aa615442aa82108367029c2a985550aa206cc108c3dd185106ce1688555014e1f842a9821118561f945e3832f009e0e842e085bd03650e8605387d705a21c44057804f275a1bca197c04f0d8a1e6c0dc87930d021a141d042d1814e08442a985550aa230a43ee8c2c84230f7405340af814e02bc3f287d70fc21f74108804f0d6e1e8c36287970aa606e43c9855505a230bc5e38c2d065e596c28f846507de0c9c19692e9172511962a9855506f645545d643ef8ee24c1cafb432f8aaa154c6158c2d178e30bc02786c50f3606e43c989c3065e17a438f890510ba243c1bd94b317590cbe02786c50f3606e43c98de70e421a1c63140af8aa208442a980a70f461e9402786b50aaa02bc6144211809e1ad405387a50f420fbc108832f10f6119405387a1009e1ad4108851903a21e8c2aa855109f22fb2232c0a70f42013c35a82110a32071c2b7432f8dbe013a108c04f0dbe029c027877d0f2e06e43c985550aa20b4429e832f186a307436287db0fc630cc5e494b3175e084448a885d2bee0ce41968af52a722e521f7c469182245fa197c5550aa230c461a858b0b322fb432b89c485a3029c02786b50f4a1e8c057c3e317ae11ba053c04f065e029c35a80af07c62f82053c32f009e029c2e285bd268502be1f782d1138e0cba053c32f07de11943c880af0a9e154405389d3092211b2232c3bf077a0eec44740a7a672029c61f87570b4610648bf81dd10e61eea1f7c2d1065e1e44057804f0aa615445798c2285a30cbc1f1832f009e0b4435a8c0485a3154c3c8855105a2276c4ec832f015e308c232933908de07641f7804f180a595c2678411092e2fc2232c907009d0fbe3c885510aa60b444ec89db065e013c23283ef17c211a435a933888cb154c2a8840f17e10fbe1f1832e85a30cbc16883e311e50b461978791015e013c2a7855105a2074c0ee846508c6592c28887ab0e12146424889d311122f9a168c32f07de1eb416843ef865e0fbc1de8791015e013c2a7855108f60f8c237957d0922144c4e98be710e22de223dc6b50a3207440ea847b2c950cbe3c880af009e154c2aa85511852275c4ea8c1d150a0cbc61a86db0e9e1bac99c93770832168c5bd85510aaa1e444eb89d5015e3074027832f186a1bac36d855318522a143a7933926ee10642d1854f03a607742318519290a133c1fd432f8f2215542a8875f150a02bc60e85531852013c5f68a9101aa22d428b84cf065d22d63c880af0aa2155460e8a85116a2f546188bed0c822e5c3af89d513ae154c614804f0a9e106423095ff092e31242e2964b0b452f562a8855517da2a4406a875f0aa630a402795eb08de10643d695ff092e133ca324b978aa215543378a9107ca14d245aca85015e1e442a88555183a27544eb85531852013c33388b529da063c5bc813d035a199c0e58b7b87ca11ba5bcc7570b46106428d4a85815e1e442a88555183a154c2a08c288f234eb43c880af0aaa4acc5424791a31607240e5879095e7132c23649c78a1211b24e1c5530aaa2f1c19c8af2891311242218d8a815f4b5405741b398c237fa057c1b30e2202bc257804f0aa615542a88c291386122429d86f30b8a170424b8bec8a771acc35a9464891302bc4e181b30e2212bc0278489191e15442aa854f29660704333964b18820e2c5d78bc8891302bc2aa8551138630d402784890b7a46ac61889c517d9122605785550aa22fb402784af138606cc38886f30d6a1acc28f85530aa215540578c291976122494b929500922f7a244c5530aa215540578c29009e1ad43598cbb0d62270c61a81b30e2212bc29d84890cce30c44e2c6411bd9270e2a985510aaa02bc614804f0a86154c2a8855518521d3c4ea89d7095e153c4e184190e9e1e242e0818f22c21ad424385a3267206b40e581cd2c6211ba4e1d2bd0d6a145a43cc1990eb60dd20d9d2d50aa202bc2aa939313aa275c02786e30dce1b64b1e9339179206cc6b742118ee214cc5f641b38aaa15444ea89d70aa630a45d78d3f052259040d940af8aa2154c057821110f22dea4c7c3fb2842100a45ac5c10b7a1a6243cd33b015d13ee2218c9c842302bc27d851110f221cc234850908321c240278551116a0844483c5c50b7a0fea45ac4af10f50e861d08c5f0e3d22261de804f10e230fa43dc04f1bbe10fc2238d7f192a171494b487989f602bc2888c0510e71eac2788c108a2307740ec854f0f760f8c27e851108d113ee05781d90f66119c27d48718822171424b486f8b1e16843794497892e360c2208dfa8a77310c2208c48865f45fc20b840f0cce21d41974497887e11146c54489809e153cb2586f30f7616f42868df71b0637ec67684818d021104b27441f8b7a1bca1f7c66f07de) (q (ReplayFast.packedGroup 6 0x35b404c8d1506c60b2c00787b1071a0e441c58df105ee1e1c3b4832702ea2da45cf8bb115aa0a9c3e88896801b37740e68d6d013234541b1800f03b607740ea800d1aba0bcc6f888b90ed2207c427837c813335b40598d7d001e0e341c894791b5a026401f803b196a324c14b82cf1bd6162469685b30486083c40e91db253e37743b5918c81330e441c694791b5a02646f58621070102661c8838d28f236b416580b31afa003c14b862f19260a546968013048608344108803013237746db89d705f5026604c843b01710e061da8d6d059602cc6be800f040216cc2f991c51bba208c1c08df105f61aac40b85cf28aa37921c0c0b31afa511c8de8c92816702cc67283811a96010c2dc838d072235b4439865b238a208443482871a2a51e46d68437078d0a1e8e2881901e220ac04b8363050e210490d85811b8a36b416b86b50996142407984aa90e733941c08d4b1ada27646f580b300860f0400781db03ba07340ea8c9305020a5c68a8363001a0bcc6ae465b9bba339405980430b721ec40ea844d238a5984a4788211b8a32d4401941f2862146ca3d8d14816733946f8865b008622e4410880313b237ac1c6839101663454a3c862f052a36b404a8437017102ce02188b91042200c04b80b28cb733946498d6d13b237ac14b8d150702352c35580430b7222e41b18819103e210441588e71b8a486c6d6862d28b2513c4578cd51bb90e06a228dc5070221cc6f84381a88a37141e083810b721b141788cb50cb612e467749d998ba0e441c694791b5a10d40078ce51a5a090c83c48af896e12f46e285091bb9220e2ae93268fbf1aec17541b78b16195a0c3c4090e92061c97d87df115e06dc441845c93af13544eac5c52529274e0f681ac900f2f4457d457b81ee33bc2bd880693a3011c68649cf939e2bdc572847515d9273e5738ae2938f3e542608f9a938b07340ed817a913f07441ba44c7a53a131c44f88bc93871c1c16e83248fbf15a49a0850686b71f7c1ad83a69357094412a872492d31f8c1d349678eaa55fa48ac1ef13e2031c4b38969120f589c07649058dc61cf2479c7030e7d142e28584a491d33be425c9086916b40dc74884432099226e4d689ab0059225e0b481e526a1225607f9664911f16b4107488991124a0c7be48898862110c7b6487b90f6110c227912a90f743c422490d690e712dc48d48718c5a109a308c6050c22168a0afc15f03c121b622184371b5120164028e951d3210ac74b4805a3ce41fc218907c8fcb1f9458d8b6b057e2ee23f2cead16e62cc23cec86f05ed1e6e3f8941f05ed02de22180b68f2f16ec38f86568f2716ac2da9142816f201405b4791a102426425c8ef68ee3473422484411d4d1d5e1af82f48e3f16442c4861c8903115c24046eb8b2a163430e46e58b2e163c30e46d7818e4b049a782a30db61a2c04281f101da1b5c06846db8b3a163c32b46d7a9265542345c59b0b1a195a15dc209057517568d4839e8aab0e3c0aa94f50e060c822a9c7cb028e509cab0454fa66a06a228bd25f0d35144e2d9886d2a8514462e785f489f7510c91044979e4e439c25c9132892307944fb4489ac3e1e12240c42b2a6a525223dc5b71b9654ea236c479278111962e194408327064c08944178b5a09846489319194d0f4e62c9156873b063c0f8853d03590b4637286d70b4508461c886710f7506e692f86a0815f589c91440a78d6a133c379404f815e242402781b9014e155c2a9839d288e2f64108878105a108460dc804f073a13542a98557014e02bc5ec944703e204842ba81c105a106e60578211073a105c0f881210aea4eb4053804f0aae154c5ec81c107a6029c21091cb0c5a06e220bc0a7009e155c2a9878117b20f4c8e581b8873b518c0574211921202ba0e1c405008a2eea0dcc46d09f6362a0cbc197182d030e022967a815f15542a88557014e3024057859307d2070a057c0c308ca155c2a880a70aa6303c1088bdb0a86306428f818f015e27444e785551812013c36287970f261d5c2d186b50d6232ec8d4922109f23af43518b8f15da0724236921f0eda37b45d489152bfe21740dc931d177906e60dc879306560dec1ce40c38aa2029c2ab84650aa6303c1088bdb0a8630642a0851f015e013c362879d0f2e1e4c2cc86f32c7a2ef40e180c3080a17a430a861b182a2cec32082c30eda23a434541c38aae1544053804f0aa6303c1088543015e1504379963d177a1554604870108ca2f6c3ce81b90baa0fec9999389082e17a430a861b15da2e3c60a8b3b06562252061c0710aae1544053804f0aa6303c1088543015e15042cc86f32c7a2ef45ed8c190a3e155460486c50f2e06e40e1879307d6030c220876d1222204453e808d011e2bb459d833502d5030e2ab8551014e013c2a98c0f0422150c05785410b321bccb1e8bbd08ca29f462185570aa61544607818f13a2273c2aa8c0903da02340478aed16760cd46ab82f3294e02f407180c288db11242208c8c88cb029c2ab85530aa2303c108804f22d6511c0c794a714f9103e0a983a183d605ea168cc531bd9084610880af0aae154405389d1139e15546048553181e0b44026929528de311c1f4875685a3013c108916b0361084602780a70aae154c2a88c0f0a76063c05789d1139e1554604821117b6125c0d9915d1f99084602780a70aae) (ReplayFast.packedGroup 6 0xc0684884431d35099612d8fba838b41e47b140038426000c47c826506ca07141328213000623e412b85eb091602444c183008917071400182570426010c2dc9157103a20dc2f5848b011e2b0419c82c8891701140e282650426000c47c82570bd60fdc03180931a720c062dc80630776122c0618300891703cc0948efd05ea489c8d082db170d0c06859842b21610716132800304ae084c02185b922ae206c8b788f90bd60fdc3888301011634e413a84130389116656c8ad486cf10fcb0041c586ca018c1dd836705ea03040e244138cd201d21b3c3f70d3a018c181c5e507764bc416e82e3280a519a180c3f712d21a742dc825707760c0418182070bca4ea433486a10f460d9c8e382dd25e10d9e03185e523f64ea410383bb24e6273495280ad279a01141b2d0b308863a82181d0bf0a223efa180c71112320234502832d14010b5689085111fb10b168fa8b5c84cb17ac1ca800304ae084c02185b913b2455a110c5c123fd087615180a10535001602282a2800717ac4d482651ed60e5410e85cf1e72000c0028a83275100164d4821d0b9e3ce41038ae31da2011c03183bb000a0716094802c800b26a438c8f9b15c63b441788f5b043a173c79c87110bd609947b5839500060b14152946705fe15fc8e384871f2603fc16a884310d249cc03a8207042616ac03183bb0046276c06c83c722fe00f40618e82800726a410e85cf1e72172c2bf857d0e323e6c5718ed105e23d6c7b5871b0e2a084c2d58833107203c4434800505aa0c0c17f800328cd00164d4821d0b9e3ce41038ae31da2011c10985ab00c60eec00280f3078e276c016400390662244078820719c6339c7c483f500c60f541dd82d706ce0d941b188cf11a23d0c4528851055e4bac0018f7f015a27447c9848b091e490c2834003907221a4419917d19c633a4673800d08560f1c001803d08263a0c22c882503c6071210ec9a90e323e6c5718ed105e23dac1ca8265042616ac2f585f511a6236c078883b043a088417f8a8484433d6c1ca82c5054a519c8e38487112a3e4a10ec9a904ca17ac10985ab0bea236443488d3107e1c647cd8ae31da20bc47ad80471ed60e541fb83bb1e7209d4180821d104e08847a1831d000208248b389db078d2b9e431886515cb45bc8ed94350be92b8e7b5821313522b8c02081150b563e2417a8ae5016f02dc7414ae5841601042d580630776011401680f302223e4c25c921295c70e541098041135209942d585eb13b60f1c435883b0591276e10989db1f12110c7414ad9885610dc75c4ad5a206110c75849db804a008c03183bb01863dfc2158f8893530fdc7cb4915922a2b6244ec7a30f661a82413d2271615084e1fa83f704264392269c6530535084e1fa82132101131603183bb266a529c2a781eb0125084e1fa82131ee1107620e917e85a7558c2d1421387ea1c6487482650bd60fdc16984c5042641aa262c5ad0e3243a4869826507760b2c10789a91032207440d90dd01e220dc8b786b5119617242bf85cf1f8e081c56a82d501ea3c142698487238e2e44978869c85a70fd438c90e921a6276c83585ad0e3235fc6bd871b0e2a099410789a91032207440d80f1106e45bc465857f0b9e172c7e38ad505a60b5407a84c5113a209c8564ad585fe0cb4542d46715070a9416249db87ea0994109c2f1215a26f41ca821313b3207441b82c8935303fc1078819103a03c441b966505fe0cb418082c5189e3f1a1f0c5b907c123e612b90788bd70fd41fb88f729aa19dc457883511f217ac34390e520f216e4021843f0856455c89d9111104218b4a27886922620f2425b9143108b1e04aff45eb915e535433b87112242434c54185eb108a010c410881f10d2213c1e484af03821d7c62590b291f320d445794d50cee1c444438eb921a62a0c83c891b089a12bc0e08781223d23de8488687214122be7c486871f2d221e3438ec321ca21ce2219078908316642c586dd0cad20d613282571f2d20be19e93f8902f051c41a93fa9007199caf747b18fa61e143d58dfc8e83034c15c468f81aa222a32dc70109f1191623a960e8c6b00c430e90a08c130544a7045d58e1a54ba2bcc5090fe114361468ec8884f1754939440d884e0a8466c43818c6a1434213437d8c125902150ccd3254a108a143c23d245e019415b41db84460ae205cc32b05821a3a059ca170586299a04cc5b304860a9c3428644812f06b4a2381a8801b003c0ed81dd039a07540068d4b288a371404b8ddd1ada026465a82ed05e233946ae8df1048a221c2db840d11f10266672800d1a9651146e280971bba12d46b680f7001e076c0ee81cd03aa00fc08f919f1016207c47b88871be20bbc6ae8245280d025e6b680b91be200346a594451b8a02cc6be80991bd61d9c1438096813302e40598d7d001a352ca228dc51be236dc04c42879aa2162c94f40b9801a352c0598d7d071a0e3c35b82eb002a275a04ccce5196a16dc01f8c572389025e6728ca5196900366728d6d059602cc6be80991a2a003405c8cb505f600fca238c93012e0a1c2bc882e817335b468a8363016635f41dc800f0f620e343d48db709ae37ac1508e07236216cc31194470b0e163c2df84891be2379486786ab0ece173c4d48740801b00340e681d5035900360598d7d22d6003401a8c69022a37740e687a90ae6)))) (q (q (ReplayFast.packedGroup 6 0x489c5b983f70d3a018c1dd82e52752109c1cf91c70222000c57180850a0724fc01642e5820604bc91383f70d3a0fd4541940f1069040e097922716e60fdc34e83f500c60eec08187b32bde19cc3b193a91506002479780150046023497c8b6e8207489c5b983f707ea018c1dd85551506002413a8015004618d45bc808d16de0e3c97c810302aa1784172810d07e24e04a11850296f318d42aa83f704ea2a0c913869d1e5e4e0457dc6a3056918d62aa8009004600541fb8275150604bc9138b730d3a0fd403183bb0c6a0fc42f092f9106b2de45b74635a70245fc06a8f2e8aab179409783f70d3a0fd42aa94d50c6a20d446b46358d3a2bec7b1825b0c692de60468b7780062b8a2aac24101222ddc111812f244e0fdc34e83f529aa15525bbc08f025e489c1fb869d15ef000c7054ae787ee53541118091048204bc91383f70d3a0fd42aac003100e2bea1b2c063077600b40618364825f04bc57383f716e61cf4045855500462bdc2f283bb0db21b9c2d18b3b851a0a6a57bc3bb16751556151812f01162dcc03183bb018200b2142cf711f2612e4768412f800a04bc573839f27520fdc39e821703565344031809301a64b0c0f68555050904be1fb873d15ce085c0d593a90bca2dcc03183bb0c1204ba573cb730776002400a802315ce458c0f58af695cf0fdc1fa922704ea2a0c1dd8b730012008c00a8ae696e7081c014800895cf2b9c5b7c69d29aa3e7457d4b6b82ae196a5b4c6b509552ceea3387032bbd1b86056829c883b036420e45b19cce16c47bb85a71ee91b5636a86e10b452c2eabc90d70d0a43c257dd0912102428c7b185b12bb12bde092817c95eb1e8c1d34af38f4613e2576c1fb01d92b9e38192f895c72b8c50a412f83d604bc0be4ae3954e0b0c5324ad9839605f256ad3810d4526a615c8e750f664884af7447f9d4242cc85690bf08fe16acb26887a850b0a1407646fb8df64ae40b543c796a62bfc1608b1e8763024c1a78f2e820700a4011801525dd026679384c32289001e0048a8307ea26a47b88099078e010456a8f990082001c1d880231e723b442e794a5020e040c08285f5054a0a9c7c98f5b11a63d0c35788c90c3e188414a8f7f07020dd256aced11f2a041c92149a995060fd404c83c31ee1235e0018b628133218c8b785f50b9e3ce2004c099001216ac54183f729aa235c7c4899185aa010c66848d787ee535404c80090b562a0c46b8f9928d63fa246cc5cf1a49235e2d58a832bb2110446b8f391d06529415382851e85235e22086830b562b9c43d48b18bc21c041f8488d8856444a43dc443007a0f1a415c8cb263222c2311c8d311b620fc411917922ad002600483f521cd0a16104806307760114b3b400990f6026434185a715060fd44c885cf0bea236446b888d23b600241048f6f135231cc7b640099506026434189910b4e173c2fa88d3105620fc00483f51ff100261538623043e002414249a987ea3dbc03183bb018652ac8f08f3f08fe1154351499187ea3f1a43dc0990d06169c54183f5041e206c8b785f50b9e3f1a04cca8307ea0fdc4d48e67013221ec1028c991d5502661fa83f713522a0c03183bb008a026401682090d3a264415a94cf15aa435c878868512a52b562d0858f1d6a2b524c8ce6713224504aec91209323082434e90d71f9243c47fd8685054e264204cc0a101462b5486b8fc921e23fec4ec809895ab399c56c8ad52bda446256cd12b2ba2441a56ac9d904092a1604780ed03f21f9243dc87b1d9621ec5428eba93b311044ec4a8590f611047554a8387ee56ea4edcedd0da1276621790cc91f30d3c9fc48d187760ad495282b30a1a1eccaf7830324e121ce5bb8b6f057e2f0a421c7db037120ee51182bd14b520e63d18324906720cc799824f1ee920ce12d82431f911c9e393825b04863f52393cf83049e3cd2286c5990a19084e8fb8213145517ae1dd83e90e4e168a180c2bd143d0b4e0e582b884270af453140038bd6084c00182d30601209e09891d28afb47fc17a42d381220fdc84890a1006255a42be869d0c9a3d8c02191eb0b92173c7dc860905a51c6e2218a068afb02340488a1286030c04001821307ee1c6c12081c50afa42440188825085610fc846909f0c5a5104833877f0f02499a38dc0630e36000c10983f7012601142be471b818e1c6a412d0910882428a38dc00304260fdc2bed09121423d8c74d825b10e5141e06a80cf084912867dc82a71fe90c0e1dd83e902ae0c0a1b2c09d22fd0c0e27c84a10b450c06283871107ee1a7403183bb06020d9469c841304ea15f4a3e962b060604a417a457d87ee1a843d182750bca34e434e80630776519caef80a3013a45fc1f88303238d0d96180850707ee1a7400182130bd6018c2be954b1ec60d9483c457d8776081c9d4839f0cd24a44a3e93e486cb42842dc804322ae206c8b783bb0bea424401885cf08563ee48468207073e028c316916705a50c062838003042617ac1fb806306ca024c180857c8e3342542218e9c8afb566c34e83bb0afa081c2f293a9073e19a496195630c5e4e921b2c003042609041b245cb9cf6110c7b0457daa9641e473d8f671e6200f42d585cf29450b4e1dd82070bca0b4c1cf450787ee1a740018213002e0114023808b0c9a00c41dd83652a9617941cf85a309170b7417a4365838a) (q (ReplayFast.packedGroup 6 0xf1e05b93810cee000403183f1065f161c3124107800202dc1e38a83020e24a419784c5052e0a2c1fa9381140e1d8431195c4898b018c9c083bb05660ad406b95ef0c6a236c016432f820e0f1c262850f06be05d404480b7150624a49c0800107ea0fdc03183bb065e0a5ca5d88d1056a00b42e087b30f5a57bc9d384fb10690cbe33b82990c5e0a2432b95ff0b160bec42d9443065e282a287c67716ee041e05b83c72702000403183bb011a0214a6794b101a60a2c14b82b9005a566c3d995ef09f218d408381110ead0f1e33b80b715060fd41fb806300e20f541dd8f2f164a0234042956d0dae000c193850f102e0f1c31a85d504160b6406880c5150a22bc14c888728f25712287c50f1e5d1b5e33b80b715063cbc0468b250af70d7c00144c58cee02dc54183f70af61314797808d12320d7c47b44c58af602dc541800100c6195432785ed0dae0d7c04481751252234414b84c48daf19dc5bb462388ea28222f6d38100c60eec04294cf2962034c14582b9005a1ecc18195ee8af7018c05b857b08aa4e041c780010caa193c23f95ef05720ad40e981cb03be034c14b9357035115ee33b80b71506000403883d51e5e1954327808d2ada2c94001832708fe0f1c40b850f83ce1b5c58044938776165c2f083232c0e4be223fc3e90e1a55c222ad381281e57bc1f882b90bc24d9a206c9e3058627aa197cac924d23b1c892878f0e3502de311839f040e018c1dd80b701120d043b1831b279902de1cf93a908fe179400083bb24a602dc19e82071c460e9417a85c103960b7428140b7873e02dc8d484f310820fdc23f92530bca081c00083bb065e124c978432f873e46a49d486690d420cbc71140b790824ea433483f70d421e843ed87d50cee018c23f8093008a00bc929888d0c4617948fd839f040e00041fa807107aa0eec93989cd08aa4bc471186b505ba0a8417a84ff28ca143c19381a903c602dc5328a53081a0dec55540b7927e02dc79290e51d863e5c89884b90af502de12d85ed1f1202dc7b8493f93c6205c506484188fe494c1cf93a90bca081c00083bb127e0abc71185c11082140a49fc47f00c6024c46dc045053122361cf93a908fe018c16c876301260114417c28905311d8e311839f08fe081c1fb8063077602241a0882f24da000c9e6889d15c5188e03185e5073e4ea423f820700020fdc1dd801301ae024ca9c83410a06000c2e0873d105e081ca9c92f115c5160e1618a5a8a073acc2d1862f056d0cbe2e086b5065d11fe03185e523f651a410383bb010a023c9d4839f01a602f2206cea1216642b4221847e868b449478a91031f12160c7fe40bda66a07b40f080ed017a459a163c7d30e7d070e4e38ed0825f18a431792c2820742fc12d8f6a8003018c1dd8b73025e00040428503025e0004069808f011a040c5b983f507ee018c9e981c3270252c415c95ef051a1ecc31a830306be087e37385c68387040c2f28001011e532409782a300c617948fd802301a6023c1c880e51bf2042c2068009a2da109a000c3f729aa040c000817500c6011c049826b02520022000c3f70d3a29cc0318001150617940818da704820d141fa83f7043e070c1a08092843f2a0c1208b7300c60eec10f9273084e1a8c14e80c3093e472a10fca830bca040c12094c9025e0e445b980630776037c952828b19a6087c04481772b59087e1208007800a024a000c10307ee1a74000826b142500061a2812f07ee0fd42d88009004600047cb80070ec208161028f7708563e12102c441085e3db2000c2a50c4608140008f09007e455c40e8837058d00061028763111a455c000803f1daa173c8bb821e911b2074572881a8c47008c3b08623111a57642178fc11dfe173c01f91ea911b22343b1cfcb0ec63c2a311c62313b243c23b0d3812b8e2bea311d5d922810d1609782a502060fdc1fa85b1068a090413594d50c461d847c4912113223f0c78087638b9e00fc692476187ea0fdc3b04623825e0a941fb83f50b621d8c1028fc321ae173c31185f48ec70fdc1fa85b1000e3e323b0c5b10ec23dbc7c794a9034e112c7c5476185aa234c46d883f1046455c00080431f86087c86b4345868a0a8a1d8c2c314e50d160818063008a024c1a285e50682369a1a2c3f70d3a2a0ca6a8a12825f0fdca6a8103025e002400a8a8307ee1a740318345012202341d84345820604bc1a28063001200540498b73077602ba37dc55115822c4c0a28387064e1f2437c816b29de4cc4407881116ca233445f87610acd0d161fb869d011e27e4081834d07ee1a740478763068a040c0978009064e01c4ad881450df658440b5880f108e0d5470586f9061a53c416586c5106b04a417d46fb80c6023c081812f0012008c1fb869d0df6229c1f180e1001a07c40ab855d02162bcc8c546fb82060d54047834502060c9c1fb869d07aa01c437d834d2c251bee0a38763102e1bec5cd476383ca079c55091f514c50d16081812f00120c9c1fb869d07aa01c431a8763011e0d141a488a71c16584c40b81e514c51d8e081812f001218d4541832707ee1a741ea807115822d4c1628343102e2d8a31ac5d5022246a22aacac1064e2d8c40b82db0baa2d4a162c1e503ce0b14591412f84d64ea2081c3f70d3a489c0978103011e2bdc1fb810315ce09d2172c4352115040e08183e3025e) (ReplayFast.packedGroup 6 0xdec1e544158efe1de43dd43a58dce1cf2180c30114ad0e8e0d4818d05990b1616c832484cb0b641664107a1a644942618f14817b0deca0540b78fba1cfa02cc26529ca552a001c5310a5a2d32000c3f70002000c02c87db0d4202dc7eb82c4816f000402c80b71506000c1fb87db0d4224a41624059816e2a0c0018059020e24a400083f700c60e8c4f18089074a4e0445882b5017a23421d2c0b700062a0c02c81070746278c044806307ee0eec104828b22c600b420a8125074910561c8806313520ae408787b729a205dc0f043a5839637621d1c063000602dc02c810700020fdc0b08093002e011402382c506cb0b5415c42c58f661e9431487370b821b64752410780020fdc069812f057254142f640bd8f4a553202cc0b715060164797808500c60eec0f680c72452524c067955108be00b202cd63d00050096314862b0f75000e05b8a8300c601c41ea83bb020e009402c808d010a524cacd836513062b045b182c5017a0e2c0fc80ed28660344001863516a60fc440b83270925000e05b8a8306ca041c02c80bd07160094acd949303f250cc59e920b160619848fa8b5d011a2b041628b6300e21bec00140bd816e2a0c02c808d020e0d9456082c516c6260c042806300e20f541dd8b230672205c5a9855d07460d7c1c7855501a202f21d1c365020e02dc54188d686cb00043298001074619441b243a3804a117a1b2c059269e02dc012808d150600041fb806300e20f541d183a5157e0d944018b5126162c840f28339102d0d969a78b2f011a02141fa83f707760f8c20a8364874b0e8c02c80b7004a02140468a8300020fd41fb8063074a2b1455a853124ca2ab455a87c92b36111c55d88030dee4c2c559926b117622841ea83bb09de4bac0da8aaf03ea270c55b83e525e1111e9328aad156a0f541dd83e3082a2adc07681e303e90e961d187c900b202dc932802515060fd41ea81e7074a2c1c59a83670ace07d445f8b41114a0f8c9fd8b5686cf0d9cb0184471d4d0e96006802500b2566ca498085016e2a0c1dd83a50a3e14bc298852516522cb40f6855b22ca07821d2c1e7004a0164a498085016e2a0c000806300e20f541dd8567117e204445293fb074a2cac24d8b0d0c6a0344231449b828a0ccc9df43a587ee02dc5418059004a524cacd800d07aa079c2b388bf114a4feca8c87c924ca0214046800107ea018c1dd83a5082a03b40fc857b08c70eec23f86350c5a18bcaed4415ab36033c0688ceb2bea18d422c930b12320d7c84043a595fe07d459c43a380b24d3c05b9265011a009454183d516be2b0c5b38b33160a079c3e1853103ea2cfc06a836583da03b20fac0cd0cc2553a02cc0b71506285402c8001016e2a0c08380891426194c328864d03e90b560e981cb035107d60388a1713c607d49b08a1083eb281c1ea81e72b6622fc45293fb141a0f8c23f95bf2776280202cc0b71506041c50980630126009408380b7150600041fa83f707aa0eecaae8a150ca624a45088a17140e14c402c95bf07c60f943338a0d25e21a8498586f70f46281493588bf114a4bacad28a0080b3281c3298a172aba284449483d503ea283437b95551fb2448486988bf0b9e16ac45282d525d613bc4698059255507d61f183e90c9a1944329955d077617ac9788705244212746a0854d03ea2ca459b93eb168907d6ae2911f0a5e2cd20aec7e324fd009605b8a8302ba285405b815d008a2a0c03183bb12524cd405b8a8302ba07d41fb83a312520e9435087a90f4e018c0228093077600941b284152b810d9698281ac804b02dc5418001052e464c1fb89290d421ea43d387a10c9a19443298063008a024caae83f5077613141f28025034e00b48b192f103c2118c251854d2b6e126a012c045004600941b244c580c6011404983c7082b05c400143c7ab82555a1d2c063008a05741d28092874702dc0fa8001052e464c3288063008a05740498a831006199c66183a3074b05dc00143a382a6199c3dc87b72aba4a24ae094b7033e063c4a7897912ee4fac4be41f5816e2a0c0838a1302bb038c9144107816e0004083815d03ea52c414b920a83eb041c0ae81f923ea02dc54181f5018e25fc1d141f5820e05740fc9331011a0e2c05b8a8307aa0eec0fa8b67130e2c14561865f03ce031ca49959b01da50cc0658b3f08ee51c428f80e883eb041c0ae81f9011a02dc54181f5018e25741d1c3bb120d07d6083815d03f20eac3d387a327c20c9c99880850cee02dc541800100c601c41ea83bb03ce205ca9081f5292603b40fc83bb08be554406841f583f20e2c07180bf0db600b4085833d278a2c3a0aec3c7016e2a0c50a810723ea0e2c0fa83ab074a1e9c19388f9016e2a0c031807107aa024c009804505320b344f19525127e0f8cade84fb0baa0574a8041f5816e2a0c50a810700020fd4031807103c607d40498013008a10541d18002882b47d41ea83a7064e24fc1f1841519d6571450343c7820e02dc00083c70fb24e0403183bb0caa193ca4b8093098a0eac00b804703960ae43d985dd2bde588427c937308ab1ad417d43c7820e02dc03183c7067a115227dca0914022844a7989e2878f0f1c1f48107016e000403183bb261e23e40498017008a011c14c862f098a13ec27c87a30f660b4e16983aa89f7510c17d85c10f3d13160e481d92795))) (q (ReplayFast.packedGroup 6 0x252a184c36906d60c1c18491ee905b081c10491928c6b1c8c103820923261c8ca678635104a254a31ac7230412081c15981cb048257f437293db0e46533c4a98723299e18d416189388c6b081cafe85e90e46533c7a78fad048a18d240ac723299e20544a74635902a1c8c15d894f128218d449c4825902a1c8c15d894f08ee250215dc0df0ce60aea40ac723040e08248c994110f4a15b42a487f38db6579a3cfd55d01251d5e30a91aa86e3082c10483708e473f5c49644d38412134a382d63d027a21ba37dc20926624cdc36d829a815f006405746eb8df20514408884911fe059c1868721022a4f8a365c5db04de48fa357c34d244d18d60f484770cba18d22fbc5cf0b5a09242fb46a78b7216ac7a9411d84920472348d043209a3b9c4868f4e8d1f1bfc2f3468b8d1638c481f842b20611a2e81d9047086640b2109c2131e5d198654485838b06282a1d8ca570762281a31fc1651c7918d63e78858881b10344fc46258b76195a2f6c7db250d17463ed94608b3f1f446c444ed8fba55ba0ddc48509da06ec950432d8df20cb4390459b8f561e1a2cac0bd244a49aa1e5c74703d20f2a010c473004115ee78d84b71e0115c60f3928e89d701d423444dd8fae15c2226c2d905e910ee1a99618837b22144288475081206f4967440ba42a22f207fc6af01fd0efe0f581a903a205f21dec7cf05821a421ddc139069e0bd2125c3bb04ae092c79c43bb9ea209147d743b98b7253a216bc703063d03fe07f836305ae20b490d4371831a0dc21c9c5b91b290e2686e84b51e0907d622c95c5219610c47534153904a420207dd19b089a432c21d8ea6803300641de80fb12360a0c4108869292a102c22c8153034e447c215910e82a70efc0fa842b02a6446a0fac3bd077e443425c8f1081f70eec7bd83bd1efe3e2422b8019085603ec0fa89c081f70eec7bd83bd1efe3e2422b8019085627041dd83bd0c4a03ec234846b0f4a072c7a883ab22a1054e25c8f1480330ee481783b91ee22924038838900320e4c47c91f502a64924937933703f24f847e393db064e0cf4121898912e6257c4c09521130900661dc801909ba0ee45248595210213ac1218fc71b4e49bc1a092e1249113ae1dc83bd21960eec863857b0c4a13aa2bdc01907720ef486583bb218e17b40fa84eb92f6115c869438987723dc41dd90c7149209041c4908104d609c41a68fc721ca00642e985ad041e206440d883f22de343c16085f487130c9c1c483b909bb0e5485644379efe10dc741444d88661134758431d85b20c7c18e87ab113d123ea6c82432b4511762da863e88170ef41df8433096244321d7d02f20f23d421c4d2270031094e3e99594819b49a48748f29097244d2015c7ab0f09009e02c82528043148c4404019927600ac0108027003207d4066889a83eb0eec1de95ea819b03344df83bf0e0a07d4ada89af08120ef488141f5819a4b044df40fd8dde1e2a066c0cd0c6a0eec1de893b2bd656d2066c0cd0c7607d407e80cd0c7618d43af8153004e166c1de83bf0a9a22cc68340fd819a054c4c683bd071215044d689b30c8226ec49d868f135e4e3407e4389819a18ec0fac6eb09b9033634589bb0c6a033407d95b4819b18d44db89ad0d1626ec066857b13660ef407d93eb135d03ee1dd83bd0ba903363af8635019a13fc2a689ad01fa04f407d40fd8c6a55544db40fb8c6a26dc29887c30b3e0ee41df88bd11ea56043b640cd936615044d883bd077e32ec3d68635136e26b42cf8153131a248c1dd8469135e1bac06681e71276554c4b240cd819a198429887c30aa20e241d783b9077e15a40fa88bb117a21fc46688f508ba17443b6840b0d4e1b2c40a889901f6434421b8eb681f713ac24780fb01fa1fca345c75f0cee1a2c15186eb818e24ea31ac1f10aea18d42a389ad0ebe26ec345864113620ee41de83bf092e069c9da46358df626cc4d6852b03e21d7c1dd83bd0ae64c343d289bb0d1611a432090ff135e449c22b91168b3f0ef41df87470c69054e970815289bb0ee41de891d1359054e49d84dd02a5163618b823c89bb13748fa895089bb18944a185570a3e07f449983872c7a25643e486f9263e255432e84770a0222ec46684dd261e24da280c7c90ac513761de83bf0e861d2465d894c83fb07bc9e7415392764c7cb1e8625128625541dc83bb12b2054c37588fb126607f44a884dd07f9054e4ac89550c4a250c0a985ef125623ec49981fd14a2254426ec07101221d5a0a9c95912aa18944a1815309ba07f44a844dd928e25643e3859f0b1a0ee41df84770f3e158c89b90eb117e12dc47f91470e461bcc193966282a725543e38625128619742ab83b907760efc0fe895109ba294436280710a022524645815312661d5ea7989268a030ef41df86f70a02378c8ba875712991e7e290857b12991e3e0f793d88ec710d488247578e86145238dc7d92b3248ca382d1611365061e29181868df714f42bd46d78a92493a312c6730c4918d64cf8745116626ca312c3bb077a037c238462383a207240d645ed92560af449745eba25e438c25b913e82a70eec1df815309ed175633384688af7063c9c1456583d604c40d64555831204a40d6450f8d7a129227dc61518c9131637b833927ce2bbc39044a383de06b2249c4790c821592231c33d12d1111e1cf93808797) (q (ReplayFast.packedGroup 6 0x3e52496c92d125e04f45a1492f8a5a2caa243c487125b4b045a844878dc604c45aa9293163e07a43e8848722c22d3c362811515760ce48a98b0f05e62cac2918567117e204447f81670e42050437a82f1064124ae06e802c92530d0495d4927831e150c2b249258faa3f8c32987ad0d3d237e28f88df165611cc50695d516710b06506807925ce2bfc1608b5312471f549a6490f83d604c40bd49078192030435645978b2e176c2ec806f005906f6295865d037917ee3d987a50e7117e62669234892714c424945778bf615dc2fc48fb8bba58c2262c4850989210e048963e8033006442148f780325612281c0190a051b5600c86d491e30064b0f48db80324e121acc01906b10df600c837c8a1b006428648d780322742308c0190c210b4600c82d0836700640d940c38032030a244c0190911145e00c8516832f00640cb454f8032153a0dcc0190371234600c962a9163006499a460180321802457c0191ab1227e00c964091370064b22489980324be244bc0192c45223600c92f0910f0064a5a4885803252f2440c019153521de00c887690df0064b0d485b8032577a42cc0192499210600c9338905b0064a2f40e9803203a2412c01928ad205600c940481a3006406847fd80324caa3f9c01927991e7e00c9304824f0064093479d80323aca3c6c01926b5031600c80c48ee70064568476f8032497a3abc0191d911d3600c878c8e8700648fe41838032060a391c01923751c1600c874c8df700648b346db8032458a356c01922d100b600c802c8b4700642d146358a56197432087c10e8a06f4489876c8c631a8c15086312ca116866f78dc31b0236c43428c548b3b03d43558c7e8b2b1f6c3ab42d78416081c1a182d68b1f1eb4350456b8f8a16521bcc58b06f1142e199952086e31f241b840bd8f8a02f21dec65f0779134e050951a89571af428541db8cd2076a248c7e306c112060f4849088bf1bf4b17441d8fa22dc21ddc66b0839013e0278dc0875b006415280cb24e10e6e1998d5a86f3164cadb437186661ff21b5c03b270d0ca60c4955085770caca0a42a9a54a539a0c3c7ab0649020e9189160802f0ca47eb80832526005caf280ca802f082414d863b002e020c06582071fde3e9c1548953127224f415d92c508f2061a15dc08303d2061e960894e802f3f5c00b40d581aa45fa00bc08309a6020c94980170106032c152820725820aecb0882131a7209dc0c3836b064e0cfc0389613132656c4a90895286d7020c10586e306aa0bda1b4d4cb060f0ccc37588be85770da400b893901064b04105820924c2081c1b58d3904ee061c193833f00e20aec85b8857102224c4105820704123fcc8018faf06c60c1c4d293bf12c10dae041820b0412498410395bb1fe6400c1b1897486d3020c9608017040e26e41b495bb13050da64ee87d10106082c103818712da0da413c82f705ea01c4371811513be0ce444b4369830e25b40f487d1064e0d5419f929b13be0e6c4cc40178416020c06582a50b4200a400f801706d21f4c371926705f60bdc09e813106aa12ac04982130416082471e8f511fe6400c827905b006a16dca6d43698bd2020c065820b04121b94960818705760da417b83271272254c32f82c106d50da649c80830d8a4b043728187057617a406583690582254a0c3c20b0262061a1b5cc5d11e10da64ab86ad06722492194c4d301050c2601a945a81070eb404183091a7218643f94309864e0cfc1a983550652117c1b5836906f61f1410583710fe626544d383090b3a1be417d86c510de34ec1bc89a486530ca44ce897113c207943e595f707371bac42b43798fc21fda194c209053618ec22f87c506d2243c42b885506f223d4194876e86f3082c10487430e8e0dcc4b089950dd6269a194c45f06520da60f280c712490ca610586c505f60da4194899a86d3243c42b881104161b1417d811506d2530c4b7436984161b1417d83298d92117c063813d12890c2608a8961132a269c09e95af1345061e1a982f48107061c1cd8fd70612020c1b880cb057a15ac10482071f4e3d247f79025048e189c04d8e3507f20fdc80f90190902406a15dcaf9136a079c4b1408386e2020c1d6820704120de42c783bb1fae117c14d87f3065251fc15d83691e9a091c71c458f86f2082422f829b203a5164a3f86da81070dc42c780828b3b272c1bd89a08b1f0eb47eb856b92b60dec49a43bb93160dec4ba408381060eb60c3839b84120a6406389388107020c22f836b818e256a041c3790f8a020c42a88f506d6117c063894f0a6224f21bcc0cb057a0c267eb89288107082c103808307364afc0f2832712fe0c244b5436b8f8a0dc4104836b18ba1dca1b5c2090e8e0a64063893486d351647d542bb803216842c7859d0b2e2d620c3c6fb030e082c17b870505e9061e1a6892905764c7c2c78597030e58f430e42bb803e005c15d809286bb1f0c2b54329803e005c3cf42bb86ba0aea184c32924ba265a128c2511e710aee105834f292e0eec3ce4187840e2f2a065c7230196533c412882d12a5032e40a86350e460aec10582070412533ca089193056624a43d986590f4a1eb44a980cb03a6072c9cb8379075a1f3449c81e9126a24c42a88187070e082c103820920d23fdc1848fbc830f24e449a894104120dec22f829b12b6330c49e94dd030e) (ReplayFast.packedGroup 6 0x45e19393df291a38fa078c89f0e7502d691986f2807b33a40e785b91b8602d4221803d23ad02d664b80b503ae37840d38cb8816b073c12384b9016a10a45f98ce8816b06ac6fa824701ee073c25c8041016a0f6440493dc816b36c40e78247097201041e2886101e245ec08b85bd016a0fdc6e183c103be36747048d05040e1b2c2ed81ff05fe34c444a8d4d0d6e140c2d08ce8848f108c0d5cdc3039e091c0d5842b08520c2449641ab876a073c2da804109860f24435882310c206ac1848283199d06ae8be917b0abe02d408b83f71b8615742ad820b059635944898d971a8216ec49683b71c1206ac67f862f0d96176c16e85a2876f370c2ae855b125a36fc290845712610ed618483b7048e0ed21dbc1cf0b6a010426183c910ce239c368858122950ed63b389428613073c2da804109860c241e44247839e16d402084c3079221ac40691ac835724f46894117876a073c0208de9076e4cf443291db022e368c6b181ab0492073c2d58dc3198a0f7c67b41ab822e358c2038dc3039e01046f483b7267a21948ed85ab0356091c70188c507bf1a048f042479bd2045c6b18da3039e01041db933d10ca476c2d583b5048e0f7c2f78def23c234621efc1171ac6370c0e780411bd20edc99e886322de16ac26c85f127161a043558912822f10f46f483b511be370c0e780411bd20edc99e886122f6136493d811708ae0f7c005892e887b33746f48dc3039e01041db933d10c645bc26c88cb1a4d10a60e78dc3088611046b19187193d108e0eb8de11bea34dc6e443d99b86073c21584410ab6157c67b8d4119b90ede0e78dc30886251a1dacce9039e0ee441088690b7201046e1920310f641e41da8c9f0856461c6dd43b58abe156c0eb8de11a82073c6e183e120f212bc261842b1aea36f2123c1cf096e4a2c435880d048d0c263fa886a848f073c02091ac840700f48ef41ff80c209bc96b41cf9b8633a40eb8de11b0202d40e783f91bd213646db87af1971073e6c080b507f237a426c87b70f4e1a641fa81cf03ae156c2af8dcf1bea36746e48def1b860ecc354868117ba36c46d191870842346464b861f0406237466341cf926e3602077c6a90a1d02d60ef81cf01de25246c08dc318da33a401a855b0abe0edc0ff8c97048e36c46b184231bde025405a88012531091e1db81d71bc2157c8ac8a691bea115c2db843c83ff25246c08dc318da33a401a81ff03ae37848c3883d288e36146e78db109ae37d46e483b5197216dc35480f7061237bc21483d924f6367412383f322ae37a43f7881887b325246c091871b6233a46368dc3076e157c22b8a68861316dc1da803503fe0c221dbc03503fe075c6f08d8522b2373c6fa8dc90b6e0edc354894b192e461c41e8db109ae10bc65c8def01ee0c2614b8d190c4e026c45c8819061223243f483d924f5252e2ad855f089210c46f78d411b6125266368ce9078216e41fe83d5087b10f493d4947928e325a426c81b22de21324a3c55b0abe10ac6e6494587fa176430e458b8b1618724a1cd6b1b3234f24a0c035048e363249fd255064924f66cc8d0a9273018449c493b806a01541238076927309b4680493783ae45646f04935806a097423d49338bb20fc2498cd651b2d24be02091d88d9f00ec367492d8aba156c6a38d651b55244e2ae855b1aa635946eb48df849e092466547af807e47ac69845219a8e352422b8d42885b00fc68841d7885a147c0e781d71b1d10b6216851f039e075c29081ac8ab329dc2928a6e885b10b42ac855b08a22fc45fd852917cd148628f87af0f4e156c2af813d0f1235c46a092371b02372467c8db088a31144297852117e911465f4852517c910b6228842d1b6111466b18450885b10b46e144518ab6157c8e58def08a2325a46ac6ff0dfa1ecc446940c915307946cf486f8ae21cea428c79d11b506ee4898851122222940dd481186f623523e8c013003602a404981772bf51d6e02293548e2b04e463c45718dce1b642d145518faa194c437869e8a1f16e402184b713b5121e69f82ea877b199c97942c18db605ea035c06b28a5094e30786030b4506660cc875b2b1d061e298846c82871f64af84141ab220b6437d818681ab4a4c58f851f0a92150c5a88b4f165607a41298b5308da22ec45480d515fe48b41608143163103569498b1f0a922d440f48b2b0a3e094c5a9846d118223ac45d847901aa0c9c3e885510a862d3c0a083830cbe0ef450685e903da031c9428b190e92233437a8715058e2d52160d293163e15245a881e91656147c1298b5308da22ec4548543169e48b458c92e3080e45b2129d293163e15245a881e90fa22cac2a18b4f0a3e2834aea8b3908e615a445d887f11524c9497d8aff25522c620b3c1eb171206a20a1d2fb167103562a48b5125262c7c46f80d505822c6206ac543169e152c5a19293163e15245a89487117622a4595851f25f64b8c59c8407141a01e406a4141a5262c7c08a8131157607944968b2b028615242a1819d03462d445a787d1253a22fc45d88111152094c0b38141028a2c3c1c7950b16324bec59c94331419094e55d832706720cac5aa8b0f0e06094a0a1c13d090e050c93387870a1e1e2c91b8b43125a17aa0a1d293163e121c3c5865316a61f3c595892d02622aec08a87d30fae2d545a8833908f215c491e81430fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26d44a94b4387f600045a0d00d200e110c7434833802e02ba393d5fd0e4e10ac4194b3f85c20dca59bc37b166d2ce63a38b378f8a2faa59acc2717560dec5e0436786ce3b0488f844321c52cce140896285d30a44174837489cb139417d4b2d8b3218dc56481ce95872b0ca3c46ad8d5a13e2181c0a9052900a60148302935f43bc4d790df0fa12cae36f888c8ad31f6c2b449bba8860bea300c2990d4603ea184c00d061115a64dd869a88171f0c205856885a30b444c742a78c02073a0e2c1c52101016e153805a9107220c0e7495984da09ac4ac4b279eb23e1c7be8f4101fe3da2592c6b502252c8e44f8dfc8e6f227c39b8775039d2c8657d9010963f182c2d14b19ab3603b419280cf04160b6c0164b119cd23e5412c9054891f123ca994b0f83ce3802583d02f17e63d42582c26704b6388257fc00115fd092e125886296073ba457fcf51123640ba57dce4904b23d8a57cce4b200d252630a894895ef04a409d802c9377198c33289ba95e709741228e2e90db0a044368d7c95df085c11c83c5801e0f120afc8b102bd2b9617d847d895203320cbc19708f922264448ae51cf92b9e55f8b2106562c4208bc11727ad12560ab8494934b1c244d24ae5911239fa4a9ce87201a4054803802712a63e9256dcb33156a2c349dd8b2e95b3248471b480185b620023c2c0170daa1e1234cc7d50d321eb470b410b8202042c2714ad78df61b6c1af4ad19fba395c7e54acf8d5a1bec56447179f8610d47e946278c4e026c22b87171c112b2e1c785a3132e108c0ac42ab96362cbc59382ab15f92b262eb870e9587259c9284abb8d7e0bda22cc459205d2ade0208ecc907b51cc41e8acb15ad20f641e93f6955f265c9744aad828a512c8a64a9b83b22b62325c1d90c960ae2542d39523292a0e4cb8324948b29141394495892a13da537d48906064bfa528c429234d292600681ce8e4b1f1c39245b98f921efc61d45b58b6a16e498b8fa2948b176c29049e18ab6157427149df8866444a4eec7b30f4a1cea308c7550eb218424d3c5d92cad075e1c681cf03ae269a4edc12d00591cde44f873689cb510c27249d98faa1a6a4e9c6ff047d274644f85d0939b00344e042d18cc60b44ad449cba4ea08fa2c7c7a10b1d271e1e2852092f709dc13e833f12f527064cb81ce937f0d0c2b8873892e30e4415a82b700ca26ca0bdc01b12e1049e06d812702f526ee2b88f8093730e7c20045e3854a032c1c881cf0572265c2f1823c936f19a415280cb07221f6c44f81ce936b00041fd49b3878a08f24d8c4bf0fa126be3e884c321dd26b6089802c935318ac4d3c7550b4525c600889709107220c38485a2934b0fa42f349a394ea27b452b82bb1469262e5c2898b179926860f389ea933f1f84350499d94f211dc543499b821648c241ec83d06662e0a4ccc4c30982438a4cbc70b0e0e168a28dc1970a3526568dc94d68e571f4c15280cb0e56084436a49938e561cc40e749918c5e168a4c6d6092a0d255e133895693170ccc56d4977802e1c144bb498983d606a24c3c00d03552616522802114bd260e9a989d29303347ca53497f92ee1eac1634897802e1f5444b87848b1b178c2c64885802e1f54442869a92f341ec4bc8e4c92fb085c0078423063600942d1497ba8ce10024bcc1651df925de37189758fa61e124b9c23d11621bec0d54971803a23424b7c1d312db072c0d6496b834a067c0d5496584da49524b1c55b08460bea4b0ca7514d61b2453b495f8dbe0bf2174c2e90b45091e44f824692bb0b8417b495b84d64b624acc94d0805255e2d594a292ab05dc0b881aa92a7173c2d58d2310f50f662dd80170bfe1f8c34a83d892a307e4076494f8622519a4a6c33f28cd252ead0882492931f6ca6886a0928f0f1411f49439a561cf42e0889e87b30f642d1493d85be00b249bc8b1035524c6082802c925f1d943b59028925b0174a91491383a6076408948fb871a0b7c2af802c91db1b6c8e948e7899e13da46fc1970a31232e0e681dd01d923263d187b30d3d201e5e88acf100d23163b58769225922e651482bd14c122562db949c90d74fcca3c46858d0a23b2433c6ad09ed219616880f090c740447b182431f71191e3b5864690b7446c8378ffd216603fc88147ef82de05cc3f7819b079120f61958339171520367578809a59a410421590349003055408947fb8fb6185c94347f59a7e1fc209ac125026a0eb23c6c78d04b2096c73947ef802e157c3cf47e980d201940d5466b83a646fc8ad866b08dd13362668d668fbf4fb40aa84ac8fa31f443ef8f21097a3c0a3efc4b109663c323e8cf071e551eee06f94988f6f1f24a7f919909351ebe05481aa8f4f07bc942478d9eae418c1308e428eb70cfc42d474d85625772035d39d1c4100f601e806a8e8700f49aa46bb807a1d6a2f8c03d11f5168601e87d0878f00f41e34025807a009220ac03d0829057e01e815e8b0300f43ef4211807a08422afc03d2b81157601e96528ab700f4b254521807a453a287c03d2c29136601e965c887b00f48da4429807a5212211c03d0d75042e01e810a880f00f43c643df807a4d5a1ecc03d26410f2601e9206878b00f491d43b7807a43b21dac03d0e990c2601e91f8848f00f43a141e1807a46720efc03d235d075e01e87fa820300f408041cf807a1eea0d5c03d03c1) (ReplayFast.packedGroup 6 0x151403094410cae18bc1ec4bbd810a0fec9d48b18977757fc5d8c62f053106de2cc81b69757005492242ab94e617bc53a427f86be0e3c1938007002e2eac2e082990c5e265c317827f0b8257fc3bd87750dba073c03c835917a621041d895bb05552eae00b8bab0c9e0d7c32a8997015e1d7c00383b11686416c7a88eeb173632940249295209e13249574bab800e0a6431786570b8626d414c8b9b0c5e581223ec4af08f92e1e7b19081202255ac83c4569802e15a259fc1d1167d2d0e9298b42886f246c21b4b6f9f2e246c872448789c60bec088848709591c1e00b8b630e0e1c2c5b6c88d27f92d0e5d4804701262d8c17694cc967f07240d44685885e1a12262c7cb098906ee29481ba91331efc44c4503802e140a05cc1e50171153e00b854e80e70964039494b8d2a252a196c7cb0659236ea0888da86b3005c1ac450d8b1214322a9c3390aa521de386887686f316641bc47fd802e1ff23abc0170ead2be63aa8b3e8b731f1c2dc49e180864f724a9c08b0102252600b802c878b085c1e24899866656ba3f9c7c727a902e632f80b8832306446b04073806a01ca3ddc2c316d9143e3e392ac88ff11fc9c442d18c52143a12ac255273103a600b80e883af56343f9405b9dc2401c7a395e9202d0066adf8b2e800f20cc00380170ca2075c022809300c6016c3ed861500321a842c982d0885b173c2164627834a189a02dc83303ae0114049806100c6017c003931f0ca2193400b805b06be265c4e1888d0bfe174202dc00710662ea40eb804501260a5c0308063263e005c33b87bb113a009c44c89191f7242247fa805b20211eee003864d10662ea40eb804501264d14212829700ba4a9c030931f07f227843dd8301170d1eee84091c32119189e0cf86ba8ba3194400b888d0ede179a0ebc0070ca2193400b81d70c2a006444f86d90ba10f6681c8ff3208a40f43138fae83af001c328864d10662ea400b81d707161f8c14c931d038e1eec34a85ff07b22234166855b05a6494c71186ca8f774c740e387e3002e4c2c0dc866912ce577217cce8d208a10c481e41d785f2001c328864d002e0d7c4cb81d7129201241fd80010f762e6a4a4c35f10662ea400b809315ae0174030919516dd1eee1fd8443800240bc74684432089075e3268833002e19444cb838f17521a5c34a85ff03be22340eb86bf12c60b349298a8485f3001c4198ba905f201241fc809300ba4d14030919512d2227441980171132252448c87bb060240423ddc949113a005c44c89190c9a1094245d0911d3610c484642f992d2252400386510c9a19dc2458ae90f760be41fd895300c64ea42f2823d24e62eac21342f9800e20cc245894915d2005c34b86950bfe223417c830115872be47a342f9872205ec2ad842305f2024a3ddc949000e2ba43dd83fb00024042245c8331292001c3268ba90916109440289e107f6000422c49e18c9a20cc00b86511232265c1c786970d2a17fc0ef8acb02f6223435980930d7e0be602382f8891720cc4a48007002e4d1404980470f760fec5a183e51232122c44647bb90664d1404980470cce194432680170d2e17fc1fb888d29321eec0ee8acb13c2157448c8ac2975f20141809009201a402c7d286271fd90c061808a068e331c648424bad867629925d5d1c704624dca5d4c01323c92e7e07081aa97373d44725902e8ee31dc48738ec50886448a172cb9b08820b925cdd08f0856425a5cbc02d05d306441744b95833606846ae4b938c72065c47b4b9183d6414c4764b8f818200b25acd0e321d213047824ac3a0221e4441d486f96b221ba431d44305224dca003c69d07f20fdc30585ff000e022403f886305462e3c0ba817702e220cc05882810f06005c2af802d11620a6c1e382e9158657742344b8f8546001c03f80890536005c050802d024a23b22d0c0a50b41218e34e88c9000e01fc044860b0bfe005c3348815029a218c0ba8b8f0a1a46542d181d308ab0b8c22a8112971f001c34e88c910c60d0436548638cd201fc0448815002e218c3658b89a32a2a6e09a8a9a90c7008c3f940078d3a182c00b800710c62404331876f263a0a8c14d81c712ce0b3a5c3d02f1ea2092c83c48638d3a0fe400381ff170e18541af891910c6262a5c3d31f0d3a001c0ff83f907ee182c2ff88c910662e1c9c4801705362e2415180450142024c37d801d299a270c17782ed17162b96572883b9076282a5c5c4e309ce15042564b89802e0a8c02280a101261beca6689c305de0bb49288b079dd220345834b878d3a0e3c0ff88c910660c8c0e881c90d760a8a003c8330cd205ec0034b258d6e2c925c2c44b208d2e0e12c8e5c86430c84ac686fa96f7005c3cf898896f355147354b77a7da4ff4383888c91c3238432149b1896a26c4870444f889e3a3c95b8e8a889f2ddc816844f20952dde224844320692dce12b8e3c96e3391c12c8f6096b32d6421f8445210d2d2e00d823a95732d2c58e83391571172e2e58f5e905742448508e9b202220ac7b14b6f858a0b321f7c7bf07dd2d8eac6889896bf186413e4b59a12e41fc22590929317054c0e24185830a262a5abcf6312364202123c2470daa5092174c01705d20dda437d0a72106110484945fd821a06aa1bec5fd0d2e19341be886e96ab01ec0624b518fb61ce25a7c64d12852d1600982cc92a7)) (q (ReplayFast.packedGroup 6 0x1e3c3cb8198810b0a8c0768359002e000403d80852926141c14c86a30a6a4e8c3d688f68a0f03b41ac8007000201e406788892bd6201412b85072af6537cae24507819e001c1ac80ed1196000430083fa899b1a8c14c4359819e03b422c862d0a0e48a20ccc00717760bf45df9253004e2852076cba9002e01e406780070332000410993a319d6201414c862f008e03b432a86e301e31f4c07840ed800e2eec31280ec808f0a64317800704260e4400b8919008e0d6417e4047808e2d0c132c7b3177906665d4801700f2033c0038459168218b44388265059a06649a3891904a6133432a889f058d13365d48871268e005c3168253074a5102132c0cf17521164675800727461d8422383f724a60992227c76115f90f6651094d685a7538c5d78ac080f30a8c1ec800100f20d4400382d326621e5c1fd42d387b2000403c833d06a20fec14c8ba90716001c8f885bb0f2e561c2eb87d905a6273c0e743d980f2033c22784590c5a0f64283895087b301e40678459089e0cf45d48ceb088e1eec16682ed0f4d01e603c82a283f7117c478407980f20bb4023800707b207ec43c801700020fec380872d0e6a180c30782990c5e094c31287050f0e1b0c2a184cc80f3001c06783d910f200040fd82fb002e0fec436872d0e6a183c2cc83790d821afc32b80cd0f0e1984465807890db0fec12982d10c5a21b243cc0cf089e0f6443c82ed019e0d0c3ddc29908b21a8c0568cd3088e1eea45ac6550d9d21e600383d903f62c0a3ddc8790599111e22393a288232c04a6f8bb30f7611cc5ba43d987b200040678007116a104203cc079082922d61af838f07f60a8c300c58b0e3e005c8f88625104a175c20a85350c01110e02382ed15610d662e08bbb0ef61dd41ac89c08823001c1ec8213175200041af9389002e0e3c06793a307f61c7c2c584251d4647c431288250bae176c20a864b16860c94177847d09ce19821ecc0cf089e110c1af83d9053201ec20882f3002e033c22c83fb116a02b446b902f2ba62bfa1ecc299019e001c8f885bb0bb60f6405684588823033c00382658532005c22c83fb0d4602b41f2826517761b742084b4da05e3d445e1891a8887033c227844306bd099671182fb27020992221cba9019e1164675887103320b3422193a286db0db4363c6c705d508c6146823096631c0c0eb4b1ba7461a8a58bd0e51e4a130c8a1418d831a0c0a380c7011f3e4f1cacd8ba896271b2c1cf83fa95fb334c43c947895832c4c5ae93bb15812ac65588212819f033c1514ab197562ea404988d10f6653322c5c5930b151f9625891348bf72ac41bd8ac481732bf458d8b31156a02e45864247962e2c741bd8b4c81db17ec17e80471779033e06780ed1792000412385c3178d091e00380cf01da1e3c5e4801700020fec12386d90fca0ec2123c0cf179200041fd86030b76001c076878f002e27741d882470fcb094c09787e49793033c0768b9b0b860fd45e3c3f91bb6263a123c599048e195a5e1d05b205e12f482a4bc184261e745decba9175623441094829a60220a4a9442c385862982076c83301d92d9672584bd1f352c8e8568e4b1ed51cde03c887481db03b40678351000e0ec2367c7d30e6d03b641980ec87bf4ec432b43a784120444a2182ab851e00b20fdc6e3177503b606780ed0e6a1ccc30183f91752005c38882ab115e23c418287870d4a07ec77481a3033a0f7a155c00701da080e14c862f0c4907ee0fd8e791eae080c7a541fb9c963a24367903681db005c06780ed0dc6193c32a8b2283f356ec1d340ed800e0a64076862f2c0a0fea076c3f5173503468718e4b1f29033e0fd82ab27a648143d0801703f2524c07680cf059a0dd416f808501a121ce5b28a14874f538c822422184420bd2155c1fb053218bc4399663000e0aacaff82fc855707ec14c8873074e1e8c5d4804724a62d8c1554baf93c628442858a00970f2aa415f8a2e96cb2a9c15f8a2c94430afc510847714512d4e8698e4b1f110ede5a98b6516ba552456042d38fb20edc1694b19908211ba576c79d05712b6e7a78e4b20592b0e7a49079203121ce0fd833d05320aae0fd800723ea18bc5d4838b00e221cc3ec83ab03960edc32a82ab23e2561c21482b9139f1d441664873800e01c432b87970b0e48fc155c873273e281c51a89ed14e20aac3db43b78fb22eac1c5925328322f4c1db930f0b021dd417d4873abfa2b6a00cc873273e273c00c8a350f6e29c2439cadb146a27b453a837114e100661558018905704dc40a43d9802e524cacd89c307b20b343ce874087b30b641ba87ab05890c7e90883c484ff4a949d441fb800e07ec1ec83f9063e246413f85bb2b0e47c42ed87410fca2b0a18fc00707b247c42ed85d90bae0fe438f85bb2b0e07ec191831f03b2566c16c82b908de2ea414a8ae9084a2eba1ecc3d903f60fd457490a12112173441542318462168a1ecc1fb15d22e1a13fc1fb000e2ba41d8901083f7001c0fd835f0b7647c42ed838f05a211fc2eb83f92b0e1e5c20a827f00f60214acd8b1927da072c17782ed08fa2e6c15c84e710e62ca213fc35f168606c20fdc27f06be001c1ec81fb177a012403d92b315da1e8c3eb80d32c0a2c642c8895a977b0f641af827f03f601ec95987a315da034c5de43d984fe001c1d88b9b0b860fd4024898f0126) (q (ReplayFast.packedGroup 6 0x1f9c0124007801a005c023800700320394071810116a900660038707008d001e02380c700be01ec00c85bd008e001c02280bf2c7a1b645e040bf808e0114049805d00c200642de800707ee162c58c8aed178201c40238007008a02fc04980610a6a47d416981992b5501ee03d804700320fe40d287a680f70064023804507f21d0c0cf87a680bf011c02f81a1093e011c02f80e5175600641fb807b03923e7c00383f9076e18040669231094e1af42cc80e503de069429f92d280bf011c132805f16aa04043dd405f808e1c1c00c83f700f6011c022809300be3e7c3a18bab000e0fe4085849f031e129c066963d0cc1042e00c804707f20eaa03dc04700f606840854535867a21b2085c04700f603945d58019000e162c1fc810b093e14d491880cd0c0307bc3304535893e011c02280e50032001c05f83f7278e1ecc0f78bbc80f7011c132807b02022d54383407b808e001c022849f00f647d48c587a5018e2ef203dc04704ca01ec3dd8b5480f7011c02287431756127c08582650032001c2c580bf07ee0fe403d899b019a19840229281033e063c33587a52b9611ac4688198817f02fc5d4449f80320fe4581410b808e042c0728707008e00641fc83b7834a139a085c019008e0fe4022826502162d543a1819b008e00641fc826502162d541d5c62709cd01ee9c4807b07560bec3d187a105d649049e3426583a6038c35d4019808e031c00c41f98d023bc200cc1f92c7a00620fcc007008e01140498063003201741328c13076e3e045de81f8876f1b9c1db4265808e0114030809301ca038ca0d8207018a13cc08082f5008e0114030809301ca038ca0d8207018a13cc080801904ca48fc1cf858705f60ede374898e84cb0d0c00c400980124ea202cd04508be415a00cc047018e0164913801900b20fd41328047008a024c02e8061000e47d403892810f4a05ec237833d0c59099600c8059000e47d402380450126017403083f525021e940fcc46f03f10166023804501260174030801907ea21c40038bbd042614d433682b31d7a0a5c1db826500b224648548b3d2122422422b908c876f011c022809300ba01844388019000e084c1598297177a1e9400b83f517521d049e38071064e180470883b125aa127cad594d5076d21c600c8879000e20a4023804501260174030805f07ea189ca318f3b13860c74438487980320d7c0038047008a024c02f806113860fd41c7805d1752005c0a0862728c621c600b81f908d64e8c237884128f2170c14d486d95ea2d8a429c04124251f46279802c8f7713cc17d45fda0b240bc220904489e704242fe444389e60fea0d9c2db05e9006600c80c7008d006602381b307161c1c00c42d385a621ca00cc1b3244e06cc00c84428e4f26943824019867a011c022809300c2017400391f50716017c0318071250207bc3d281ab0cd605ec237887300321c9c169444383660e2c3dd41b38fa206cc22182651232011c022809300ba017c5ca4443808e0114049806100be005c176835f08862ddc5a147d18366011c3e8870710530e3c48c8d208fa306cc023835f071e1c1e022819b03421d0a0d9c1b30fa2011c058828104ca24643138ef716ae427c25f908084cb011c022809300c2017c5d483230e0e09923e8c1b31e760e3c3ddc7bb008d06ce3e88047008a024c02f806106be270c0238045012601840319389071e017c5d580170c4e20a45c58d6905de1bc40c78ab1299a4fb40d987a30a2d20a602380450126018c9c4882915621984177847c9053018402e80632712017c00b919515ca0bbca6693ed16d91f46023835f071e1eee31387a79dd640bc82a8f51097e246a3a0c047008a1ecc44e8bbc8e6f26bc3e884c113611b3e3ee88f28d8740bc77584bf20a9196e7a483e1203114fe5d4853508490be617c8f888a6b00049d18212893f0f7c1fc804901260184add4411882229c2245c49f0cb5117e3409058882346e453943df942211e4509416982d2079c94643d9a05a3d3c82695e91dcd0f5e26c89b286b3117c3ce86ce85f341e486941fb820a214a0ccc3d929bd050e23584692746072c0ec83d6825f1d4414a40cf8c6e18cc4c9407b86be0bf203cc4491d19011e151883300f601e42e18007008e598c2834047800e01e40248ba906b2024c03080cf07ea0fe42e1898f00f6376c1098761008e122a03dc079019e0fd41fc85c3131e001c038832702860d0c1a886e91f02066403d959b2af614d47cf812f0e821a3c17c8017160210440fd841d1fb620a4ab642f98dd23e0434785c305f2005c0fd412f868650642c6812f07bd066603c80cf02860fd41fc85c3131e1ba47c083510092001c5d48093177a01740cc45079762195a0a1c017015e141c03c83f507f2170c4c78049000e2ea404980610c020cf48fa82990c5e195c3af86ef0d861eb429f814310e236dc264892d275e538c380d11b224a3e246528f148d870124049805d00c20fd41fc807102f611bc316c873275e0b4a300c09300c2017c00b835f13862f0217cd44105f1141e03c83f506b2001c06785c30e6e14d426682f886b301e406783f507f2170c4c78049000e2ea4049805d053218bc32b81990a7e21c417c419988de33ac17c40ed8a8e4aba042c7d30f0d01e615180ed010a01e400396630f1e1e5c4da40ed810a01e4003966327c2) (ReplayFast.packedGroup 6 0x522425387f897a30c9c1a986dd161e2c0c5a6c1a716992c3eb088e0b114e2c3cb094bc980ea42ba5e3c46703552b6e22c8ada95ab2b54a3c47e580ea29fc2f5800d0fc92f16052847088bb45247b7845d1f212f0653f8b028f1b1e347d08cbf1c4d26e64dc8bca84ff0f7c208827f17950ace1d682b2977b0ac440a40ff9df63b7c77a8f0f01fe3c4a5dcc22500592ede17082cc937726ec2714bb581520a625d9cff107c23cf20afc13b02bd2ec625280cc8e4f1c9c44149f393ce4bb44f94baf818203241604bad8f02493a09ac13525bd2eae8f182b89753099c12d8e1c848f069c09e8bc3048d2e960d7922b06052e8e7b58af3923642b2349c6932315038e57983e101c642b2579caf31ed52e8676883e11e091f7e2c98d650fbd12c6776904f096240ba081c10320412e7e13b894d08012e767a5903304c238da5bdd27d16f51f4610b800f04120abc112828b0fa12e5609e82fa97170304064802c96ef40bc1f08f5096e703040648b7295072b5c541835e96eb1dd43bd86dd167926ce10b800f136525364a693a896e707ac3cf82c096db11ac23480dd1ca129f67ab9079206d26563f48315173d1046208899514f92d5e7a7907920592d562a581b08a4309dc1a48520958b084c5814abf9cbe3d3c82482611c75049e1d682b681af0acc0e581d901ae049a55ece1f1236393a53eca7d08ea535a292cac5157a149455f4b4f8b721f0c3e68c3c925703644954b4987c2434a1bcc2ed06f1166e3d1859a96871be463e4b41a7da0d7a59ec3c511e106760d1819d03551b362db86cd23892c8617d87f501992c7621491f08f0f005c32a87050f0d2c0637d832495a71e4c2db85ad21e51c9e3d68726863f0c7c11d47e58aba48d22f5c7e50bd524fe4cb893e8fcb1f9425e8ad28fcb1f948744aff97d22ed41bd8ba08d1b17bc3464af58bde460a2cfcb47163a2d2459484790b3d2bce7c98f431efe03fc7ad4af186ae001a168c2d10c492bae7cd8e4b21d11ed63d587b30f6a220a572c341000d2b4e25990dc8feb1fd4a214acbab8a2d4a1b7c0ad06de0a5255dcad306f62baa542c217001e06940cf87e9136b06940cf83c68f5f1ebc0b34255ab2e0952350c7a90d411c763e4871c90db26d443649db807a06ac052802c936b04c43d74951932e4b72436c13102cd1ebe06480c10db648e238cc0a50f5d0df64ed886c860320cc180425586fa095400b8b4f06fa1c62414ca17140a0dec50146bfa052409c3b2902286fb095400b837d0d7d12de25b900e8d7f095430b895084f72aec4e042559066095435f827b12d209a443646bf84aa005c4b48273123225442ff860b0d2a1a5c326888d1596265c4e686bf1509201670984c31cdd16ae1c588288943280450b8a1513c628443df836983ce0da21dbc3b714c1095640282550941127624e888c894309ec2d54255900a4f4433b89b515ca39247dc90812142128412a4ae5a00e3e9480a8f470d4e51aa4dac29713692b065088a05142e204450148058c3253dc2ff8805232620cc80884a113fd20164da86970b761a5400b862f0b460a5c41994f7140e32244028423089f02b422749b58e3209cc4da471984f625422e5c531081516ae134867710f61c642e585ad0b5631bc8ab487b9066281a2d5c821103621a48b785f50b9e3ed47db887b1d0909562d5825495732edc90b8bf895671264a324ab1963a4b445a3493d91fa1c72474c8e921350dde83f90791ec10dce920893d06e501be920837305be0ddc01681d103a601ba4d8c0c900a125464a8869c935f03244d845fb8bf62aca4a8c615135e1f8400b920f156216fc2ba955d12a2072434f89192ac61dba4a8cab10b7e26bc3f080170aea07241b0869f0ede2544ab1922e956326bc3f08361136a26bc90785752aba072446489190e860c8a4dac9af0fc20d843a189b4949f2ae4578891506762f12510c55b083d276e4ed83351759276e4f5833713f5273e334882a936b09447248fb900aa26d24d7d597135d270617b8d4f05f926be30a89ae936b420485181532b9126ce09483b4936303045b149af906625a44d7862d10d9127e24f8a56935f17a4851862d1066005c2a88a11142a278c50b87c32a4a41ec3b587672805266e12b82631c3d254672490a31f723c7c7b1492d885e111488742e5ab7e28420b6c2e5210e05b483f48f3a0ee41e47ae48d9827a0bf21e9c05507a5234610487a70ae10f7e1ef8a069197072c93c48b587d601ba383ce19123638da31fd0110c7e3baa316cb210c5a2c841318706916711bc06e92d684bb3d3c71d825d201921e621485a284a30944a7b48718b7e4952436c9e3142a0ce450242878bb60a1a3ddd3a908051ec612987a78c6618dc0f040098012100a3aec4f305d51d0e9d483fc8e83510c270473183ca42da09fc13f13b51c1e71e825d1ea1094657982508d7b1fa496b462d96e63882128c2511c41189e42084688c0303d407b90708a7f1b8c3d841018e62156c080438981a20a147258388825f18dc0974535974a2ee41bd8bfe893f29842398a58876f2a941bd8a4e87572edc5d1837b17f50b4e2d6824911b1099623a8a78833332ec459875305d50096012862482173e4c76884bb1f3504063ae899281cb193c45a40e3a0d6437486580ff1ff102fe3ce841480f70b745ce405f8ce657ba023d5ff0033)))) (q (q (ReplayFast.packedGroup 6 0x10741f186292bfe0f6620883d8883b014c0fa8089013605dc0b880170f72018caf78467126d07d60298007011609ac00b809b0c521ecc03180292bfe07d441883c300461ab408888d705f50f0e045895306c70a2c15941f5813600a431495ff1f0206dc029800704821774031805f00ea1074857829703ea0cfc09e848683eb00a404d8053000e090431495ff1f02018c02f80750bba10748578053000e245c562409b80a610ac04d835700a607d404d808902ee05c40ba806300520bbc00b81c12bfe18bc14c80b10502157c01688b10aca132c08941f58136014c048800102ea2c0a04dc053000e0d5404d40f996923e2204dc053000e0d3419f826b048200a4038832703ea0bbc1798bbb038212bc14b82b50b8257fca20861f08862ecc74f865b14fa1a9c48d8adb07863d347a2886101360d8c07c4a7d9e9640ac77192192001110e36296131c1656c40a286f92bf24eb4b0841f580a6001c13581f5052e0ad4058834d067e00a40388327036e29f414082fb05962b1427181fb090e110c4a9855f03c62c0cb098e0b2b624e441864ac580a6001c14b834d067e2c845e04a7d800e245e06083658252254a0fac1f500a6001c19f826b005206dc14c82fb06ca118448b82cc88c30a3c16f895283eb014c0148007048209ac1a68ac505320bb422781f5027a11844b08a7c88c3382c2308a76961f40cc83c8f52958b005c3ecc89b057119ce33980170fb129be5c9875128f11f663d6866f0719030e49580c308d50e3614c838d08d6050c174892a805300a41fd4727859a1d449e4402980a600a45788355005119d607d85f199a60a62014c05308564b04014442b811e023400343a984820eba014c6550c9e005c2f88ea50bba1ee43d980530752018c215800702e205dc04480292b8629bc4588bc7190900a602986550c9e17c41d4842b000e022414c80171d4a17743dc87ad00c616840148b972bb910ae32a864f002e3a942ee805300c60904135808b0cea0a5c562841d075e4114817842b207919d62ee82990052107485740298f66017c1458029291117c6006801700a60ea403185f1000e05d40bb8089116206b43c08b028be3014c32a864f07521c9c00b80630482022c5878675082217c4661868b16ad1c9e1358ae516250ea696083a888bb51640cb918e8753014c000808b04d6193c32a845d052e1c9c00683a88e4f1774562807487530a5c0298001011e005c048826b0c9e19540388327056a19d420883a908fe1c9c3de87d917910ea620883a91c16584cb0893b7114d19d6029801707ca59cc4788abd12a511760298001011e005c048808b04d60904031864f0caa0a645c38675161e1044351838b072211725c3c7b300ea3a941458a6f00bd2c3e14c80170c9e195433a84110d4617c407d82f88be31de43bf88830be2321233ac29907ca4e04382838d22fe036449582e90599155e2ab93c289cb2e1c50b414b929a09da029d5f3080a19d4312862b0b7621d418484050cea1894315862f274e014c2dd9441029606dc00b879704da143427293ad03811396120833f161e151c09e84e4961f0a648fa8b0f14fe408457f8b9b034e492c7494b9ba05e2b6c1ec4b0f9642069c92585ea95d7132ca244adb87c2545a562c2b505660aa43d980288ceb4b0402943eb8fae0e445768415039615ca132c2651511014e33a80c715d610140298ac5080a014c312862b0b7621d4184840500a619d431280c90182005c058879704da0cfc28687e707fa0fac257813d05022b6a1f5c7e7002e070458783eb07c600b4208812907ae0f62587c00d00492bae029840506a60d5c3cb4ac587162b1256dcac907ae3a7a564c02507c61042562c34d05a12946731824d1fbd25b612682431c3d1fe6a3c81428e5b005c2dd85e90c4a06dca20850d0c4e10445874025836e2b24012406780ce038209ac135057119d62028053040511865cd8aeb0d9229fa20ec4610ce90f5eb08841d1791014e02987d9071610141eb872d0eea2942396c40500a61cb43ec8bd10f0d1cb61eb80530fb20e2c202877908520d448f844a7942252bc50943d7869a014a1c6c01728f202b45cb4053abe6193c202801700a61d449d39577052e0f5c1c682e104a50e36abb838d0b7647c4ac385d7082a0bb40d843d780a6005c2028607296623c20a4c46f0cd625b2042c1a70501014e02980170c9e10142dd8bd30e661cb4457860304a602140a48297018203240d387f915890526202801700a62f4c4578733010a1cd4933864f04a61cb4193829926f60ff40a483d704262f521ebc29926f6152c32784050b760a2c9c08411002e129c56d805105f61984537847c829305249d4806d05620f5a5eac48f215d2f4e8f88bd18bb20ff25e2d38105320b3456a8bc497935844705961306d256c2029cbc900a6101400b860711e2186c2f483fd0192030400b8abd291200b45e883e708212f2602980c901820a5c20285bb0c9e005c30388f104da0ad43d987f8957b1b7417188348ff30ff453782a880a7101400b860711e2186c136805288bb0cfc3fc405385322b5402982cd014a0d4c19f845d22fe10443fccadb2c22382cb0995b12b9e0da222ec2411791014e14c8ad5002e0a2c9c0841129ba090419f86dd15b6129c02882fb05c6510c01680cd00a6117455e44a7825204ec09e82ed11b6) (q (ReplayFast.packedGroup 6 0xada072c02900320d540cb80e505ce1cd40fb81dc85cf170c16881cd07e604840298d2883ef00a4173872705f61de400c80e5032e0d0c1aa801700520a640fb8309104a252c5db82e107e602b40a141f7888e4114609841081cb005c00c941d1f02039419780290b860d541a180d72872065c2338c1307ad065e01485c30032005c1aa83430426035c327839106b207dc0cb82e78a964d7a0fbc7d303bb180c3c341978052170c00b801906aa0d0c10980d70722193c1ac85e9113e1c9c23383570a3e105441286a50532196410984470e2218ec1588c131c0a1d7c2068411032e5494253419792da29443668f3681af195c19781b70a1a595428140399dd6416c2609054805f074c0cb846a803300a42e1802f00924a549d6872705f600641a080290b8600bc024929500fe05dc0b881dd07ea058400b803901ae0a6447d94430d2213842a5805281af0bec00b82970c5e0e9c32b869109c210443bc84470ce62e4c23440398e4e0bec01485c3005e012494a84af003201fc0ee83f905ce005c10983910a1a4e042d08657082203cc17181110ebe57f401c402f85ce077400c87270052170c01787972b0e0fcc36b92df026a11bc109845c805f00bc00c82e703ba1c9c00b80290b86271496f921d08060c5414b80d704260f5c26e81f708ca21d41979401007a50ba18ad21d13110b9e00c834100520774438802f042e003c39382fb05ce01846d394190b1a177c19792e5082a1d02173c341073e100a0eec353003101ee8b693a916d901ce495884122fd01be8268769208d006639380170052170c00c806f06be1c7c8f891cf2b0e162c1f98797071e265ca84841508fe01cc03d83cf0a8a13843ef8499083a117203dc0170b864d7c94a8bc50532004c22e83eb052901ce00c806f0e3e0d7c01485c3239e11fc3cb9587002e265c1c7841507e6162c393821315da1d5c9d1828b0ec2192c1f581d30dca104495a807b05b612b41e781dd0cc101be00c826d048200a439383f300e6119403782b5a08a3bac81c8faf1ea240f4a0394131c1105565538475150101be00c826d002e00a42e180730cae1434317862b036e11941f9824107f21c9c19395131c1605541e782b5067e0bec03782ea856b12549d6872c82ab4d7c53f86c91ffe44547cd91251d8e10c41b54073803200a430380730b86193c39382e705f501ce00c8607002e23c401483f307f21c9c2e1935f252a004c136824105f62edc9d192c1082239747c48fcf0fd5006601780290e4e01cc0aa835f0032084c003840327524eb400383d680330f3c2e186570c5e0cbc43a838f056a0adc1888317062a074c0e587730032044c264856e82ab0f0c0398007005e15141eb802f0e4e01cc003835f02aa1eea1ebcbcb07be41120aac01702aa00a21e1c02900e60d7c00b802f0e4e084c0aac5c3079e01ee711807b05f61e7416d88da80e70cfc03940bf8dee051c63384ee80e70554039802f0e4e005c01485c304ee01241fa8081017e119432b81b70c4e18ac31783c305f60dcca2182eb09c204249d689b500a60f5c69443c38052170c28380bf805e1c9c17d8b55052e02fa173d3730a9613820aac33f02a9006600c865682ab09ac0399467080502fe2a584e1265e510a039c02f0e4e005c01485c3072201cc11182770a1a0f0c32b899702aa0c9408882e7017e1382039c0290b86090401784af0e4e005c03982770a1a4e041e1865701e61d7c916854505f6510c20882e300731d5c14b840f091200e401f8e8089133b3c01d8e76881f122408f919f103e08342078f910b523e32244cf1b1d9e11ec789440f881e083c74080391d9d103e1068ecf1f0e36447c84073805e4eb4152872700e60a5c952841119860d12039c2250e4e005c244402f91ae0d0401485c326be141c3bf88d702c200a42e19295002a004c9af8727002e0bec0178213176e23c4931923100bf21847a8402f8b864a5417d8161009200bc00a8011054a48b417594430b2608f45e59381090e103c36b805f05ca1a44330807312763b3c7c384bb1f2124ee1068819104220fc3ff8d0f12763962039ce2d1e6e3f3c03949639db63fac4868fe091af1dfc014935f0b861c9c46b8506816702cc55448d786be547c2e1929500264d7c00b807b1c460b343ce84868eff00a42e19295009209dc008935f0e4e005c19f8489805206c414c862f2c0a1de43bf848890c33bac82d890d209d20c62f284028f733d4482d8ca5209d1e4e791913f097644ba244c217001e251c1e284890562258a393c13d246e00a2372d1f1239e2d0211bc2af046d196e1128bbc898f14bc263447d844a205222ec4112089077688f91250966446a029c017036e510431384108053014c014827108ce47c40ee87970eea1dec006842883bb014c0148271000e05c423391f1134e16ecac391cf011210ac1a7817505f611f432d8e9f0f2e00a4029827108ce47c42eb858b0b76561c372871f000e022403f842b07ee077436b841083bb4e8c58c862703a6077406c892b082a1c9c088845c8cb7084c33081fb11b518a656987931ef216a47ba45dd91f2001a2d0c017005a16841594487856a0ae414b82d488cf0d545784443954a11e4554441d925611ba0fac62f08c23114175402980520fea04dc14529dd00a6029842b00a6026c3d2802903ea05d4a6280910002) (ReplayFast.packedGroup 6 0x154e98f807287170e2c01089f7147a29841db88a8804300842a9451983d234ca28aca9527d22902055c51911be145405593450849154e50e8a59130a295a010c021149a15ac54b412182422a642a98a70824304842ac45538a562a92010c567117e21248db8a37143228c451a80211475135e5258a8714b615ac5464473950e11cc53c438b953a29945558a5314ea0ab454042d1941a278c50285531429080e17b82550c7a0f9c2c041c795462aac2b58a52825704ac33741218a62148c54f40f1824619ba039c07b00df005c07886eb00de193c32a87d304061c2a037c74b0c06186c2dd81b70c4a18bc16880e500de4fc40908703038e4c4c4e0406f8e96186c16885bb0c0606dc317944110ea03c403983f907e6014c03742d187160b443c7406f81e20f3c30d80e505fa12bc26884d700de084c096812680df403480f904d1c763d3c821806f126901ce14c80290f1e0bf4257804b0256005c09380730426104474f474b84061cf2078c01701e21bae328864d13a103c60788203ac7a0392078c0170406193c32a80f084070bf43a593ef13ba005c3bc86eb0f1e0bdc082820300964d7c14b812704262f0c74f8323048e59cc32c42038e7a005c3bc820282b31c0c0ac83210046049a3a5c0170e961de6328864d0c2a227c5a8477392660ff23a5c2fd065e06dc0d3873d0b7618bc14c4741a18642f47b5890d1df91cd62a092ae8e5b430c85e84bb1df9170e2e19237252a02240bf457d8afa0bf2393cacd16f91c2e44f873f0c06219203bc4d5191d002e3ff800b00ed10de5d0843721ba03dc5d0888918f616b45b746eb8c361cf222cc2d708b10db61038b74815302a41b646e586862cc236bc01715d91b3606e934a846f019411b436f8c720dba348c561169d122e2a08ab282af055c245450d802e1432344c33f15c9196610589308c5f08244c84549840e25ca25bc3330dd512b610488f688bb18cc59644598e0626fa223c20b11f50f9e105897c876b1f4c3c24359973254f201bc03712ad0ca6313846b05c624aa191c99d15110ade2dd82b38c0e168a01dc0d116ca3a9c01d8f7084f726a49d3424787ce10720fac8a5109227cc9fd830d147100ee01d943c833b06b40c4818f095903fe7b08e4b20fd03b6136826b0809020e4a7827680f7005c03d802901ca0d3c1a6833d0b8647d40039293065e1e5c06b823917960f7c250407bac32020c90780ff00f62464076829701920bf417b813d025248dc4d981a70fea0acc1098f47200e404c84e891a81db020c90780ff00f6246407689c104f606dc3eb952c81db0a649078289088d01ee07f8083241e01ec14b80c905fa0bdc003813d025248dc4d981a705b20acc12889af042640842cd824680f7020c0f8801705fa0bdc09d82990c5e01ec2a4845d174901ee041934901fe0bf414c8cd301da48dc09d81f106520cbc03d81f50516067441541f5a692334c907821320221164574407b80f60a6417b82dd05b20c64a56831b10560c8a07fc08303e2005c17e81290be203fc9608299036e196414789c081ff0a6431782f705fa0e3c16c82dd06b20b340fa8303014a18940d5831904e903be1d6879d056d020e07f96630ebe0bf409e923705ee020c1da82dd0d82246407743b585fa04f404180ff0caa001c24496630c9e48dc09d801711e21a44109868929ba1e6c1da8919202e401c25b8a0a876b1c2c1da90ae8d13456c344469185ee48b422e89c08d1304f4b3182130d1224644e09017200e282c99784bd26f6404a344d50b0e1651e414c83b5936626ba041c2f701fe195417e813d246e04a409d8017010607d42c982dd29661d2c2f88299076a0a2c1f5867392a609ca2f8c9b3087b03041b28272876b005c166801b047e09d413983f7071a104456541f585ee04a44788c4d0c0e09f413a822b044e0ed40fa829881070bdc32780830d82458483385f081070bdc32a864f11e2020c303932f08c209f2041c9c1087a21dc0418d4081ff489c0db82fd025204ec00b8c4d0d120a6407f828b051200b44e083d7826e08bc0cec7b316c503fe17e81b7189a1a2414c862f0c4a04f491b867301fe001c1098117215d03fe33982fd036e313434482990c5e189417b87e7027a48dc094824107ae196413a81f5014a0c640ce8691082203ec4b080fe8d2304f4348922325a51a46120879b235217ac3f28b768d1304f491b81290276005c4d981a10182066c203802d04e600f43cb84008ce70bdc17e813d246e04a4a2085bb0ce60a64a3c80ad05b2196448c84468ce726cc13a8213169903fe7c88ebf221642ac86d40f5964e03fc01f94071042202c08f80f701ea41b22efc1eb0bbd19be10b800f076919664a983d68747414c1d145df8f5e414c2d0c08911d91636044854580fe00b2283c7a30f6913be052829889bb0fec202806322710c8e4e082cd16960c8a253c4af01f1117616d82dd08b912663648ae28913045c92a825088ff2514202445d8caa1e7441544478426404221ec9970b462104303822b07ca179a1acc35926d6549c9b487ab0f6618bc30989cc81df3d8c852908101de4262218c41101f1103e4cb888087d70a2c5dc43d7840609f21e1c01700fe1fbc21e8bb500590dae3e3868886b34dac111828b04e60c8c04586fa85cf170c09e8caa83ef0f94337846883bb3294821419792de))) (q (ReplayFast.packedGroup 6 0x170400b82ef2892017c037935f036101be30c84050102022c0d8862311620304089895280bf4d8428f8021002a01cc1a9834d0c3217044c783d50de61acc19f9449064e1934362863b24fa1534a598cbb00be0ef41f187bd00de4df404b821703c6135c03b89f7152202fc5514077a53a22fc42488ff00ee1452037c073002a00841a686190b82263c326805f07c61bcca59944904820c9c33b86c50c7603b403790ad217a3bf425c8ba280df135c14289bd041a207440d883722de01bc82b8faf0b9e31d2037c3b70592071c935925900ed018e78a80f921a612e488d4021895e01cc30c8241064e193400a85c10c76005c1778355067e0d4c1a686df111a1dbc4cf889d0b1e02b413b89a50ba201c41fa806301160f541f2805f00de137c28d8d69021e0dd407c849f275612045d08ba316de121c0908141076e00847ca8fe5102e0472037c4af099603e424f93ab090201bc536881713d902b6135883080e700541798015002e01cc2ff86970d2a22342ad839103aa07341d1809701622cca039c01505de170400b807308ce001c044807f02ee05c445890530aca00b4052caeb022501ce00a82ef0b82005c03987e123ea55744cf889d037219a436f86d906be07c4a3f94b320a60e8c05280c9160102969d4831f28ee0ffa039c01505de170400b8073296645540dc4073a63e0054193864d0b821b1431d858f00e6101494a935f0022004c0d882d5167e0c141668b7b0a3e49f40d58669136e178c1af81e328921ef48d484d71582040c1db929d117e23fc03b81c714c901de6e98a4d14ba0f2c54b4073802a0bbc3268017095e1ba436f8403111a0f942f2805f17960b942028077099e4abc14b80f480df038c14b843680bf3af4266401580de005401dc65300f5005602f807300760bf400a808101160bdc32c80958c3209d432686510be204f414c9237131e0a2c05680a50bca519c4458877190900ee00a805f00e605741769361007606541b2403b82ba0bb402f834d002a1a240458091010201cc30c8241002e20d4458813d12a648dc04a80c12bc20a64052819907f6057c07d8b2300762bfa0afc13d0a9a068c0af83e90939057e40186a102bd06662c7851d0a9a19d42f58aff1645057602f8015011602040398619002e0bec0ae84610b1e0dca0aec05f05f60054135868901160204039861904821934328806f288605743f0930d0aea267c1de889d0392199420984f9190a0fc494a853908420ad20aec01500be09ac039815d0cd2121a0aec0150d12017c17d944305960d3413583270116024404080730c321944037863b002e05741fa9295113a163c27a84e10a82174428f859305c6254c0609053071a078c1c5415d80e6005402f82410c320d3434482fb288619dc00b84e30c5203340ae81b10182254c07982e3111a17245d18b6f17422bfc59a85f518f6234c7ca8f9b1f26224429191a482bb020430c80170a9a057405880c10502254c1718109111a26d41f283fa82bb510c14c82cd28f2008c0cc405f802a001c044807f00be0bdc17e81050cb204ee00680890fde13bc1e1405f802a001c03f8089002e05dc0ba817105f6017c22382df05560a6202fc015000e05d417d817700fe0224039801700be17fc44682e320a600b202fc0150d12001c0ba82fb28860b2c0bb832700fe0224039815d2aba0584326865100de18ec00b813b054a0e44334881509e6008c17180df084a153c2438555052e085c28f81b90f7a017c3a04141949a2a3c54b8a7b055a29b202fc345093e4eac02f8397076e4a7445f8849061628c42b58a4282771a24003817505f6510c0bb815d002e5064829802d05c604ec1fa889d0ba104ee58180cd09c620ea00ac07326c201cc00a8b5f002a0bf417b807300de005c09d82d905c222342ff85c912d2050409c83ec8283045c48c8f631c924044850803523d6128209dc2fd05ee0414328813b0bfe1a5c34a82e7040504ee2a982fc802b005418a81f5002b005403980170276186413b8141052e2be4446822d0bca10049af804d05a20bb40ca813e85a3005c17d82df171d0506039813b0c320054417814b080504ee039864d0ca201bc00b813b05ba0b4209dc01500e601bc00b8299051e0b44176931f027652cc41a835f005a223411a814085a30054039806f2a3e4c7c1af4015802a0b4418ac131002e07ac5d742d1802a07d60988314802b01cc168861904ee0cfc00a89b300e6186413b801705f6510c0fa935f080907d606480c105f6085c00784e1034a067c3f4802d08060b8c2f2888c802b0b4403986190ca2005c14c801505da09dc09d813d106a4a541f58b9e802b0b4419f82fb28860a641a680730c3209dc193864d0ca201bc00b81b1167e0b541c7818f0e6a06a40f180150a0e13e200ac51f28860b2c10b800f0c76101493b8013002a1d342c087bd08060f5426b872d076e4a7445f884903ea14521c7c61904ee334c445889d2ae90b7602582ed263e26cc0608a8285a30b74039864d0ca201bc00b931f06be0e3c4cb85590bd217fc34b869503be22343a9855d2352045409e82d102421534588455985ba154e09e83eda46e101216ec0730c9a1944037801705f6154c98f835f132e0b7416d8e23111a17fc2e883ed1715154e17d832700e601bc00b855306be0b74711888d0bfe2f2c0d8851f1581) (q (ReplayFast.packedGroup 6 0x447421a9100844310e486542079586407c80c843f2045080e264929481332c5c5858683013107d63b4892f20c907ce82e876720bd078e2e685d31fcd078627885e10d721c3a046c08d018e04c40f941df99a60a6a0e6c0290545071e7148f6e822758a408941c181c62e720c8c2df032106e6522827c836f16d487a406d840e01b401641ab8f524d920d1c5af0c9247748d941998466168a0cbc44b0725065622589de82c753f45828b7882bf44c48a18f25121a3e5a0aec481134105662408a6082832d74597864116c104ee5038a130c82285a09cc1d9022624aa092c291053504760ff8742821f005c37d89950649040e21f903481f7002434e40f581ea0bb45ca40f995b2248470e82431c5503d62718009002e03b407a834103d60a8c06082fb01920b0403f83a681eb03b427184e70012005c98f82a3018206942a0819f05f603246b281fb288a241c27d802d13b60f249c484010c320d7a076c0090535038e5d48e5481af0a4c14f40d18d4e3d2c2d69032817f40dc1f08f5681730f8c31340b582ea001a056c09d01c1025600e824680e702b44e54053801a156a013c25d13362dc200ac07f0581002600a8009004e1e042e0836d0dba1b5c3ab81d303960a5c0d740278012193c00a85c1002e01cc05c8017002a00240298073016a025401340b58ef61dd432785c1155e254435b8b3c804f014c03980b50b86002402980150ef61dd43c080170dba23c4013842903aa1592013c053001200543bd877515de525c329821300e62eb43c0802720222ddc1d790550a5a0d6205ac0150dde0022039c05306ae002402980150ca600a48b585c105de1bbc36e935f252a004c02482cd243a02d2029c0150012193c2e0801700e6014c05cc6d5113e180c163405380e6002400a8017012a014a056d55b252902ae13e827501020f1411f40958c9e0db436e82b704e9014e00480732cc600543bd87750c9e194c3af85c10d8a005c10985ab163a02548b58053000e24645778f47200a40547198ee11f4a16b4648842d1032207c4a0883f109e058c6568b4306fd02563ba877b0ca616ac58e8007080901ce00a80090dc6002400a86530052005c039864f0b821bbc1b686dd252a0adc045827680e700243298029002a193c2e0801700e6014e4cb85c10dde0db4a84805280e7194c01485c106be0bbc377871b00a74d7c5a29294808f008c1748294804b089c13a40218db2094a004c025004200542e081b7065e07043178053008e0a6400489172c7d002601280150b8200840db832f0c5e014c0238131002a00840048025038258f42e081b7065e18bc029804710ea0a6402582f102b2005c06b82390426510431d800704a2069c9f783df0d1602e2029d35f0531011e0128021002a07042e086570c5606dc197862f10ea002400b829905ea02c414081e1008e58fc13a808101160dcc1fd80530fea0baca338b6b0551014e06086e4808f008400a85c110ea195c3158025038206dc197862f053202c414081e10012011c28181d303962a6c35d8404808f58f400b85df000e045c00382130c7e278a012c13d275a00542e086df00420cbc3178299008e135443a8197099e002417a80530dd2489c31180c10fce00941fc808112a609d416d823e804b21d4197827d04e60fcc10b83e709ee003c0124047a75a00542e086df00420cbc317829901620a0400482f50cae18aca2086e9002e01cc26f922725a609ec0238d650e1a510a039c0150b821b7c010832f0c5e0a64058828100120bd402982410dd212bc00b84cb244e011c06080c900e6254c16d870f10ce0f8c2184073802a170436f8021065e18bc14c805300120bd405882810dd2489c3f3824110ea12bc20283fd04e60f9c56480f880a7005437480210f2e014c8b5813909b9014e9d680150b821b7c010832f0c5e002437488750cae1e5c02984d5032e133c4498017244e177c10980070c7e100c244827f0a4a411a029c01708fe177c0034009804200a400a800926be2eea004c01505de0bcc010802908ca170425784cf09aa1b7c19788750c5e065c004824112b24df49d6805301e901be9de9191229900260108029002a0bcc2e086df065e18bc26a86e9099e0bbc23287970012001c1fa965b00a6216a004c4af0012100c5e5806f23ea596c2b7856d06be072441c406f84fe03d2010c01500e6008430a86970d2a0034510402180de0904039802112d2193400a85c1002e09f413a80910116085c94a800f12861bcca2491ff0d660bd49b080950156245c1b381c515721144068409580e6008400b927d025202540d1840680ef1efc3b6406f80e6008432680150b82005c4a191ff00ee01bc003807f011202b4092813b005902b600a80730042005c3268943044101de91b82f480e7005400b80770042005403980170c9a250c267916b095e25a436f888d017e090498182750456321c05640bf802e0054010807322d6177c00a8073099e005c36f888d004219344a184d5079e45ac25789690b82001c08b80ad1232265c95789af018208d40eb40ad9ec6426477b90a10b5a5502039c0730c32008400b801504ea1b7c44685e507f501de2ff8b2a80e7008400b801500de001c09c85de80df095410b800f00de223435886b303be1012037c5ff0bca100202fc8b11359008600a82f300e60d540108073002a) (ReplayFast.packedGroup 6 0x1b6a0cec1eb002e4a1482980c90db506161d0814f03d6005c5b99284830732844cb413984d6001a07fc2590fd903de2d6884d293903862848cd281ab26bc97e408f818e26d2031c0ff05ea038407f813905fa1b14042809500b6399c2a1854b0fe2023c4bf966303062ba448c8a4f2352125c06a8441059a152c2a187f1012a018a06ac095137a471440f884f0a86016c3af90e5215a3c1486e825f06fe03dc06a83952342121416c8b5a83071e4477b9081213226f414180f7234504e609c8f6282db005c4838b3e827303842a1854b011e03fc02d808512fe598c04a8a4f0fe20a12047c05b010a04e407f82f512fe598c13e808f05b6050e10e8952811f023c643413981c2150c2a580ff05ea1fc4042809500b616c412087911ec63bdcaa0909881c303fc0428095027209040a18f631dee420485180e1213d050eb31805b010a25fc07f81b10192005c060932902721d6c96081852c86201c3e682f512de1e2c37686dd0ffa188c07e9257012a0a6c13e827500c2519c53783a709fa53740dc4139810a016c44280ff010a495c02d897f2cc6025496082cd07be0df40d140ff80b602144bf9663012a005c960812901d24ca40d580af018e03044d981a1033626bc203825504d209e41ef891910de03fa097c92b258d03a60428314812b025400480c7025e36dc074412f812a002406382d516aa50b40734095812a0a8c2e286ef1c0d0256151802b00b61a644e496251c0e1624833878b2362069c0cf80c10192031cac4801725821d7c04a890709f21fc417d4095802e12943808411012a45b48bf8139005a0b7c68340b9ab12276202dc05b010a02e43c580af034a48240d3802b13925624b128345002e0bf417d827104da1fc406080c9018e090430386131c0e0ff435680cd175629fc5bb40b9815e1bbc0b6805b033a005c2de86070c3604bc38280850172483406480c12652060c58086dd0b461434179829b089e5374abb87890f7a031c1a292c10ebe381c0dc8143179201020e7d58b2995050e20883e3028506e6b148e931c165844ad8961314fe0da41c4892d092d06760ce805b02da10f20d1c86f06ed067617a818382da16f402d86b7010a02e41a292c105de181c14d92510192031c120801704e60fe41fb832908220a4a0b6c5bd002e016c303808501724ca406080c9053605b435b85a3024a0a340c1801d0eb608fa0c1c02d04520baa0b6c05b010a09b430380b926520304064832102da08fc00e866f05e905b602d808501920a6c2de80170c0e0a341f58abd0b4504be02d80b910b1048e09194088173016c0d29209288e069c0cf877d0a86152c28f80c10192031c05885bd002e181c382861b0d8a02141a285e925821d7c14d828126f604bc2cc8633051a073c37a8acf02da0cfc1a9845d0306010405c84108307382cb08815d24b505b614682f50fe205b416d831b0ce505b630d81b908ba0fdc27b412f80b6181c2de80170dba168a057c2a3010b005c057800880b7060c0638009002e060c097819b03420d141b280c70192016c04280c12582069c8e486e30252101c2de861d0bb2495438f932905e20bcc098966316c6067475e841102d9067600b892b08e20526227829a825f016c371834506ca060c02d80850b7a005c38f858b2b0e187492a83730bae176406392c1029207dc208812e8293052475e412f8192005c06093c70ebe5374097819d055504be06381cb03de0ae41098041a05a20348258ee720760104a504085816202140d5405b80560d140c180c701921e2c0d3805b002e030436d812f13921c7c833858b02c25624b12836525821d7c1d083f708d2104458a81a280571e8c01541a3834647b49498661076208b42bd8adf0976436a0b6c91906be05b4a1d837680b70a6c0c1878b034e2724b1280c706ca0d149608cd32526016c8b683d90cc245b42088106825f005c15a405b83064a4c3c581a7033e2724b1280c1018e0d941a2821300b604bc4ba405ba5261c7c16795770fe23bcc527805b2a160d7a0c1c1830b760a8a0c1c2a3068a060c30e85d72b0e162c38f8365005200240748845189a10520c1c2a30012005c151864f113e0d9401487d3068a07b439d87d3002e1e043ba8183035e075421443678efa1ddc37184290c390d961b2854b06da031c1b3436d8a962d5426d83f90f160db400443738efa1ddc2ad887886db03a4a2a898086cf002407e436587f216fc7038365001248dc4c043658b7e381c1514359851a25c21a2c5ff0c160d143318922868b005cac985a2865f54445d8431f8e1e1294400431d8f160c560d382a28617074c0c48596860b09d400342cd8482001c08b42c985920b3207ac83301e902de05b83a5113d0be6320905884570c74adc875904561e84308845885bb002434d42d983ca1bdc19c8c7c85a31c0c27642cd87c60f7499d846e837f1bdc3a2848527ce228c45288ab119e06fc95042cb8f9a11dc958850e85930f8c3d28692858f023497b800701d50ade3b98404856b22bc4ba42ada106392c7b242ab89be572a154c00d0f4d0a7e86c90c90872435214cc44b0ec50a4e17c91d12245065ea7c8e3c81c312fc0cb40298ca600a202ec05d01c1078e0f18fd121f509fe0e9813884f71f241b4425d839e0c5c4a3423580da100a0d1d02d20764134773904b101a18840d1422da1a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2bdc0d0803c8363447c887913d1f2a1a1482a416b801a180c46840fb801a08243d840ed8e26102a073c4bf071d034e09883be804b009415680d301f60e1452b402581a603ec00b816b0cd2009402d82a6804b03ec06980252a1e03ec0b580d3004a088c0ed81d90a1a005c1f1402582d6034c30c80fb049e034c8af816b0cd206c41b0817b055a0094073883d1066090400b8af701da0bf417a8305051a1adc11385a30b8a0712127c0fb02d620cc1ec80d30c3205aa0d8c16b036203ec8ca8017113619a4243869d0c32034a0d8c217036220cc01282ad01a60d4c4d141b1872e0e64069826d01f608940b5866910660094156801706a60b743f0915f26220eac57b824f157606c45d3837b180106c618381b0849f2e341bd8b80836349ac28f869d036225bc14b92a682d7009415680d301f60a24193883307da27b40f28a750f96093c19f8a35229a051415d82d9096e247c4258847022a22fc2f4881311fa05ac19680710d8a09dc00c82fb05460f6c14d80c90fa207c40d2878b0a6a0eac3439502849f03ec0698025051220cc19f8a35049e085c286938114ea1f2c1f689ed03ca0c9c7b9839b11fa016c3128a7707b60faa127c5e9042e00940698289106629d41f689ed03ca0c9c1f88a6b067e09dc09e8a3500e205140b5880f1026211c481830c8027004c12743f181a60ab4012828910660fb44f68a750f960794193833f04ee01c451a81450df205aca77880f10261b1436488471206006453b831d061b0c349f1832c87db034c1a98288804b034c1aa80d301f6009414443eb946a291c53a8a7314d21be42ab43e38c1a103a012c00d002e235430b87fb0fb619a439c855b004a22321eec66906890ef637685a287631ba44ee428990660a24156c6af01a50a2607d8289051a03b2144c00d01f6034c07383610762018c53b8241002e0ef413a9527044a089c41e80ed05120a2c1578af705fa0bd4aff94430d6e1d7415185a3034a1bc42e28a6b11d223cc3b582ac877b0ec403180170c4a08740408af70c260a4c4af857c87630ec430d82748763005c112822701da0a2c1468af70ae20bf21b0c0d301f60d841d8956505fa0bd413e86b70b7a1ff415780ec876309cc069436181a609cc1b080fb01ce034c00b822507622bdc44d9370876319b4031827d0c4a0d8a1c4c08506c726cc151436196be034a1a3c00d03d624da127c02306c504d623e88da81cf034c00b809110d9034e09a80d3011a23e41d840d3800e034c09a83dd244e0ec2069c135049e03ec1d880d3011a001c073424f849e04d407d93d3067a0d3c51a800723ea0d1c10b9381082225b21a3c135077a29cc2f789ed293629c2127c135068e023412783b0868f04d407d8007049e55941d8424f826a0ef407d93d323ea0f7c1c48b2e826b4c7c1b0887b07c60ef41e58347077a0f2c19b83eb10660f8c53887d50f421e8c07d86690e220d7c09a9333049e29b21e5c83314ad04d6000839f02690d1e4198a710faa1e8407d81e9066e29dc1a38a4706f60f2c40895f714d6147c090885728ca122c0c7946f114a120c4e78a6d27ce032496589ec849f03ec0f48a77146a0d1c523837b2bee52fc42b824f298d0d86419800906c10fae07d83bd1066295c19b808506c21e843ea8a77068e45c4523436186c203ea1f4cafb03890f9659d85a287c720cc07d87e100120d821dec3bd07c60f941f4861507610fa6b1e83e287cb10ac1ee43bd877a0f8e4198a74877b0ef4046800707bb559407d43bd877a03ec3ed83d98cd20b721ded63d076103ee07d931f106629cc1de83c99066287a1dec833057e281c35780fb81f60ef21e2c6190787021434e4301824a52cc2d142a78ca64ff415340fb90660c0430c80fa854f003432987d5054e1a6a1dec83328b905e61aa8178876f1a7420843a3802e2e421c9c8b1012d05360a691090866449a1c8c667274622ca034c0692632550a023c0170b460a543aa8046871f12f4794422b8dd223620bcc0170e0608aa03ec07d02f102e632980b8871b2a34544864114d50e2e2d985ad20c10e2619e834f161a09ec55a437f8eee1df41e243778c420b5a09ac13506bd0dce873876721d10dc61b982bf14520dc450c4373947e0dc4550436d8f26130425a913486d32d644cc84bf227d0d9600683c8868b1f8c15542d78b5e23843684285850a3b3c0198e1e85ab532c45f88ff0f92541c37c89ab27750a6633084990165091e888842f2241002e01f88952852002c41040ef8a96150c3f8409faabe13d48d4886709ee12543d187ab013e02840e480ef138d057616b82d4829b110414c401f803e091a091c14d024505661a48006821b05642b0815c8153043405443298a4209f2105c20b06510c5612084888187011406142478022091a077c01701dd0b661998aac8463082411842d58e061d6a15ac6ff0e7d0ace3ee873f0d9e274a155c0850d3d04ce09988ec8527184c1594285806a00fc7074281a75a242499f929484f3104448491ca83eb10ac00440698b5a1a0422491850a25003e10b800f00ca01a44b541f38d7e07d40f94269834e1e2a116c00d0fdd08a6138800683db4b2498a92d283ab520c14a41b9802e2dca0bec35702f906ae0f5801713124ee42c6921c834707ac00b81ad0362487404f8189008a15120bec17f03d605f400b808920a6) (ReplayFast.packedGroup 6 0x3442c385930ce20aec177962901a5034604d805b012a00a4032801905360a3410e8017054603240cf81a506ca00b40d380d103b2037659283bc81a34e0400b836503b63212032c09b012a00a415181a5033e032414d821d00321ddc3be804100b60dfc00780d1055e0e5c03240d18476256c12e832900e9027615180c9012a010404e801701e21b6c4b780e5068d027606086e1071d026e04a802900b647244ec9329064e010400c86c51066005c94992c10dba1b8c37682f305de0a8c10e896f0192027458086d72b62084cb088e0b0df20d4c13b87c9021a584c038809a813b025401482a301920064177957705e6188c4b7829b0dda1b7402d91c913b20104419801725264b0404e8859068e084c1468198813b1b8c04e821328f22534b088e0b2c260cfc23895b1082209ea04ec6ed0dc61b74068404180324a4c042804100c6027414d937b19a647243a7853b055a1bb417982ef12de2bf422780d1872e0e6205dc0bb2096040c82e40bb817640b42229030817711045c2409d8082018c00c82f300321b8c042829b015e0304a6e804100c6016c04a801910664a4c96080bb01ba1b7437686ef05de55dc3a6809d06be0c5c11882cf262a1644524823b0efa00745b48e92813b04e43af833f013a034406f839681a31d341c281d501a211c206ec08500b6221205dc05b010a0254add880d075d010604282a3010a0a6c419801703d604c482980c90db60214015805b012a0064960875f008216442cc86370c660a3431c89d929ba02ec2a5877d033e0c1c52480d1005a0c3418f870d005603740f0846881bb07ac09890530032005c09182ef11d9034606e809c81775374042859100b60254068801703d604c482986db02c200644b781ad068e06240738b6910b212c4772811b233e207c07795bb1652527405d40ef80c2460411c40e7810a03f2072c06102bd010600b81eb0262414c06486db010a006436e86ed0b4601048e4896f035a15549bf8347060608cc46d40419066005c00c86dd0dda168c0728085124e334c02d888502620254960875f06fe56ec1ef804081cb016c00c885906a60dfc13a409d88220102015c6e3003300ac00c809c81731964190409d8876018a01dd2a50c61006600c82a3013a20cc01d4019924a025496092931066027407280e70a9600642a181dd252620cc05c809d01ca039c2a5801905f603bc3af810f14d620249bd829a83bb29fc01280c1054245b4191960a81cf0274419929300321e2a072c0b9012a039c05c82fb01de0332069c7fd122604d205cc31d05ce00a204ec3550055019615782a6805700ac03280d300c5019601582a30ca620cc94980e5054600ae064892501720bec0ee80ef034a152c0cf809d00ca20cc94992c10ebe0394ac4802b012a016c060829b036e45cc110826512ea1d441b39315046e0922132d29300ca027405c82fb03ba067c0d2883301ca4b04193854b0536025402d9173044206dc060802b2b1203bc28f80170ebe2b5c18382372b7609241098ef315610926add83df002e0a9414685a30b92179c087866100023b648c48e0d050a0f4a110c5930b32259c1718977059e0e841af41dd813a20cc949878b0ca60392087cf4f1dce0774826409d813a02e60428268813b0e8c0314065802e088406480b905fa02740d38af70b3601945b140b98192088404e81cb03a620cc00b80b9034e04a4176889b0b3624ac08740b9864e032411081cb03a620cc94992c105f6388c0d682db01de152c1d6809500b602e4add8213019a167a110c017010a0304064878b0df60c1a0d5c2df2aed039e5ac836901ce3c8a029c5bd00a6168a0d4c5a72b7651d2047c1a5033e0d940474195832a0884873408d811a001caf941919a3a129200ac011003600520afc1eb002e414c1604097826206a404481eb20a606ac04680170db6068c183854701220e74ad3955d02fa0a64822809725aa1e941fb871f065e419c535846904c9025e046955d026206a40be95a703460e7404881eb20a606ac00b80890db60c1c14c85472582002404b8a0b15160e3454485ef20c1025e046955d026206a40be95a703460e7404881eb20a606ac00b80890db60c1c14c807f005a03cc49492c10012025c1cf838a812f023409881a92b4e068c1ce809103d6414c0d5801701121b6c96a87a300fe00b40cf854712524b040b0933307f6263c0c880972362161c58a823d02be1cb40858963049220a214cc5472582002401283c7053202cc109800105360abc9c0832f2b76284c507863514110cbe96083f90b164b5420f87a3065d0e2e04681612b7604ec7aa8ef10716468208cc03f023247121d0c017075a0a2c1d043d99312062c0d543a18db6261a0dcc13103530e840a7921d03d606e40d443c7906619821dfc61507850eae4198a2287370c9c913439984620d7a1cbc6ed0dba1ff21c7c91d00490db61b687931e5212cc78e438584ee253413e400d801a255204fc00d013d0d9e006875c811f00340474361801a1c62196c00d06cd0976006825c821f00340874329801a0ca2186c00d13690c1e006896a85bb003435e4101801a0402067c00d019d0b66006845c8577003444142ad801a264a153c00d0a9100f6006803c852f00341e34289801a1602127c00d0abd088e00684228413003420341db801a1c8a0e2c00d0336)) (q (ReplayFast.packedGroup 6 0x45c1ef42239bb60e944c783f504f9088602580ae82b317fc58f4153800a07fa0a2c47314d500e625789d50071031e0a980c70289054e2e29447009a005c8b589d50346257c4b7815308560fd458c9045014610440aac1bf0061054ea23916b03460b3402689d504564084913801904fa18fc2fd844d123200c20a2c01900121cf45df961905fa0b340d389b303e609d45b341338f4a5832095c79906d5047eaaa86410fe503fe012904481ef05545fe40938c4e11ac35a86b704fd01b6a68868e80d30d2c0ac405782fe005c2d0405583a611541d64031a022009402a8e4900ae0fe421580850d3a00c202bc0551c9201a40364031828a015c02a8e490062024c840804901474eb494a4093812600248514093878201a631d815280af4244208808500ae054c0a2405780ae021485190a121220154724803100924a541fa908900d2028c366846b01b2024a051c0551c920fd4844804900ae021485190a12122005c0518133012602040034093802e04cc34080551c9204fc0498ef7048203dc7b1405780aa392402b83f92101015e80880551c92015c036c1f52145015e110909080ab0154038862d010a262a02ad01100aa428403883f300ad01a6042822280ab021485190910bd201c4201840500aa3ee40188f63006a01a46488e9b10422074026880b23b631cc84680a3252e01b409584af01e6047c77b40559ec6404402a85ad01fd08ce137800680af39247b1908900ae452210ac24f06c20a72101c2471e5908063e587c5187907dea9b8a1e836326cc3ec41819f223b3c7c78f6918a23e1a0bdc2e50baa0f7a001c00316c214cc5a34137807e17ca019c0c70b7e00cc703407b962206c2019c137006605ec019813707f20fcc042807b030243f4736805722923e620c0c025085e060472d90f700ae45247bf4181810a3af431c829a80f7408482d8085006604dc1fc83f320b201ec30f86211d7a40f203dc5af0ece19dc257804d0b7e190c16b88dd11c623942bf86ab0d5245ec45b882300f638847328cdf09a2384a03dc767095e48047bd8f5b1f2650ac10184e91f2a359422284ff0a6d00ce03d813707f216fc72e9125030202142ff91230b5e42cc3b38677095e005c0fb861f0c8604f44728f15104600cc10a8f8883ef3af42d191030d4a0dda0c0c3f321f20ecc89290b3095e04dc02685bf208a009400491230ece16bc0c088710c3a1c7c7ec85c91d7a080488186210872447c101911b0d521614a9d41818c0658f44bb80b280f750fc09e943f0302186c30c807b224a0bec25786070482005c1fc85bf2166448c72e8f150ece00cca8a8f8908f6446c1809442830b061417d41818b7e0604703418586da04443f886c109524b249c482ea8303186409b817ba75a104209bc1370b7e0fcc00493a307f206040bd829b02ea0a44119818503ee175430e4185a52e2bf41b7866b2c9204f40c295910a8208441af423387e605d400b94b304a5060602682fd05ee082c09e929682f7005c1f98009053605d409294b3052505d69d187f8826f0fe4af94127a1721d9485a40058c32001c029866902f605d43258085002e001440a860b0bfe0a6c14685a305c60bec0c48b2480a7049c5c48127153619a409b817b024e014c3d192a705161b2c04481d6826f049c30c88cb232a176c3048180824f08cc0648669046651f430c800700a61f8c3d1808502be04dc808812702a60fa2093c0530cd2057c30c87a30fc608cca3e81372122001c3d083f30b7e4e8c844823b211a1a8c15092970916049a11dc6191066115c3168a088467186402987e3010a057c419837d04473a6c85190110466424209bc919026e075a029c0850cd2005c2ff829b051a014c17b86690446021400b860b0bfe0f92119c44900490886220802480d30984034421183de4dfa0f0cb831f1106fe0df83c283bb449c3b3912883b7176c2dd83e6837f185430c8833263e0df20d5c327244e24620ccc72715cd051e0a3951c82bf20cc00486150bd905363338344828b0094808411386761be424d814504320c3a087c8b91421002e2d482610015040e17082fa81fb02142b440f1845e1b92077c025075d039e76884c31f35029605282fa81cb00d499140dd829a0a7a069c1050cdd034656a829a819f0f6c10940cb803a0a2204ec0170edd026e15280cb0f39013e02781be80cb013ca0b4041809e233a016c04f119900a60148ab71e9500a6021803f1dc5006602d801900c600a4048827c805320cc004801900c607ac020805b10664a4c15180c90052472404e89d90426155446d40298546032400c8063034e0e8a00cc01901361ddc3be854b0a860254014804100b620cc00b92930546087406481a7033e019401680cf0b0e16442c9851704261cac108885115ae0bbc3848112819f00b404d809500520a8c0cf81a701920a6c10e80190eee005c94980cf15ae0c1c068828d01ba0eb2068c09500524a4c01688330082016c4428212805b0254014829b0032026c3bb877d0a3e0c9c020805b0d8a20cc94992c101a200b4067807513b22924b088e0b0dea4ffcae789031186158c935848c819f033c1da402d81a20254014821d002e0a8c064809b033e069402d806504ee0d94016829b0b2206ac14a40d180b6019413b809b012a00a415181a701920a6c00c87770efa152c2a18017051a) (q (ReplayFast.packedGroup 6 0x20cc51941ff906628fa0f0c833155107764198a2a838b20cc4f541ad906629720c5c83314c106064198a6482bf20cc5334155906629da08dc833153d041e41989f481ff20cc52f40e1a88e00ca06ac1f1031e14f406a81ad027a4e3a06ac1af035a155433780d48147015c0aa4053810a4e84003402783ba014c05183c1078602149d08027005e02bc82280c9074600940038085119203049d08017037e095443785db001e075c11e402785f6014c05183c1078602149d082fd208a0a6c012815f01c20a0c01382431042001c0c589391016058408d8ed681c3014c0519547078202148f680ff1f16060407081c680a70f0c0ee8085274220cc029802f015e071402283a3000d014e1e1810702be014a083c1e1078641140ee81ff010a4e8441982a3006603d4083883a83ff005c042896909222404017866302b2118c17d829b043a0b8417186c683c30bf40eec0850546069c88f80ff81fe02149d080030146112c7c780852742000c051844b0a3e41141e180852742449c0018259048639840a98fdc824f00bc01941198232049a0e2c17f2bae278a0d1c5b70501021e1a980868343062c07381a104b23ba20d0c8051ca5062e0be80e703162c5c12d8ee883173f140a9800882fb039c1218ee881cf039c7b84175819a138c1e3416d8caa45ca0a4c08507b5050e131948a824708247384121848e450208cc8c503b9032ea6a817280c30184b0e40c584fa0232056d5d702fe1032052c311019632ba051d04503c2434c7c4904507f2096c8904027a08a09641208abf004e51b4707802f245e398c17f831119be1674722407b8442196203ac0850285003600680068087010c8e24055a08a575cb09403d96360682017c02f05de0bcc03a85bd0e6600f41a9832d15d6015203ac2f3034600ba01ec2f3005e068c01e85bd0e662bac17982ef005e015609181eb002e098400a8b8a807b005c3ea8887055500be05780c900f600641a6826d04e2186400b82f305de1ccc04285bd01460ff4017819f034a2bac01e8075056e0154ace80a5018901560cf80190232076405680a500aa092208cc16d060d01d60cf801704fe4e040a4917f09a60a6a017c0190482005c4b78983029200bc366916d22fe22c43d6884100ea0dd436f820701761b0c57f40a380320d3419f8619002e0bcc39980850b7a0fcca1f80a3288e1b7c3f386230526239c16c829a80f70bcc17787330b7a01ec004861d08fe0134a23818b023101ee00b82ef0e6602149b0931f043a23240af80c900f60d7c56b81210649059e00b804d0725046600b8623094607141af40dd810a0a6a061c8331511021e09881eb00fa059c043854e80d30c9c02b4047906629aa017d46308220372004c02f0012011c138861b0c264b049d69463034e15f2023c007012e0022017c1f5054500260fa80090bba09c49134009808e184c0049045008e16242d2802f008a08541fc842b07ee084c00393a302c208b475e8f1901ba071c14d81eb033e0e840798118808f011c365826f24aa08cc0348056808f0a6c023802f01420064004821507f2030c120827112a6129c2be81050292582a061c02f085602840049045042a0fe410987612c15011e30d817d000d00be0fa8046801310ac004802f008f08541fc8770805f00bc215841107ee005c00380810c26181c061800900464e8c14d8175024a011a017c42b002e1044044805700fe0fdc048832704321c7c017800d12560fe49d181ff042a021404888f9042620240a482df01a108662338030842b10ac07f822f01220f7c10a8a3508220fdc9d18a1f043207fc0128fae842b08543448030842b10ac07f822f012208541ef422f804a0fe41d48006842b00948228327085609041fc841107ee4e8c08e824a82e720cc509416f83ea01fc0b9816f042a1e7a008c011003608bc5b14295911e0a0ca038f0885234e8c27540dda08a037401241218c324ea40e8407b810a0a6c351815f043a0a8c30c80071066005c2a888c90f061854177813306be032458086fb150a4b4c090807a82670a8c09989008513066c151415f800a02141ee82890cd2192c0af80170c320a8c14d828d02b2243c0cd835f1c36270a144c085002e0a6c14681590d6a0a8c33480050b7a192c30c82f30dbe0a24703896f0a764654833916d084e0ff2144c017051a056402ac0c900aa0c1a140c5b31c29000e00c82810006147ca31428184d214c4140828590662842140c2690a5620cc09e839d141d09a64198a1684cf0ce401841bf864e21b40df4265812206e2130c13107b10826720826704b638920e2c71f127d06864358cd2824f049c85d419b82520bcc00b819b034203040e2820907fa00cc2014015802e005212ec01107ad08061a682fc82fb04c40be41d18c320e420adc7c715e9053e0ad88b480fb053c03e418b83a2062a072c7cf0401010e02180e4803f007400f424f809a0a02027c529009d060e00b81828317062c1854249802e2142046c08d142908ee298924680af07ac098905300ad08ae36c86e70ff9088e41989ec818f009406380ae825b171405140eb81d616fc1fc812d1956381c0bf8025058e18fc4f6412d982603ac30a83f307f2021401283cf0dd21c541d880332b9a0b1c82289ed082218fc096841c81d7304c07f8ddb010a53441d2898f18e2381c1fa822301d6) (ReplayFast.packedGroup 6 0x3c5c0fc8eee801b0034042869d002500de4b3935d0539004e00680b7013a0214036801104260cb48fa8013000e019c15f95bb04aa0b0410b833d01c6048c1b881ff04721104a4d81130b9200da033c06d02e6004c124821323ea0a14008832d001a02dc04e8085067a16c41c7850b131a09ec10d847923d22c2a02ece23245d003604e802f016e021400880b9263e0a8c14d821d0336032417d832901a201740e581eb034a00341af8e1b06260b1416d9479072e07b4065405da63e021415180c90652066c01782dd130e0174167810302b1017601780850cc618e400f80f50d3e017403380270fc205ea068c1d3031e067c18b80a90d120c44065c14f1aca0cba05cc213002207bc38f85e9010a0a6c0c682dd042623e4003801906d6009410991f500220cb404e8327091e05cc142834b023d02de04e80850546049c05b931f017202140b180ca8173177405bc09d010a0a8c10981270d39027691380a30425026e00c815e81130cec018406d80220adc0368089046625a414083370061022603680850d3a021415b802f054600cc0448689023a123a044c01100da17fc3058089050200bc04282a3006603d41d5889705060c9c119829306be1be4aae8519021d0226042829b005e118c099890110c60272036c21323ea09c40098011065a084c15b81dd048601b40fe829280db17bc3db824d1319004e47c821280230efc008963d04250046008808505120224036963d002600441df834305f6510c0ba4089ac7a02141df80ce80db58f404283bf019e00440178019002602141a1846705460bcc10f86d90dd20bbc20080c90536026c1cf828d055a040415c88db03b225bc0ab84ab0325004e00883430025014623a82628027004c0088023805e021401982a2802700441ab963d000e004c0b183bf010a14fc059871102e6001c04294f92982009432090fd082e4502009c39f07e60efcadd8173010a5352008c057000e0144a4683bf00261c0c04486d90dce026c00880b901a2014426c963d00ae0c74482800726220d9c4bc401381a2022436c86e72c7a01440118057000e0efc1cf80b700264e04add86d70fba537c06d83910159008e0368057000e014420083c1004502dea68873f12e20a341874023810a0144a6880d100461f743678359016d008e02b963d021a022437483bf078e014448280b3063a534400386c50062050c0b987c1032e059478b84c70442008c0cc406d81120144286806d064503460288bf68113014439e402381e2008c41540518112034408282f1044202141b1805081a303440b582fc81a3022417e85bd0e5e1b6404d87570536076c143408985ea02bc17b85bd0db2026c0d8405193ba236a025c0190505007e02581b9003d012e00f804b07860fdc044866706de17540a983f72932036430585ff010a25bc1c082e901a1007e1e1804b010a1654333801f0c3205f4017814d06be014417d82db072d01460be8619010a16540a6835f005e012c028952b02b101460e8808502fa00bc2ca8619029a0d7c025822900a2199c00f83bb12920b6c41a41d18c3202142ca817d029a0d7c01783f3006652640e885d503a6072c0ec89c30aea056420c81f7035e225c2a641f78c3202142ca83f3029a05f41af949903a2036433383cf06de0b6c464838a82fb18640428595029a0d94018404b809605f406c95e1111506fe0df803082fb199c00f83908097199c00f9673009604a44a4417b82f60d140a281f702fa03e415e8ed309863eca04ec6630cd2027416c82e1015e0b3c06e43a195a211042178fc08173088440a802301710e668a08f991e4e10b47f441f983f24112157c2af0ff90cbe30c802f01ea1cdc19742059dd20f8481741c7840a071a13cc02f02c5017e4198278802f005c02f405590660152056c8330159019e419806682df005c0b741bf802e06fa010c017004103de41980f68127005c0494159802e05620bdc83302f50e36419838c8363005c0d840cf9066033a1cbc0171715043e419810e872720cc1db4347802e0d1a1c8c01715ed027e00b809e86e320cc1b8438f90662802059c833016504be00b812e8717005c58040b7802e02da02ec83300b90436419810c828b20cc0a2427f802e09fa09dc83302750dfe00b840e86fb20cc2394377906612321bac8332a250dbe00b841c86d720cc27243699066110a09fc017027d0d9e419882883ef20cc0fb42e590660b921b2c83306f90d864198410858720cc161434b90660f7a1a2c833093d0cbe419883a865b20cc4394329802e2b5a192c01711d90c8e00b857084a7005c12943219066160a14bc833052d0c7e4198ae2863b20cc2064317802e22c2187c017113d084e4198212861b20ccad8430b906629fa183c833114d0c0e4199612860320ccb0842ff802e1d6a175c8331c150b9e419952485b3005c41642d790664e7a163c83313e10b0641989f8857720cc50d42b7906627fa155c83314090a9e4198a54854320cc501429f906627a214ec0170b450a664198a26852720cc50c4283906628ba140c833143909c64198a2884df20cc4f7426390662962130c83313f9096e4198a8c84b320cc52d425590662a82125c83314c5092641989e2848f20cc512424390662792119c833145908be41989f6845b20cc4f34219906627ea10ac833148508264198aaa840f)))) (q (q (ReplayFast.packedGroup 6 0x9e129803d010a08840138033053602841b18b62807b021414d82a905f9009e1298085004e03ec14d40338c1e021437e87030e520c3c013c1251381008601082a90535008e01380230c360182013c0af004602141f985bf07f2013401994470536018cacb8e07244e4eb405384db0dbe00f4049896f028e009c02a87fd01590186008806101d501de09780e502962f32034c64104b5014e018805180d20d92027c13b20b1006e00d802b0796057c04180770037013c0c5805301060144155801b030217bc19d81cf04b21b2404d401b8302020c0298051055617bc12c80890a020f2c45f88c111fe23ac04e801b02bd0276364864102561c7200dc2ab010601440298259005a022428088c111d6056c14088bf11fe044c1038085068254e414d801b05160a340c192dd03ae016c11883d102d90226297809a80a7014c01682ab009e020c02981810112062c2f7810d00a20ceca6582d51c02098c45d8207035a1974165887f27124d8c00083d501fe116c0b1840907e62d4a044c04f031606040278053021a020c02882ab011217bc19d82d51c02081c54981ac811300b4029c181003206e404183cb00a619040af40538012020c15585ef010a4502028c14f0316013e1e592c100a6304c04b805105924eb4041815f030203fc01681ad04b21b24027405181064b040af92c100a6304c044818100a20aac320868d11de098c0de80fe81130aac06d80b30bde098c32280fe80a301440414077802205aa029c1f10a7a58b40c0841b0a7a025c9608085055601dc044805280ef14f40c781f1073a066c0d74053922a2b840298533227900b6016801904c100b604e8223026a08bc23c87cd0c8214c4094963d043200b416386c90ac622fc45e88ff11ea01dc3ca839b0e4100b6094839b025204f4083963d0432088c09a822f027e1b1401681fd0459041e3a28747020e0a7c2a08210805b1be41c38531013a190423c87cd0b9601dc0da8911121621240168ea90cba197c10b826f2702090a09fc13d025258f410c8223013a04d41178201049217bc0684135a58209848fa8129813a088c3208129010a4302094c085038a0dec14f809d04460be40a480c682370a3c4a441138df20cc42f78724812302440188081010a044c093821d00ea04fc0d94113810a0162087d1211f120ee440d916f00b215da074d0d3161640cc343845e817f2b54230844e81631e3405f403b80760064058806102a902c600c8155007602142fe404186c609ca01dd1f50075004e0098511040500ee04d8019029a02cc04b804101620e7403d803a816307c41108129026a1e940748572808307c42a392af0fee4cb406481128077010401d407b8fba0d5408782fd0646021459d4041803202cc1c1814d0412039403d82610236096c0f283390062052419f80af054e085405880250e9212dc37c852710fa22b402085050cf619fc25c845280f7006403d403b80320534042802500763c44793842f1e2905ae04282f882cb2b441d0871680b3535402c403b99a600ea002c00512c901560028054815b001405640c3800a030a0acc00502e5055e00281cc81cb00140724101800a0402067c005019d02ce00280b2828300140a0413b800a04ea0a9c0050629053e0028376829b00141ba414b800a1a420a3c00506c1050e00283c6826700141a5412f800a16e2093c005100d036e00280da81fb001418e40f7800a1c7a07ac00506190386002830a81bb001418340c7800a0c0a062c005060102d600282ea8147001492a409d800a0b02041c005049501ee00281e080db00140ee406380ae018a030c061010a4162030c06100da01e47468449208901e6a23801e80db0184822844901c23a32030d045088a415202fd05920b61d9c810401f800a021482c9045003e017c1b08c13275a0064030806d00f643143b3906280db001407b80c30d92416a030c00502aa078403d8120803f027403c809d208a0184026808520b2066c00f82fb00da0f342a081df000a45b410583f5129a052cadd834a80db001417d875f009a46c41c680830af201b4088812e81071cb43b3905a803f067c0cd804d049e47d460993ad05920e7496a80970d9a45b40c887a52ce645fc234894904fe0fd4041801e813b001482280610336006408093ad05920e7477581910f7101e604281f280c3001403c8bbf0e7a01840fa9059208a031c16b842f049e40f203cc061208a07d482c8079018d018639e8bbf00c101ee042845e80c3045c0624053800a01ec5704027800a0272004c0050011007e400835e800b02bc05183c3005e009c00f83c50d12014c05a800501ba01fc0bb817105f602a414b4027837e018401780fd01ea007c01383c503364d8417281a1028903f60308127037d01862028061003e4d841e2802717960b92030c1bf037203f4030839681fb4c7c07e8189033600641e2835f05b6200405382fa824706c417e411f8cb62f3c3fe411d84822c3a089c7a50269013e3df86f7028e013c0dd9647114219e449e410f8c0a0ad2082c2c30509040e1a482d082030da40aa40f182620c92053c5c5014d006e00d825c81c704c40ce40db80220c7a06cc4af0309034623c811e8073013401c40cb88f208ea05cc5e90351013e3df804e816f02141c9409d86c2411203dc64115b901b625485f905f5019e10e807a8027) (q (ReplayFast.packedGroup 6 0xdc011801f0022004c03081b906bd010e17882ef0026014a01bc00b0046004c13e82ef015e021417682770622087400780370046013402182df0469010ea21836d00b2030a01bc00b0046004c13b827d010a0c44057800f043a0bbc02682ed0085003e14d821d009a003c0d280370fa20752021c4e1022208d201bc2df0235002e02780370016012417782ed0342004c04281b700862084434824105360f6c4f080f90bb6527c15880a501461e84184404f8016012412080132b764754200404984820112005c013001606e4001400b80920bbc0428037001609b49c0833f05da0f6ca2184e3019a01541f0804f25820dcc12d404f85da0bbc06684e3028a434a024c00b006e004c139822700921adc2de808516760a72024c2fd006e004c1398225009d002e024800302b2018c04282ed06820d3c177800b019e0264a2184e30641018e02480030026565a024c037002609dc13e82ef010a171c112815705360abc1718396806f012400982ef05da00dc0068ee90016017448d80f90409002e774800a80c30d04188802c8017004c48d87070162070477190330016058400140378092021417782ed04820cfc1a68061040a087414d86070c2600dc43181fb019a0382030c01312f501569ac8af280930124022c0132b2e011400182fd07120942024c04900260e241394049802609f417e80850b7a09cc2ed89b100aa0124054829a80ab0c6c18c82ff06fe030406b405382fe011201bc0a9006e1b1a027c08500cd012611f8037003a4142022c0130006094408b85bd0042028a019c31b05fd004e009816f002600cc01fc085051100ce00980850066000c004836304e900a60608390802701140098353010a0024019805902b1004e0098049008a00cc0018467010202bc00c80c100520bbc0b380a70392005a014c009008a119c01980030026012404080af018200fc1fa826b069a021414d80bf052200941cb80190d12068c17d820f02120e9c40c881b107e45bc014808f029a518c27080d906fa046201fc019003e01e417780a70c46005a014c2a503c6048405c8fe91a1e43f2009c033000601140048295103645bc04285b104d6013c1ce829b19a600a40b28013007e0164169812080530214019802520f203a4014404f8066000c0408045001202142d8826b009e02bc1cb80c101e6014c9c08761016e582a029c03300060d34233801900ee021414d808101160c5c086826b0d120c9c0388053018a031c07a80b5029a02fc0ca94d318f605a2029c80d01760e042564029806641e41358029023a0b4c7d4404f80120114042803320f2000c13590d321ca26f48738fc70d020b4a022c2fd008a013c024812c809f011404b803300120bf4022800301de0204182804f241e4b04042803100b21dc409393ad089a549c62d9616809f01ec159404580ae002417e80330006022c02289d51bb6489c0484045a44e00240228033000602140188059024e0bd416d8074808b0024042821f1bb61c44019800301160bf40228053016e013a029c98f0bca0c8c1dd815d00e6037c1154045801202140198711052a206c8b7882110d20114027c10f21a501163888085137a01149018398808b43942fb8fc6806707d41518241006600c4003807f001256ec01ec00702e20214022834705360d0411b40338482001c03f800904be091412b8fb1064e01140199419047a19c4a3e80f080670904003815104820c9c4138006805b56ec001c03303fa000cb1e803280070154016808d00c2013c01e82e7010a05640d5813304f60d745848b0d1176000c32080d120b219f4029406180aa013c016803d05ce00cc0ac930f0056003432f849310f5015601e8284809f0064134404ba61e00aa01ed1f5006700cc6098085007a0064134802d0036023419c81e507b621ec09d83670542000c59c403d80320034025403390f600b400d801903ca00cc01e833901b6012e042804e807b0564001846d118e21740998085003642dc42f800d07b60d9a019c085003205640a0810520b100ae01982b7007a53ac015403d84e200cc15b804b00c60d6c015c28100c2015401e802b00ca2b1a02ac03d012e00b201ec055007a4b04141403d80aa00ac00c803c80ab00ac032827103ca00ac03687cf00660adc119833900aa0eac364807d05321d14262852907de091c1bd82bb2a620f241498641096e2444b23407d873a4d2408a819b113203541494055805608cc19c806d00aa1cc442a88f500da07c42a3841b027a0a641e4937f0a56190405e82ba80ab00ac119833903ca01b4012864103e2151c20d813d05324dfc2958745166e0aea01ec06516fd00ae015805504e200f401982b7108600b401982b706aa05e4018832b0525015601982b702061f7430d835517ee02aa01ec28305761d1c02a806d050200f41bd80cb079101960258063807a018c1e4403d83d200f447c828080c700cc15b823300da061c45e88f5117e190429887c30d5e0a0405e82bb00c6099c01681eb0262021c071807d05ea03242234063846600cc15b8353067e00b425b829280c300cc13282b680ab00cc35782b680a71f0c3a380ed00c900ce1208032807b079c0164033801a01b41e4808520b2190402540278042489c0294021810a00844ee80270b32257414d82a302460b3a013c085004e0a8a010c0850041) (ReplayFast.packedGroup 5 0x2a006c001001a003c193800b00a2021413e808b009e01a4033833300e20a8c060803305e900360008085001a003e02780012ab2006c1ca8018801b013c006807329aa049a006c00300360cd407e4001800200c2005c2750059000601f80850002013c006800f05de02bc14d931b004a101409c844f0015003e000800d05f6007c19f8085009e005417d808505360a8c027804d001e09dc04083a729aa01fc061400f85460bec00794d50025005604194d50185004e03b80c2801b021400982ef015e000402794fb0dbe0a6c006833f002a16c4257803500ea03cc024885300a50056042821d05361bbc36f86c529f6013c00083cf13ae133c4b78623002e00744a98277002a019410b809f00d2019c03d807100da1efc037400d80060d7c00680792b75004e009808529f6000414d821d05f60de40fd801f12a600d600a8400803f01841af401584ee021c0154013812a021400c801300861d9c01d8101006900060188353006204c40f58085002a06e401e800d0002018c00f403d8372416402c90450d020564add803d0545021e1528384801b0a94006400b8016071a015c2af00550176152805c8107002c073407f8016042a03ec2a503a901ee152814c80f308c401540778016070a035c00b00d501cea87802a80e30a9407a406d854a0372034c2a5018d019e15280b480cb1ff40154063a74600aa02cc00b1ea501560058f4a80a7002c768404f80163d42024c00b1ee1011e0058ecc808b002c7ab404380163e6a020c00b0186011c0348f9880730d541ab8002806f0d341a78002806b002c7c4401f8016025c0a38f888033002c7b540139f32002e042800b0032004c00f95970005007e024800b803e002c009828904f20bea00fc0190006004c0dc4019810a006400f80130081007e00c800b05e9006600c819b003d00660058019005e0bea00cc0130032101200fc157003302141448019010a007c05780190046004c13b80850016010c7268037008900660118085003245042d68085003202bc120800b20ea3c9c17d93f5286d00660578019006900de029829a806b008c00582fb008642fc2e280368033002c05782fb008616cc1208035041a20748ed835500721a0c02780192636029c257860118f5014e17d85c5009a4a5c57e896f023d013e77e8f231e2a111432340398b66090400590031dd600e4a1b40458026384c73481371cb500de2d980230482002c8398f25227604dc01b91108087511c0d382fa806f50dc2579296803f004c736400b8026002c011801f006e010c08b88f90005010e01b801f0016008c009834f02c6000a00fc037008600dc022800b015e))) (q (ReplayFast.packedGroup 3 0x1c3038613067e218c2718040800f00040178023010a001c3888011008e0154022805f0da5001e000802f000e000c70d848e800f00040178023010603dc0428341015e001c0a1804e800f139c27189bb289e033c58340018002489c000833d069a00dcadd839f069e001c2014001801a0004042800f002e0054005927500520a8a00bc00d002e002c042829b001e0004166821d05fa0bd410f80030db258fc03a808108c200ac16d807c802f003c00080158072119c1a183551371003e000800f1bb6003439e82cd000658fc04589d4802701a4015400f86aa0044027400d80ae0d5c000c08500020c9c006800f06c6) (q (ReplayFast.packedGroup 2 0x54c001827306c600140dc80010042002c2de8153000609cc042829b000e013a005c001000a002c13980268017001417b82fd01a602ba003c2f500d61adc0094005800200240038351007e001c01b8001091e00bc17d834d00ba0014025949e800f000400480850512000401780230106021414d805b05f6) (ReplayFast.packedGroup 0 0x292270002002404281b900020014010800b0b7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37031 : (runProg 6 (evenMask 217) (s37031,get4 s37031 0) p37031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h44 h78 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R Z7491 u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4771 u8 8),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5816 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2680,Z6706,Z2680,Z2680⟩⟩,⟨⟨(R u100 Z177 100),Z3682,(R (R Z7647 u44 44) u108 108),(R u100 Z177 100)⟩,⟨(R Z1044 u22 22),(R Z4881 u8 8),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z6035 u82 82),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2871,(R (R Z6910 u82 82) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R Z7797 u104 104),(R u65 Z434 65)⟩,⟨Z1343,Z5218,Z1343,Z1343⟩,⟨Z2300,(R (R Z6274 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3050 127),(R Z7130 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4240,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1553,(R Z5589 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2518 49),(R (R Z6552 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3220,(R Z7268 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u65 Z27 65)⟩,⟨Z941,(R Z4805 u8 8),Z941,Z941⟩,⟨(R Z1918 u102 102),Z5842,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2706 49),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R (R Z7679 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4898 u8 8),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2125,(R Z6102 u82 82),Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z6987 u44 44) u94 94) u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3886,(R (R (R Z7824 u44 44) u104 104) u108 108),(R (R Z485 u14 14) u26 26)⟩,⟨Z1390,Z5264,Z1390,Z1390⟩,⟨Z2349,(R Z6354 u88 88),Z2349,Z2349⟩,⟨(R Z3094 u44 44),Z7162,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4478 u102 102),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1631,(R Z5673 u102 102),Z1631,Z1631⟩,⟨(R u113 Z2538 113),Z6591,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),(R Z7291 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3559,(R Z7544 u88 88),(R u1 Z44 1)⟩,⟨Z970,(R Z4836 u8 8),Z970,Z970⟩,⟨Z1936,(R Z5911 u94 94),Z1936,Z1936⟩,⟨Z2767,(R Z6804 u88 88),Z2767,Z2767⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z3761,(R (R (R Z7725 u44 44) u94 94) u108 108),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1191,Z4934,Z1191,Z1191⟩,⟨Z2155,Z6163,Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,(R Z4018 u8 8),(R (R Z7846 u44 44) u108 108),Z512⟩,⟨(R u90 Z1423 90),Z5291,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u78 Z2381 78),Z6414,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R Z3123 u108 108),(R (R Z7195 u82 82) u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4592 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,Z5734,Z1712,Z1712⟩,⟨(R u113 Z2572 113),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3266 63),Z7354,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z7564 u88 88),(R u65 Z117 65)⟩,⟨Z986,(R Z4855 u8 8),Z986,Z986⟩,⟨Z2015,Z5999,Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R Z6867 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3814,Z7758,Z349⟩,⟨(R u90 Z1268 90),Z5011,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2185 u108 108),(R Z6211 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3002,(R Z7083 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z565,Z4074,Z565,Z565⟩,⟨Z1447,Z5309,Z1447,Z1447⟩,⟨Z2454,(R (R Z6476 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3183,(R (R Z7231 u82 82) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z757 79),Z4730,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R Z5795 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3298 127),(R (R Z7383 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R Z7503 u88 88),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4776 u8 8),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,Z5824,Z1873,Z1873⟩,⟨Z2684,Z6721,Z2684,Z2684⟩⟩,⟨⟨(R u100 Z182 100),Z3690,(R (R Z7655 u44 44) u108 108),(R u100 Z182 100)⟩,⟨(R u86 Z1051 86),(R Z4886 u8 8),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2104,Z6054,Z2104,Z2104⟩,⟨Z2880,(R Z6949 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R Z7801 u104 104),(R u65 Z446 65)⟩,⟨Z1356,Z5235,Z1356,Z1356⟩,⟨Z2326,(R Z6295 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3061 127),Z7134,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4248,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5606,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6562,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3227 u94 94),(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R (R Z7521 u88 88) u94 94),(R u65 Z31 65)⟩,⟨Z951,(R Z4809 u8 8),Z951,Z951⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨(R u113 Z2727 113),Z6767,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,Z7685,(R u65 Z237 65)⟩,⟨Z1142,(R Z4902 u8 8),Z1142,Z1142⟩,⟨Z2133,(R Z6115 u88 88),Z2133,Z2133⟩,⟨(R u49 Z2920 49),Z6997,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z3982 u8 8),(R Z7829 u104 104),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1399,(R Z5278 u102 102),Z1399,Z1399⟩,⟨Z2354,(R (R Z6374 u88 88) u104 104),Z2354,Z2354⟩,⟨Z3099,(R (R Z7166 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4511,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R Z1655 u94 94),Z5683,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6602 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),(R Z7310 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R (R Z7549 u88 88) u104 104),(R u65 Z65 65)⟩,⟨Z974,(R Z4841 u8 8),Z974,Z974⟩,⟨Z1940,Z5947,Z1940,Z1940⟩,⟨(R Z2778 u22 22),(R (R Z6824 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z3765,(R Z7741 u104 104),(R u86 (R u78 Z290 78) 86)⟩,⟨(R (R Z1208 u8 8) u22 22),Z4980,(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨Z2167,(R (R Z6179 u82 82) u88 88),Z2167,Z2167⟩,⟨Z2977,Z7032,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z525 15),(R Z4028 u8 8),Z7852,(R u15 Z525 15)⟩,⟨Z1429,Z5295,Z1429,Z1429⟩,⟨(R u78 Z2390 78),(R Z6424 u104 104),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u63 Z3140 63),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4611 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u36 36),Z5739,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2594,(R (R Z6656 u44 44) u108 108),Z2594,Z2594⟩,⟨(R u63 Z3270 63),Z7359,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R (R Z7581 u94 94) u104 104),(R u65 Z128 65)⟩,⟨Z990,(R (R Z4868 u8 8) u102 102),Z990,Z990⟩,⟨(R Z2024 u104 104),(R (R Z6010 u44 44) u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6874 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3827,(R (R Z7762 u44 44) u108 108),(R Z401 u104 104)⟩,⟨Z1280,(R Z5027 u102 102),Z1280,Z1280⟩,⟨Z2189,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2189,Z2189⟩,⟨(R u90 Z3007 90),(R Z7089 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z589 u44 44),Z4096,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1464,Z5453,Z1464,Z1464⟩,⟨Z2478,(R Z6498 u94 94),Z2478,Z2478⟩,⟨Z3196,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z768 15),(R Z4739 u8 8),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1799 100),(R Z5801 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2647,(R (R Z6680 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3317,(R (R Z7390 u44 44) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u65 Z19 65)⟩,⟨(R Z887 u22 22),(R Z4780 u8 8),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1893,Z5830,Z1893,Z1893⟩,⟨Z2688,Z6742,Z2688,Z2688⟩⟩,⟨⟨(R u100 Z187 100),Z3697,(R (R (R Z7668 u44 44) u104 104) u108 108),(R u100 Z187 100)⟩,⟨(R u86 Z1058 86),(R Z4890 u8 8),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2110,Z6070,Z2110,Z2110⟩,⟨Z2884,(R Z6958 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z452 65),Z3876,(R (R Z7809 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1369,Z5243,Z1369,Z1369⟩,⟨Z2338,Z6318,Z2338,Z2338⟩,⟨Z3071,(R (R Z7147 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),Z4358,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5635,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z6570,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R Z7527 u88 88),(R u1 Z36 1)⟩,⟨Z961,(R Z4826 u8 8),Z961,Z961⟩,⟨Z1928,Z5857,Z1928,Z1928⟩,⟨(R u113 Z2738 113),Z6776,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3739,(R (R (R Z7707 u44 44) u94 94) u108 108),Z247⟩,⟨Z1168,Z4925,Z1168,Z1168⟩,⟨Z2141,Z6139,Z2141,Z2141⟩,⟨(R u113 Z2940 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z3998 u8 8),(R (R Z7834 u44 44) u108 108),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1403,(R Z5282 u102 102),Z1403,Z1403⟩,⟨Z2362,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2362,Z2362⟩,⟨Z3110,(R Z7176 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4528,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z6612 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),(R Z7317 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3613,(R Z7553 u88 88),(R Z87 u82 82)⟩,⟨Z978,(R Z4846 u8 8),Z978,Z978⟩,⟨Z1944,(R Z5962 u82 82),Z1944,Z1944⟩,⟨(R u86 Z2792 86),Z6842,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,(R Z7748 u104 104),(R u79 Z331 79)⟩,⟨(R Z1256 u26 26),Z4989,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2171,(R (R Z6190 u82 82) u94 94),Z2171,Z2171⟩,⟨(R Z2990 u26 26),(R (R (R Z7048 u44 44) u82 82) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4036 u8 8),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1433 90),Z5299,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6442,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4636,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1754 100),Z5750,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2608 49),Z6663,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3274 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R (R Z7618 u44 44) u108 108),Z141⟩,⟨Z1016,(R (R Z4872 u8 8) u102 102),Z1016,Z1016⟩,⟨Z2029,Z6015,Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6881,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3832,Z7766,(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z5040,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2229,(R Z6223 u82 82),Z2229,Z2229⟩,⟨(R u90 Z3011 90),(R Z7093 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,⟨(R Z1494 u94 94),Z5460,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2503 u108 108),Z6534,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3200,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4744 u8 8),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1817,(R Z5807 u102 102),Z1817,Z1817⟩,⟨(R Z2668 u36 36),(R (R Z6686 u44 44) u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3324,(R Z7401 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R (R Z7512 u88 88) u94 94),(R u65 Z23 65)⟩,⟨Z922,(R Z4800 u8 8),Z922,Z922⟩,⟨Z1911,Z5834,Z1911,Z1911⟩,⟨(R u100 Z2692 100),(R (R Z6750 u82 82) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3704,(R (R Z7673 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z4894 u8 8),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2116,Z6090,Z2116,Z2116⟩,⟨(R Z2906 u104 104),(R Z6975 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3881,Z7815,(R (R Z480 u14 14) u26 26)⟩,⟨Z1381,Z5252,Z1381,Z1381⟩,⟨Z2344,(R (R Z6332 u44 44) u108 108),Z2344,Z2344⟩,⟨Z3086,(R Z7156 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z660 79),Z4458,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1621,Z5648,Z1621,Z1621⟩,⟨(R u113 Z2534 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u1 Z40 1)⟩,⟨Z965,(R Z4832 u8 8),Z965,Z965⟩,⟨Z1932,Z5862,Z1932,Z1932⟩,⟨(R u113 Z2745 113),(R Z6798 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3756,(R (R Z7716 u94 94) u104 104),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1180 u88 88),Z4930,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,(R (R Z6152 u44 44) u108 108),Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R (R (R Z7017 u44 44) u104 104) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4006 u8 8),Z7839,(R u90 Z501 90)⟩,⟨Z1413,Z5286,Z1413,Z1413⟩,⟨Z2375,(R Z6398 u88 88),Z2375,Z2375⟩,⟨Z3119,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z730 15),Z4542,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5722 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z6623,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3261 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u1 Z102 1)⟩,⟨Z982,(R Z4851 u8 8),Z982,Z982⟩,⟨Z1981,Z5982,Z1981,Z1981⟩,⟨Z2806,(R Z6849 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3799,(R Z7752 u104 104),(R u79 Z341 79)⟩,⟨(R u90 Z1262 90),Z5005,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2181,(R Z6202 u82 82),Z2181,Z2181⟩,⟨(R u90 Z2995 90),Z7062,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4044 u8 8),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1437,Z5303,Z1437,Z1437⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6466 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4694,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1785,(R Z5791 u102 102),Z1785,Z1785⟩,⟨(R u113 Z2623 113),Z6670,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z173,Z3663,(R Z7635 u94 94),Z173⟩,⟨(R Z1020 u82 82),(R Z4876 u8 8),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2044,Z6026,Z2044,Z2044⟩,⟨Z2860,(R (R Z6903 u82 82) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z420 1),Z3849,(R (R (R Z7777 u44 44) u104 104) u108 108),(R u1 Z420 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5052,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2238 u108 108),(R Z6230 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3025 63),Z7116,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z612,Z4222,Z612,Z612⟩,⟨Z1499,Z5495,Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6547,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3211,(R Z7256 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z792 79),(R Z4748 u8 8),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1860 100),(R Z5812 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2672 u36 36),Z6694,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3351,(R (R Z7448 u44 44) u108 108),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4772 u8 8),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5817,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u100 Z2681 100),Z6712,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z179,Z3684,Z7648,Z179⟩,⟨(R Z1045 u22 22),(R Z4882 u8 8),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨Z2872,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z437 65),Z3863,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z437 65)⟩,⟨Z1344,Z5219,Z1344,Z1344⟩,⟨Z2301,(R (R Z6275 u44 44) u108 108),Z2301,Z2301⟩,⟨(R u127 Z3051 127),Z7131,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4242,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5599 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2521 49),Z6555,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3224,(R Z7269 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R (R Z7518 u88 88) u94 94),(R u65 Z28 65)⟩,⟨Z948,(R Z4806 u8 8),Z948,Z948⟩,⟨(R Z1919 u102 102),Z5843,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6761 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R (R Z7680 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z4899 u8 8),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2128,(R Z6103 u82 82),Z2128,Z2128⟩,⟨(R (R Z2911 u88 88) u104 104),Z6993,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z486 78),Z3930,(R (R (R Z7825 u44 44) u104 104) u108 108),(R u78 Z486 78)⟩,⟨Z1392,Z5265,Z1392,Z1392⟩,⟨Z2350,(R Z6362 u88 88),Z2350,Z2350⟩,⟨(R Z3095 u44 44),(R (R Z7163 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u78 Z710 78),Z4486,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1651,(R Z5676 u102 102),Z1651,Z1651⟩,⟨(R u113 Z2540 113),Z6594,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),(R Z7292 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R (R Z7546 u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z971,(R Z4837 u8 8),Z971,Z971⟩,⟨Z1937,Z5915,Z1937,Z1937⟩,⟨(R Z2775 u22 22),(R Z6805 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u78 Z284 78),Z3762,(R (R (R Z7726 u44 44) u94 94) u108 108),(R u78 Z284 78)⟩,⟨Z1200,Z4935,Z1200,Z1200⟩,⟨Z2156,(R Z6174 u82 82),Z2156,Z2156⟩,⟨Z2961,(R (R Z7028 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z517 15),(R Z4020 u8 8),(R (R Z7847 u44 44) u108 108),(R u15 Z517 15)⟩,⟨(R u90 Z1424 90),Z5292,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u78 Z2384 78),Z6416,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3124,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z737 15),(R Z4598 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1733 u36 36),Z5735,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2573 113),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3267 63),(R Z7355 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R Z7565 u88 88),(R u65 Z118 65)⟩,⟨Z987,(R Z4856 u8 8),Z987,Z987⟩,⟨Z2016,Z6006,Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R Z6868 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,Z3816,(R (R Z7759 u44 44) u108 108),Z380⟩,⟨(R u90 Z1271 90),(R Z5021 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2186 u108 108),(R (R (R Z6213 u44 44) u82 82) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3004 90),(R Z7085 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z576,Z4078,Z576,Z576⟩,⟨Z1452,Z5310,Z1452,Z1452⟩,⟨(R Z2475 u44 44),Z6486,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3184,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3184,Z3184⟩⟩,⟨⟨Z758,(R Z4734 u8 8),Z758,Z758⟩,⟨(R u100 Z1796 100),(R Z5796 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2635 113),(R (R Z6677 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3299 127),Z7387,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z7504 u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4777 u8 8),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1874,Z5826,Z1874,Z1874⟩,⟨(R u100 Z2685 100),(R Z6731 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3691,(R Z7660 u104 104),(R u100 Z183 100)⟩,⟨(R u86 Z1052 86),(R Z4887 u8 8),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2107,Z6062,Z2107,Z2107⟩,⟨Z2881,(R (R Z6952 u88 88) u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z447 65),Z3873,(R Z7802 u104 104),(R u65 Z447 65)⟩,⟨Z1363,Z5236,Z1363,Z1363⟩,⟨Z2327,Z6300,Z2327,Z2327⟩,⟨(R u127 Z3062 127),Z7135,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4250,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5623 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),Z6563,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3228 u94 94),(R (R Z7274 u82 82) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R Z7523 u88 88),(R u65 Z32 65)⟩,⟨Z952,(R Z4810 u8 8),Z952,Z952⟩,⟨Z1925,Z5854,Z1925,Z1925⟩,⟨(R u113 Z2731 113),Z6769,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3735,(R (R Z7690 u94 94) u104 104),(R u65 Z238 65)⟩,⟨Z1153,(R Z4903 u8 8),Z1153,Z1153⟩,⟨Z2134,Z6131,Z2134,Z2134⟩,⟨(R u49 Z2921 49),Z6998,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u78 Z492 78),(R Z3984 u8 8),(R Z7830 u104 104),(R u78 Z492 78)⟩,⟨Z1400,(R Z5279 u102 102),Z1400,Z1400⟩,⟨Z2356,(R Z6378 u88 88),Z2356,Z2356⟩,⟨Z3101,Z7169,Z3101,Z3101⟩⟩,⟨⟨(R u78 Z719 78),(R Z4518 u102 102),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5689,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2544 49),Z6608,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),(R Z7312 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R (R Z7550 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z975,(R Z4842 u8 8),Z975,Z975⟩,⟨Z1941,Z5954,Z1941,Z1941⟩,⟨(R Z2779 u22 22),Z6826,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z300,Z3767,(R (R Z7743 u44 44) u108 108),Z300⟩,⟨Z1235,(R Z4982 u102 102),Z1235,Z1235⟩,⟨Z2168,(R (R Z6180 u82 82) u88 88),Z2168,Z2168⟩,⟨Z2982,Z7034,Z2982,Z2982⟩⟩,⟨⟨(R u15 Z531 15),(R Z4030 u8 8),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1430,Z5296,Z1430,Z1430⟩,⟨(R u78 Z2393 78),(R (R Z6430 u44 44) u108 108),(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u127 Z3151 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4618 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1737,Z5747,Z1737,Z1737⟩,⟨(R u49 Z2595 49),Z6658,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3271 63),Z7360,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R (R Z7592 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1004,(R (R Z4869 u8 8) u102 102),Z1004,Z1004⟩,⟨(R Z2025 u104 104),(R (R Z6011 u44 44) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6875 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3829,Z7763,(R (R Z402 u88 88) u104 104)⟩,⟨Z1287,(R Z5028 u102 102),Z1287,Z1287⟩,⟨Z2203,(R Z6218 u82 82),Z2203,Z2203⟩,⟨Z3008,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R Z590 u44 44),Z4106,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1465,(R Z5455 u102 102),Z1465,Z1465⟩,⟨(R Z2479 u44 44),(R Z6512 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3197,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4740 u8 8),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u100 Z1800 100),(R Z5802 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2658,(R (R Z6682 u44 44) u108 108),Z2658,Z2658⟩,⟨Z3318,(R (R Z7391 u44 44) u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R Z7508 u88 88),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R Z4781 u8 8),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1894,Z5831,Z1894,Z1894⟩,⟨(R u100 Z2689 100),(R (R Z6743 u44 44) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z188,Z3699,(R Z7669 u104 104),Z188⟩,⟨(R u86 Z1059 86),(R Z4891 u8 8),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2112,(R (R Z6082 u44 44) u108 108),Z2112,Z2112⟩,⟨Z2885,(R Z6971 u94 94),Z2885,Z2885⟩⟩,⟨⟨Z455,Z3878,(R (R Z7810 u44 44) u108 108),Z455⟩,⟨Z1371,Z5244,Z1371,Z1371⟩,⟨Z2339,Z6328,Z2339,Z2339⟩,⟨Z3073,(R Z7152 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z657 79),Z4362,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨(R u113 Z2531 113),Z6571,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3235 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R Z7528 u88 88),(R u1 Z37 1)⟩,⟨Z962,(R Z4827 u8 8),Z962,Z962⟩,⟨Z1929,Z5858,Z1929,Z1929⟩,⟨(R u113 Z2739 113),(R Z6794 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3745,(R (R (R (R Z7713 u44 44) u94 94) u104 104) u108 108),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R Z1176 u88 88),Z4926,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2142,Z6147,Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z7012,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4000 u8 8),(R (R Z7835 u44 44) u108 108),(R u78 Z498 78)⟩,⟨Z1404,(R Z5283 u102 102),Z1404,Z1404⟩,⟨Z2365,(R Z6386 u88 88),Z2365,Z2365⟩,⟨Z3112,(R Z7178 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4536,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5717 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z6615,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),(R Z7319 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7556 u88 88),Z88⟩,⟨Z979,(R Z4847 u8 8),Z979,Z979⟩,⟨Z1950,(R Z5963 u82 82),Z1950,Z1950⟩,⟨(R u86 Z2794 86),(R (R Z6843 u44 44) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3793,(R (R (R Z7749 u44 44) u104 104) u108 108),(R u79 Z334 79)⟩,⟨(R Z1257 u26 26),(R Z4993 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2172,(R Z6194 u82 82),Z2172,Z2172⟩,⟨(R Z2991 u26 26),(R Z7054 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4038 u8 8),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1434 90),Z5300,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6444,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4658,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u102 102),Z5751,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2610 49),Z6666,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3291 127),(R Z7370 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3647,(R (R Z7624 u44 44) u108 108),(R Z162 u8 8)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4873 u8 8) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2032,Z6018,Z2032,Z2032⟩,⟨(R u127 Z2852 127),Z6882,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3842,Z7767,Z406⟩,⟨(R u90 Z1330 90),Z5042,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2230,(R Z6226 u82 82),Z2230,Z2230⟩,⟨Z3012,(R Z7094 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z602,Z4204,Z602,Z602⟩,⟨(R Z1495 u94 94),(R Z5478 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2504 u104 104),Z6535,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3201,(R Z7253 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z789 79),(R Z4745 u8 8),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1847 100),(R Z5808 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2669,(R (R Z6687 u44 44) u108 108),Z2669,Z2669⟩,⟨Z3325,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R (R Z7513 u88 88) u94 94),(R u65 Z24 65)⟩,⟨Z934,(R Z4801 u8 8),Z934,Z934⟩,⟨Z1912,Z5838,Z1912,Z1912⟩,⟨(R u100 Z2693 100),(R Z6752 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3706,Z7676,(R u1 Z213 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z4895 u8 8),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2119,Z6091,Z2119,Z2119⟩,⟨(R Z2907 u88 88),(R (R Z6977 u44 44) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3883,(R (R (R Z7818 u44 44) u104 104) u108 108),(R (R Z482 u14 14) u26 26)⟩,⟨Z1382,(R Z5259 u102 102),Z1382,Z1382⟩,⟨Z2345,Z6343,Z2345,Z2345⟩,⟨Z3089,(R Z7157 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z702 78),Z4462,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1628,Z5650,Z1628,Z1628⟩,⟨(R u113 Z2535 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3242 63),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,(R (R Z7539 u88 88) u104 104),(R u1 Z41 1)⟩,⟨Z966,(R Z4833 u8 8),Z966,Z966⟩,⟨Z1933,Z5870,Z1933,Z1933⟩,⟨Z2753,(R (R Z6799 u88 88) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3758,(R (R Z7717 u94 94) u104 104),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1181,Z4931,Z1181,Z1181⟩,⟨Z2146,Z6158,Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z7019 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4008 u8 8),(R (R Z7843 u44 44) u108 108),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1414,Z5288,Z1414,Z1414⟩,⟨Z2377,Z6402,Z2377,Z2377⟩,⟨(R Z3120 u108 108),(R Z7185 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4544,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5723 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),Z6624,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3263 127),Z7340,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u1 Z104 1)⟩,⟨Z983,(R Z4852 u8 8),Z983,Z983⟩,⟨Z1998,Z5990,Z1998,Z1998⟩,⟨(R u63 Z2808 63),(R (R Z6858 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R Z7753 u104 104),(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),Z5008,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2182,(R Z6203 u82 82),Z2182,Z2182⟩,⟨Z2997,(R (R Z7063 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z556 79),(R Z4046 u8 8),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1438,Z5305,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6473 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4696,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R Z5792 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),Z6672,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),(R Z7380 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3665,(R (R (R Z7638 u44 44) u94 94) u108 108),(R u100 Z174 100)⟩,⟨(R Z1021 u88 88),(R Z4877 u8 8),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2051 u36 36),Z6028,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2863,(R Z6905 u82 82),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z421 1),Z3854,(R (R Z7788 u44 44) u108 108),(R u1 Z421 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5054,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R Z2240 u108 108),Z6247,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7121 u94 94) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4224,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1504,Z5499,Z1504,Z1504⟩,⟨(R u49 Z2511 49),(R (R Z6549 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3214,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z793 79),(R Z4749 u8 8),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5813 u102 102),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R Z2673 u36 36),Z6695,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3352,Z7450,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R (R Z7501 u88 88) u94 94),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4773 u8 8),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5818,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2682,Z6713,Z2682,Z2682⟩⟩,⟨⟨(R u100 Z180 100),Z3686,Z7649,(R u100 Z180 100)⟩,⟨(R Z1046 u22 22),(R Z4883 u8 8),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2084,(R Z6046 u88 88),Z2084,Z2084⟩,⟨Z2875,Z6920,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),Z3864,(R Z7799 u104 104),(R u65 Z440 65)⟩,⟨Z1345,Z5220,Z1345,Z1345⟩,⟨Z2318,(R (R Z6276 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3056 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4244,Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5604,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6558,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3225 u94 94),(R Z7270 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R (R Z7519 u88 88) u94 94),(R u65 Z29 65)⟩,⟨Z949,(R Z4807 u8 8),Z949,Z949⟩,⟨(R Z1920 u102 102),Z5847,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2718 49),(R Z6762 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R (R Z7681 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1129,(R Z4900 u8 8),Z1129,Z1129⟩,⟨Z2130,Z6110,Z2130,Z2130⟩,⟨Z2912,(R Z6994 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u90 Z488 90),(R Z3974 u8 8),(R (R (R Z7826 u44 44) u104 104) u108 108),(R u90 Z488 90)⟩,⟨Z1393,Z5266,Z1393,Z1393⟩,⟨Z2351,(R Z6370 u88 88),Z2351,Z2351⟩,⟨(R Z3096 u44 44),(R (R Z7164 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u78 Z712 78),Z4498,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5677 u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2541,Z6595,Z2541,Z2541⟩,⟨(R u127 Z3250 127),(R Z7308 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u65 Z62 65)⟩,⟨Z972,(R Z4838 u8 8),Z972,Z972⟩,⟨Z1938,Z5919,Z1938,Z1938⟩,⟨(R Z2776 u22 22),(R Z6811 u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u86 Z285 86),Z3763,(R Z7730 u94 94),(R u86 Z285 86)⟩,⟨(R Z1204 u22 22),Z4936,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2160 u44 44),(R Z6176 u82 82),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2965,(R (R Z7029 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),(R Z4022 u8 8),(R (R Z7848 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1425,Z5293,Z1425,Z1425⟩,⟨Z2386,Z6418,Z2386,Z2386⟩,⟨(R u63 Z3127 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4602 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1734 u36 36),Z5736,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2575 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3268 63),Z7356,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R Z7566 u88 88),(R u65 Z126 65)⟩,⟨Z988,(R Z4857 u8 8),Z988,Z988⟩,⟨Z2019,Z6007,Z2019,Z2019⟩,⟨(R u127 Z2837 127),(R (R Z6869 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z390,Z3817,(R (R Z7760 u44 44) u108 108),Z390⟩,⟨Z1273,(R Z5025 u102 102),Z1273,Z1273⟩,⟨Z2187,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2187,Z2187⟩,⟨Z3005,(R Z7087 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z579,Z4080,Z579,Z579⟩,⟨Z1453,Z5311,Z1453,Z1453⟩,⟨(R Z2476 u44 44),Z6490,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3194,(R Z7234 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z764 15),(R Z4736 u8 8),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1797 100),(R Z5797 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2636 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3300 127),(R (R Z7388 u44 44) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R (R Z7505 u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4778 u8 8),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1875,Z5827,Z1875,Z1875⟩,⟨Z2686,Z6738,Z2686,Z2686⟩⟩,⟨⟨(R u100 Z185 100),Z3694,(R (R Z7662 u44 44) u108 108),(R u100 Z185 100)⟩,⟨(R u86 Z1053 86),(R Z4888 u8 8),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2108,Z6063,Z2108,Z2108⟩,⟨Z2882,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z449 65),Z3874,(R (R Z7803 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1364,(R Z5238 u102 102),Z1364,Z1364⟩,⟨Z2329,Z6310,Z2329,Z2329⟩,⟨(R u127 Z3063 127),Z7136,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4328,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5624 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6564,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3229 u94 94),(R (R Z7275 u82 82) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R (R Z7524 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z953,(R Z4811 u8 8),Z953,Z953⟩,⟨Z1926,Z5855,Z1926,Z1926⟩,⟨(R u113 Z2732 113),(R Z6772 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R (R (R Z7692 u44 44) u94 94) u108 108),(R u65 Z239 65)⟩,⟨Z1155,Z4922,Z1155,Z1155⟩,⟨Z2135,Z6134,Z2135,Z2135⟩,⟨(R u49 Z2929 49),Z6999,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u90 Z495 90),(R Z3990 u8 8),(R Z7832 u104 104),(R u90 Z495 90)⟩,⟨Z1401,(R Z5280 u102 102),Z1401,Z1401⟩,⟨Z2359,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2359,Z2359⟩,⟨Z3106,Z7170,Z3106,Z3106⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4520 u102 102),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R Z1657 u88 88),Z5693,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2545 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R (R Z7551 u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z976,(R Z4843 u8 8),Z976,Z976⟩,⟨Z1942,Z5958,Z1942,Z1942⟩,⟨(R u86 Z2783 86),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,Z7745,(R u15 Z320 15)⟩,⟨Z1251,Z4987,Z1251,Z1251⟩,⟨Z2169,(R Z6182 u82 82),Z2169,Z2169⟩,⟨(R Z2987 u26 26),(R (R Z7039 u82 82) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4032 u8 8),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1431 90),Z5297,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2395 u102 102),(R (R Z6432 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3152 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4619 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1752 100),Z5748,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2597 49),Z6660,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),Z7361,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R Z7612 u104 104),(R u65 Z130 65)⟩,⟨Z1005,(R (R Z4870 u8 8) u102 102),Z1005,Z1005⟩,⟨(R Z2027 u104 104),(R (R Z6012 u44 44) u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z6876 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3830,Z7764,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1317 90),Z5032,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2212 u44 44),(R Z6219 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3009 90),(R Z7091 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z591 u44 44),Z4110,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1490,Z5456,Z1490,Z1490⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6514 u44 44) u94 94) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3198,(R Z7249 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z4742 u8 8) u102 102),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u100 Z1801 100),(R Z5803 u102 102),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2662,(R (R Z6683 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3320,(R Z7399 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7509 u88 88),(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4782 u8 8),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1896,Z5832,Z1896,Z1896⟩,⟨(R u100 Z2690 100),Z6747,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z194,Z3701,(R Z7670 u104 104),Z194⟩,⟨Z1075,(R Z4892 u8 8),Z1075,Z1075⟩,⟨Z2113,(R (R Z6083 u44 44) u108 108),Z2113,Z2113⟩,⟨Z2886,Z6972,Z2886,Z2886⟩⟩,⟨⟨Z459,Z3879,(R (R Z7811 u44 44) u108 108),Z459⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨Z2342,(R (R Z6330 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3080,(R (R (R Z7153 u44 44) u104 104) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1617,Z5639,Z1617,Z1617⟩,⟨(R u113 Z2532 113),Z6578,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R Z7529 u88 88),(R u1 Z38 1)⟩,⟨Z963,(R (R Z4829 u8 8) u102 102),Z963,Z963⟩,⟨Z1930,Z5859,Z1930,Z1930⟩,⟨(R u113 Z2743 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3746,(R (R Z7714 u94 94) u104 104),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1177 u88 88),(R Z4928 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,(R (R Z6150 u44 44) u108 108),Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z7014,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4002 u8 8),(R (R Z7836 u44 44) u108 108),(R u90 Z499 90)⟩,⟨Z1411,(R Z5284 u102 102),Z1411,Z1411⟩,⟨Z2369,(R Z6395 u88 88),Z2369,Z2369⟩,⟨Z3115,(R Z7180 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z727 15),Z4538,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5718 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z6619,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),Z7333,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u1 Z91 1)⟩,⟨Z980,(R Z4848 u8 8),Z980,Z980⟩,⟨Z1977,Z5970,Z1977,Z1977⟩,⟨(R u86 Z2797 86),Z6845,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R Z7750 u104 104),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),Z5001,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2179,(R Z6198 u82 82),Z2179,Z2179⟩,⟨Z2992,Z7058,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),(R Z4040 u8 8),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1435 90),Z5301,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6454,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4678,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z5789 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6667,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3292 127),Z7374,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3649,(R (R Z7625 u44 44) u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4874 u8 8) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2033,Z6022,Z2033,Z2033⟩,⟨Z2855,(R Z6884 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3847,Z7768,(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5043,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R Z2236 u108 108),(R Z6227 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,(R Z7100 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z605,Z4206,Z605,Z605⟩,⟨(R Z1496 u94 94),Z5485,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6538,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3208,(R Z7254 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z790 79),(R Z4746 u8 8),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1848 100),(R Z5810 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2670 u36 36),(R (R Z6688 u44 44) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3326,(R (R Z7429 u44 44) u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R (R Z7514 u88 88) u94 94),(R u65 Z25 65)⟩,⟨Z939,(R Z4802 u8 8),Z939,Z939⟩,⟨Z1913,Z5839,Z1913,Z1913⟩,⟨Z2695,(R Z6754 u82 82),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z221 65),Z3707,Z7677,(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4896 u8 8),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2121,Z6095,Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u104 104),Z6979,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z483 u26 26),Z3884,(R Z7821 u104 104),(R Z483 u26 26)⟩,⟨Z1388,Z5261,Z1388,Z1388⟩,⟨Z2347,Z6348,Z2347,Z2347⟩,⟨(R Z3092 u44 44),(R (R Z7158 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u78 Z704 78),Z4466,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1629,Z5658,Z1629,Z1629⟩,⟨(R u113 Z2536 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3244 63),(R Z7288 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u1 Z42 1)⟩,⟨Z967,(R Z4834 u8 8),Z967,Z967⟩,⟨Z1934,Z5872,Z1934,Z1934⟩,⟨Z2756,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2756,Z2756⟩⟩,⟨⟨(R u78 Z275 78),Z3759,(R (R (R Z7718 u44 44) u94 94) u108 108),(R u78 Z275 78)⟩,⟨Z1187,Z4932,Z1187,Z1187⟩,⟨Z2153,Z6159,Z2153,Z2153⟩,⟨(R u113 Z2955 113),(R Z7020 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4014 u8 8) u102 102),(R (R Z7844 u44 44) u108 108),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1421 90),Z5289,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u78 Z2378 78),(R Z6408 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3121 u108 108),(R (R Z7188 u82 82) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),Z4546,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5728,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),Z6628,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,(R (R Z7346 u94 94) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R Z7562 u88 88),(R u65 Z115 65)⟩,⟨Z984,(R Z4853 u8 8),Z984,Z984⟩,⟨Z2001,Z5994,Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R (R Z7754 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u90 Z1265 90),Z5009,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2183 u108 108),(R Z6204 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z2998 90),Z7067,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4054,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1439,Z5307,Z1439,Z1439⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6474 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R (R Z7227 u82 82) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z754 79),Z4710,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R Z5793 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3296 127),(R Z7381 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z175,Z3674,Z7644,Z175⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4879 u8 8),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6030,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2866,(R Z6907 u82 82),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z424 1),Z3858,(R (R Z7789 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5213 u102 102),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2241,(R Z6251 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4234,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u26 26),Z5503,(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z1525 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2514 49),(R (R Z6550 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3215,(R (R Z7265 u82 82) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z794 79),(R Z4750 u8 8),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5814 u102 102),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2678,Z6700,Z2678,Z2678⟩,⟨Z3355,(R (R (R Z7469 u44 44) u104 104) u108 108),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R Z7502 u88 88),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4775 u8 8) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5819,Z1871,Z1871⟩,⟨(R u100 Z2683 100),(R Z6714 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z181,Z3689,Z7650,Z181⟩,⟨(R Z1048 u22 22),(R Z4885 u8 8),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2086,Z6050,Z2086,Z2086⟩,⟨Z2878,(R Z6947 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R Z7800 u104 104),(R u65 Z441 65)⟩,⟨Z1355,Z5221,Z1355,Z1355⟩,⟨Z2319,(R Z6294 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3057 127),Z7133,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4246,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5605,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6559,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3226 u94 94),(R (R Z7272 u82 82) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R (R Z7520 u88 88) u94 94),(R u65 Z30 65)⟩,⟨Z950,(R Z4808 u8 8),Z950,Z950⟩,⟨(R Z1922 u102 102),Z5849,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6763 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7683,(R u65 Z233 65)⟩,⟨Z1130,(R Z4901 u8 8),Z1130,Z1130⟩,⟨Z2131,(R Z6114 u88 88),Z2131,Z2131⟩,⟨(R u49 Z2914 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z489,(R Z3976 u8 8),(R Z7828 u104 104),Z489⟩,⟨Z1394,(R Z5277 u102 102),Z1394,Z1394⟩,⟨Z2353,(R Z6372 u88 88),Z2353,Z2353⟩,⟨(R Z3097 u44 44),(R (R Z7165 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u78 Z715 78),Z4506,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5678 u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2542 49),Z6598,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),(R (R Z7309 u88 88) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R (R Z7548 u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z973,(R (R Z4840 u8 8) u102 102),Z973,Z973⟩,⟨Z1939,Z5943,Z1939,Z1939⟩,⟨(R Z2777 u22 22),(R Z6822 u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z3764,(R (R Z7736 u44 44) u108 108),(R u86 (R u78 Z287 78) 86)⟩,⟨(R (R Z1205 u8 8) u22 22),Z4962,(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨(R Z2162 u44 44),(R (R Z6178 u82 82) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2968,(R (R Z7030 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z519 15),(R Z4024 u8 8),Z7850,(R u15 Z519 15)⟩,⟨Z1428,Z5294,Z1428,Z1428⟩,⟨(R u78 Z2387 78),Z6420,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u63 Z3128 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4606 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1735 u36 36),Z5738,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2593 u82 82),(R (R Z6655 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3269 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R (R Z7573 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z989,(R Z4858 u8 8),Z989,Z989⟩,⟨Z2022,Z6008,Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z6873,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3823,(R (R Z7761 u44 44) u108 108),(R Z400 u88 88)⟩,⟨Z1277,(R Z5026 u102 102),Z1277,Z1277⟩,⟨(R Z2188 u108 108),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z3006 90),(R (R Z7088 u88 88) u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z588 u44 44),Z4094,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1454,Z5312,Z1454,Z1454⟩,⟨(R Z2477 u44 44),(R Z6494 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3195,(R Z7235 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z765 15),(R Z4738 u8 8),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1798 100),(R Z5798 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2645,(R (R Z6679 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3316,(R (R Z7389 u44 44) u108 108),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R Z7506 u88 88),(R u1 Z18 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4779 u8 8),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1892,Z5828,Z1892,Z1892⟩,⟨(R u100 Z2687 100),(R Z6741 u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 Z186 100),Z3696,Z7665,(R u100 Z186 100)⟩,⟨(R u86 Z1057 86),(R Z4889 u8 8),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2109,Z6066,Z2109,Z2109⟩,⟨Z2883,(R Z6957 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R (R Z7808 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1366,Z5241,Z1366,Z1366⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,⟨Z3068,(R Z7145 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4354,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5628,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z6566,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3233 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3522,(R (R (R Z7526 u44 44) u88 88) u108 108),Z35⟩,⟨Z960,(R Z4812 u8 8),Z960,Z960⟩,⟨Z1927,Z5856,Z1927,Z1927⟩,⟨(R u113 Z2733 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z3738,(R (R Z7705 u94 94) u104 104),Z244⟩,⟨Z1167,Z4924,Z1167,Z1167⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨(R u49 Z2932 49),(R Z7009 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u78 Z496 78),(R Z3992 u8 8),(R (R Z7833 u44 44) u108 108),(R u78 Z496 78)⟩,⟨Z1402,(R Z5281 u102 102),Z1402,Z1402⟩,⟨Z2360,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2360,Z2360⟩,⟨Z3108,(R (R Z7174 u82 82) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4524,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1659,Z5694,Z1659,Z1659⟩,⟨(R u49 Z2546 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u65 Z70 65)⟩,⟨Z977,(R Z4845 u8 8),Z977,Z977⟩,⟨Z1943,Z5959,Z1943,Z1943⟩,⟨(R u86 Z2788 86),(R Z6841 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,Z7746,(R u79 Z328 79)⟩,⟨Z1254,Z4988,Z1254,Z1254⟩,⟨Z2170,(R Z6184 u82 82),Z2170,Z2170⟩,⟨(R Z2989 u26 26),(R (R Z7046 u82 82) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4034 u8 8),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1432 90),Z5298,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2401,Z6438,Z2401,Z2401⟩,⟨(R u127 Z3153 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4634,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1753 100),Z5749,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2598 49),Z6662,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R Z7363 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z139,Z3644,(R (R (R Z7613 u44 44) u104 104) u108 108),Z139⟩,⟨Z1006,(R (R Z4871 u8 8) u102 102),Z1006,Z1006⟩,⟨(R Z2028 u104 104),Z6014,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6877 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3831,Z7765,(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1318 90),Z5033,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2214 u44 44),(R Z6222 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3010 90),(R Z7092 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z593,Z4114,Z593,Z593⟩,⟨Z1491,Z5457,Z1491,Z1491⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z6515 u44 44) u94 94) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3199,(R (R Z7250 u82 82) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4743 u8 8),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1808,(R Z5805 u102 102),Z1808,Z1808⟩,⟨Z2665,(R (R Z6684 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3322,(R (R Z7400 u88 88) u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z7511 u88 88),(R u65 Z22 65)⟩,⟨Z917,(R Z4783 u8 8),Z917,Z917⟩,⟨Z1897,Z5833,Z1897,Z1897⟩,⟨Z2691,(R Z6748 u82 82),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z200 1),Z3703,(R Z7671 u104 104),(R u1 Z200 1)⟩,⟨(R u86 Z1112 86),(R Z4893 u8 8),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2115,(R (R Z6084 u44 44) u108 108),Z2115,Z2115⟩,⟨Z2896,Z6974,Z2896,Z2896⟩⟩,⟨⟨Z463,Z3880,Z7813,Z463⟩,⟨Z1376,Z5251,Z1376,Z1376⟩,⟨Z2343,(R (R Z6331 u44 44) u108 108),Z2343,Z2343⟩,⟨Z3082,(R Z7155 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z659 79),Z4454,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1620,Z5643,Z1620,Z1620⟩,⟨(R u113 Z2533 113),Z6580,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3239 63),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R Z7530 u88 88),(R u1 Z39 1)⟩,⟨Z964,(R Z4830 u8 8),Z964,Z964⟩,⟨Z1931,Z5860,Z1931,Z1931⟩,⟨(R u113 Z2744 113),(R Z6796 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3747,(R (R Z7715 u94 94) u104 104),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R Z1179 u88 88),Z4929,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,(R (R Z6151 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u113 Z2947 113),(R Z7016 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z500,(R Z4004 u8 8),Z7837,Z500⟩,⟨Z1412,Z5285,Z1412,Z1412⟩,⟨(R Z2373 u14 14),(R Z6396 u88 88),(R Z2373 u14 14),(R Z2373 u14 14)⟩,⟨(R Z3118 u108 108),(R (R Z7181 u82 82) u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z728 15),Z4540,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5721 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),Z6622,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3260 127),(R Z7336 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u1 Z92 1)⟩,⟨Z981,(R (R Z4850 u8 8) u102 102),Z981,Z981⟩,⟨Z1978,Z5978,Z1978,Z1978⟩,⟨(R Z2800 u102 102),Z6847,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3795,(R Z7751 u104 104),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),(R Z5003 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2180,(R Z6199 u82 82),Z2180,Z2180⟩,⟨Z2994,(R Z7061 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z551 79),(R Z4042 u8 8),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1436 90),Z5302,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6455,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4680,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,(R Z5790 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2622 113),Z6668,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3293 127),Z7375,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3661,(R Z7633 u94 94),(R Z165 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4875 u8 8) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2038,Z6023,Z2038,Z2038⟩,⟨Z2859,(R Z6894 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3848,(R (R Z7771 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5051,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R Z2237 u108 108),(R Z6228 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z608,(R Z4218 u102 102),Z608,Z608⟩,⟨(R Z1497 u94 94),Z5491,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2509 49),Z6539,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3209,(R Z7255 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z791 79),(R Z4747 u8 8),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u100 Z1854 100),(R Z5811 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2671 u36 36),Z6691,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3328,(R (R Z7437 u94 94) u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R (R (R Z7515 u88 88) u94 94) u104 104),(R u65 Z26 65)⟩,⟨Z940,(R (R Z4804 u8 8) u102 102),Z940,Z940⟩,⟨Z1917,Z5840,Z1917,Z1917⟩,⟨Z2700,(R (R Z6757 u82 82) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3708,(R (R Z7678 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z4897 u8 8),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2122,Z6096,Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6985 u94 94) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3885,(R (R (R Z7823 u44 44) u104 104) u108 108),(R (R Z484 u14 14) u26 26)⟩,⟨Z1389,Z5262,Z1389,Z1389⟩,⟨Z2348,(R Z6350 u88 88),Z2348,Z2348⟩,⟨Z3093,Z7159,Z3093,Z3093⟩⟩,⟨⟨(R u78 Z706 78),Z4472,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1630,Z5662,Z1630,Z1630⟩,⟨(R u113 Z2537 113),Z6586,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),(R Z7290 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,(R Z7542 u88 88),(R u1 Z43 1)⟩,⟨Z969,(R Z4835 u8 8),Z969,Z969⟩,⟨Z1935,(R Z5887 u82 82),Z1935,Z1935⟩,⟨Z2761,(R Z6803 u88 88),Z2761,Z2761⟩⟩,⟨⟨(R u86 Z276 86),Z3760,(R (R (R Z7724 u44 44) u94 94) u108 108),(R u86 Z276 86)⟩,⟨Z1189,Z4933,Z1189,Z1189⟩,⟨Z2154,Z6162,Z2154,Z2154⟩,⟨(R u113 Z2956 113),(R Z7021 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4016 u8 8) u102 102),(R (R Z7845 u44 44) u108 108),(R u90 Z505 90)⟩,⟨(R u90 Z1422 90),Z5290,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2380,Z6410,Z2380,Z2380⟩,⟨(R Z3122 u108 108),(R Z7192 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z733 15),Z4552,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5729,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),(R (R (R Z6634 u44 44) u104 104) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7348 u44 44) u94 94) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R Z7563 u88 88),(R u65 Z116 65)⟩,⟨Z985,(R Z4854 u8 8),Z985,Z985⟩,⟨Z2002,Z5998,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z6866 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,Z7755,(R u79 Z346 79)⟩,⟨(R u90 Z1267 90),Z5010,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2184 u108 108),(R Z6210 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3001 90),(R Z7075 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z562,Z4056,Z562,Z562⟩,⟨Z1445,Z5308,Z1445,Z1445⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6475 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R Z7228 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z755 79),Z4722,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R Z5794 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3297 127),(R Z7382 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3680,(R Z7645 u104 104),(R u100 Z176 100)⟩,⟨Z1023,(R Z4880 u8 8),Z1023,Z1023⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z6034 u82 82),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2869,(R Z6909 u82 82),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z426 1),Z3860,Z7792,(R u1 Z426 1)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨(R u127 Z3049 127),Z7129,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4238,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u26 26),Z5505,(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R (R Z1526 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2515 49),(R (R Z6551 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3217,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4769 u8 8),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5815 u102 102),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2679 100),Z6703,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3357,(R (R Z7482 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37031 ok37031)
