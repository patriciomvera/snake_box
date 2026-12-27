import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 93465736462372) (lf 57349)) (node (lf 1319063) (lf 16913031292) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 9150422825756193669166) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1004406082137194534) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740061028098481635332) (lf 3162443) (lf 972868784883171366) (lf 9740061028098481635332)) (node (lf 57727112241189) (lf 8855274904083629555728) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125265038) (lf 8855446063959214129210) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 1044942878508122180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114909770817673) (lf 3506553) (lf 990910671452045368) (lf 114909770817673)) (node (lf 1071961176664227982) (lf 9297978751853001097240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 9150593986731289870426) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 1044909887320260616) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 1116999920441557020) (lf 1098999263142969436) (lf 31337759285257)) (node (lf 66524816023593) (lf 119857237147676) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980386013) (lf 1004423672578670604) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 891794094777729044) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1138823) (lf 3490079) (lf 891816085010481188) (lf 1138823)) (node (lf 4362346525) (lf 1135043458626453624) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 9150512897748741242926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 1004418177033715754) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3359063) (lf 846770192461004842) (lf 5033271307)) (node (lf 57728185999369) (lf 136349106503696) (lf 57728185999369) (lf 57728185999369)) (node (lf 16175079633) (lf 8265105220901695832128) (lf 16175079633) (lf 16175079633)) (node (lf 140753663492304) (lf 1004417079669555274) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12013707411) (lf 878287698908119056) (lf 936852083834486844) (lf 12013707411)) (node (lf 925713) (lf 119856968712216) (lf 925713) (lf 925713)) (node (lf 66526963769431) (lf 860268901815189512) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943320) (lf 7969660049559096819724) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 972865490711134356) (lf 878307492130979886) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138001260109995) (lf 7084333443002902364200) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555800657) (lf 891817739512496148) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105567) (lf 8117369114535909539860) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 972886377069330468) (lf 4630683653)) (node (lf 15101075617) (lf 7084252365015470014480) (lf 15101075617) (lf 15101075617)) (node (lf 14698537163) (lf 9297996782744185028662) (lf 14698537163) (lf 14698537163)) (node (lf 136904835899561) (lf 1044957721042681906) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731940491) (lf 3375457) (lf 7969840214434912895026) (lf 9731940491)) (node (lf 1053944578863022218) (lf 85772107743256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14698569875) (lf 138552290541646) (lf 14698569875) (lf 14698569875)) (node (lf 16846315731) (lf 1004421478253002834) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876947) (lf 1008895936393117712) (lf 972885278900027460) (lf 10268876947)) (node (lf 133603213631667) (lf 9298167903037351002136) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 936853734980976648) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186392) (lf 6272640659568023879692) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12550627467) (lf 1135014320695902262) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 8265006128515753967656) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 105015306240036) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 7969885233938512265236) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 972892974139195428) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 95667175669776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960239353996) (lf 9298140897932261146678) (lf 120960239353996) (lf 120960239353996)) (node (lf 8389533805) (lf 122610311200824) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892722831) (lf 3309929) (lf 936859778536783928) (lf 13892722831)) (node (lf 892941) (lf 9297915701458217795608) (lf 892941) (lf 892941)) (node (lf 14832836757) (lf 8043744299713359953998) (lf 14832836757) (lf 14832836757)) (node (lf 16980582645) (lf 1098999263142862940) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 981891931351760920) (lf 972888577434910794) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 95667980976156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 76972189581324) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 846753703007846412) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 1080969474624847936) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 9298140890235679752232) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 122609640030244) (lf 1925283) (lf 1925283)) (node (lf 9482761497348356702400) (lf 91263223513124) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 548869) (lf 3326229) (lf 103358120001572) (lf 548869)) (node (lf 1269911) (lf 1135020368882270286) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 8265006131814288850990) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1004417077253636134) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454791) (lf 3293515) (lf 7969840207837843128358) (lf 92918464454791)) (node (lf 31338833174537) (lf 7600923328666862616592) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 117660629778496) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 1098986069003329604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155233932) (lf 3375485) (lf 120953527566392) (lf 936836693155233932)) (node (lf 925743) (lf 9150422813661565763608) (lf 925743) (lf 925743)) (node (lf 103367511432038939215151126) (lf 9150666047623862812768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 7231889363602151653384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054144109948558278664) (lf 864783498371137576) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11511308769138242404392) (lf 138548935098396) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353181) (lf 1099000914021089292) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606779068) (lf 972858889278357524) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1204363) (lf 3260709) (lf 990895278289027108) (lf 1204363)) (node (lf 6509830169) (lf 6715299469142098378768) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 9150548926545760272430) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 105014769844266) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033517067) (lf 3211609) (lf 846770195682263082) (lf 5033517067)) (node (lf 127554691580040) (lf 8265105194513416765456) (lf 127554691580040) (lf 127554691580040)) (node (lf 1080987069898670224) (lf 8265123235300205346880) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7852679251) (lf 1044957722653294666) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 878297594512916496) (lf 8117540273311982485564) (lf 12013756563)) (node (lf 7583834129) (lf 138548666662936) (lf 7583834129) (lf 7583834129)) (node (lf 1549304248956297302) (lf 122604673597448) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955257345633878072) (lf 76969572335628) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 981891932828155950) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8855220874082240544808) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106389051217826615441096736) (lf 1004417076045676564) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056415) (lf 945837291111645204) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221568645) (lf 3178809) (lf 936859778536783908) (lf 13221568645)) (node (lf 352291) (lf 9150287701274697891856) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 8265006136212335362102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461608) (lf 107764957872184) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10537279629) (lf 3490145) (lf 909830483788398648) (lf 10537279629)) (node (lf 352269) (lf 8855139800492854706200) (lf 352269) (lf 352269)) (node (lf 14832836819) (lf 136353804124246) (lf 14832836819) (lf 14832836819)) (node (lf 2007157) (lf 1098993770618060882) (lf 2007157) (lf 2007157))) (node (node (lf 1220755) (lf 1134996725959720976) (lf 909835983628353606) (lf 1220755)) (node (lf 12685041813) (lf 6420223628153316507676) (lf 12685041813) (lf 12685041813)) (node (lf 50033349713947) (lf 1004421473286946824) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 6567806579146423091212) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 981891933633462330) (lf 1286173) (lf 1286173)) (node (lf 139101174472891) (lf 113260972589096) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 105015977410596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 909808495837659156) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 990910671452045348) (lf 13355835527)) (node (lf 100616656707719) (lf 9150368766067990708240) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 9298239977124063477814) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960527) (lf 134155384815672) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 111057922768952) (lf 7600842263877932630150)) (node (lf 7315365901) (lf 7600842268271616311320) (lf 7315365901) (lf 7315365901)) (node (lf 16443482309) (lf 9298122896727891165262) (lf 16443482309) (lf 16443482309)) (node (lf 2040053) (lf 134155384815724) (lf 2040053) (lf 2040053))) (node (node (lf 12282175639) (lf 783715955829489692) (lf 8117540284307098763344) (lf 12282175639)) (node (lf 855784546461073558) (lf 9150368772665060474908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1567305453124927516) (lf 1004396184787566604) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727732084829) (lf 891789699281633292) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730837) (lf 1135014321366990912) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362575929) (lf 9150666016837537234984) (lf 4362575929) (lf 4362575929)) (node (lf 8929278100447367282850) (lf 127556167467044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 990883183660941348) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3522841) (lf 114354578456612) (lf 286731)) (node (lf 1564823) (lf 1135024766928781398) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 117659421818926) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449927751) (lf 1044957720237375526) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001325701) (lf 3244369) (lf 7969930279830390702118) (lf 92919001325701)) (node (lf 2751766537) (lf 8855301925681393827856) (lf 2751766537) (lf 2751766537)) (node (lf 1513262256791076880) (lf 136352327729216) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 111225898279995991999184976) (lf 945864779774967878) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1812111379) (lf 3359103) (lf 8117450201319434911804) (lf 1812111379)) (node (lf 4362461201) (lf 7896071238244798824472) (lf 4362461201) (lf 4362461201)) (node (lf 119311441748119) (lf 14965792804) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295481) (lf 1044909887320424456) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 119307280507029) (lf 13087604776) (lf 119307280507029) (lf 119307280507029)) (node (lf 94902964506261946789871642) (lf 9298122869240100470812) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 1004393986301149204) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 747678905762365460) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 936856480001851428) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 7895891089861657165840) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 9298167915131978907694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757368004648) (lf 1004410480989077554) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624254603) (lf 3391835) (lf 936842188229836842) (lf 13624254603)) (node (lf 3959808043) (lf 9150593946049359642640) (lf 3959808043) (lf 3959808043)) (node (lf 12470512453668972421186) (lf 9298167925027583557696) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332403) (lf 1004418179583852624) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 837748700024881168) (lf 1098981670956924988) (lf 1220629)) (node (lf 11289920815357025861650) (lf 8855401009271242670104) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711885015) (lf 1004400582565707784) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283625) (lf 909804095509135372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959644171) (lf 1116999921649516590) (lf 3959644171) (lf 3959644171)) (node (lf 4362575931) (lf 9150404808059149271080) (lf 4362575931) (lf 4362575931)) (node (lf 141302345441489) (lf 105013293449236) (lf 141302345441489) (lf 141302345441489)) (node (lf 2023615) (lf 1098959680723943444) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 111057922768932) (lf 1006706695)) (node (lf 1466531) (lf 92368640737296) (lf 1466531) (lf 1466531)) (node (lf 13624713357) (lf 113261912113206) (lf 13624713357) (lf 13624713357)) (node (lf 1925227) (lf 111055640977464) (lf 1925227) (lf 1925227))) (node (node (lf 3154255887) (lf 3228003) (lf 972885277557686328) (lf 3154255887)) (node (lf 7315218469) (lf 6862945483724127797272) (lf 7315218469) (lf 7315218469)) (node (lf 14832787653) (lf 136354072559706) (lf 14832787653) (lf 14832787653)) (node (lf 1675405039932162148) (lf 1004423677678944344) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10268876933) (lf 878301993096364056) (lf 945864780647383110) (lf 10268876933)) (node (lf 12617924756) (lf 7600815248872875294748) (lf 12617924756) (lf 12617924756)) (node (lf 120410684874907) (lf 105012488142856) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266907) (lf 765688909715030028) (lf 8255266907) (lf 8255266907))) (node (node (lf 51131384569877) (lf 1135014320964337722) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980123837) (lf 136350717116456) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 108864469516324) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 8117513229723985657876) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 120953527566372) (lf 7305658333200028598407)) (node (lf 8486322024707362447522) (lf 100065222246416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 43435743043599) (lf 117660227125306) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 1044957721713770556) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 3195253) (lf 990906273405468728) (lf 5435957261)) (node (lf 7449468967) (lf 9150368770466037219352) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269854691524) (lf 8265123247394833252438) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023543) (lf 666607514057605128) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 864780749122306076) (lf 8560262143176444936274) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 9150404801462079504412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 891817738975625228) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 972854492574449676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939724) (lf 14362894422) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140750441922748) (lf 7084369475098456277038) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 14966161444) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 93462246801444) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 127550328602660) (lf 1138821)) (node (lf 8191210140627507527822) (lf 1080987068958376032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 136351119769646) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 122606955462698) (lf 15638257863) (lf 15638257863))) (node (node (lf 756683911430455428) (lf 3227987) (lf 972868786225610790) (lf 756683911430455428)) (node (lf 57727112224777) (lf 117657408552976) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948559) (lf 8855365002464456196160) (lf 16174948559) (lf 16174948559)) (node (lf 140753663541480) (lf 1004423676470984774) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570256915) (lf 3506559) (lf 7969903270327254335548) (lf 5570256915)) (node (lf 335889) (lf 9150449835259330035736) (lf 335889) (lf 335889)) (node (lf 9076798002144061571222) (lf 127558314950719) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 972852293551194120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 119307280490633) (lf 1116999921246863400) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916399648923) (lf 9298239962830412316700) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 122605479067668) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 7969759133148945661972) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 1098986069003108388) (lf 1409392645)) (node (lf 12953329817) (lf 9297843639466133225488) (lf 12953329817) (lf 12953329817)) (node (lf 12175328519692063694914) (lf 7084387493895012302902) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789404841) (lf 945860937054306354) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3178845) (lf 990885383758381098) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 9298275985030361579536) (lf 129205167022219) (lf 129205167022219)) (node (lf 14698602707) (lf 119860592590926) (lf 14698602707) (lf 14698602707)) (node (lf 16443662547) (lf 1044957723055947856) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243006692703223812) (lf 10939924496) (lf 936856481880997956) (lf 1243006692703223812)) (node (lf 12550824083) (lf 9150566928849641881624) (lf 12550824083) (lf 12550824083)) (node (lf 16711884953) (lf 1004410478170505224) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360920) (lf 990868890009763852) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550643867) (lf 13087719478) (lf 12550643867) (lf 12550643867)) (node (lf 8389107771) (lf 9297996775047603634216) (lf 8389107771) (lf 8389107771)) (node (lf 9445746397716005126304) (lf 105014500835364) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105473) (lf 7969840197942238478356) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 990906273405468708) (lf 4764852231)) (node (lf 56628540203047) (lf 9297915697060171284496) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771213) (lf 138550679928886) (lf 14832771213) (lf 14832771213)) (node (lf 16040943787) (lf 115461539381304) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3178857) (lf 972886377069330488) (lf 5301985295)) (node (lf 303117) (lf 8043537104443686584344) (lf 303117) (lf 303117)) (node (lf 14161584277) (lf 138553498501216) (lf 14161584277) (lf 14161584277)) (node (lf 16712114419) (lf 1098997064119607384) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312389) (lf 13087473688) (lf 990900776921169990) (lf 10537312389)) (node (lf 134153036513428) (lf 9150341751067296202780) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029609626) (lf 1099000913752653832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 972854491232010252) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 981890282822516800) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 8265105207707556298792) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 122609103093796) (lf 1892547) (lf 1892547)) (node (lf 17249018049) (lf 990873289130475540) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 22541666230281) (lf 3227975) (lf 6936741474914936373286) (lf 22541666230281)) (node (lf 1384489) (lf 9150404794865009737744) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 136351925076026) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 1004413780731969604) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059465) (lf 3252619) (lf 972892974139195448) (lf 114908697059465)) (node (lf 131403384971407) (lf 8043600154838469885976) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269451923604) (lf 8855446079352376918102) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130803) (lf 74770549080072) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 981891931620196380) (lf 1098993765584830546) (lf 1253401)) (node (lf 31339772715033) (lf 8265006121918684200988) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 945832893937762316) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 747678904554389524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 16107462768) (lf 221207) (lf 221207)) (node (lf 565315) (lf 7084387489496965791790) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 860280998456541222) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 936842186350477348) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 1098971775351734308) (lf 90117)) (node (lf 1319055) (lf 963883583041880142) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 105564793733166) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1004410480183771174) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740061028098951421958) (lf 3195211) (lf 990883183661088806) (lf 9740061028098951421958)) (node (lf 3825541159) (lf 9150422809263519252496) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092016033906830) (lf 9150593969139103825978) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 1044957722250641476) (lf 1974385) (lf 1974385))) (node (node (lf 720655664502898824) (lf 3539321) (lf 1044953867785797688) (lf 720655664502898824)) (node (lf 385065) (lf 102264782405656) (lf 385065) (lf 385065)) (node (lf 48934106488855) (lf 9298167939321234718810) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 74774038741000) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945329673) (lf 1135014318951071772) (lf 1099005860212736104) (lf 48929945329673)) (node (lf 66524816023577) (lf 123155772080156) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 1044957718492545036) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606975708) (lf 909808493555646484) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1204359) (lf 3522847) (lf 909830483788398628) (lf 1204359)) (node (lf 6509830173) (lf 5756068777307456864272) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 9298086850338686091310) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 972882534281707562) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3424599) (lf 972870983906426922) (lf 2885804043)) (node (lf 128104447402121) (lf 138548129792016) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101206673) (lf 8855401031261475225664) (lf 15101206673) (lf 15101206673)) (node (lf 1990771) (lf 1004418179181199434) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 756694357259911184) (lf 7969939299124273365052) (lf 14161191059)) (node (lf 4362412049) (lf 123155503644696) (lf 4362412049) (lf 4362412049)) (node (lf 53332287348761) (lf 1004384089891045384) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950812216) (lf 666609717912698892) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972861642219094152) (lf 11678277678) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001260044443) (lf 95668786282536) (lf 138001260044443) (lf 138001260044443)) (node (lf 70925010313305) (lf 1004411578487455764) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105535) (lf 891794094777892884) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 990900775847247908) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 85771570872336) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15772278987) (lf 105565330604086) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803241) (lf 122607492759602) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10537246859) (lf 3408225) (lf 7969876243231931924530) (lf 10537246859)) (node (lf 8633913991695749628042) (lf 7895909108658213191704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16309182611) (lf 119861129461846) (lf 16309182611) (lf 16309182611)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876947) (lf 1008913528579162128) (lf 1044942872938086468) (lf 10268876947)) (node (lf 133602945163411) (lf 9150666008041444212760) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278171) (lf 945860934235734024) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410180968664) (lf 747674507715854348) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14698111115) (lf 864793393975787578) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 8855301938875533361192) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 122607492284452) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 8117459186528457113620) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 990907372917112868) (lf 11208302727)) (node (lf 100617059377319) (lf 8043564121643404345360) (lf 100617059377319) (lf 100617059377319)) (node (lf 120959836651660) (lf 8855446061760190873654) (lf 120959836651660) (lf 120959836651660)) (node (lf 13429788193594314408036) (lf 127558314950712) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222795) (lf 3244397) (lf 945866977925742648) (lf 11745222795)) (node (lf 4093943821) (lf 6862972505321892069400) (lf 4093943821) (lf 4093943821)) (node (lf 16443449541) (lf 8265105228598277226574) (lf 16443449541) (lf 16443449541)) (node (lf 16980582645) (lf 127558314983528) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838921751) (lf 1008913529116033048) (lf 1098989367538319434) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 7600842270470639566876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 122604942032908) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 7969876222341210996748) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638221) (lf 1080971125838446656) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 8855446054063609479208) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 118760074313764) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 846767993437601828) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 90119) (lf 3375385) (lf 107756703383588) (lf 90119)) (node (lf 1269903) (lf 981902379597906006) (lf 1269903) (lf 1269903)) (node (lf 178127595151426) (lf 8855301942174068244526) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449944167) (lf 1004418176765280294) (lf 7449944167) (lf 7449944167))) (node (node (lf 92919001325703) (lf 3342667) (lf 846767996659007526) (lf 92919001325703)) (node (lf 57728185999399) (lf 7896071233846752313360) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 119859653066816) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194665) (lf 1099000917779185732) (lf 7584194665) (lf 7584194665))) (node (node (lf 936836693155233928) (lf 3391869) (lf 1098999263142838328) (lf 936836693155233928)) (node (lf 4362461225) (lf 9297996766251510611992) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038939215052822) (lf 9298240000213807661152) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 765686710691774472) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210772) (lf 878307491728326696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11511308765289750265880) (lf 8043708243428550230044) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980353181) (lf 105013292859412) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054572732) (lf 990873288056274964) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1044938474622779428) (lf 1335435)) (node (lf 6509830161) (lf 6862873421732043227152) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 8265123225404600696878) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196226605860044900) (lf 122606955888682) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9597722763) (lf 3227993) (lf 7969876238833885413418) (lf 9597722763)) (node (lf 127554691580040) (lf 9150548910053085855760) (lf 127554691580040) (lf 127554691580040)) (node (lf 1728595) (lf 9298140903429819285568) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 122609103372362) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 878301992559493136) (lf 972880880853516348) (lf 14161240211)) (node (lf 11216124835161132302352) (lf 7896134288639582126104) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1549291054346977304) (lf 1004393985495842824) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 136905775554793) (lf 846753699786424332) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946378259) (lf 1008901984982138926) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 9297942731852075089960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537184) (lf 1004418175557320724) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056383) (lf 972858889278521364) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000375941) (lf 3211577) (lf 945866977925742628) (lf 10000375941)) (node (lf 417827) (lf 6420223621556246741008) (lf 417827) (lf 417827)) (node (lf 14027415749) (lf 8855301946572114755638) (lf 14027415749) (lf 14027415749)) (node (lf 1117020816129425576) (lf 122608700391480) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10537246853) (lf 3514795) (lf 945859281344233528) (lf 10537246853)) (node (lf 892971) (lf 9150287705672744402968) (lf 892971) (lf 892971)) (node (lf 14564352197) (lf 138552827412566) (lf 14564352197) (lf 14564352197)) (node (lf 68727597867123) (lf 1098993765584724050) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321931657349) (lf 1135014318145765392) (lf 936857581392625734) (lf 86321931657349)) (node (lf 16443220147) (lf 6862945485923151052828) (lf 16443220147) (lf 16443220147)) (node (lf 104575551798932480008470554) (lf 990896930509520904) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 765688906225369100) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069845) (lf 1008913531397734458) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107357) (lf 117659019165736) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 107764957872164) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 9002920916466635718676) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 1044953867785797668) (lf 11208417415)) (node (lf 127005875314855) (lf 9297942718657935556624) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806791) (lf 105565599039546) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449960495) (lf 1004410481660166204) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187857) (lf 3457393) (lf 1098989367538040888) (lf 1187857)) (node (lf 1433647) (lf 7895990173451506008088) (lf 1433647) (lf 1433647)) (node (lf 14832672917) (lf 8265123242996786741326) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 630578717038575624) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 878297595318222876) (lf 972891875969794128) (lf 14429659287)) (node (lf 1107989974220161190) (lf 100066027552796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1567320846489067548) (lf 1004400582834143244) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 70926889558125) (lf 7969930265536739541004) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730829) (lf 13825064995) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 9298239969427482083368) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 127558314950692) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 1044926379994693668) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286739) (lf 3391773) (lf 115454224302116) (lf 286739)) (node (lf 1826967) (lf 1008926176385433690) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 119858445107246) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 105014501408806) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001391241) (lf 3342673) (lf 936839989206581286) (lf 92919001391241)) (node (lf 7046766629) (lf 9150449830861283524624) (lf 7046766629) (lf 7046766629)) (node (lf 1513271052884099088) (lf 138551351017536) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507192074449) (lf 1004418178912763974) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 3383707) (lf 882808888305942588) (lf 3422724115)) (node (lf 7583834159) (lf 8043645190834743672856) (lf 7583834159) (lf 7583834159)) (node (lf 119311441649815) (lf 122606687084582) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122665) (lf 74774038904840) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 119307280507017) (lf 927848736896958504) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558541550665754) (lf 8855446047466539712540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1004396185324437524) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 7969741118750436147220) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 972885277557686308) (lf 1409359877)) (node (lf 12953329821) (lf 8264825971336519286800) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 9150666020136072118318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044840) (lf 1004411580500721714) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476787339) (lf 3440987) (lf 7969939289228668715050) (lf 11476787339)) (node (lf 102816082649227) (lf 9298167898639304491024) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470404365078690807826) (lf 9150666030031676768320) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7718199347) (lf 972891881539829840) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944596496403) (lf 878304191582781456) (lf 7969885260326791331908) (lf 15944596496403)) (node (lf 12550856883) (lf 9150548914451132366872) (lf 12550856883) (lf 12550856883)) (node (lf 14564384921) (lf 105012487716872) (lf 14564384921) (lf 14564384921)) (node (lf 141303956283609) (lf 936825693676011532) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107389979) (lf 1135014320159031342) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 8264979106917989695528) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191888) (lf 122605479493652) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1958111) (lf 7305757411287486660628) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 1098989367538040868) (lf 2617319431)) (node (lf 10773348921001831055364) (lf 7600815242275805528080) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832722061) (lf 119858981978166) (lf 14832722061) (lf 14832722061)) (node (lf 7315742795) (lf 122609103093816) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3260771) (lf 909835981346619448) (lf 5301739535)) (node (lf 7315365931) (lf 7084306412609045069848) (lf 7315365931) (lf 7315365931)) (node (lf 16443482323) (lf 138553095848026) (lf 16443482323) (lf 16443482323)) (node (lf 1675407238955417700) (lf 1044957723592818776) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10268876933) (lf 878304192119652376) (lf 9002956972751445442630) (lf 10268876933)) (node (lf 16376103090) (lf 8043537106642709839900) (lf 16376103090) (lf 16376103090)) (node (lf 9224371956933029675210) (lf 74774039224328) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 891789696731381772) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 12886237248) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 138549740404776) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 122608834625572) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 945837292856688660) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1122313) (lf 3342661) (lf 1098999263142838308) (lf 1122313)) (node (lf 8486285992611741450374) (lf 7600878292670588829712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028197523471) (lf 119859250413626) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194319) (lf 105015977803836) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957257) (lf 3277173) (lf 1044949469739221048) (lf 5435957257)) (node (lf 61026049777679) (lf 9297942723055982067736) (lf 61026049777679) (lf 61026049777679)) (node (lf 990910679371776148) (lf 8855419057754612645974) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121147479) (lf 666607518889443336) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 13087506460) (lf 972892975481421906) (lf 14429642887)) (node (lf 35737953558569) (lf 9297978754052024352796) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 1004411577950584844) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 990868891083964428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414155484147122316) (lf 14631067738) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151776) (lf 8264961095818015064110) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258149) (lf 134153237332004) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 846770192460890148) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 7248216100) (lf 1204357)) (node (lf 1318945) (lf 1117015865977405536) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 138550143057966) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 882810541734133802) (lf 15638257831) (lf 15638257831))) (node (node (lf 756688309476966532) (lf 3277139) (lf 9002983976757023670310) (lf 756688309476966532)) (node (lf 3825541129) (lf 119856431841296) (lf 3825541129) (lf 3825541129)) (node (lf 14027448465) (lf 9150512907644345892928) (lf 14027448465) (lf 14027448465)) (node (lf 132507124957392) (lf 1044957722384859206) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5570453523) (lf 107212852977692) (lf 8117477222917199183932) (lf 5570453523)) (node (lf 925737) (lf 9298023787849274884120) (lf 925737) (lf 925737)) (node (lf 9076798002144061472918) (lf 134155384815679) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 1044909887589253128) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 119307817394313) (lf 878301994572759086) (lf 119307817394313) (lf 119307817394313)) (node (lf 103916399583387) (lf 9298275991627431346204) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 846758098034458644) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 8117333085738890510356) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3195187) (lf 909835981346619428) (lf 2483134469)) (node (lf 15100813465) (lf 6198808649475800924176) (lf 15100813465) (lf 15100813465)) (node (lf 12175256455500754599946) (lf 102266795671606) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835915945) (lf 1004418177570586674) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 3244381) (lf 1044928579286925354) (lf 1155085)) (node (lf 837765199679471754) (lf 6420169582758764707864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16309215443) (lf 123159127523406) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 122609506025552) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243008891726479364) (lf 13087408144) (lf 7969939303522319876164) (lf 1243008891726479364)) (node (lf 16308986035) (lf 9298140881439586730008) (lf 16308986035) (lf 16308986035)) (node (lf 136904298930329) (lf 1004411577682149384) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058410315284712) (lf 1044912086343516172) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 105564391079976) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397715736690848) (lf 122606686879780) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 8658067577) (lf 8117414150532183326740) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 1044949469739221028) (lf 4764917767)) (node (lf 88858040197222780681601030) (lf 6715398548333900709904) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832672909) (lf 8265069186607118663734) (lf 14832672909) (lf 14832672909)) (node (lf 16846250155) (lf 122609640030264) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3211625) (lf 990900775847247928) (lf 9731956875)) (node (lf 892965) (lf 8264898033328603856920) (lf 892965) (lf 892965)) (node (lf 16443400341) (lf 136355548954736) (lf 16443400341) (lf 16443400341)) (node (lf 16980549875) (lf 1099000919121363032) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286293) (lf 927848735823216664) (lf 1098987168515063878) (lf 1286293)) (node (lf 16376103060) (lf 9297915703657241051164) (lf 16376103060) (lf 16376103060)) (node (lf 9224371956382669815962) (lf 860268902083624972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 990868890009927692) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 981891934036115520) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 8855401018067335692328) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 114362027737124) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 9003001981259928535060) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79790579942186610048679940) (lf 3260743) (lf 7969759143044550311974) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 9297978747454954586128) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 8043744288718243676218) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 1004417079266902084) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417976457) (lf 3375481) (lf 990907372917112888) (lf 88520417976457)) (node (lf 855780147877691534) (lf 8264961083723387158552) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269854576788) (lf 9298167937122211463254) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712130791) (lf 846751500763168776) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759301653) (lf 1008913529384468508) (lf 990910672525819992) (lf 31337759301653)) (node (lf 66524279136297) (lf 8855301932278463594524) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843421) (lf 1004418175020449804) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672658288700) (lf 765693303332306964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778267) (lf 16107724912) (lf 778267) (lf 778267)) (node (lf 581699) (lf 7600896323561772761134) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1004396186532397094) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 972870983906312228) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 936846584397053988) (lf 155653)) (node (lf 1564833) (lf 1008919579315667022) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 7600923345159537033262) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1004411579695415334) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740061028098951421956) (lf 3244363) (lf 1044926379994841126) (lf 9740061028098951421956)) (node (lf 2751782921) (lf 9297996761853464100880) (lf 2751782921) (lf 2751782921)) (node (lf 1712209) (lf 9150666026733141884986) (lf 1712209) (lf 1712209)) (node (lf 7584211049) (lf 107759388057668) (lf 7584211049) (lf 7584211049))) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 118754504278072) (lf 7674566190327676371080)) (node (lf 532527) (lf 8043618169236979400728) (lf 532527) (lf 532527)) (node (lf 65426781003847) (lf 9298239996915272777818) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 8560036922513145774088) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846101) (lf 878297596123529256) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279021593) (lf 131951865233436) (lf 66524279021593) (lf 66524279021593)) (node (lf 2072797) (lf 122604942622732) (lf 2072797) (lf 2072797)) (node (lf 1153060609606975676) (lf 936830091722522644) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1335431) (lf 3178789) (lf 936852081955274788) (lf 1335431)) (node (lf 2214797329) (lf 6198790635077291409424) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 8043744282121173909550) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1004421475568648234) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033287691) (lf 3490135) (lf 93465736577066) (lf 5033287691)) (node (lf 11342758024) (lf 8265069165716397735952) (lf 11342758024) (lf 11342758024)) (node (lf 16174948497) (lf 9150548936441364922432) (lf 16174948497) (lf 16174948497)) (node (lf 7986913395) (lf 1004421477716131914) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 878294295977984016) (lf 8117513251714218213436) (lf 12013723795)) (node (lf 7583834153) (lf 131951596797976) (lf 7583834153) (lf 7583834153)) (node (lf 66526426882073) (lf 105012487553032) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 747674506507878412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972865490711134344) (lf 13087653934) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 7010609527555859234970) (lf 7600842277067709333544) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555800609) (lf 1004413777510744084) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056439) (lf 909808493555810324) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 108858899480612) (lf 9463472261)) (node (lf 303139) (lf 8264843985735028801552) (lf 303139) (lf 303139)) (node (lf 14698504331) (lf 7600923349557583544374) (lf 14698504331) (lf 14698504331)) (node (lf 1117024664621465828) (lf 1098976173398679602) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 86321394720901) (lf 3440993) (lf 8117540267814424346674) (lf 86321394720901)) (node (lf 352293) (lf 8043483061248158040088) (lf 352293) (lf 352293)) (node (lf 133605092909203) (lf 123159664394326) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 1044957723190165586) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 1080953530431176720) (lf 1098986069003436100) (lf 10537312403)) (node (lf 133603213598867) (lf 9298239960631389061144) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626206978123) (lf 1004418174752014344) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 8560036924712169029644) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 13087752250) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 9150449844055423057960) (lf 12953559227) (lf 12953559227)) (node (lf 942183) (lf 12818251812) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 891794097328144404) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 115455969345572) (lf 13355786375)) (node (lf 96218610196615) (lf 8264925050528321617936) (lf 96218610196615) (lf 96218610196615)) (node (lf 120960239304844) (lf 9150593966940080570422) (lf 120960239304844) (lf 120960239304844)) (node (lf 1957999) (lf 14966161464) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3260781) (lf 972888576092618808) (lf 11745222791)) (node (lf 7315365925) (lf 7084333434206809341976) (lf 7315365925) (lf 7315365925)) (node (lf 14564237461) (lf 8855401038958056620110) (lf 14564237461) (lf 14564237461)) (node (lf 16712114405) (lf 1099005867393450088) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 7969939310119389642832) (lf 10268893331)) (node (lf 93696104730988573316399126) (lf 8264925057125391384604) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057693) (lf 860278797688422412) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 882782500026875916) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 1116999922857476160) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 9150593959243499175976) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 122610042732580) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 936839987327189028) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 3424537) (lf 108856349229092) (lf 155655)) (node (lf 1826971) (lf 1008923977362178134) (lf 1826971) (lf 1826971)) (node (lf 178125514752004) (lf 9150449847353957941294) (lf 178125514752004) (lf 178125514752004)) (node (lf 7047274567) (lf 1004421475300212774) (lf 7047274567) (lf 7047274567))) (node (node (lf 84122371432581) (lf 3490127) (lf 7969876236634862157862) (lf 84122371432581)) (node (lf 57727112241161) (lf 8043645186436697161744) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192721) (lf 123158187999296) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194641) (lf 1004413780866187334) (lf 7584194641) (lf 7584194641))) (node (node (lf 936836693155217544) (lf 3416479) (lf 127550597431352) (lf 936836693155217544)) (node (lf 3154452497) (lf 105563317338136) (lf 3154452497) (lf 3154452497)) (node (lf 119311441748167) (lf 9298276029010826690656) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393833) (lf 936823494652919816) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107210760) (lf 11274616867) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11511308769138242289688) (lf 8043744272225569259548) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1826911) (lf 81370236092436) (lf 1826911) (lf 1826911)) (node (lf 1153060609204125884) (lf 81371108507668) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1597579) (lf 3326245) (lf 103361341259812) (lf 1597579)) (node (lf 6510092321) (lf 7084234350616960499728) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 8855446057362144362542) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820840) (lf 1099000916034355242) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403029131) (lf 3277145) (lf 7969885246033140170794) (lf 10403029131)) (node (lf 15570641032) (lf 9298140877041540218896) (lf 15570641032) (lf 15570641032)) (node (lf 63228026216531) (lf 8855446067257749012544) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 1098989367538212938) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161436819) (lf 837748699420712976) (lf 990895279363031100) (lf 14161436819)) (node (lf 1466419) (lf 8043744270026546003992) (lf 1466419) (lf 1466419)) (node (lf 1549304248486510616) (lf 1004396184519131144) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 136905775554777) (lf 882782497342259212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3959660571) (lf 1008913530592428078) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 7084369471799921393704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095471648) (lf 1004421474092253204) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 990873288056438804) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 972888576092618788) (lf 13221601413)) (node (lf 1368227) (lf 6862945479326081286160) (lf 1368227) (lf 1368227)) (node (lf 14027415693) (lf 9150449851752004452406) (lf 14027415693) (lf 14027415693)) (node (lf 1117024664621465768) (lf 108864469516344) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 702640716170477700) (lf 3539297) (lf 990895278289027128) (lf 702640716170477700)) (node (lf 4093992997) (lf 9297861658262689251352) (lf 4093992997) (lf 4093992997)) (node (lf 16443449555) (lf 123159932829786) (lf 16443449555) (lf 16443449555)) (node (lf 68727597867109) (lf 1099000918718709842) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537345173) (lf 878287699444989976) (lf 7969939304621831503942) (lf 10537345173)) (node (lf 16443138197) (lf 7084306414808068325404) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357961242) (lf 990866691188293640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 6936741460621285212172) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521685) (lf 1080971125435793466) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980091067) (lf 123156577386536) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 107758515421220) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 8560226080294565445652) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 118754504278052) (lf 13355901063)) (node (lf 100617059360903) (lf 6863008529720864587792) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523106831) (lf 8265006138411358617658) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 1004411581171810364) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 3482023) (lf 945870276460675128) (lf 1140957193)) (node (lf 3154468903) (lf 8264925054926368129048) (lf 3154468903) (lf 3154468903)) (node (lf 16443482261) (lf 8855446074954330406990) (lf 16443482261) (lf 16443482261)) (node (lf 2072821) (lf 7969624018563054534664) (lf 2072821) (lf 2072821))) (node (node (lf 12282159251) (lf 878301993364799516) (lf 9002983999846767853648) (lf 12282159251)) (node (lf 1107989974220161174) (lf 8043600157037493141532) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305051) (lf 105012756152332) (lf 15101305051) (lf 15101305051)) (node (lf 70926889558109) (lf 936825695555420172) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8117288054694580748428) (lf 13826023502) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197728417) (lf 9298275998224501112872) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315726437) (lf 12818677796) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 91266713174052) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 118753161838628) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 1117012567442522202) (lf 1564815) (lf 1564815)) (node (lf 1876165) (lf 123156980039726) (lf 1876165) (lf 1876165)) (node (lf 16040927463) (lf 122606687453222) (lf 16040927463) (lf 16040927463))) (node (node (lf 6198790635083801870468) (lf 3162451) (lf 7969939287029645459494) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 9298023783451228373008) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513271053890756624) (lf 7896134310629814681664) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141303419314385) (lf 1004421477447696454) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570207763) (lf 3408255) (lf 7969885255928744820796) (lf 5570207763)) (node (lf 7583686673) (lf 8265006119719660945432) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571270) (lf 122608834625599) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621122649) (lf 846751503984590856) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 88520954912905) (lf 1080956280485314600) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 9150593952646429409308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1004400583371014164) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 8117315071340380995604) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 1044942872669356068) (lf 2483101701)) (node (lf 15100813469) (lf 8855121781696298680336) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 9298239972726016966702) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028456) (lf 1004413779524010034) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11476885643) (lf 3490139) (lf 8560262121186212380714) (lf 11476885643)) (node (lf 129205167055019) (lf 9150666003643397701648) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512451469747699730) (lf 9298239982621621616704) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896691) (lf 1004421478118785104) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182728842672787832836) (lf 864780748316999696) (lf 7969903274725300846660) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 9298122867041077215256) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 122604673761288) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 945832893064970252) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 8855274917277769089064) (lf 68723839311931) (lf 68723839311931)) (node (lf 8302034753247350751392) (lf 1098959680724262932) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1958079) (lf 7453331363877431509012) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 945870276460675108) (lf 4764803079)) (node (lf 1368103) (lf 8264898028930557345808) (lf 1368103) (lf 1368103)) (node (lf 14832771269) (lf 123157516910646) (lf 14832771269) (lf 14832771269)) (node (lf 7315742763) (lf 114362027737144) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723147) (lf 3309923) (lf 936857579513495608) (lf 5301723147)) (node (lf 7315218445) (lf 92369177608216) (lf 7315218445) (lf 7315218445)) (node (lf 14832787605) (lf 131956428636256) (lf 14832787605) (lf 14832787605)) (node (lf 1675407239156768868) (lf 118760074477656) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1253525) (lf 878307490654584856) (lf 8117540278809540624454) (lf 1253525)) (node (lf 134153036513428) (lf 8264898035527627112476) (lf 134153036513428) (lf 134153036513428)) (node (lf 8191345281055680184474) (lf 122604674187272) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 936825693676175372) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 13087801408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 8265069178910537269288) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925351) (lf 111063492804644) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 8117540251321749930004) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 22541129293831) (lf 3162439) (lf 127550597431332) (lf 22541129293831)) (node (lf 8486322021408760414342) (lf 8264961079325340647440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 123157785346106) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 1098981670956818492) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907356971112272592904) (lf 3309941) (lf 114356457701432) (lf 82209907356971112272592904)) (node (lf 96218744414351) (lf 7084369463003828371480) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854691476) (lf 9150566962934502342742) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147447) (lf 747672307484622856) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 927848736091652124) (lf 9002984000946279481426) (lf 14429905047)) (node (lf 35737953558553) (lf 102265050841116) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810651) (lf 1004413776973873164) (lf 1810651) (lf 1810651)) (node (lf 68726792364093) (lf 1044912086612508684) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615890572) (lf 14631329882) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 140750441922720) (lf 8855256906177794457646) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852630117) (lf 134148203995172) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 882798990016725028) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 134148203675684) (lf 1335429)) (node (lf 2214830105) (lf 1135030264486920288) (lf 2214830105) (lf 2214830105)) (node (lf 47834057990151) (lf 8265069182209072152622) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 1004411579963850794) (lf 16040911047) (lf 16040911047))) (node (node (lf 756688309946753158) (lf 3293523) (lf 990883184735125542) (lf 756688309946753158)) (node (lf 7046897705) (lf 123154966773776) (lf 7046897705) (lf 7046897705)) (node (lf 123709085573265) (lf 9298086860234290741312) (lf 123709085573265) (lf 123709085573265)) (node (lf 140753663541456) (lf 122608834936902) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10134659219) (lf 1597475) (lf 909830486070214716) (lf 10134659219)) (node (lf 532497) (lf 113259898847256) (lf 532497) (lf 532497)) (node (lf 9076798001593970114710) (lf 630578720997998600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024345) (lf 666609713080860684) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 720660063086346376) (lf 878304193596047406) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001394393259) (lf 6715398561528040243240) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 882810540257738772) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 765693307761541140) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 936857579513495588) (lf 4630618117)) (node (lf 12953329809) (lf 6420169578360718196752) (lf 12953329809) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 8043618185729653817398) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803301) (lf 972882534818578482) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1946296333) (lf 3277149) (lf 1098971775352274986) (lf 1946296333)) (node (lf 1053944579064422562) (lf 6715317487938654404632) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14430134419) (lf 131955220676686) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1099000918584492112) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243008891927830532) (lf 927848735286345744) (lf 8117540277710028996676) (lf 1243008891927830532)) (node (lf 16308920467) (lf 8855446045267516456984) (lf 16308920467) (lf 16308920467)) (node (lf 1117015867454570648) (lf 909801897895477256) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1153058410315284696) (lf 76973061996556) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 12550627475) (lf 12550627475)) (node (lf 4362575901) (lf 7600923341861002149928) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 105014769303588) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 846758101054357524) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 114356457701412) (lf 4765048839)) (node (lf 88859811120685952419553314) (lf 6862972500923845558288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120960239354052) (lf 8855364996966898057270) (lf 120960239354052) (lf 120960239354052)) (node (lf 15772246187) (lf 118760074313784) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3228009) (lf 108858899480632) (lf 9731956871)) (node (lf 499725) (lf 8855193843688383250456) (lf 499725) (lf 499725)) (node (lf 14832836805) (lf 138554572243056) (lf 14832836805) (lf 14832836805)) (node (lf 16980549875) (lf 1044957723861254236) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 963859940656201752) (lf 7969930299621600002122) (lf 1237015)) (node (lf 1499191) (lf 6715398554930970476572) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1004384090159480844) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 76973062160396) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 1008911880586788928) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 8265123222106065813544) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 122609505796132) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 1044916484659019796) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 909818389160460326) (lf 9739988966106397196292)) (node (lf 31338833174565) (lf 7600896307069098344464) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191291231262545068174) (lf 8855419042361449857082) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 1004418178778546244) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697043081) (lf 3424633) (lf 115455969345592) (lf 114908697043081)) (node (lf 1071961176664260774) (lf 8855256894083166552088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 9150666042126304673878) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 936823494652755976) (lf 16712130775) (lf 16712130775))) (node (node (lf 31338296188949) (lf 1080953531236483100) (lf 1044953868054364248) (lf 31338296188949)) (node (lf 66524279136281) (lf 113260167282716) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 972882532268441612) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 81367618846740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 16644595832) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 8264979110216524578862) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1004400584578973734) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 990885382684229668) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 972875381952888868) (lf 286725)) (node (lf 1826977) (lf 1080977173353726030) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 8043645202929371578414) (lf 1728707) (lf 1728707)) (node (lf 134155989721284) (lf 1004413778718703654) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 84122371432583) (lf 3260747) (lf 91266713321510) (lf 84122371432583)) (node (lf 7046766631) (lf 105562780467216) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192783) (lf 113262583201856) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186217) (lf 122608700719172) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 936828446616682632) (lf 3219847) (lf 1098997064119550008) (lf 936828446616682632)) (node (lf 385041) (lf 8855274908481676066840) (lf 385041) (lf 385041)) (node (lf 47834326425623) (lf 9298276025712291807322) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 747672312182259720) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846089) (lf 878301994170105896) (lf 48932092846089) (lf 48932092846089)) (node (lf 11511056563710617518104) (lf 136349911810076) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810589) (lf 1098955282677751820) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345000124) (lf 945837291111481364) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597575) (lf 3195173) (lf 972880879511109668) (lf 1597575)) (node (lf 4362346521) (lf 6420151563962208682000) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 8265105211006091182126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 1044957720505810986) (lf 1908841) (lf 1908841))) (node (node (lf 5033385995) (lf 3178841) (lf 8117414162626811232298) (lf 5033385995)) (node (lf 15570641062) (lf 9298086833846011674640) (lf 15570641062) (lf 15570641062)) (node (lf 132506252353681) (lf 9298122889031309770816) (lf 132506252353681) (lf 132506252353681)) (node (lf 8255348851) (lf 1004423676739420234) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161207443) (lf 783715955024183312) (lf 945859283089244220) (lf 14161207443)) (node (lf 7583637521) (lf 136349643374616) (lf 7583637521) (lf 7583637521)) (node (lf 66526963769369) (lf 74773166325768) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 765688905285795852) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972865490711117960) (lf 927848737299611694) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9224227824150620029098) (lf 8264925063722461151272) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537232) (lf 936853735786283028) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056431) (lf 936830091722686484) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 1098987168514752548) (lf 10000343173)) (node (lf 319523) (lf 8855139796094808195088) (lf 319523) (lf 319523)) (node (lf 15772246155) (lf 8043645207327418089526) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063144) (lf 1099000916571226162) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9731940485) (lf 3473761) (lf 882808885621522488) (lf 9731940485)) (node (lf 499755) (lf 8264843990133075312664) (lf 499755) (lf 499755)) (node (lf 8929206034056095482002) (lf 131955757547606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 122609640243282) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 1080971122617221136) (lf 7969903275824812474438) (lf 10537312403)) (node (lf 8929061901273685835922) (lf 9298275989428408090648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 972882532000006152) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615731) (lf 747674511205515276) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 927848738104918074) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 9298023796645367906344) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 14965735460) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 9002902902068126203924) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 1098993765584617508) (lf 11208351879)) (node (lf 127005338443943) (lf 8855220860888101011472) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 9150666024534118629430) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 134148203995192) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3285391) (lf 990902974870536248) (lf 13892968591)) (node (lf 7315169293) (lf 95667712540696) (lf 7315169293) (lf 7315169293)) (node (lf 16443449493) (lf 9150548944137946316878) (lf 16443449493) (lf 16443449493)) (node (lf 16712114405) (lf 134148204101727) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 1135014318682636312) (lf 945870278205522000) (lf 10268893319)) (node (lf 100617327796375) (lf 8855220867485170778140) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067610) (lf 1004393985764278284) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2072701) (lf 7969885229540465754124) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 1135012670153392192) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 9298167911833444024360) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 122610311200804) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 972868784883023908) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3490073) (lf 111055640920100) (lf 155659)) (node (lf 1237135) (lf 1117010368419266646) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 113261375242286) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 1004423674323501094) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454789) (lf 3211601) (lf 909818391442309158) (lf 92918464454789)) (node (lf 3825541157) (lf 8265006115321614434320) (lf 3825541157) (lf 3825541157)) (node (lf 1513271053890756686) (lf 131954281152576) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584161873) (lf 1004417079401119814) (lf 7584161873) (lf 7584161873))) (node (node (lf 1204243) (lf 3539325) (lf 134148204101688) (lf 1204243)) (node (lf 7583686697) (lf 7600923333064909127704) (lf 7583686697) (lf 7583686697)) (node (lf 135804250415315) (lf 122604673818632) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393785) (lf 972852292208754696) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84122774184073) (lf 11275624488) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 8265105201110486532124) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 122605478903828) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 1098959680723779604) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1098981670956531748) (lf 1597587)) (node (lf 10805813401) (lf 83572547584016) (lf 10805813401) (lf 10805813401)) (node (lf 1035941177349128326) (lf 9150593962542034059310) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282160193960349040680) (lf 122607492333618) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476770955) (lf 3359067) (lf 891806191956049962) (lf 11476770955)) (node (lf 1400875) (lf 8855446040869469945872) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 9150593972437638709312) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332435) (lf 1099000918181838922) (lf 8255332435) (lf 8255332435))) (node (node (lf 7748434236364146507923) (lf 837759150552727568) (lf 1044938474891575356) (lf 7748434236364146507923)) (node (lf 11289920813158002606098) (lf 8265105198911463276568) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272279) (lf 860285394489851912) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456473) (lf 891789696731217932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107144219) (lf 1080971124630487086) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 8264961092519480180776) (lf 1548349) (lf 1548349)) (node (lf 106390194929471083827036192) (lf 1044957719029415956) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023647) (lf 81371108671508) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3309881) (lf 990902974870536228) (lf 1105927)) (node (lf 1400995) (lf 7084306408210998558736) (lf 1400995) (lf 1400995)) (node (lf 14832722117) (lf 9298023804341949300790) (lf 14832722117) (lf 14832722117)) (node (lf 1117024664621449384) (lf 122608834625592) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1171471) (lf 3162467) (lf 103361341259832) (lf 1171471)) (node (lf 2885984269) (lf 6715371531134182948888) (lf 2885984269) (lf 2885984269)) (node (lf 14564352149) (lf 131956025983066) (lf 14564352149) (lf 14564352149)) (node (lf 13724936103172250681444) (lf 990910671653404760) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537345173) (lf 878297595049787416) (lf 8117513257211776352326) (lf 10537345173)) (node (lf 16443220117) (lf 92369446043676) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608357357895706) (lf 1044957718224109576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 7969759128750899150860) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237020685) (lf 1116999922454822970) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 131952670539816) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 122608700391460) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 936830093601931284) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 1098997064119549988) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 7084369458605781860368) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197556295) (lf 9298023806540972556346) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 1004418178241675324) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361882121) (lf 3178869) (lf 972891874627551288) (lf 44531361882121)) (node (lf 3154436111) (lf 8855220865286147522584) (lf 3154436111) (lf 3154436111)) (node (lf 16443285653) (lf 9150593980134220103758) (lf 16443285653) (lf 16443285653)) (node (lf 2007269) (lf 630578721870413832) (lf 2007269) (lf 2007269))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 1098992666073202768) (lf 14429642899)) (node (lf 1107989974220062870) (lf 8855256896282189807644) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305051) (lf 122604942196748) (lf 15101305051) (lf 15101305051)) (node (lf 70926889492573) (lf 945832894810177548) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8117414157133615939732) (lf 14362001443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115624304800) (lf 6863008546213539004462) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852597349) (lf 7248535588) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 1098969576328445988) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 120952453529636) (lf 1106053)) (node (lf 1826959) (lf 1135026965952036954) (lf 1826959) (lf 1826959)) (node (lf 1613957) (lf 131953073193006) (lf 1613957) (lf 1613957)) (node (lf 16577798375) (lf 1099000915765919782) (lf 16577798375) (lf 16577798375))) (node (node (lf 684626317392527492) (lf 3195219) (lf 8560262118987189125158) (lf 684626317392527492)) (node (lf 57728185999397) (lf 113259361976336) (lf 57728185999397) (lf 57728185999397)) (node (lf 15101206735) (lf 8265069192104676802624) (lf 15101206735) (lf 15101206735)) (node (lf 1153054011731804368) (lf 990900776048754758) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570224147) (lf 3441023) (lf 891816087560699964) (lf 5570224147)) (node (lf 532521) (lf 8855301930079440338968) (lf 532521) (lf 532521)) (node (lf 8191327264458147414166) (lf 122609640030271) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 936823496532164616) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 119307817394325) (lf 1080971124227833896) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916399648939) (lf 9150666010240467468316) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 81370236256276) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 6936741465019331723284) (lf 974943) (lf 974943)))) (node (node (node (lf 4630585349) (lf 3326257) (lf 107759387836452) (lf 4630585349)) (node (lf 10805780625) (lf 9150269686876188377104) (lf 10805780625) (lf 10805780625)) (node (lf 50033081278475) (lf 9298276001523035996206) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803303) (lf 1004417078058942514) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3539291) (lf 972870985248866346) (lf 13624500363)) (node (lf 129204361715851) (lf 9298239956233342550032) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470512453668770955282) (lf 117661569302606) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846332147) (lf 1004423677142073424) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243008891927830546) (lf 878307490117713936) (lf 7969930296323065118788) (lf 1243008891927830546)) (node (lf 16308953267) (lf 8265123213309972791320) (lf 16308953267) (lf 16308953267)) (node (lf 15101272217) (lf 882810539452432392) (lf 15101272217) (lf 15101272217)) (node (lf 141303956185305) (lf 972854491231846412) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361547) (lf 878307492667850806) (lf 10537361547) (lf 10537361547)) (node (lf 4094124061) (lf 9150422822457658785832) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397716005191840) (lf 1099000914557960212) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445859000902036996286) (lf 7748479269057321205780) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 972891874627551268) (lf 2617368583)) (node (lf 56628540153895) (lf 8855193839290336739344) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027366541) (lf 131953610063926) (lf 14027366541) (lf 14027366541)) (node (lf 7181262891) (lf 122609505796152) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723143) (lf 3342691) (lf 945864778902454328) (lf 5301723143)) (node (lf 499749) (lf 7895963151853741735960) (lf 499749) (lf 499749)) (node (lf 16443400389) (lf 136354475212896) (lf 16443400389) (lf 16443400389)) (node (lf 16712114419) (lf 122610042896472) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312389) (lf 10200834072) (lf 972886378411655238) (lf 10537312389)) (node (lf 16376021140) (lf 8855193845887406506012) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029675162) (lf 1098983321566609416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 945832893065134092) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 963875879145463872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 8855364989270316662824) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 111057050353700) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 972858890620960788) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13745036271621) (lf 3211591) (lf 134148204101668) (lf 13745036271621)) (node (lf 8486322024707295297670) (lf 8855256889685120040976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967751) (lf 131953878499386) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 1004411581708681284) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 3342709) (lf 1098992666072973368) (lf 79724190736521)) (node (lf 131403384971431) (lf 100065759117336) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098997070428668052) (lf 9298140915524447191126) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986667575) (lf 765686706262540296) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 963877533110681628) (lf 990907373990936658) (lf 7896026202252887867526)) (node (lf 66524816023607) (lf 105563585773596) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 1004417075508805644) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 1098955282677858316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778273) (lf 15033983072) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 9297978763947629002798) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 134155384815652) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 891806189405683748) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 882808885621522468) (lf 1597573)) (node (lf 2214830097) (lf 1117024662070427760) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 8855364992568851546158) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 909820589593149482) (lf 16040911015) (lf 16040911015))) (node (node (lf 756688309946753156) (lf 3342675) (lf 1044926380263669798) (lf 756688309946753156)) (node (lf 7046766601) (lf 131951059927056) (lf 7046766601) (lf 7046766601)) (node (lf 132505178595473) (lf 8043744292016778559552) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731804368) (lf 1099000917913403462) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10403094675) (lf 878285499884830736) (lf 7969930291925018607676) (lf 10403094675)) (node (lf 925761) (lf 117657945423896) (lf 925761) (lf 925761)) (node (lf 1777753) (lf 1004379691844468744) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 666609714423037964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7969714099905612644488) (lf 864786796906020910) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 102816351084699) (lf 6862972514117985091624) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 1004410478975811604) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 7969795161945964691476) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 945864778902454308) (lf 2483200005)) (node (lf 15100813457) (lf 6715317483540607893520) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519691862294538) (lf 8855274924974350483510) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132506789388457) (lf 1004421476105519154) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321394720907) (lf 3318163) (lf 846774590507515954) (lf 86321394720907)) (node (lf 1053937981793255562) (lf 7084252369413516525592) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16309248211) (lf 136353267253326) (lf 16309248211) (lf 16309248211)) (node (lf 16577880243) (lf 972892974609006674) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 981891930814890000) (lf 8560262135479863541828) (lf 86321931657363)) (node (lf 102816619585683) (lf 9150593950447406153752) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 1004413776705437704) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933528) (lf 1098955282677268492) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698111123) (lf 1116999922186387510) (lf 14698111123) (lf 14698111123)) (node (lf 8389140541) (lf 7896071247040891846696) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 122606955348004) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 7674737328758622568468) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 1098992666072973348) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 7084333429808762830864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362766885004) (lf 8043744286519220420662) (lf 114362766885004) (lf 114362766885004)) (node (lf 1126030764498567338) (lf 122610042732600) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745239183) (lf 3260777) (lf 1098987168514752568) (lf 11745239183)) (node (lf 892989) (lf 9150341748868272947224) (lf 892989) (lf 892989)) (node (lf 16443482329) (lf 138555109113976) (lf 16443482329) (lf 16443482329)) (node (lf 2007283) (lf 122610311331932) (lf 2007283) (lf 2007283))) (node (node (lf 3691192343) (lf 963877532842246168) (lf 945866979670638666) (lf 3691192343)) (node (lf 31339772796967) (lf 7084333436405832597532) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 105012755988492) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 1098955282677432332) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 1008913531800387648) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 8855419032465845207080) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 115461539381284) (lf 1925315) (lf 1925315)) (node (lf 17248821441) (lf 1098959680724369428) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9740061023700435124228) (lf 3342663) (lf 936839987327336486) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 8264979093723850162192) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297806) (lf 9150566947541339553850) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 1004421477313478724) (lf 16040714415) (lf 16040714415))) (node (node (lf 114909770817677) (lf 3449251) (lf 1098993765584617528) (lf 114909770817677)) (node (lf 1071961176664260750) (lf 9150404799263056248856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 8855446081551400173658) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 972852292208590856) (lf 16712130743) (lf 16712130743))) (node (node (lf 48930482233365) (lf 1080971123422527516) (lf 1098997064119713880) (lf 48930482233365)) (node (lf 35737953443865) (lf 117658213859356) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 1004421473555382284) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792886373586534460) (lf 846758097832935444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319067) (lf 16912769148) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 8855274920576303972398) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 122606687027238) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 1044928579017981988) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p31763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48628e8c3f923a1479e03291e6a3eb0fec8fa52038b32480a8e0c3e523810bf61f282fc8907167424142bb849e0aea15fc24f057d0af612782bc8aa716642a94449880a112223ec59d08f911ee2ce847a89031674240436b87c60daa1b7c3e306dd0dc61f18370875b0f841d643a787c20e9a1d2c3e1074909d6126827484ef093413b42c1849e0b02263c407098d09be126826e8863100c218451d8b36147228dc59b0a3514662cd851886d30f8c1b4436d87c60db21a3c251068d0b0e12782c2885f100c217442b880610aa216c403085914562cd85148a2f166c28b43f187be0fc21f7c3df07dd16de2cb85b68ab716642ad45578b32155a2aac5990aa915662cc85588b6b165c2da45b38b2e16ca2dcc5970b7110ce2018432a483093c92045e78bce49528eac3e323a94a560649224a52723bc368529183164a3e462880d91fe203217fc26f04ea187c17f528da452104a945c1150821229646588a4908723fc42152898cea1a62943c23702154a163688413250721c447a52818226104293fc23307e549f611c83f2a4f7201c47a443380de1894219527981ca038c01852778bb2009c139527587c61bfc0b4836ca4e7163c3e585aaa4e30c6418d8a90a4df0c6c181831919663034549926d87ca037c8e0526b84420ecc934c1ad03a9499e0e180db043120664338818a4cb0c7418f8a56a4c708dc0ce52618eb60e9a2d7c58f0b5d497e30d864aa4bb19c433785e8975b0f8c0b4836895eb231447ec8ff11f92b3e57a8bad15a60ddc5674bad87060df45d64af5870a0dec1c08af4a4b7186c3234bb18f3a1e943c1441187f2010409c922908212b7e5d88adea4b3101c20084f6a4af101432e85e8a4ab1764013827487530f841d44c4d83fe08240ce4bb1989a0dfc1ba8bb0989b2f141bc8c4c95ff081c109819c95bf2bfc56f83731631494e311925180c609d2311c6230c3e1eda197c24b065d493e117819ca49b1d6c1d4524b91c21fe645f87f8a49308dc0d25247808e066404d524586de05a40b8809aa487100c30c842e84e3093430d827087570f841d552418cba02dc160430187ca0c0291fc3df04660fba91ec5f10c6148ee33e86790bd114b627f852ca47314942918cd687eb1f7c1fa52378be2104291acc1919220c4455052338f4a1e6c3a0523182d61462917c3e10d6e1aec1d6440f807a103a438c8bf10e148b60ff82090349201e45f8806913717f4122889b112a239c482882911de094c915c3850da148a6439880990b620228cfc625233d489e3ef824107e5489606f8108a4471f4c1f952218f820faa90fc23d07e548761fc840f8bee103a90dc10d0ffd48263aa87cd0f6d4516201859d0b3610ca41cc23f241116ee3ef85ba821b241441c4107821a080c0835039861e0c9452f45bb8b2e09042dd41a7834e17f42fc9144834f40dc2fa90388347068c10081a6a43304b4263436187b60d8290bc037081e01f490ac7f510d5484e01b840e868700c48d1834306d948462cd8173241f00c40da8218a41b230c409c90d10251d5e29391be8eab1d5c3aa85e8a41708f4904c0df021509ce1268272a33f09348cf520787be1f641fa520587be0fd223fc59d01ce11fa901c75d097e155a900c8631193232c46451ff8096047401851fd82d208e40d251fb87c21d8c33787b683eb037c11e810283e707cc0ff81f4a3f3044c09d51f78be6094a8fac61300ba10928f9c07f23e3209c3fac9070fe91d0e33a869c8e7f1d0c3ce873ea3df1f3c3c151ed848a0a6412951eb9142244c40551e98fca21a28f3c5d10b9610ba8f2c7710da5104e1fc8412a3c708e40d04805845e06823f4c86f0fd2201409d51e1819a076c0ef8218a3bf018402f801723ba0e6c10c48e391f2238a8eec1e301f603328edc68b0c5d476680a82db2209475e3f488f30da54756383817506d92206440890510d1474e0ca818f043147462fd80410825473e08a813aa39b088c0fe85ab1036244c46051cb905222c64738804903b07f4458890d10391cc639587310f6d47260b086f3031a1c9c8e3c80f119624028e2c4990ce61a728e1c20304020c043d6836ea38319d418051bf87b6057c37a83630e4e210448988faa37b1d642ab4eefa37a0b6c16c8eeea37b3bac1708f02813f02bc066409d813e005c04e51b98b2e16ea350c72f0e6e1eda34dc69b0f3e1a8208fc007000a46e208ec11f023a08628ddcb7d16c211fe33f847ea3530f9417f4ffd8b3a19fc241478d85a63ff23c5c78b0f361e32004c009000646a28dcc6ab065d46de0b4819c906b167423f47f18fe220d243ec8bf10f946d64778875920a22023f2c7e510e946ce00380010c1e097a8d8c45720b946be43b8882a35b05ac10c51ab8fd2226a46dc60d08451f9e3f388da90ef1f9c43b51a98ca610f28d3c88511f22262418c831120e20ea444c90710610bee1f282fa8fdb1fb4444482f920a20ba8d2c7bf0f92198a3fec8ed0ff905ce0b781730061468e0b8816d006146860b3816500610fce1ef83f2a33f01bc13a519d90a2244c484519b8112023c018519985b60b641628f50a32f41b41708f36a32b41dc1708f3ea3271a3c346910ca3231e843cf8403080a120a8c7c5ef0e321b3a8c6c24d004e176413b518b8f461e6c0dc83a8a3131e8c3d0918780ce01ac10c440d87f210328c2c22d07d5) (ReplayFast.packedGroup 6 0x2dfc6658bcb0cc20f0c3c9538f8de61c8a977c15f25dd4e361e7923e824f04ac0938218a717012404d5389835a0e529c3d2d302d20d240d05385847a48129c1c0190042026a977c7c50452149c9774c7d8e9a1d2c63e5381a3524dfe3cf9204a6fb08f49bdc7dd24094de61e89222a6ef18fc34d537587c206e410c53739542336c2458cbea6e32d1c2af8b3882b3161c0ac814700614dbe3e486610e96157c3be531f857e19dc98f536d890e32fa9a6c163269907860f0811ca6d70afc05980af02114cee66b87539542122465f464f835a1d4c2b083950c9b4cec0eb426d8c9a172c327415381ca09b418041438286054c0185369808a03329b3c4b90a314d960298260a69f19fc9a753638cb60b029b0c74b0ef94d7e0b68368a6bb48dc04b4147836a051c0f6535b82ea146a9acc16b0a354d5e2d592990ef54d5613292eaa5371efc94d5353a4f20c02222c44509721e942ab5351880e10142aa534f81ce0c02061c5870412059c0b292c302b2030a9a6c6f706c1111625c85550a3211140b9534b88fe49049525349888a070c2ac526fa4de06940d18153234149be0458091234249bc018534388824d0a9a3c1bf04314d163ef85b8a6871e6c3cf85592683082c41a4c7f8e9a1d2c63f533fa40a1e743cf932ea67b20640eb533b902e215a99cc7df0af616e2487c1ad0e9a243c0eb53378be2104a99ac04b01994cce0d7854ca663082c2ac532d84c60bf417d87ad26594cbe1318301265b083c1b7532b8c4a01bc21852a581ce4a92994c7e710d54c9e03982550c4e0aaa992d23701294c8e94c85aaa643082c085531f8cba20d298ec7dd243d4c6e0da81b723354c660629210a5ff06b497f5317836a06dc01852ff87764bfa911c23d24454c5638087b6a6271afc3db531184664c3e3ee83f2a61b18c4985c7e7104d4c264319307919216ba982c5650f7e16b2981c5810f114c060d692ff8e9a0e528d6c59b23594bf63ed9270a5f71f7434f52f991e6217a97bc14b027e00c297ac4c100614bce46a88a30a154bc63ef9220a5df16bc947818c82b3032c0ac81eca5db1f442c092aaa5d70bec180867905814ba62ff92e780864b96205825325c720b443952e1812608dc96b92df841e067296ec4a10e854aa61f592a903194b6e8d1836ea5b31d942ad52d781264b5611b8102a5a705a41b652d18af64aaa967c75f037a0d141d652cd838a1562487c77d103320644874f4f9e9e0b9c85b52cb82d20dba964c2bf07594a6e94d85aca58f186c13952c582c20632938c23524e1153e0d785630e96153a961c22f2583053c0f652bf838a1d942ac4811902222da3c9c8c3118e23cc475877d0f260a4c34852bd81be46a295dd20d03ad4ae606f92a6a56f48042d652b58c02192a959c1ad03ad4ac6941840aa55f4a0c36a52ada41a16b2955c23f094616e2954c80f10c54a9e33a91a8a54b19fc8d452a38a6e16da950c61b24a14a7e8d5886ea5272254949529d8e96153294dc77d253323cc461529787be0fd2938c5830b7149be0a181a0a4cf234c46052538fde2302922c233240948de02f806104311fae3f58820a44308e4902521783fa235a909c673090147e60108094a3ef17ec94240c3818600c28f2c5650b5547860209284a3bf19d417e51dd872a473642c88cca393012c8f0434387c60d0a8e1c58f239946fe01091de85ff093417f518587c6491281cc24d24a52b7e1fc9216959f14948e44919862e49ba48bc37d237d24562fa91e48eaf0df43ab4913862e49c2488c59924cd243601b923692172b3c56f4327864e40e2483c3d7244124161fc921291ff1f7434e48f9840a470a46dc3fb11b523b612291f6919701148ee48bf808247e22d6c58f0b59107e1fd841e884b0fec212436387b60d8a130c24704c10976123825c84bf091c12f425b848e096a21ec3fd08790d961ed836484a70914129433184960cc245ac3d723090fae1eb83ea90cf0104206440b87f2102a25ac3ff096910861fd842088470fec211442787f6109a258c3ff096112ce1ff84b28a9716442a5454f8b22153a23ac59508e9207e433881e90cb219c432485990ce2162423c867108d2046433881083fb232c0fe48179196205a446c8cb1119216e46588b4901f232c407401590b6005241bc85b106d20b642d882c8ff7216c3fd483f90b620fa3f5c8bf0fd5227645f889c91d723b447548a391fe228a479c90d1215214e486885291a7244c46947ef92261fba457c913115d228648988a090a3244c428484192262102473c8e711e522f647388bc915b239c456484d91ce213245dc8f91175224647c8890910b23e444248a9920e22a2447c907111d212e483884a919f241446747e3920a1f8a44ac90511291e6648a879891af24643cc48d5922e1e62469c9110f31172646985c891a323442e448cf919e1722411c8d70b91208646a85c883fb20840fe481f904607f240dc81f03f91fbe40d81fc802b1fbc00a47eb8fd600523f1c7e300290e461ec839087270f641c9439587b20e522a6c5910a9914262c985088a17164c285443b87fa10ea21fc3fd087d10e61fe8438896f0ffc25b45ab8b1e16aa2d3c58f0b4d16a62c785a8a4e708b4939526187c249828dec59923790fd612083f4a4a3093492852318b3648c292bc24f24ad49361f0924ca4ab08f491252198d8a)) (q (ReplayFast.packedGroup 6 0x450c43988e98bfe104a388c3df188246dc13a464f8c9e406c789803511da20ac3fc807b009e015421790dc8c9f088c3888bed17721c7c0d6864f0b5e2f84461881303ae074c2ae8131189a1562388c223176e1594982871925321dfa1cac18f049e02bc566823d01be31d4902879d07de0f1416085d50bbe3214903937d0b9a496c92083cf075e1e6c3dc858f055e4de45ac8c6119062d6c5a58b5707b21d341ca88e916a631fc5a887111a1b199c3cc4c85808a018c63b925098ff08f41f783cf159a4df45ab92050f72482c2428b530d22199c5a84b538936482a1cac74d10a623cc1ca877d26de06a42ae855916a531868868c7f203519360d683bb0c99243e1dd890e98774df461d8c610452063c56682af017634348ff8b5907862edc18d8c84a3ff08f48eec3c507dd2d665cb831b16b119363269300990b2e5c6428565260206b43264c83853a0a3c83a4bb78f7e2edc5ac8be90aca19844874c3b98c208f406f818f015e31d417b8acd055e093c686920507de1e741e282c10baa177c61d815319053c46788829f05224062788cf1105263be261dc23d07de0ebc29387bf04520954928920b090a16bc46288c1108621441b18b6b260230ea8ddd1cd0b553436064818e98c334346304847908e2332686c23d0f724812630c23d01be063c0578c7505ee09541278c6102a648141f7879d078a0b042ef8c83818e31de8d18031066a0db263ac3010f3e0fcc639c3c525d53186566818f015e093c06f823d18e60fcc3cd879f0602179c630920b008a018c92880310baa0b040de83390751318611e8c7307e61f649bc848518c131ce566818f015e4de406f823d078a4bac16085d524a2482c24292050fb231861148cdf0a4e16bc462884306c63162620c0af049e47fa5cac2c10bbe093c018812718ed2b3611e92050fb20fbc0c780af0fba037c3cf830104ce0f1416085cd159a19141564b09a3420672566c23d240a1e6c06f879f060209940c7804507de0f141ef87a1015e0b042ef824f2336049c63b826701fa4d2c217933f01260f3c1d787dd0fb21e743dc83f501764de41758acd16122db666b8b47a6da336a566c09300e649041578acd18ea33643a68b83035a4c0442b8851102e24245a3877d03ae198410e8b3c959b2b345ca8b6d237630f62438b84972b147c29385210a2a2c7a5b6c2231616334c2b285ab1182230c42888f318e52c2e11181af0ac24aec2d54acd959a08a42938c7d0b5e23044618851102623cc5858b6d18c2193c6204b6d8aca4c040eb81af18792c2e5b98b6d26de2dba566cacd1582088c2b293051182230c42888132602075c0d78b04959b2cec5668b0b0c9f088c327418fa6f2037c11e83df24aa07d424280732702063c99f92d7240a0fd41f787b90f361e7c3d087d90fba0ebc1e783c506020a8c5848b9519b22ca463e8c58972b12145ca8b8325ae01cc560848518fa2daa5cad2d700e62e5463a8c3b160631f61be92ee972b0abc3a6930110a224245ca8565168d2e563be877b27461c649d24b478aba158c6669241011e02241278c770ab2101c09380b523352c260478089055e093c5848c831a1234345ca8a1b0e9a4c04330885112121df42ae85631a0231dc9a492f4961331f45848acb16862d1c3a682230aca4e6a63ec2af19be2e1c1149305118221449808c7898e31d340d691dc8b4f2144980436386fa057c37a8362831f08f406f81f5270249549bc83df270a1ee43ce879b0f3e1e843ec87dd0fbe0c04031826d0b4e0fbc1e783c5093631c40c7809b00320b042ea8275085e4e5c29e919727424e2459f418f80c60abc0468c7718fa08640b4819302ca063c92885d7068e0d5c36493a11a123434330939ca743465c9d093a30e3e4e9617082db1e754e8e17082db1e514e867ba871f273f3d7416c901a9eeb41d416c8f74a3074e7c886871b23054e7e38b871f221d4e766418d0d172a1d341dd81ad072a46743bc538b96464e2691c8cc48b4f07d49c280df0f3e0c0411e93810b4e31c41f753338e964cca63fc293169d31c61ef823d0f42049c20380630f361e7412783cf078a31c463f808d006215d49a44c7fa482018c9c5857508c531c6093806318e2026c00c82c1038e17542ee821904ea05d42634c71824e018c63e821902d605a426385d724a1169e92a849b03ea4e143ec87dd01be1e7c18080630f421e6c3ce823d270212149bc83df0b4e02341f783cf078a31dc63e821902d6018c63e8219032631c48cb4c7d816a0b040e385d502524b4c13a4c77a482093c2ad80b5037e0b042ef803098e731cc63b8c7d27122e12639c66126de1df43a68c7298e349041d7851f270e49442ea82c1016a156c9cf8c7f0a4231c46638b7f19961d349ce4c7f970e337c66d8c7f27394e7e9cf852119a2157c66f539f96fe1594665539d84464e6e330929a8b4f1f643ee879f0602018c3ef87a10f3a1ee49c08073090a0f7c9c5809b0032006c023938d07de0f1492082c10baa09d42178463272e14f42d3919727321e4c6648385163d4e663c98bcaa32f465c16d82d91ee1169e9cb855d27320d9c1ab86c90b4d4e6610c8575038d4e5e0ba851ca72b157c56653938e964a6a9c8c2290319169e2d392c58f2633242938b1e8f2714842918b268b4f169c8cb88c5101a23f43c9938f164e08a49624793998e) (ReplayFast.packedGroup 6 0xf8c63f83e504e237cc30d827709ca084410282a326da146c027821508ae040c26c9197278e35b472c80ed15314f1e0c38b589b9337cc3648c7f07c60f9430d82770042013c1388279054608443d182050f6234946e293d31b924f1c6e584e5034a1cf46f1871b030e2c9a9e3cd250bf64f4420988730ff601fc07593cd1ce7079499a4df3a78e39cc2778df29ce70f8c63f83e504e20a8c30d8277002e4f1c01093c5233208541028457021603340f282d705b639ca9e3d3c718fe386c6e553c7a7aa17fc1f18c7f07ca09c415193d1278d4f566f993d3069e37229e9c2df1bd94f4602180371a494f3e6218ec986fa324270dc2c5278a386a6efc3e107c64aec1a386bb1d91370608981151b824aec6ef53cd81da357a9e5c0370826485403f53c987c60f941388dc5008617fc9e3c27925c94ed643e8820a3af475c43d4d71854200dc439886b0ff61f9c040837d2479356e6ad93af1ae1368603f808500aa06046d04e4d9c9a35b402a93b4a78b0f841f183e526270af498982ba9d033a042f985f11b953a0674085ff1bd14f0e421881aa783018c13b53bf82c24e3c9ded1c703154eee47386d0a763010c9d88252a773015404053b7807e060414a8b54a76b03b403f53b389ce1d029d8c8270fce384a9d7c055030202029d6c873105a23b271ec03511d938e635586a91c7a132c71c53ab8caa233a9d4c65708794c1e01a80331b1521169838844a74f149c67853818bde4e02986c5f3261a23b29d0c5231a014e762fe82529cb3393427f8e58955314942938aa895572aac51b852315614e6e2ca80d903f928a6514837714594436089910ca7031aac6dc536d87c60f949abc62500de09da9a2c03f03024432989c5d5004209da97ac18701014bbe03284309bf302a432b843e9b731c5c3684c7f9b7237e46dc925b18fd4aee1f083e3025b04b436283469bf30b146fc529999660df4625525b87c20f948ee52138d56044c909832f107a043440388ef245748ac09c521386f20dec09c927b0da147fe2528108a3bb02bc15d51cb839e04ea886c139239623b278dc03f1e2304e48e582529c27183491e4d658d66046c25a4d0d8da23216473882898ff384c1738d6498eb05540d0426f87c60f94031826e98c3127c909418f8a4a063a61dc3d90e9a234a5f6c84110b92f9e5f38bed1976122c54e4bed891a121c54b4be7953e32f42448cd497c3093c12682fc97bb08b41158a8897ab1f749104bb98faa190c34c46c38d864c4a5dbc74d0ef92ece19e8baf825e1ae41ab4b9b8fb608fc25385b8972f1e7428d4b95847e129c3ed91b896e7080c41a41f1819208c40f84b5b84720fba5acc035052a17f45aac08123e2094a5a9c053006e020490a840c8ecb07143b2855696a31f34370873c95c31efc9ab4ad18fae1cf206dc0db01ba00c2566c1b7036a2156046808700610e4e0d6874d0725193e120934487eb08f4903439587860ac49804153847a037c0a99380870b15940eb418f82c21bcc2844153847a037c9bc818f159a4df41ca9297070a031c06483f5015e31d417b824f0e220f1416085d50bbe193c0a992050f3a31da327d2510c9d1c4611e83ee8c9f482c3308ae087eb02bc63a82f704aa481c05d83df1a12342c5c983f5167a477410e83c3055e0b04640865b260206b442a88571086205c1b181d718c6158c0a98cff0b322e521faca19240e34245f180af18ea0bdc127920507de1e743d083c5058217542e68c8524b61c44788815306f6318a1c2c395047a481c9be80df031e02bc63a8acd049e0f7c1c2920507ea0fbc3ce8be314320f1416085d50b9a321492d864e8b4f40b41488f14870b0e5411e920726fa037c0c780af18ea0bdc56682af049e4de41ef8385240a0fd41f7879d0f420ebc1e783c519ae0b042ea85cd0bbe321492d8b530e22054c3278bb30b4e2f9a1c2cad116a21ef41c245a78e9a0f643de8b55175e2f5498086f50b4d0e161ca823d240e4df406f818f015e31d417b8255159a0abc12780bb07be48141fa83ef0f3a1e6c3d083af079e0f1466b82c10baa17342ef8c8524b60e145aa8bb3043a4c0448788550ac6210c5ee8363018e2ebc0a98b94870b0e147884b51872a2b349bc83df07ea0c6c5f34ae189463362568c31b072a2b341ef83f515b5169e42985951a190e5611e920718764df406f818f015e31d4566824f26f248141f7879d0f420f1416085d50bbe32141ca85a715c22b443884ae195c2198456e4ad1802e055458445a7872a063c12780af159a08f406f8c75240a1e741f783c5058217542ef8c8524161214903937d0b9a496c1e783af0f421ee461d82f7055e02ec9bc8f110b4e1c4400b815300d646245849249035204c428f8ad10446074c90685ae95a32b443308b9b06f62dca568cb9706f62dba2d3cad10cc2169c5644ad186362d122d3c223260a198446085a7160d0e560c7824f015e2b3411e80df18ea48143ce83ef078a0b042ea85df190a481c9be85cd24b60e54327cc831e210e561ca8223047a0fbc1e292050f72481c61d8acd031e02ec9bc864f15c22b445a5c565121d193e1ca818f049e02bc566823d01be31d4902879d07de0f1416085d50bbe32149058485240e4df42e6925b24820f3c1d787a10f361ee461d82af01764de40758b530c9e3c6c83a80350e22013c03d84570ff6))) (q (q (ReplayFast.packedGroup 6 0xea43c4859916022c4c58283b516752cce10987af0b320f4c1a583cf06da2c0457c8b1306ee1ba459c4b018b2e16645808b1515f60ddc3748b3e9603157c58d8b0106ee1ba49b84b2f8a7a3b4a561c5970b3616646798b2d165e2ccc76e85610abe2b0c59a86ed0f521e841e98786966733cc3d085970b361ebc59984df272b1cec29e4b33a72a3a0c2cd8cf31cc61e843d78ed30e822ccc38d8ee5279b13b42698daf27933b140208115275b219c9cbce1b10e533ce6798d8305c23b8a679d3970f661e8422c8cf2a72f165c2cd85991dba4eb46789397171e158c9e48cfaa72f166c2cc8597275a33c450681551b5e3b7410681c9258603249cb8eb908ae11347718e831d5201042fb84130a8221cc7628809243204d40898e40a75b05546d78edd041a4eb496181c90b2e167406493971d7212a422b844d0d063b8c7418ea9008217dc209865310d221cc43688751012238c09a8663001e157c21f53ad9dba4eb49e4c7a90f421bb43c153c7a60e13e29d6d3ad0b3616649e353958f661e8422a8cf39d721a5c6799394a78f33dc2b08b90a75b166c2cc855f0aca2e32914d22902694e5e2cb859d0b362a646628489196d4e562cb859b198933ce2cd859d19e6166c6634cf3890e32da670c5970b3616642ce8cf119e6121c67053898e16165c2cd852727114db6031809aa677048c26348df91ce237a6b5cd7b1ad64c1e2039218a5cb0df409c52bb90d61f9c43987fb0c1a0154317832100fd35ce6b984331acd4936032842c8eff1efc3bf411f8bf623bc47a810d10e2047c209521b89424bf28edc6b10e9a0cc28d7c24d054d3ace1e6924c987b30f45be4ac5958a4e545634e818faa1d0264cc5f109521a0c64c4e59a65218ba72ac5f10e3e0a2c3184aab853e476a554caa9155536e62f78db89c9b0e3c160489d80ba097a41ecdcb113a20f2724c4b5001a10923acc7590aa538e60dd855a9c530284714453f8a7e12c2714c6530879386e40481389be71c1c9cb4de9a53e104a6efc889104d376e1dd86d29bab0fac6e8c8230e4536762fe86ab04a60cbc418c10d104909766ce882504a617042de832f106209726cec82f021a367240ac1d70e4e23f440a4dcb82361acc25b4dc9a736235a6e2c183010137062ff88e58086104a411c8651205028e47388e480af0cc441f8822802b091c0518057002936f62a084b69b4f044c020813924360cba6d0c7f110e5367612e85c5065d35b60c0841096ab014c13f8b549abf025c1524d5b854a242a6abc7190da12046408818c9aa302842a0843e9a8300a41a34d338fce476a692c60d0d1218ba690c60d19bf1a3c3174c7fa75a104a60fc29911d909c613882db1a412376266874084e334cc46e8c1f000209c463f936d1bd237449e88dcb1a4a4f146de48dd9bda307c001827118fe4db41f183e504de018c13c82771bd237443048cdf1b96115c2288ddb1baa194c2348d41087a221446e4cdf98fe09bc6f682711bd21a2c2f683e307ca018c13b860904f2326631788e110e2102a60fcded0f6a1e8c13886991a66337c63f936d042a0f941ef8de91ba2372c345845708a212046ed8dd508d2307c1828c989a8f0c1c18e8c0a9a8317b48ed4d378c1a18ba699cd5f1bda34cc16a8dbc9a674f1463f4d2588ae11446ed8dd51bda194c23480a911b646bc21e4cdf881209c463f83e307ca3494137806304f209dc7408de90c12337c2094d2f97760c445d14d25881209c463f936d1d0237a46e88d250c1a0a7c4828cdf90d61f9c317868b1bd909c663f83e307ca09c430d82a304f209dc0278d5119be34946e28d8b260e06046e080810fee22c409c4cdf99be17e4690cc7f278a0b147144cdf87c631fc1f2827105463544690827919be094a690c03f260e348266fccdf1aa231fc1f183e50c3609dc0118271054620ac40388711a8234cc6908d57007e104c69b8d2f09c6351c6a5c185027134be08981151bbe34ba6a0c82b10e2241463f8d5110561fe46a083e307ca09c4983861b04ee013c13c936d276e36846ce80ed01e6356c22b8da69a87045409c4d4187c60f9413893070c3609dc027827926da4f246a04cdf9aa20f8c63f83e504e209e466f930704a6354466f882b10e224143fc83e318fe0f9413893070c3609dc027827926da350c6a0ce4900fe393422b8d409a8720a44738d4319be354463f83e307ca186c13b804f276e36726a1c6c918fe186c3da87a30f62180c6a184dd08aa1cf434e86449a871b246a88d4306ae4aec27a4d438c060f8c63f83e504e20a8c10882051aa2067430d827700464db41f087b10a3e132c28e8d430e161b4435183471c71350e3d182050a7a191425085b899bf354463f83e307ca09c413c82a31a4200fc1298825105620a444a880710e2239c8e88d3719be132c26e8d431a961aa408a91cf0da6158c25b4d5187c631fc1f2827104f20a8c6f98dc90bfa35446b68d3727a24b926b6cdc9006a35446f985fd18fe0f8c1f2827104f2094c4158871120a386a6a8cdf31b9217f463f83e307ca186c13b804f04e209e42728cdf006a35b4129882b0ff201fc0408d41030e03cc7594d4181e6395266fc3e318fe0f9413882a31a8e34cc38d87a30f621b2439e936d0f56350422a8d4b0f0635443b88cde9a831ed410a87a3040a120408591b9267635026b6cdc90f62) (ReplayFast.packedGroup 6 0x48c06b4859916600222a6cd4f1b06048c7418009042e081c75c810501de21642a68edd116713742758ed3030636ba2a6c5410a9a3b1242cc5991535153600484d91b5e060c2658ed28247048c257c0431bd5048e77285fb082621bc47381230d521b447728123095e165c2cd800902f21c2c35485fb082621a444a8115096a149459744af9dca048c35485fb082621bc4738daf0a9a1b4c2578edd09c249ec769481b80b21f8a2a6cee502461aa48fb44af8ee23b8a091c1231dca17ec209886f11ce21a40868873001234642cd858d0b323b1420392191c821aac00a8daf099e135476986d11dba3b9435580090a4a149c2cb859b0da6158c0ad8b8e802b1aac40485fb07f222fc08986d30da208740d791db06620cbc2b1854d0776057c45988b71086216440f8363002a4c02091cee50bf6104c43788e710e62024434810d07f2002468c859b0b32048c76284072432390412586ab095e3b7444084cf1b5e22fc08986d1043a072c197881b0aca1b4a40dc5970b3616342cc859d19e233ac0b1818f01aa228c40d488180121e842cb859b0f5e16647698739085a4e8467a442d8b2e166c2cc842c895f3b942cd8599080e486472086ab10de239c2fd80090b2e132476986d1085b14949d3440f8d561b4a091cee50bf6104c43488950d5212c425b81151b5e048c76e8e631dca00243d087af0e76103c29184e11da5103e2cb85991a02138438d8ed28287058411485230f7e4a442d541239dca12ac2ae840909e217ec20986a910de239c00481790b2e166c36880118e1614f2004c1231d523b8c32980091d06004476e81431d8a1504001840f1dca1aa425b800f000a10fc440921c881f050c76280111dba048c754854100123a0c77180031b963904207834d1b5d000e329889923562214437843f00064872207c0091d064f240a1cee300123a0c2cd8599080e486472081431b5e010408993972439050e0aa842c8023004476284d5160236ba008c1231d52050c0088d0710d23b8c0048e830bee194c1fe8ac3081e36bc27084ed1dca1aa446786091665103e0a1800f00064e5c6834143885a084c103840f1b5e2c04762814309be3b4c257819e8287341c439880900123a0c2078daf00822c040a184f69603002474180411a0e21cc404859b0b32101c90c8b011c8112be9b88ac2881f048c7548ee30ca600247418d0710d221d421f85f707fa2b0c26a84e11d8a3b4c25784ad09fe103c74d8007006e233c6a78609228b01948a24d079dc6002474185f70815340e0878410966f014c3f14009a7a600247628b371dca3b8c0918ea915861ea43d085970f5e16647698739279a13ac76e87830a821dc468385211a054f4e0048ec5166e3b940918ea91dc61ea43d0859909ba3b749e8c7830a821dc466953cd80123b142168ac30426081c769819f26e313fc58d8e9a80133b8c59b8ee50bea10040918ea90ca60ff42168ac30426166c1038599243213647208daf04961aac08984d109963b740cf8915163623bc47a8e9b10ea233c403841b001204e259bcb3709ae3b1259bcb3709c63b4a59bc42d1586084c103851f09fe3a6c58d84ef033d2c6e2cd859d24992c06089813895bf073c5c0440f8b3a166c56184ff1d3610cc708824702463aa41fe8b36828713246a18ec48247166c2cc859d1006389c0a18ec5081e36bc09184c70bba11240588d830bc30b54771440f9dc6103c6c1880305aa389a207c59b0b3210140a18ec5243239040898ee308a23a0c2fb84108287103c6c18ee308a23a0c2fb8143251636ba0a1cac30b3a16642078d83089a114405884490baa2ccc7418ee30bee17843d987a10d2e3ae4202842d0332353c2cb859d0286013c5f380eb15bd103e216840f02aa36ba401c5990b3a15ae05b865d0891103e7718039022a04c45808b1b081e3a0c2718135100622ec2278ee501761ecc3d08207041a167476e81ed0ee215ac2258eb916771a5c61e440f807204541ff9229081d2c6e58d8ac296032b0c0e78edd16023b9426f8b1a9603073c76e8039022a2c0258dcb3b1da52c062278b1b1d0510b6580842d1da6138426e84c909be36bc7418ec51dca4be608a8e7180822c6e9cb91d08a0b141c282847108de485a216c51f16022b0c2cd859d1ce2100427584e909a2116c2278daf1dca2c6c7628d831dc63aa49b883ff095e13fc01c80a10ca617d474d8433085610b47088609009e091c3f54e718a3e2b0c3d087af1d0639c47728b1b0e7217ec97c852112ca102c43788e70da24dc62cd8599095a1aac76292191c814be67388ee50f5e147c3d087390b2e2cfc93dc71b1cc539c674193cd16012cde3f1804f0859035e22a8e8281ab035406b87e29637165c2cc8b3715861e843d78ed30e722c6a59dc4ff167533ce97c87789683166c2cc930696773a6c2cd85990b3a10ac21685d500421122599c59b0b3a3b4c27f842b1d352c6e2908b38960b49ec3694b018f521e8458087831dba165c3d087af16021cec7728e630b362ccc58d8b05167d2c6e2cb8599158a081c106855f02b607b40f780c9079e28e418e8b1a9667165c2cc87a10f5e2c0439d8ee51cc6166c59c8b058e362cba580cedd0b2e166458086ed158b2b145828b370aca2cea582c5610ac62d02580ce631dba1ea410987a1040e08343d78b331ce20fcc0f7834d06da)) (q (ReplayFast.packedGroup 6 0x2d049d39301007e0a5c2f982531056201c6a58b05228a345427186a915bd352e08a8d4a9a2b0a5c2f9803f04a620941228b41274e0ffc2a28d148d3f451470280630a8a1ecc10b82130f5e0cb4980836d04ea09dc13c8dd3235217cc34f8adf2616044c01f8253104a20ac4039329274e1acc9d593c985b235ca9d5c8031d1a0ff40578e4ca653133409c818516093936086824b119e0cc43288e4ca617374c762834f25e70b5c7364d15919e194c74e469fa6021ecc3d087af0c4e1b2438c873b06ae0d4c6f58d73015e07949b480fd1d1e1a7c3478cda9a0f17cc1498edd2616094a5c7d1a904ed1fa62cd859d26511c4e08a84b5027212dc36886d302c21c4c3a592f28867166c2ce8d150866344a2d2cc8504a5151e01f81388a8b183c3068547274e4c045c78d07052e3b146f58d730b7a1714973854508a216942778adf275623bc47b8895105a094c00284b70a82116c3f44547971e341c762860f0c1a4c042a38b050e3e16f42e284db09b22b7c2a293a180864a12994ce33086637f25c7c213040e151c09881a10c1a183c5829301030a1ebc31387a10e821c7c59345478c1e1834980932916822e3c99d854700664e9c08a93a0a74f166c2ce8e0b08663a4a2a3c54726520d347624547a74e3b140aa8546a74f1e843d786270e762e3c9cbc5970b3604c457f853c971f1e842cb859b0f5e189c5c79395171e22029b8c29704a522062cb859b11012e3e9948b410c1a2c6c7499371171e4e9c08a860f260216f40bc81391162201c43788f527564e5c56f53ab8b7a17146ab53718332151a994d329171e4dc49d3c03f1a0d4dc69b88d06a7430604306860f0b7a17146b681390a8a201c27188f51aae2b7a9b8c60f0c1a4c0414b85bd04a620ac438932926e216f43d085970b361ebc313853d0e764e5e27184130a894dc65c782130f5e0db4306860f0c1205e457f8b1b1c0a38cc9288279221a341a994c2130f5e0db4307860d260216f430486271a0e0a5c2a3817903324cec01a825310561fe49948e050102013c1568274a677166c2ce8d3b086634aa2a3c4e70c4e151a994c59b0b3a10aa980c59b0b3a393c2198dfea4f70a6471e4d738b3616746b947f3905e1fca8d2c281053234aa683c59b0b3a341a74ac0af057d208675a88211d293b962a088209dc717cc9734ec59d8a36ca76ec5f30526337a769c5990b3a02c42244ec585b6363a75cc59d1d8e3ac47518e930d123aa62348cbc9aeb35a44018d749d3709242f693aa9d333aac2a08ec69d0734145cc4e6385aa36fa724d32924791b3e3b886ce9c831aa43684d059a0a15846854e2b85ce0b3c7154deb85b237aa713c469024537ae1708df09b9713fc7274daf9636374a6c1c60f00a60a3412f4d4f8b36167402a80531d3a10cc70a4d1986be380a683c60f0c1a33866dd84331ba52e3e2cd859d0c1e18346c884331b452c065808b8b970e158466b4b018b323342410c5990b3a11a465c47ed97162c0476d45c38b2e166c2cc8cd119ae33243c98561029e2e1a2d2c59b0b3a183c3068e0708663a322d1c5c70b8639222a3c7a10b2e166c3d79394802715041fe8d51110e1fb48d58821002612da2a2c59b0b3a183c30685019c0610cc73b447182aa14f2237c5970b3616342cc859d197e335c6688cc908e211bc2d285a30a8e15142818501242d2e2e38c87171cbd2cce02a860d0be2165c2ce8c99165f03ac9e54b058b36167470684331d292c0638f8e6895bf166c2ce8e1708663a7a561c59b0b324cea45bc2d91bcd1fa62cd859d0c1e183470784331d3112be2a08dca81af1fa4206400981ae12bc76980091167165c2cd817911031ba429e485990da238c43788bd10b215a42b3821d0ede141242cc229234a14122f0c5970b3633142438cc6895f216474184af10e620b42f08deb008622022f0c5e10011220642c8e830bfe035c004817904261e8410387af069e0d3437482531cc60fcc1b68279121512be42c8e83095e103242cc0d700121ecc3d084e909ae138c2778edd1d8a3b4c6d781831a9e2c6c74d84ff10b2114422b8ea90d2e3ae42a08ce090b3035c26b8ec509c63b4c00484ef1b5e060c6a78b1b1d3613fc2748edd0b36081c1068d8303da073c5bf412380ba184c21141058d522c148e740d79dca1ea43d0859902463a0c06b81051da6116c76e84cb1d8a114475493d11dc5041606b81231d063b943d487a10b2e166c082845b08ae22ca082c7af0f42147c39c80090b2e48e206bc1231d0600243d085970f5e0414769873924723b940918e8301ae041476987af0f421ce444088591d521ea42cb859b089e112c459cedd1d723b8c3c185a10ee233ea42ccb1b1d36002442c8edd09a23b1427f88b308d2115475c48b38b3616749c48ce690b300242a08ec509b217866d781851cc504166c18207041a166426e84cb09ca3b747628daf03da073c0828ea90a822e022a6c5990b3a11a42a08b8a820b200c2f08e2681af048c74180d71d52153406b8ea902463a0c3d087af1da61ce42258d4f1b0600240bc82170b2e166c1038eb9020a03bc554454d9a9e216476e8d83042e081c10684e51b5e07b40e7844b1d7204140778a4281af360c6a781231d06081c10685990a9a035c76e88b3099613947628daf03da150456f48b380123b4c44081830a8236bc26c8ec481af) (ReplayFast.packedGroup 6 0x9e4709441d8be20104209886b0fce10743458ed6833f1a1c0fe85f10082104c439882d033e11bc6f2441d8a8a18bc1498de4833f1a1c14c85f10082104c43587e7033e149427f84251c25067e2cb859b198a166c29386e91991035634381fd0be201042098873105a035409a8d4923da379209ac185030634d206ac13103fa081c109819f05321a1c2f88041082621cc3fd880910d2165c2cd85990b3a2c7c5908b1d1646255c34f86af01aa045476086e90f25035620e83fb026a03543f18223035e10dc2818d49053e4ee2281c58d0a0613fc68b881d0a951abe2cc859b0d72340c263469f8262166c2cc855d0ac213cc09a86b9021e131a343c68703fa166c2cc86af1cfa1ae42638dcf021e17cc01f869f1cfe061472546af8d0e04546e7803f0be60a640fe8e7f09fe166c3748cc927121a7e1498f108d0f07f473f82991d8a136c73e84ff1cfe1e842cd87af0c4e1d04725871f199107f60fe84e31d0e07f4271865185b6373a2d1c2d11ad110961498de083fb10940fe85f10082104c439882d1be211be149825288671f1458541fd83fa0a741498dc683fb17c42a284e71d8a01042098d3310d5073643587e71a49029e0e680a703fa3834212c4e71d8907360fe8e0d014e3b146dd85f30532385c6ff82970e324ec42728e02814f38542128e0b053210cc70187130be2104c43481fd1c1a029c70784df1c2e1aa40e68e0707f6151432988cf048a36ea0e6c29907f615144018dfb1d363852053c433084a04c42ae84f9053210cc70187130be2104c43688e310e62024434889510ea1094705890d1a2616342378e070a8212cc25b85c70d5e10fc21c80a71c2a216409a81cd0a0a1a1c3b7866288df109470584331c061c4c14c85f1082621a4439880908de21b447183fb0a8a200c2268ed31bf6382470a86511d361a2433186b30eea37f41a58e0088df24348e58d668867109470581fd1c1a151427184dd1c2e383c2f786a90866115c6b3844b1c0e385432980128867109470581fd1c1a137470781310532081c10686271c123b9470384511ace07b40e787b30f42165c2ce8b3b170510960fe8e0d0996380c2f887130996380c2cd8599080e48646fe890d0b2e133470b86ab086610420fec29903fa380c237859b0b3a37ac7628d6709b211447058e0709fe32dc23484571c1107f614c851f0a8a1e843d786270be21c4c0fe8ec51b7609142128e0b09aa136c70787390e1a170a212c3fb09fe104c43487e5112a168c46786a90d66385c1a68dfc83fb1c4c2f882991a260fec2a285970b3616342ce841310d221cc43787e5112a202447388ad0fd2383c486869f1c1613fc25a84b313de32dc66284250d5a1d3c06a805b03fa06146ff41fd826a14b438e81af044607f43f788d7118211ac2d6469f8b361664203921909a61a7a486c59b0b3204540898e0b260e37f23f4c713053217c42098873101221a43f281310a8a165c2cd8207041a16642ae87e9198633142128561001a013c02a8b7f026a34ac0f680cb019205e404b47e98aba0a642f881310812147c2cb859b0b3213fc7058407243237f427d811308221ba491c4713808636ea34fcdfd2702385a237c51f02621e842cb859b040e08343d785990c4e1a7c707846f1c0e11446b381ed039e2dfc5c18b810a42157c5c58b890dc21ce234fc2990a3e1e842cd87af0c4e13a439c870d1992134427f8e0a88df0a6468981310b36081c1068e0f08de385c34f84d71ace07b470581cf09fe2dfa237c51f0f421ebc31386c90e2e1ce4237469f88a2381c2cd859908b6383c26b869f1c151c3670b87171c191a7e27f85411985195e01993ae85330a641ff443382f2004494243ff8b36167467042998cae4cec01a85f323da1fa49d3869f15be1aa41ff8657267600d414c85f3086615142c68825105620a44138895100e21c447387e7121a18bc31885010d0a1c5c3868b0509ca1c4c762469f8fd24e9c1ff8657267600d414c85f30a8a1a7c76284ef0a022434439886b0ff61f9c3178aab0642353c03f469f8cae4cec14c869f268a4c023f4c657267600d414c859b0b32101c90c87e918fe2b7c26d84cd1d8a44340c18b0498ff166c2cc840724321fa463f865726760a6471e882911ce4e0458280350d5617cc2cb859b0da2443468ac70b1a0f05e429e4c7f8cae4cec14c859b0b32101c90c87e91c7a20a447386ab0be63b1426786d10e2e2c12280c59b0b3a140234fc11502261a7c9d386c50fd1195e58d8dd30cae3a3c63f80fd279131fe58d86571d1e165c2ce84a90f661e8431386988caf2c6c6e98b1b25e62c6c32b8dd30a8a0d3c762803f1a0d1a7e2cd8599021e045426393a68caf1a7c2ec8adf18fe2c6c32b4c7f8b36166435486ab274e48643f446579ba60914702806315be17bc34f85db0bb2175c2ea854518fe34546f58ec51ae6011c5618ed3274e3a341ff88cf0cae38740578031021e04849d587e89a2b374c56f85ef007e4c0438c82971a1a094a63fc8ef0bde355c980469fa28a374c34f87e9228a31fc70e8ee31cee0b646b984511d1a34547628349059a39b2771d301052e3b8a63fc69f0fd24c0414b85f3228a3814031824d261637ac7628d73008e04840578031080239dc0218c7ea61745144018e8d26020a5c2f9803f04a620ac4388d15082639da68ac69f0fd2)))) (q (q (q (ReplayFast.packedGroup 6 0x4516902938504720272886c6f502be485a82dccc91e6603b477e50398f8a08a429385aea05f07740664f75a05e1a347ba502fa0ea1a3c82e4e6d845a39b223bc47700de10ba7bac68b20b5387600c8e1c9e231bbc3034bed86c62fb41f54eeb8dde105430346e78f3e1eb437386410e753a8611f85cd0b9620e47504ee581e64f2a771c83310fa47d2769c39b016a4baa75bc2271d6d3b4605782fa9d87080c0f1809f05f53ae694885ae8b0316043c14eb78a4e39b2753c20f02053a860858e9b81c21a02746d273240222d2736c7cb261222d2730d24b00fd2f1e02a93ca978b1c648bf48e18b0a1e0a317c5d10b9a1e9c3cf862f11c20b7c16582dd205640247f98601015e1e1415f82f705f22f1c5e282df05963fcc2e682dd015e0afc17b8fe305062f3a5e3c2df07e21a3418f83210cc22f1c8128a9501fa0a9272cc15506b5395637a87269c7b01949214d73863a0c645e14bc7863e0c84330831b14b2487c5e34be9846203240814b4d83720ea2470c62f0ba217348168b4d11c20b1c16e9001015e0afc17c82f7178b0a9402287b50f660d6c1a98121233600c403091c891c318bc8168b4d20360fa43cf83f10f4e1e1416390011bf63fb414188e117852d36300907491d7037c17d48e185ba1e7c18d8d7316991a4646388eb0d2118be2e6879f0c4e0fc45e2868b05be0b2c5f48605203e0b748048ff3015e0a7415f82eb05ee3f8c1538bc324ca0c7431788e1204a03f477d4be9978a0b2c16f868b0c4e17343cf87ad0e760b7481790091fe602bc38c829d057e2fa417b82a6978b1e7c1f886270b9a2f143029037205a0b7480d82c7053a0fa480080af057e0bac17b8fed054e2f0c347832120ba238452780fd1e052f163cf83f10c4e1eb439d902d203641dc163829d07d21c648008bc519660a9c17b831f06123032716c0df0462042a70ec021012d38460ff820b0205238601b87f380a6360c3f9807e8f130194217462f8d1e17342f582dd05963fcc6fd80af1fc60afc307828705d61e2480f862f11b2238441788712366104a3c4c2dd08b611443c44e0f8cfe2442706ce590825382624d868085bb382416f82dd1e79382679582e12059380623b91e69bf717342e58dfa969b0c7c1908b4d07e608f452c83c314751e263d3879f0f1240a4816868b05963fcc057876f057e0bdc7f182871ae62fac5ab8563259a2f7a5a6cbc707862d326ffc231020537f608984189bf70bdc1398021057d36f617b82bc9b03417416f90249ae70324932927f178635b61908a4e9acf17c46b64d658a4a4efa1a1c5e30685355e2f78d568d9f17d43674d4f8abe4e4a699c03f221934ae9d28f74870b088c1c240c38402030a137c26f2071248e183892290b3088c42c46af8ac21aba692c03f04a5345e3078e549a2714e463a4d0387ba4e6a3abc7c50ead2c161518b0491db05c4476439387760e4a120c241267133fe1119304916b1f2c45a481d892e2072630c0e118c1029e0538e1099c307fc1058108999303c40798eea93130c14181898892470c0c4914c99803a007c92e4c7f8be224125a3c5fb08252cee97582ba966717c4021937096131c1c9ad4b058c021cd492f4adf8c2a185c3db43618dea0d82555c0af015646a254dcccd1536122465c49efa2aa45342a0914692bf08d42da495d8f5a1e9c363925c92af082410081ec92231874217490d80d20862476c26906dd238e307825e917716740708218916f089c0c548598ac216aa42ac95d12be17a22e1c5210b85208645d88988cef19dc2f4481d8ade11043f4d3430b7207fc10185590f4e20d23f1c2410fbe16da3b7c0af05811d3e3cf87a70f051ce611b891110aa16649a3471d8fb24882389c22f25c2024c06280bf16111c363d987a1094a1a72357c1af0d0d1a7e11181d48d0f088c0eb45e186ee0dd459f45c38f8a4e3a082c03f0209140e75788031c591066355832e83fb165c2cc8ccd1702159466940d583fa106406a846f9bd635fa06ac0d509d2106423788b71b0111be14c841901aa11bc27f855d0b36081c106850316fe152e27781ec8a0713fc2cb859b0b32330c2b08cc488df106406a84d71bd635ea20cc0d509ae0a6422d846f08a21ecc3d0859b0b3a189c22b869708323adc7618ea71dbe1a2423484ff19c9106628187b30f42189c34b84190b36167475c84ff0a8232dc2f08ea08a07166c2cc850309fe330a281c7b30f42189c34b85970b323b1c75886890b4233fa237c1fd01aa116c76884511d4a135c7608541053210642288ea508ae20820e6c1151b79035606a8ec509b607f43438deb039a3b1221bc8950969109627f8d64839b0a643d786270f421d042f884251afe379476b8e5f00860a5c21b8eb5039a487221bc5450b2e16745998c9901fa3522212c59b0b32109421b871f1cb635bc27f844d08b2330c72985411cc110de2cd8cc909fe35ec2e184591d8510963d987a10b2e166c2ce86270d2e109438f8cc919ae2d1c27f8eb0884b1ecc3d086270d2e166c72d8e651cae13fc3448cc681ab1a1c2f88041082621cc41680d5084a2d0421b81151bc223b414b8e5a886f17c4208442581aa1a1c2f88411021e067c20ec115022638ea0cfc59b0b321ae426340d5814e0354031868703fa0a642f88041082621ac3f3859b0b32067c35c84c7003610740bc93890136) (ReplayFast.packedGroup 6 0x3c3433f8e0e9e1b0b6416d91cb252e2f9c2548f6c9e13010c1294efd8af64a8a154c26f08ee472c3cf92211e120aa416282db153e19fc77e879f24423c2433f82a5252e0bdc5f390b09e0f3c2c17b8f069e131e7c9ae8e1d24fe4da2154c2db05512d2e17b82a485530c8418482a91e122982154c3210612298419082c50cfe0aa43018b4b252e2f9a5a5c2790bd642c417b8b4b21250aa615482f721621a3c85d4f098cfe3bf694b84a89bf700d40218f08913b184c44e47938c020d6a137c79304de37ec9794e0f878a0af26fdc23d274e126c2e685cb02a61a02619c58725852fae11f84a3021109be1378a4d0f252ed60d7933d26c109be23b82c505b61e4c5da828f04f60a445f580c1008a421c2e8826e97d73c2c6fd8f06976b4c245e74b4b9e2e487c89c4a598e3a09b252ac2230ac24ab43574a4d8f3e4e1251dc74b11a91e4e23b8a3b0f2609ec16d919905b237ec7a347939ae619fc489879f07e24a5c902821b04660ebc48983c507a22ed43c982db05b20c845268a5514b21f245a54bd785ae298e16d82d91ec128ee51d847683b3159467f920d03b128ee489879f07e248146b983c5079e086c1e883af186619fc5318a3a976b2f5c52b8beb176a2d5c5f182db1c1312247004a3b92264a5c5f384a914762fac5da8b5717c60b6c700c74d0aca4a6a531c9130f3e0fc46b98c33252e19fc5f384a9259a28ee14782911e191e4e18d8321147518be780806f1c1d11de2e6879f0c5e11dc3c993852442298c79e8e1d1b4f0f141604a638f3e48845314cfd9a122d0c597c52319f9298e9c2935c8f27369c23b85cd0b963bf48e5808901262cbc151905b1c1211dc77e8da7239602240498b2f0546416c251879290fb324418f8cda8f2711dc6d38efd239602240498b2f0546480482d8e012702017413c861305d6097c419887d0c0246543208a630f2647d28fcc58708c5416e9008b2f0c024654320860314c63cf413c85cd0b963a6c11f879320b60bac33f842f2702464e309805d1dc6097a3c9c4fd0a7a465c38d92390f262cfa597cf3d165e0a9a8a2c39707a93a6e2e685cb244a3a6a82dc2bf016e117a818c53d0992147277ecda708ee18bc8e5808901ee03ec77e860105464c142e885cd0f6a1ecc47590058ede31046644efd88ee472c07e8da701263dd498282a704c60bdc77e8ff7991e315c1ba8b249feb0c7c1908a929dfb406c761c2cb1fe136f60de919a9b4f11dc3cf914525e533261cb8356986701149029385047247e4465426f8f4e1ecc3cf87ad04de018c63b4a538f8e4aa223bc62f0b9a172c3cf87ad08ee3324902820114a60a9479e82f71b7a0afc1cb802106da09da55acc33060e2ad2529ccc90f3e4e1494b8d730cfe3bbc531829b14a6295c254905a94a70a6c1908a5514a6121c254937099934bcc1528f3d165f0bdc9824a63a746406a23bc62f075e17343d3879f017611dc94b9205270a07fc11c8233165e0a9415686411992499422c844d0952156433f8a63153d33265f38cc90cfe29841848a9e94c70c841848a65147a289c531914714d12cbe3cf9385252e35cc33f84a9165e180c300879f240a4e146b9867f04064a5c2e68ff505f63b0c3b7804b072e2f9c8088efd20be40c47f28f85200a06041af86ab1b4d3fd63cf93851ae619fc94b85cd1bf649946649291275e0a6c52b8a53090e2952597c79f270a35cc33f929709521e7c9c28f7523cd11de9798279054a0ab48c993050b9611dc30185eb05ee4a447fa8ff700aa2cbc8e551938c0617342e592651992464c3408d4701c24d6a8c9c2790bd6172c33f826505ee10bc9488ff5178e3fda6a3cd47063e0c841848a5ea1e7464c87a868b21e54ebe2f5901b20163be41658ff11bf63f84142921ea50b01ac13a4f3da50a3cf29d5c4a30a794e9e2e685cb24aa3a6e74d8108a553089c9544ff59fea40da7fbcff70596411290ccc35060e2ada8e5d219239540be056902ea74b1dbc1e3809e9e5b3cb481b539b8092025a9aece1d008a40bc70e87b50f660114465935ca727018428e4f2d85c23cb29c0cf2f05c24112900cfed05c23c926b9d20106420c2418d8a4a922735cc4898d6d863e35b29b8d05d05c23cca9adc10b047a4c127fac2cb1fe94c169829347863e0c24601534599b62c9466a852719ba323c66a8b850aca3a327eecfdd063e0c2418d8ba0a6731d9c3695329a6162f3c1818c16a6170c2418d8ba2a5e74c249794cc7998e33542918b24a6130c7c18d8bbaa60b305c1828c8ea60307141d64fdd9fba2f0c1828ba89e0301bc1394ef59dea0a1c78052f3979e0c5c6475215a42a0212664c0f319920bdc94852e1a0da0b2c7fd4f3da0020b2479e52cd86422942768c0e31da1332666480f31d2a4a467818ef785963bda942c2e105963c9a932d05d24960b8417b8e951e652fb63e3822717d9492e82e82cb1ff1208e1f588230e4d487e02993caa4330c8418f8a869da7082c76982faa403480452b830314cd48061838319175147b651a830715dd144e036851308612a7e54f8307182d479e5e78319153d472e54f831d191d46ce6568305185945563e58b0a9a8f351c548830514cd3f7618b8303181535ce6b9891314ad1fce01987f29f9b3f747e651478a4e10ca2c0c7a70f3e1602750c49d1d413f76347868d1fb93f367e7868b1f99)) (q (ReplayFast.packedGroup 6 0x161c083810919c2051c0f6804701b54c9e107810895eb12940834a3b84524efc57a932682c7058c51d53278a4e1f1499354018dee49729ffc4bb0a314ff63cf83c5075607fc1f943ab8cde1e9c1d483ab04a20cec15f802d24b94fee13b82a4a7f314d43748ad0a7ef08c407080c9093604229fac24d04a20daa9f9c3ad27e3196474a47858f4e1e7c1e98784a7df185432253ed8dd21cf233bc67b0ced4fae19d83a8a7d31eb49ed53e78b064aaa9f2c79f25a14d36131934d06d5483e8d0920ea71f23f40b186c9271d4f6e13193daa7c71e9c3d684bb0dbe1b1a9efc6b90e794f7625f86c6a7b70cdc1b545098f3e1eb42845265880e100c28a437182be49941b887f38fe639529a6c337066648ec01692ea8d8b094420386c50bd131ce1f89205235e08041018c730a3a101c25d85e8a67f1d340d6921691f34cfc13188f898e710bc010826518e54c9e1b88c7d264e3952961c3d107e11bde19b836c8db3011404d45098db21cea0b1c6f702c61e9c3d688a310861422925c6d90e791e3e127824d11d51ca60b9851a8a1314249a684ab065a1b1a392c7290f1e1c92858d36b060a4f6a343d0b12495172e9e48307181109be961826f0cea4f742e5826f0cea1a1c9ef8305258609bc9f0c67527b54f7e2e5826f0cea4f7c343c2370d0d4f7e961826f0cea4dae9ed8307150d1a1e2e684a50d0e4dac85840e981d208629eec48526ee3c129edcc03063a2982961d2c30b951a1e2e684a526d6492a2d4c6870b514f6605982bea5c3129434d47498e924b829ebc8131e0d20663a581af0ef620640ea53d382c21bcc6e44e6d877e39b29e6d3cd06064f4a9e6cc09062e2e9a2e5c5cb279a09bc9bb826f27ab19d47824907877e0e0c4835323a6462eda858c2c505b642c275bc3831d6d4f4e1828bc09e0b2e8c18b830318052e8e5d1830517751d2616282db216d0966149827b1e09015e3a4825900ad4f46265851c8b9729342e553cd8b961294137510d835a44329cdc1ad02be470a142c29f050a0a447f54f0b858a3c2a8ccc2bd1e7b466479e45cb84de19d42e5939b150e0c1453053c9951e0c1453253bd944e0c14516539b8b9609bc33a831d060e300a9add3bd0e45172e137935b0c7e19d42e5879f0f5a0fc490282ad054e0804031827706da0d2c9cd53bf8a4e4ec63e285aea7374e6c3034d2f9a5e4ebe9d783170606297a9d7cd2f14960c145274d2f863234ba9adc26f0cea4d6c9ae53a7866647529aeca61060629429adc26f0cea0c1c9a3c31917454cf61e79310a59b08743dd85650a4e1dfe991877ea5871e7c910520da41a2f8a95bced125d5382653b8c5d18d230fc7048b6ea567057c40688fd031a0a7c72a47f38fe63ae2906c319155d3d2e90685aa8d0f483434342c985923ca41628f4a85930b641648ff0a55b2abc1838c2ca553291c1838b66a5470c6c966529b86120c84534529186120c8452d527f86120c84530526582be1f0c63e93910d1e203c4808e54a4030c8454e51eb86422a8285ec56f0b65319e1c1837518cd42ee8f5818ca15f15941e08e8ca12715ec2d9500584c60a9a7aec3331d653d1e0af83609e2f0cb41b04f0784460edc95948b58f964adc45a48458f8a0dc2285c6f30a1511de5928cdb18ae33545c28363077a210442e88b486e308a4154c3630a4e2112137c5d30f3e0aa49c285d304de0aa423b809306e23b265928ea1863e2c326fdcdfb06120c7c5724dfb962e0c14577447786e2174c23b82c505b609bc6fd867f055a0a94300825504ca0bdc85e8f07122242945ac8055215d377e7308d3686e31e7c2e982a9270a0dc423b82d9058a0b6c1378dfb1bbe0a9c17b8263214a323c1ba8c569bbf172c33f879f270a3a843c482eb04f217ac30182a31bbe1e7c9c28ea1054623ac300808901be174c2e885cd0f6a1ecc07d8ed10ede31048cd81bd043204941ab4ea1855a0a9432082f704c6429462b8c8f06ee336a6fdc79f0ba63a8415446e7823a05da340c0c72345144e1cf821886e3174c13786e70f3e174c1549385063e0c2423b82d9058a0b6c137851306e20a9c76482f704c64f3c85243718f3e4e14340851f0c0637ec1518371279e3d7407e80fb23723232340c5271921144e18f83090ba611dc16c82c505b60b5c154826f0a261a0415682a71d920bdc8cc90bb01fa1a3c8584ec98f3e3a869c293048d0318043018dfb05460dc434088eb01be02243cf938518863b242e885cd0f6a1ecc7ae90cf01f6401274dc6f506fa1c9a340c79f270a17342e58681181230345f880e1093a08fc1be81091d2a42921b8c08f01121e7c9c282790ba617442f585cb0f5a0dbc78691a308620dc47688ddf9e8e3da478b8dde86e317342e5868106e230226fdc79f270a03ac13c85eb054a095474d867f04ca0bdc78389111bf642bc84982529d3717342e586811d423022289c79f270a0b1416d866504521a442898627055a0a9c98282f7233203f48584691863e121c9a3867f190d144e3e486910b5d0dc611f808f0ba617442e587b50f661e7c3d680e1093a46e474d85132336468c1b891f382520862289c0e1015a02c445d851308f9471e25c853ca273133c28e509380aa47ca82dc18d238e1c8a78bc04300763d925ebc0f303190aa623b82a917ad377e44e8ddf04a53c360ba836e97af2f5c8cc91cb0b9a) (ReplayFast.packedGroup 6 0x9bc9fe86730a4e1f1418383dd0f3e199416486b11292252c5538a8514f6497406c81ad02be48144db91c303fe31c455646b18a4e1f14114858f07ba15942d588c51182210c47e8851072a24b44988a6d14fa1bd47a380d911a61c8c35886cd00ad28ee183879f156e15942d583f111820f14428839515010aa60e282a8936f15840d791c2928f15d43b249098aca1f1421982e126c11f0e2038765142d086e3cf92c304351a463488f7a8ed3101c202855313511a461658f8c84371e7c9c2821a88ef49744ae93e3095612fc0c793331849086e0da816304de1e7c3d6847706fa4814100823304362d74954896b12d2500210dc79f07e20ebc902820103fe086c13786910ed22fcc52d8bf70f8a149c05e93fd070a06b45f747698cde0ebc3da87a70f661e7c3d693f506da0dbc31186c50dee497420289290ab602f44d4914713591a461d78c2d186a299c3e28527017a0f141c281ad17fd11de0da81630f3e1da43e184770d224cf45b246918ce64cf451e8b5d0d22251c5b147c38ed209bc3cf8665043a1f0c33993fd121229946188c1d17e62ff43dd874d0b2a034c1ed910c921308742c787c50a4e24241f883af136e29ac52d8a5d0aca1d341ed86f524ce16aa4dbc5270f8a087405e89b7035a0e145fb894718450e162b28f4b070926de5f78bfb128f122451d49098a4e1f1410e8909149629ac9598a5a92130c645d58ba5173a2e7c2b280d307b64e6a3e1c21d185a30d46b98a6717ea1f14293856502be16ac4628a3b101a2f5a3b4c79f0ed211dc164d33d05911da60e48769059309bc3cf87ad27fa0dc490293f504021bdc64c925d005a03341644769843a1e7c6168c3514ce1f142938565017a16ac1f883c511864f5c5ff4691947a0c645a44477a48a2d9a1b8c659057906d63418163260a1e7c9c2927e82c719d40da837102c611dc58b8b3d063a4f9451a447782c60dc4750436180420394975416382c64f941b0416382c606d433a8cd482c7058c1b092ed063e0dc40da8c8c82c70c7c1b881b50f3e058c1b093e719190d861b886752395058e18f831b06e206d4137879f02c61e3c968867f0f4e1eb46578b7913be2f0464b8cb10f860f0c91d85950cc21b7c9ed8c4906fa057c1b0874d0e9631b45b78ca886c31bd41ed87a70cca1eb446988d51212210c3be83610ac60cb49ee8ca882c709bc33a8321063e0dc40da867f0f4e19943d68ff51226251ca0a8a89151e2a5452087c32476165433083c30dbe4f6c53783db0dea0df40af857b08ee0f5419d86c727c612fc5458a8d0a4a058a23bd131225a1bd41ed87a70cca1eb42b18769151a235425f88431e2e1b1a1b8c15308ee06d433a8371252e2cf223bc675036a11dc34892971a111a460a9832108ee06d494b8ab088ef1e7c922929708ee06d43cf8153258619d433f879f0cca48345c98ced1a162abc47c821d0b2a1eec0698c6307e20f6c37a815f078a4cfc640467d85b60b64791447782a60dc60da929724010aa62ba9202836b06d433a8b25055206d475042a982a60aa219ec48716390aa633a81b5164a06d41908a2e836b19d40da8cdb036a0c7c648815323d606d6137867d06e226dc3488a7304f231cc154867518961e3c293867f18ae323c4fd815f24760cf40398a53077e0ef466e81b518790cf664780df0b3e042c0838be903fe031c0608c3d08ee0cf41de8255268a3acc97542a98cea0bac1544c4b86fa0e0c62542a981d6315c1be82a88d2326dc1b8867d04de19d45398c7d06fa0e0c3488c4a98fb29cc13c848506e219f4075867505d631cc154c2a918ad31ce539826f0d2219f2539c9b70cea4bca1b8c26f0cfa26dc984831f06e20df462186918f1e037c3d6934c86e326dc348831f063619f407582eb14e60dc46214a7384de19f43c789b714e64fa49844a73863e275491d49b782a619f633a91cb0cfe19d42cf84a917ce149c3e2822904de4fbc33c867d0f3e1eb44db8c7d11f231cc90283f10a7a08cc1d783c507a243bc1be8a7314ed31f633a91e7136f19fc33a859f09522f9c293822904de4fbc33c867d0f3e1eb419092a311f231cc90283f10a7a08cc1d783c507a243bc1be89b68fe71fcc16f82c721491fce85082cb219d0cf62f285e3067a0cec9aa8030855308a49df88c511fa149c3e2815f05521fcc63e4c718aba480a634c2cb1fe531769d1939e987f0b6c1628f9c969b0f2c5a6437184524efc46288fd0a4e1f241b841b587a606d25a6c33b169930e63d387ad188e30e45b7c4bf06761b1a539cc5d16de382461f8c6928160b2c6384a3f86fa28ea4dbca73147e29b453d84870cc238024aac95506fa26daa0ad415128a0c744f05415863e0c8449a4947a82a278c18e8946a82b0c7c1908936a123415c13d9090a82718543244efd84763bf2a08c1550345503e0a0819ca81b0934152540b845612242d748e19d1a15743c143a7879a06ae33787a706760e9a02bc6f502be0f743dd821d10821fbc469836306c206ac02b41f182be1bd49ad41b58192162c0f881b7036a466c708454b8b1208c425280c911c21194670854aa8131bb447042738db649720b8c36d06d605c413954078dee0804107816d0757042c08480c123350e9e1d583a703820afa36dc6db11c31e9c3cf88e0a80b12940a35403841e042a959c565256623142d541478192))) (q (q (ReplayFast.packedGroup 6 0x466a3a7c7c707d5152e67e854b10a62cf22a5c5270a4a33e219bc74f0a960cdc40b88538a422cc22a5c74f0a962cbc429474f8e9e0cdc40b852116220c4c57543378a4e149419b474f8a96214c291874e926f038423e48238f8e208a038c0dd00e124c657e8377162d24b66339298924f17dc5e34909897a1462470c22d044608a455f48a391da31da009c6130025218e584879890c3180c9f7485b8c3a10aa42bc2011d4d214e5a18b1906262bc240bcb3d162a0c4c5764799a58a4e2a1a1c8ed06851ca693287288f0b0804a014769962a08745bc474f98520c4c6524337866e309a37bc9fd13ee14844f846db8a423042366c5211911076611181d88d6317dc9e546718f4e1eb42f186c7098600c22a5cd09195e0c4c617433799f20c4c6504163815a02ac10c4057866e058c02b879f0a9619d491089128b974a8c8f3406980d210ba2a5c16300ae0cdc3cf92211a5d12fe366830726b90eae7858f02874f196415f433782c60cdc3cf938525e50cde0b1879f270a4f52177c4a5250d086e05a821882c7015c0b1879f2442086c8e542c986ee39b2154d1a1281e00c210dc26f02c6015c04993ef0559058e02b81630f3e48849f0879f24420e9a0b1c057046e024c0b1816902aa06720b1c6710cea1294049928701ba4fea02bc21b00ae058c139cae7060a2c3210dc79f270a0b220dac1ff2641015e02b879f05924e140b1930483570ccc759820906d905c689c853c80af015c0da830505921e7c9c28c9080af502416484a502e20b240da830500ae1ac45bb815b019208c467081ec82e306d418280570d62161c5bb405785921e7c968826f02c606d4182821b035619cc16487ad094a015c64b89dd13be4f3492e8273196207240b8837105de31b20b8c5950f7608741ee866505520cec65493e3035e1d2c9e98ca080af0b241378163036a0c140d58673066e015c4f489e7193a497406c85270f8a07241ee817106e231bc177c3d5056242820b8c2a9067632ac9f189b702c2329a02bc5270f8a163c10e830504de1e9c36e85650b56231446088c311e624241d5817100ae49720b8c24f04a2276498089c280af1e9c1d581710d4623f442186650dea39547a38363271e1c8c2f7824b065a0bbc02b93e313ad0cde29387c5043a19cc0da830507ba09bc3d6837d0a96172c4f48c9d189e497406c83370dee1b7c0ae895d136e12fc65545cb860a1f14137816303560b243d386dd0aca16ac46188f3121205c41d5c407080a276c1c9c5750aa505c63d6854b094a19c492e86df18720e4c19b8201041e05b41d581708a974fd44da43938f5a1b7c37b8c38835719bc33883af076e0f0c4f489e718de06ac2f4427393be27741be9407189106d61398163036a305a139c2c9149a058c60c83930592058c13782730a961b6c4b4896b24b909ce1c982c9094a1a6c31392ed02c6305410e87a70f3e1f14293827307060ef41f58e8d10c2157447e87830d921c92139c26f133e2684139439382c60e4c60c447784024c9a1c9c2c90f3e4b440b184770726306a23bc16318290e4e1c982c902c609bc3d385270b960e0c1df8e8d0aba157c3b489a324ba1e9c746855f0aba1da42f2847716c1172e4cf89a116be11de118940487270b240b1879f0b964b4410e8c0918621f1c483886110c62174451885b04de21444d589ad24ba19cc60e85950cca11dc5fe8c3b07261bcc19693e3184d11de4d589ad24ba1b7c19d82a908ee158c61545cb82c6306c29387c5043a072413783c30aca16ac46188cd102623cc4328909120e301c4cf89a124ba0aa42ba83d506e22fe48538f0705aa2eda164c1630f3e0b242c092c30b960b241838309146a058c2c08a39267a288c3a7929714651d3e16485cb060e28dc3dd8309146a09bc0b185810dba4ff451546dd8aca0e5436e885705c2205c78345cb82c60b242c085cb252e2bb22e5c26f144e0c8457785810f3e4b0c57985cb267a2aea2e5c67315d2122405e856519fe230c4098f0727fa2b8a2c0d3bd060e0c7457242c982c642c494b816321621ac42c08307036a2ad4164933d14910b26164816321621ac42c08307157206d455a8307156219cc3a985ca8dbb0f0c1ca919d176d172e1378307156233fc4608851072a4ff4541458182c606d416490b10d622ad4534929702c609bc61b8c2f0b024cf45b445818ce6308424480bd0aca33fc46193fd10263c1c60043a7860e0c1454342c982c609bc1648d470ce648d43cc8853063a30144cf89a124ba16042e587c50a4e502c46188130dba0e9c5fc87850e9e2d7c2ae80bd1e0d16064cf89a10b01214e3cc8163059248d46a3826f0f4e1e7c4948a5f124e49741c188532792149c36e83a714ba0ec44704853924e24a42c0479982c60b243cc4581a4ba1b742c0479984de0c1418389351a8e24dc13946b1a52e1ac2366d34714c11ac610d82c98f3e4b0a10dc21b02c61e7c16486b1270a19cc18383dd04de1e7c33287ad1566250c4a08aa50f7649742ca924527fa29149028a7f04020e543a686f710a629d437a87988d630b240da81630f3e4e1495642c984360c1c3cf82c9270a1e7c9228a428593086c0da81630f3e4e1429387c504520c1c137879f14764ff4164837d240a08043588a7b14da15948dd83948d631eb437b836d27ea4974196894b12660e4c2b291ba8593) (ReplayFast.packedGroup 6 0x14ac40a48bd90d203ac43a84390bd600dc6008bf316b20b446cb8bef117a02c40578e1e97e701e49744bef89aa35e245ec1e7266922ae2f589051aa6349c021921c8acf21bc45e88ab1aa6159c6a648ab8bd622aa5f2cdef01e62fba455c0f311552e762b48c070bd616542c98bf3009e0194205886910de1f9444a88bd08422f942b38e911d2e13545ce4bf38bd62fcc434840a97e722545f28c07180a17ac5ce8047012e05e40cc840b10de22f445685930b1e14ac2b38ecf09aa3afa5cecc070b2a163c5ce8d8d23a221ac4478bf2980f2e746f74c0581d617ac4554c0188264a7c5f2c5910b261aa425848ab8b2a163c24886b70815159e2c8858f0acd1dd605880308acf1dc42b3456997ca3a2473387751b6a16542c9858f0ad23b6477381850a5622ac4488bf38d1a123a21cc5950b22194c21c489380fe1fec44948b9915a14aa443c86b111e3012410c2971a4915a62c8858f1042132c26e85691b0d208677385950b2211442658ead1d96194c21c91a7110d17e62fc8d248ad33b8476581cf110e20842b448878b22164c08a84b28eeb3b9c5f28e8917e63ab42ca85910ca610e444391ab180222e42c784eb09b23b847658567095e1dd472283491ce93016347848e980316542c888750872194c7734bfd8b1e165465d4bfb8402145a5fcc7db0b652fde30c92ef00ca192c04d86fd24612fce5f28e891dce11446c382e71be92fbe2ca858f1b821adc2484be59bea2e762ca858f1b822e74435888f064212425cec5950b1e2e725edc6b3065d10fe329843e97b3183c02988691ae220bc9b248b5845a22d25ebc3e30dfe1eda5d5c06f17552dce5b985b497a308ec2da4bc38dfa1cea5dbd18704ed2eae312842e8e0b1c1428d4ba9873a4d8a5cfc67523822e7c17e4ba58baa173432546c18042038c13a91c08d7b1b0435e87b697431c043db86c10a392e7e07182c0973b370435b848e9727490c30c806900de4702436c61b04e91ade448886c8d6b1adc35a87b682af087c1e180bd03ad05160a2815724f12d763ea8742949f14e45a84a4b9cbe397410c46fb8df61be42f449e98fb24912285c1610a4a142a042c6fd0a35020e04280010105216e42d8ba914ae0c445e1458396ba08d42c1814d03da486c0db81f312ae0f3c5258beb13d2293c0488912949f2dbc527891296f32b7c3224a4f81164c5c2ed85d30c8a46ba525c2350b062d7410592c090b7216c19483131495216e5d08315149d14ee99583010cfe216a0dbc7d70a7616da0a5c14b027e0f9493c8219036e4bda5bacbe1006249e4031830096e309ec147908496df1014200846296d30c244d24b658bc617945d9803096c71014200845c96bb486c06492f123952d36032809896931e9c3cd869c966304c49354b2f8c7218fc3aa40d581aa002258cc7d7237104f62ff81151e3504de09e8005026d2c4630c864895fb015434585ed053e377a57dd37b040647023e4c7c90f7e32d2578c033082504162fe8104951317fc5444aeb8e024ffa574c7d325852b961be8f46958f1d7c5a64abf8e0e3c3255ec6251e0114162ca8504888b4d44222462f80ca4e4a30fc61f0c5d2ae6846827d20652ace3e285aa8b7308fc2dc4ab185060a7484b4aad81fa1a6a554c01b0046026a536c2e914d92a3e30a86030c910ba654782e905a60b947934a8f951e3cac1688f4c951f0b9c5474aa780ca2442552cbe517b2149456d4a8d990a1b52545c5fb00822a2a167ca8d059d2a562918ca295272b742918bda85c70b8c7a84a8f85aa0ba47f94a8d94fe3fec16a8f36859f42dc7b882cf20d90cf619e8b24815302a49d44a8ba55e104a3f5c05d0fd50a168d0926284b30a1412c8ef4951317dc2f8907493c717cc2fc85ff228526be3f28e26934300dc8fb498b8d521b4a2d4c30517490c9611185a8861f262c19289e3061e2682192c325061626ba4c5c997130a0c4c4c54a8597a22f342908bca95072f445e6852715a929fe1688f4e94fb0bdc1d34a7b9f12060480a4a79920a00dc90a494184a2250253ac04123ed29ce2fc8252834f17dc0d34a6f9e2a44bc8169113006e31fc9718c1e8ed34dc416d8f6d05b24dc2375c6eb0c0d0ec61d88b77076e31aa110c2210ed126d611189b4949b336c1bb8c5687630ef41d88b7493574f4429e48e1935629323b4c8e10ed129b67b090a9059e40b24d5c383137d25461bb838315f917862f089ab07062bea1c8c95107211a7e0d785610d3d29a66468a69191d255623489ec92a325441c1895494d3121c6434a618a4e3232340c0c10d010886470822704422b1a52fc4bd0a7929365b88375159528e667f91cd25fd26ae2f08c6492cb147c51c4391935625920fcc1f907212926104820f01724682522c489190d290602e826094771eec29391e494731ca43cc4a2b8f4e1e7c9814241892e0902514c8f30eed25064a0803094470ab4153808b04ed090e0f1824293d3053492748238dea0ddc41149e582620d6a4efc045012d276e4ed8a2907060df453749db952628dc1ba8a7893b3269418889d493af05e455447578d1e1d5a4dfcabf06ee2af24dac1ad0b5125464aa837712a126ae4f28375137d267e252845e867b0cf459149698aca4c8a4a4cd4f191525063da87b3024a47ca0e0c1c11b79127611f80e1093a0422429cf751e363f3240bc2510252)) (q (ReplayFast.packedGroup 6 0x121e2438bc898f74934299823702d631d2639c4a518da1a6a638c533246131b66328b1b00ca100c13686191c7a318c977864b01c2301c24f85d30c021a743d18c6d0db203ec25d91ad023a04a41ab4c6d81c2042411b9383263e3cf2632cc650202481c6368fdc98df188437e92ee98db12946324a9198da09ec5484c6d9e8a0a4c7924c6598ca319e1fa8fdc98cb1f5434e8c638ce62a9a58cc23f163111162ba8444988f311c7ee4c5f8a4e057c1be9390989f0114014802b185d03a60b180e8989704a40184c479226015c60845138f3a48121b3c3670a2530f698b82310432042405f91a2962f0c5c18f8be2952b2c5c54a8cac856f0adc33c92bc987315ec2794c2f80ca100c01884bb185d2a2616d82dc92131bf448449e38f5a1e7c3a045ed93c62a2481b85ed20692f165e2917c986f2aac9b44c31847e0422613c22f02960682552d3991549302e605828705263fb2605d07504f6427a5b8cb71053a309a5b8cc0b16e23faa605c283184d2a461438f3a864f0c9c605830d06162a42605ca670646302a617c0ab106930a63558330984f2dc47f0828720312dc61498b70984b41bc813834f1f11308e18d92e898430a3c9744c1f84724e1c5ad4c1d8a4a058485d850a9823037c1804c0781c219cc24f8834980b030423b4c0184564ec25fec7cf25112f4629b8bd097e705a49424befa51a04da5f2c3af05ae0b725edce4918fd2ed63b183ac973b061c9dc4b8d80a60a2497a4b7d8202066c70e4b73808e018c15192a1013649d43254b4384c60c02596c6ff25952cae0af93c315c9075e0d683bb03ad2c4e2b18bb495f31f6493e49f39daa27cc711925b1afa0b9c6f149f385a2378a4afc59b2629251e2eb85cf0c9522f611880c923fd12e625c894689831f6c250869c894f1f6c253869c837f06fc260855491570e641a34891925a2d0a40fc3db02be207a443c7d907e121e63ee83f0903b1d7c9f5421b857602cc10d47eb82362f6a3f4c11b1b391f7e321869a8f2f18ec32085e88dcf1b9c10c47958bb6174c32246478baa17343234791a22a447c23491188eff17542e686448eeb468456682188e9f190c74046ef87c605b48f986e58dfe0db236bc33506d109762ee8d4084b70974412800d105e096a35dc7d50d391ae639a92b48cf72ab44ef45eb8e3a48143ee826c8b77085c2cb82070b3a04245f3456d8ada379a2d2c2470fd503be2cd859d01dd15c623484ff196d15be2fe85a5131515b616d8ede8aaf1efc3bf451b8d5212da248c7dd0d31110e55e80e717550e4e2b2822315c107de100920480f31b9436b85e880eb01e403a40ef8c3210aa03ac0ef0b2a164465c8485072607dc22181ff0476124428d84b900e912462b78392888712141c9856f0b6907de24280ef0b2a0e4c2b88b7c80eb12141c985570b7603bc03a86c90f2a16540fb87910b2632546748b2b078215b42d984910fb60e0c2218ce48ae315cc4af45578fa215c42d9451b8aae1e6c2d941c3838621e225dc0450ee90e4e5fe80ef890a0e4c07785752685110e3468cf30e9d03be2c8858f01de3332214c6010c8903be2c88593198614bc03a86ef090a0e4c2c889f30f3a4994077879f0af62dcc2da8443040610a42f44479847e16d2220c44107060ddc57c444196260df462340ef872611e43e887d700ea03bc36486bb08821f7c28f852f0f3a1e5c2c881f70f22164c67b8c9f19ea17ac6ea85930b22327c33d84ba81df110428d80ee8cf70ddc9698c5e8bd716442c983af07820ed45c6918b18f5146e1c9847900ea1ae43ce84850a3511e62f5844180ea1ae41c9879f0f361214220847b08f220d21c9c67b0aea0e4a33dc67b0bd51c0637785e88727163c1c9867b0e010e4e3f48485088212e41c947e98fd219ee2bd84850cf614bc2d9467b903a03ba25dc5910b26327c1c18b2c8903186497744298cf610a42404075890a01e403a84bb217a121403c80750976221c3ce856d26ce08042da48878b2a164c65b84bb103a01d243cc1bf006112ee2ca858f197601d425d84b90fd112ee03a8441090a01d42ba839288f3082c23c855a80eb17ac2c98591198612ec03c848500ea146e28c8201110d12ee03c84850f3a424a03ac5eb00f201d424288910af616cc2da879d0f3e080420385950b22164c6618cb913e612ec28d8835085221e2448c079090a080c443c57b0b6921e622185e88fd3164c2c78cc48ec311ec23e87a726610e4e2a985550f4e4d020e2c1c525b101e603c85910b1e333403c85950b1e32ec24288790ec20e4c41a847b041614342ba8554872721e43b087a709720e4a3b0c5930b1e331403cc57b0a5e03bc43c84850fd214bc03c475d8eba1d842f448798b26165443c8441196e21e4220852f17f921e6077852f0bd5205607084808e03164466645eb8b22163c66645698c2e1c042f445678f9e1a72248c5950b26163c6738ce30fae16ca21cc89110f107ee45488f080eb105403a8e8505b6373203ac0750bd616542c78887081503be2c88593198501e62ca8593196d01d62b48b9d115621a42b3887500ea354c69384391a7a114c1738d1c80eb21ac447886910ea16542c78be50872124424780ef00ea35842298dd680eb01e403a92e880f321cc172855d10de22b440485eb0f2e07ec0fb87910b26163c45e93b725d2198403c8a8b026e) (q (ReplayFast.packedGroup 6 0x26a1b5c401051e40ca08fc11f06d6206c46fd277062e075a40dc36b0d5610042038ab90bf6206c1af827d20c21fac41f88f70da1206e1478fe686d7047c35586c9065a266439f835706d6206c2fd88df1fce343478448df8f2217442ec8b7290371e442e884010bb232121b5c32d04aa0d7c4c381e58dfe0daa08fc11f0f221004201840704f20794899913b227e0a8c846835f06a732643f541e584f2047c35587910bf6079436888ef11ee043441687eb06be3c247f382a320d5079613c87910806101c8a6906122e2010c1518253212a20941af882f1481047e35586c9065a0d4c0f286c90c4e1cfc355840113320a5c55890330bce355c1ae811e83cb1b2492c840304f2079446f8d57208223dc4168b3283cb1e44016840120660b647b1881b03ca4da246fce1311be355a64cc83b1112290264ac15509ed25560dc83a4926f17442ec864a903710042029135080644cc3c880fd226e24dc4aa40a5814a206a645c3db07ae0e1a642cb73211932061f9839098fb0174309826106be0d348614c7b880205542794bc78f7e26da45ec9d912751e463c8840120660b6c8a047918f22075c4d289d5060e0c2449d937d13f51e465e38403080a0c7418f8305127627ec4d28c07094a037c4f68791117a0ef44b94bc798da09e42018c7b18fa17fc16c831d1dda2f1c7b34c7d88063bfc8208f3700aa03b4358906c98f731ec60b83af01760c7418f893b13f603245ca897322aa27da63dc38f005a177c160874898e71efc1c24c6d862e2642632c307063a313a631c323061a313e0eb89a48e9f1bfc3a74c4b880a101c3cd87d30aa6285a623c7a50f361cf2520c613148130be44e8da11b81307e4e08df3142124fe2ae85650abe24fa3c5c6ed0f1511ee24c8403080a11ea5abc49b126d129e33a84a6843f087c1cb83ee942728ec509898283af075c0a989d483af27540eb8b57267a25ca5abc93b271a0c844bf46afa71a25b2289d38d13a9075e4ea8b571816075a10fc23902d2144c1b641d7a52e24ec37289f713da087c50083c3017a15742448cff1186204c0eb86af182f101420389c5038a27d2605cae913a924fe49081bb127d2d5e4ea938d16ad2f8e200840717bf056c2794b6f879e0fba509ca1314392d5e5b7802d003e03325a6c401080e1ba42784b118802101455ec48508b92a464b68df312ed284e2b08a168eb31014203875893974dec10192a69033284c4e583bb103128ee51d85630aca284a51dc97b0abe25e2488c16b0a2d211e37e92648f1b056c27c477586660d4a380c6ed09e115ce2b981ba836f08ec0db46e58cfe100c20280e7090519ce06481f28c9f100c202867309051886310878d20e1188616682e5217111ee339847a8ba7486c4b941bb83764d4224fc31d060a24a2232c6ff06da080490343a184660f3c0f74341845228ec4238ae480cb33241ad40198032127c1a0806507421194936820326f6110e528831d17750e861a0849f233e2eac24e8499274e4d2a00cc34118c6110c5d585d3093e0f9458d919f0c4200643db869526964e9c24e4019a33e188463183a10cb600622e9c3410ba6110e24f834100ca4d3c9368e3d0132011454882e11815006663183a1093a2f8400c43a1a3be110c8d440198886467c0ba801905820e841b645d39756126434d449da6564d3c9264341868209b430c92ef093e38f49a792a118de039c9528b110ba600642e693a705810066032840300324e0c24e8b4c8683127c1a0809d01be14ec0328465233e2eac9d3849b26950d0624f806508060d049a780e7254a0934995919f0c421274489849f06824d3c995919f0c4214cc60f4341893e0d04032842f175624442ea846505fa038c06f864f1b4e2d6a327cd6d179d187e2c284f8893b0f9411b808d235a02d462592d288cb4d3c488830086832dc4995919f02ea18841a085191756193c04e80650db2026c024849f254a187c3128443074620d423284d30c0e2bac92b43a389362eaa1a0cb71265614c41a0435986661b921a0cb7126562eac327809d00ca1b6424e809b0092011c9c1919f0c42127c952861f0c4a110c12683e51636100c3ba82b5157a0e8c0ff835906820e842f487b70dd61f821acc2b507ca3acc3f087b717521d7c3808358874705d41f2821906ce0e6c1d183590f6e1bb43f04abd9756126c92a477596e22eac24f877526951ade35b84928eeb2dc45d5864f09360272327cb71265614cc5b8932b233e05d4310849f17564a9430f84431636019420185190c9e0264489804723c5193e1f28237011a086409380b516e917ae04e8d2f047217aa24fc49f0c3b02746b98bd51a5d127e032861d27061b646368c65157a193c623869b093e2d5a327cc650eea015c63684910c9d298e53182dc8c43188438392ee96af10bc2ea898f857e3cf2429c4a525f51dd66368abd16e1187630e831b18e6305c181861c8c9f4c2c5e7461d98f6126c63d80e118e6023411b8c6d18ca2af458d8065080604244c784310bb618746178835189e059408785db046e038408480bb011a05e462383df0e7204743ba845108a617b43278a85270a1ee438883af10a62d5a4c7cc7318ca2af44c7879d270a311a5abcb5717c62c2c5ef498f82d608dc63d80e10212023458d8065080631f41ef816318e2049c4c7803098fb31cc6328abd188d) (ReplayFast.packedGroup 6 0x25344c081c526a2154c114896f0352082410587a50e8a1e9c1ec84830a3a25d44bb81610de604cc4b581d7120e0e0c6e841338cda3722001c02d0bbe0b4c0eb89d5057e18842008405080e0e4c3a2874d0e961d1c2a989c9142a25e44b083c5259a04cc888911b224a000c25b42d3827a1014203822d077e49cc57088c3119a1d143a588f310ca154c1698960823f1b2409e855d09be047c1c5822d077e0b342ab834b05b6401a1c5c02d0bbe0d4e0eb82bf027a1d220f9c11b0d92161c0f942cd845a0efc81382db0aad07ce0988401080a06ec166855f142a25840f983bf157a3ada0f9c1bb0abe075c4ea89a9079e07cc0648307127d0b3609887bf027a0b3493985ab13aa08ac11483cf0ce6247a166c1bb0f7e230c46688f310ca0b3411482d313aa0f3c1d081b9126e1984492877b07724c444e642d3877e241c1c58a14859b06ec4b0874b0ef60ee41df895313aa07c60dc83a082370b3408d815b05a606ec3df86c9005a177c1a9855f142a258411481f10706075c4ea89a9079e0e840dc89c905620afc7cb41f1827a100c2038d6503e20e265058df313790d4e01685df1f760f2c1608f8b058a3e6a169c1bb0f7e1b2409e802d0bbe0ee41df81d713aa0afc1d081b91392254c3a5855f04523e6c2d582d31452230a166c13d005a177c26f84ed023e3e247cf834b1f720efc16681d7057e3e6208dc6c90b3e101c1a984e707120ebc1a583b514263f447d0811b07261d2c41e91da872704f41c98ae1045225321dac7bf027a100c202840726a2154c10487a50e8a14741b6839312ee25b44a6898102c21bcc1be822926b50e263df859f0806101420383891f6a3ecc6cd8fb71f76159451d894d26a2154c11481a90412082c3d287450f4e147424189770a0a25d21c4c7bf0d92167c09e838914260f0c4a6897904521d2c2d588c311e60b7c3bb4389880a101c0e293510aa607fc3cd8525076a0e22292c96f07820e261f989d486a7167c09e8405080e0d4c1c4834d069e4314860856514760ee40e2896e827b10042018405080e147c316813d1be6499428b884706d61e743d282010b6e154c27884f30dee1bb41a78a130a4a320486683f3077e2752292c5250a3e04f41b5884712ce149c51046f7880e147c316840117bd149628f8403080e04f428b82010c5a49943ce85b7080213c429286ed1439149631684070802147c09e836b0806145c10092650f3a16dc4b18847143613c4279834d02621b2420287a50aa608243b387bb17c6284c4bd834f043a0ea440c413d827a101c28f862d18f504f6316851f17c618b428f86f70a4a28343f189d50bbe17642e885e310aa1004202840712ee13c42798b4d141e1bb41a7834d070628441e090c7219242fc8669009027a432a292c62d0a3e2d344ac852513f91bde4a789f08c5b20c44f8862d129e237a316c8310af61bdc28f862c8f831f2c3e08a1c929f148c4ac49378eee24963a6874b1391237e2bd89f691330f5c1ee81d71359212650286e5135920fe194831503ae27544a7871d136120c628f836b108e15ec4ac89f70a4e27f240dc37311691ace0aa83508c5b100420386e91929179e4f686e5134912be3748e5887171d2c3e0877a86d7100c2038910823f10041b5903320da17dc2039061023640541a9811f09da3e242f3841310d221cc086880925ca1faa1b5c2db08024414610914086a70e2c1a98401080a44d489e840722760dac2019133023e009c2ec84af113e13cc3f8883f18fa1fac846835d06ee075c13b4353805a177c202840706a64134830906902361acc2a084b7113e226441f8885066237e41c782c11ff50d4e1c4834f05ae0d4a09ec0430bfe04f21a9c0430bfe1014203912306a644621c5c401202a43442ff80430715047e316811f0802101c80a90d121f2441c02186b323ed18b63748401023e4054868862d023e101c87c86b30236405420090d10bfe100c86c8791005a0fdc49b827905463c2484088250c260b1472690a28c5b440c14992e88bcf1004020803f20650e2e2008405080e434487c90e5027a44021c4c401080e13ca1a9d129027b37a4257411f823e04f412dc28f05063f9a09ec11f04f2237a08fc02d0bbe101c08f813d03ae0e2415f8849021a1fac83082c5216504f608f85e7065a1e44013801f063e0c1412d813d06a618b4151881a86a7179c08f830504b604f43c88027003e100c203906120821fac41d87e71096384c1c5906b02f20a8c04d425b8806101c12d906106a6410212dc5ff0086096c784413d880e3f9c84a85ff0fd620c4784411f804e17641ae835f027a075c18e831f023e24944cb827524d904f601685df231a0afc7f382c520f5047e1af85e7023e1e442038375063e0fa44c382a321363f9c84a9089027a0d3c7c94987880e18b4830906b023617c42088c248c5b00b42ef84070bfe0b147848825104e04343f3862d22e242d408d86b3130d18b601685df0806101c709862d229a42b42e2811b130f0b041c783308bcf1e44013802d07ee10042ec8403080e44cc89d903302361acc1b5898706ba0d7c84685e704ee0a8c0eb913f058a0c7c30685f3215618b472688d8930f10041b59033080e44ec2019133065a1e443f5883b11121f9c4258a41071242344c382a3227e18342f9831f0c59261e3c88027003e206e4cc898724ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202c40788a11202063c28584ad00aa047c07582d305920f5c3e387230e4e0a7c2f7860d046a1b4c47788f511e21fe43f3807f1a6e001c33388cf0ea2235a08fc8a1031e12b4285813d0de61d9c18787c707061c8c393829f0bde1b4c47887e7023e34da177c1890006058417982ef061f075c4ea83d1244e0f444a189ad10f20c5450c42ef8dda04f4200840707060bba179c13d00061bb40b08401080e0b4c16482ef916e04c430f42c98592000a0c4c0030dda058427e859f0a7a0622169c38305934de44ea4189845204f420084070f2249642788073026215740c4928f1565092e1ec83dd133909060d481b312de3acc7ae832d15ca25b211ac5ef23ae236a116c5770eb107c600185890802101c376878c83ab1004202858508b9046e10e82251241000e20084070006055408d85371871046e0018155027a27dc08d8a0103aa07c44fe831d127608dc04980df236e4a1c4dc8485059107ce06f82ee83e30f9c0aa88bd004e176411b8093236e4fea0eac003036327545ea81d716d227ea0c5c09324c5046e50089f7031626444fe8003045e06c408d822d16de27520d8c38106f6075c4ea9277248a1e7496589b88237000c08d89f100a2000c3df8155027a100420389f50abe16ac46288fd0b861b240d8418b92e627f44fb85d90ba2192c0c589908377100c3728c61061d062e09e818b03ae49dc5b8418b870242ba08dc53306d501462bc81ba8007000c4fb811b00a225cc09e8027003e025c3c8852f00a228042e981f10802101c2b9815b0afe062c27c81d512b2089c11289d5048224f20f8c7bd0f76287a0eac5730316100c202824b03aa082c0f88665090627b20f8c573031607c449d80d10bcd07c62b9824b03e20b4c0f989fd0de627c20eac6c9046a100420281ef03aa0ebc42f88f308ba1de424b8661140d07c61eb83d907ba075c4ea81f113390b4e2c985911415092e3a589f483e715cc0c5823508061014469885d03aa06a4105921703e6125c23e41f392b6058450141d5805a177c1d081ef13aa0ebc1e583eb0582244c24f932d0721062e2ca895913fa27ec4f8893b13ea05843dd86f30cce122c06982250e96062c46b9217114a22340c7854908e9062e1eb83dd189d0146001805113ed055e201840516ad050e06980d11091047e194893a80a30724016801f00a2033408dc57b09462d8a028c401080a15ec231400392b2280402880030236047c0eb89d5027a15943df82230b5623044288157142a26a40a1813103160e544e4418b878a062c4de8341065a0d520c5c3c506660d520a1c13d0aca1efc11185ab1186204c462880d0806101c0ea89c903e6062c0a1815f071107ce1e2837d0eea26f20eac3bb24d1055e09e85650f7e088c2d588c31026100420284070aea13e49a88553026206a40ff879b05a6075208fc13d0aca1efc11185ab1186204c2008405080e42bc1c18a15038a15d44e78b3109f1046e09e85650f7e088c2d588c311e61d2c0d7811b13aa0f041c282e10ef9046e0d7813d0aca1efc11185ab1186204c08d83af078a055c2b287bf027a088c2d588c311e61d2c3be81af070a02ec4608851080210149b782d525fe24cc4cf89cc8237279409e85650f7e088c2d588c310260f0c34f405180061004203805103e62532028c0030802101c02881f3130101461148a010f7e000c2cf858f027a10042018405080e0144405880d1142231481c85ab090a157427c815b071628ec0e293510aa61d844b782090f4a25d461d851d08d6142c4bb40519402000c2008403080e01446f9811b03e6167c09e897702c24e44039853d0f21046e1c181d713aa4e344b5811b12424e143ee830912fd046e183896a80a301441be86af0721014611487bf027a1004203811b09f215742d588c511fa014462f858712d9046e09e813102b6062c0af896c80a308a43df858f027a0fdc20084071086014408d82f302be1bd45728e9b06c6062c391824b022617bc146860f00a604c401991cf09f21ffc2ae882f021a233c2d588e3023e23043358c3a85e71004203896d03e7056c0d8c58709f1046e35686cb0e450146421813d045201440c5815f1371014609e82290f7e163c2008407026200cc27c855d0b5623044668051022204ec3ff810d023627d40d989b9023f1bd45728c290e45046e1fb8405080e07142bc896f123625b40d88b3706c50146457855d006604f42028407253a27d40e2857912de0e2c4b68c3b0e4e2b9440f836305e6182c0898051051a097c09d88071065000e364800312ce288408d85870726231447e811f0706144a08dc00314421f144b382290d9204f401685df1306046c2ae84df0b56231447e811f07060d4a08dc7c50452163c09e8403080e046c0eb89d513660f740f98901023e0df44e08df3142205841c988c1076a26dc06780d101b2252c504919127090ed61ee8a1718964d449c281a9129603443f74393962240e20f9c7c5045204f42018405080e232442c9039142e12149a885530ec206a410487a51412340c28e81611421047e3e2813d0806101c08f411b8f8a08a409e8403080e0e0c08d811f8e46170c37a8c1e823704f448089031192219442c83eb0f860ecc4e84003823607cc08f80028717100c20386f30dea2a42169c3af07e5000e36480030f7e167c2c7813d0806101420385651476) (ReplayFast.packedGroup 6 0x1ce21c5c0030e250e26001895c870b000c56640db8006036a1c0c00318ed0dfe00192f682b3000c0ac437b800631021bcc0032475030e00180c286e7000c937436b800649721aac00324110d4e00192108687000c3aa43418006468a193c003234105ce0018172862b000c8cd4031800600c2189c0030bd10c3e94d8ab485c70b8c8ca430b80060f94555920f26d10bce00187310cb601e2177c2f71e790bb647388b124550ba616c82db1ec90b8e16c82db1eed0b4e2bd8bd0844b088c11242c9844631ca00fc089003d087e11c821e85870a245ec41d58bca07520d5c7d703550ac6298890884b319d45a14129825222aa125c7dd0e8509062f9882082db05b436b42358f961f22116c0af1751089e00182eb036649e200ac591002908963df896883ef179433841e587ce23820eac703068506ee3df86dc8363496c8df418986ea2fb2070c0e11069007600e81b10b161e2a015c5db0c89007600e82c7058a079200ec251049e06c4930801d005606ec4e1402b84a2093c0d89261036600ac183892e803b093c00e83b703ed00ae91181b0803b00740d9802b061225f2015c1b3263a0c144b8401d849e00ac00e80cd05d2062412782e3200106ee18281b28363093c0d8824d03aa06c412781bb03ef3fcc0f8c2db215106ee17681b2836327fc0dd8251049e0efc1e181b112aa25c20f2c1b3049a093c7f982ed1fc5075e4c481b283ab41e47f182d1211506ee38881bb03aa0094126801d1abd075649181b28377094435941b3934606cc126824f0f1e2f848ef82fb0f3e25141019205063e24d20d9c9a30366274c5f0824f049a0bec101937e8367268c19489f9049a093c8ef41b193ce0ee44e141ab8af614d42d9418f98d240b20c4c24f14d9057e3ef805682bb09441ab40ad800603841f181750e0e0db445d8817015a042209ec61b05464942099c50d2655047e02085fb242503661d483a50cb63a52068c5310109026639687330f6d01c666c8b830ac63332028c60f0be60a04318402f808248a4209402d80920262013c32710b5007e13280708007007c001831f00a204ca00fc027003e000c01689fb0faa0a9c944918c805b000c0168027823e007c4c889fb1276000c3ea80270bb209d4936938513aa0c2c4d2401f81b231b400189d50fb2075c00f927703ee063200fc01f000600b632189fa803f0ab400189d5005a009c00f83f5012d00b6001802f027a009c01685df003e49d4596816913f603443c8874f013249dc11b92b901be0b041cf8a4a81a314e4001402f81a2000c0ae83f513aa00bc4ac8093063e27ec32182ac82bb034401780030e16256449d81b107ce20fc4ec89fb0faa190c94440d181a224ec08fcc63132103460688003132226e41b9805081a3000c0178959046e05a4689402f805e03440c4831f13a90346017818901a227541bf899101b3000c37486ff13f61f54321873a81a303440c789d481a30624017405187ea2752017c179004e17442ec801f012e00bc028927713220dfc1bc89d501a2192412c40d180061f549028201031a26e2028c02f03ae0dfc4c8402f804e007c0bc8097005e075c1ba89b904c60a92017c13d004e007c0bc809701b2100c203824b005e37cc4e2893b134a27c4028822501a2164c0b087ef118205744fb811f0b5e1efc4ec8ae91401057609e87910a6a000a05ec613022a1692028c1b3035a27d40288972805f24ec4d280d9031e27544dc8003004e176413b802f0bc60d1c01685df0586007c4e289e912e6033415880bd1e920d7c7a040d982be0dd44dc80030dfe057c1bf80d913224fe41c78c1700060ccc0f2826302ba0c144d6415d80061bfc0d587c106b205741eb813d136e000c19981e504c60d64104802d0bbe0afc1d283cb060a25aa06cc0d902be063e1ba89b882af08c494a40d982be0dd41bf80d900060ccc0f28263132103660c780d9019e000c01685df0806101406880d3134e0d6419981ba81b3000c0c786ff019e055c3ea864f03e203640ea899283e3000c3ea898503ab190c0d7c6e90e75055e0c780cf000600b42ef8403080a055c4948359066606bc0ddc20909061e9c964415782ae26940d7c0d90626281a0c7c99b01a2036449581571375063637f836e83130fd4001415f93aa0f144438002828712942b3413398ca24ea08dc3dd0265001e252845c800727f408d800713ee000c0a1818d12b2121481c88c511fa100c2038df30f8a04f420089b902be0df40c481310dea1c8c364861e831b0754001418984523ae20a1c00700061004203853d0b0a1c02003c00700061f442be89f10806101c2978bfb0b6d047e49d8489091a27b423d89fa800f001c08dc0030802101c37681550c3d001e4ac8003000e08b44fa400780061bb40b081f10de6164c09e8403080a0624003811f0236302c1eb87c70706294c0c68c1d075e202c406884102861f442be8a2b0f0e1d143ad88d5031e1fbc06784730906271c1d98974831f06bc120414392f622644a181af02861fba08fc00700060b4c16481610de6164c3b3813d0f8e089c0c6905b183a2b3c405880d101e17bc30688a1031e12b44c588ef11e2239c3f3811f0c1a0f5c1f383f71a6e09e40dd891d119e1d4446a866913d9047e3e383d70de6164c1fb868511ae1d4448e85c8800f0624379859300061d9c09e83f705de)) (q (ReplayFast.packedGroup 6 0x239c43988090bf6010428f87b3042e165c2cd858d0b321674738813b02f205ec0be81cf0396074429e870b0da21b5418086a70d4a1db43b882c9162630ac08d8cea8ccb4744434810d02261992327c2130f5e2d041b6813d1b3236dc6ca8d910bf60d7c32788e51b1d193e355859b0b3221a4437882f021a239c52084190da209e4087870b128e131a008c2610426157431684f916820cdc2cb859b040e0674327866b1b6e3654355801123ed19ae5a0866b0bcb39a471785fb0bc919ae5a085970b361664335810f0226131c6988e470d4606042fd91d117de21bc0e488e726722b12335c6710cd61ffc434813923a206046ac46719a62391c0c08e708cd7043433586658d5619946fe466b9ab206049d646658bf64744738886f06fa4eea130c2130f5e157431684f916820db47258d9f1d1638c408986ab0cd6098469c81810272201c47a89151d0d09860898e4b09e204f4701861300ba0d7c20c883b11120a0c130462d8c5a1994335cd9f007e373a332c0410086363a327c64f008200dc691464f9b3e00cc69c462d8c5a373c3168d9f066e133473e81151c961cd42cb859b0a7a05e457f8547160a22c4701882904fa29cc743462d8c5a19942ff88e525ce21cc4048279066e1cd430084cd0b2e166c29e925f02f2193c20ec54706961072332c3370e6a13342cb859b1bc2363c08a853d02f24eb2327cd9904fa36422bec547026e04542be46339bc2350c6c7462d8dda1574103820d03de07f2278c0ef1ba603bc73b85ff25ce0cdc0778e4f0aba084c2cd87af0b3209e413e82951c0a34ec582813d00c60db492393c68513061c1448b528823061420843378426081c63a862d09e20cdc321870d013918b62cb859b0c9d13c627882170f42081c90287af04260dbc2cb859b041a069433487991ab6292a237c6651bc90cde319862d09e2085c3d983010f42081c90287af04260dbc2cb859b0b3a19a4335866d066e19c425480fd08dd19c62cb859d1d6a2db4534831f12a119b6109820718e919ae10b82130b2e166c103820d0b3a292c3cc809309522f9c72b46698f421ebc9f6466589de1992333c0c91a8d19969748e7e8c6713c410b87b306021e8410392051fb918b627882170f660c043d08207240a1ebc152826d16a218b408580268c5b085c2cb859d0cce12a2278c4f1042e084c2cb82070f5e167430d86330546069431686650c8a12a45a8866797d207f2332c5970b36190c327c7990c6b3b5c16d8de48c6713c43d087af27da497a278c60109e118b610387b3042e1e84902810b0d3a472a310d3071d25187e555803089e315742e7860309e1182e2ae87a90f421e0a2f7cd590ee235522f4c1ed03f9179e0e481fc8bcb102c43788e710e6202435588bf0da607243b381fc89b72c6c6e985f1081621a43f285df1bc2067c08784db1b1e47d42cb92390821178e2bf880308a229fc76b40d78082035a2efc4ff23e907f62cb859900e207f42b0855f171117662d084ff1989164e21f800f0a35103e2fe840e8b131e843d4855d0f06165c2cd85891b6613642728ec71dae13fc2ef85928b131e843d4855d0f0616642ec84e5099636dc3b88cd31b5615042c48da48bb31e843d4855d0f06165c2cd85d91b6e3b6c26c85931d9a13fc2efc5df0abe33122efc59b0b32330a2ecc5990ee2164c6d684d919a615fc2c4c4510b11164e2cb859b041a16642ef8cf719f615842d085931722176459a45df8b2e08342cc8cd919a61684291856116522e242eccc33029e115c6d445d38d521aac2d2c5a51bc1174632986551bb2200c6df45c38b36166471a93071d4516f69c486d08b6f166c2cc8e43260e3b1a2d5cdf7001215743d987a90f42165c2cc859d08ae37743c186971be22f9c3b8868901923a0a2d2cb411b85167e14092e68b2b115c22882170b2e081c2ce8be70d1e042c0648b1b0b2a3aac7548e9c8b2b1e843d4855d0f06165c2cc82db0ee234142ae87a90f421e0c6f8868b0ee22e622c9c5231995164612a91a5051a34a22c7ce351c6e11a471942c3801203541618c7e8b1717ec9d045898b1616244018e2b1cc637c22c4ce9905ce16222c5cd851ac635ec16885411ae916266ec85411bc115fe75285411d8115f60e88e6e89e313ec56184f08af3014c02a82988aef17bc2f98df68ae72d0471845698b0a1b845d8456780f21cf22b1c0452649155e9be890a86470c441918ba68a93078c04f4525808a277c01880fb02c5144e08a84b48a1b06cc18389388a1712840afc15f098101b6036890c8a0b08c40648587077607b227ec0b70cba0afa25dc3e71e0a0c7406f8a50895b11fc5d5449f80aa03cc7308d20800300040068138892f4ed4211448d98b6208c677447d8f421e7c12a8271043246240b48327155609da0e2c76508a6071223dcee3148111d630d824d05e511ce32d831288d718d42de8632880f00cc6e240038006309a202c0031879100e00193528803000c3cb4079800601e21fbc00309750fae001875c87bb000c2b441c38006070a1ecc00316e90f5e00193188777000c98b43b980062cba1dbc0030df5051600181448297000c0a543b580064b6a142c00305090ece0018940874b000c34043a1800629220e0c00303810e7e001931a872b000c45142a980060aa21c9c003102d0e460018676828f000c0a3438f8006) (ReplayFast.packedGroup 6 0x6be00880090aba072c72585f1035e13ec06a859f1b8d06be08d81790b2e166c29e80110f421ebc0d741cb823605e400887a10b2e166c3d781d1023605e4008821704261e842cb859b040e08343d78741033f1e64525411b82363b140e585970b321bb40aa815b1589046e00881cb01aa002408d82810be6349478d882b021e201c0cf841d0af9072e0088009023617cc2ae81cb03da0a5c0fe81311a6613e4973857283fb3b140088009023607b414b81cb0f5e1e8439d85f30b2e16649738e8b0e3205540ad8acb1672158459f41ed83960044004811b0be6392c734804311ca21cc41682932739072e08d81cb03da35bc1738e6483db39a400880090f661e8422b8e570d2e16520e5c01103da3b14004811b048220ac40381370392072a0f6c0110f5e1e8439d800909ca1fb40aa8b2683a3138c9ca41cb8c1607f208dc11b0022373c0e585ab1bd6358a0e5c01104261e842cb859b040e1ebc27784e30e8206843cc8de48237046c00880090be2072c0208d2903da102c94181d083db0044762817b0012035427384db1bc9072e00880090be2104c437886b11ce1f9c6e381d101aa072c68b84e71bc907466e3801100121e842cb87af0b321cec6fb87190ba6334466b855f231d072e6e38011001217c4209886b0fce21cc40485450516345c3188de50e3237dc26686328237046c762859702f6166c23880110236002476281cb0aee05ec03982130b2e166c1038599034a1fb43cc8b39167e379476d855f151a49ea0e5c17b00e6004400482130b2e166c10380d509ce0a340d2817d8f3211ba0bdc0110f421ebc9d9873a823700443d087af0262046c0bd817d11ba1cea0bec131023605ec5a08207042601cc0ce80330022002410b85970b36083429e87991c7e292c08981391ace201c73f88f509ae3b6c3558d5682f7081c1098073033a00443d085970b361ebc0828e5b058639f427187410f323b0208dc207042601cc098819d00220024255810501aa0a3408d854102f61ba4103821300e6067400880090aba1ecc3d085970b3614f43cc84f308963b5c34b8eb50d122c920bdc0110f42165c2cd87af1ca60b0c73c84e30e821e642bf411b8426004406a8255040e04c40ce859905562b62082c0110aba1e842cb859b0f5e1cec29e84f48023041419b801109ca05ec08d817d1aa9046e08d8337002213940bd81cb03a209840f68da5100611446c982d51ab9098600881051a7e200c2288d2d05aa347a0f6c1811ca6200c2288e1905aa35ba0e5c17b020a0cdc00884e509c617bc0be87711cd206046db417d9b660604732417b866e004427187a10f5215743c1811b040e084c2728105033a132c2cb820d0b32167456281ed0192115c228817d02f61dc474c8a9b1d7505f6008833709ca081c1098105033a2ca208dc20704260cdc00884e5020a067426584e30aba1ea43d08dab1cb635140c0811b0f062ca208dc3370022132c2718ecd0ee23b1a082c3370022132c0828de1020a046c0e881ca820b0cdc0088417082a098426584e509c603bc0828e4f1d3e368c7498e05007e046c13e856e820b0cdc0088417082a098414882e5023604140be42e5807e1ebc109836f066e004426584e31cb63b347058ec70bfa09f43b8825305ca209441588291cde20bc40388e714821b4c36a840f05a21a8c1be8e3b1c42151c1cb810f068d0a4619b801109c61622130c0630546497c29c809a820b074419b801109c61e843d4855d0f060414757845105ce3622082c5e70209074619b801109c61e843d4855d0f0616642a08cd283970cdc00884e30f421ea42ae8783066e0044272855d040e08346ec84510bd105f608d8337002213942718ee91b661aa46f885fd020a262c0e788ef1b0a225422881cd1d55046e08d817d0ee237c20bec11b066e00442718df68237046c19b801109ca11440bd86a90ee236cc7328eab022a00fc0e6889f1136386a0bdc01108a2115c19b84e301de165c2cc859d1d3e3af4757854108d22a6c67580c90aca153208dc76700221574106833709ca081c2f44011866e165c008817b0332166c29e870b09ce046c74584cf1cfa1aa46e785fd0da223bc086817d069239ac1728e8682fb392c10987af06da38c409e8d190fd505ee19b801109ce046c74584cf1cfa1aa472585970b3234e40bd815b1b9e00d42fe829502fa094c3b3877310522b1473588e706921b44718837d0fd105f601a82950add05ee0aa8010823700440aa811b02fa0cdc00884e70b2e166c29e870b1bee174c4d08d28823705ec13c817d0236004419b8199008e4db41418dba82f705f4008817b0396174c2fd83370b2e06642cd853d0e161b442fd92b083970cdc2738df682f705f419b801109ce37dc0be833709e2165c2cd85fb0ba634a401b890523ee21cc38587fb02f505f62ff92e7051e046a0bdcd072771046e008811b1a6a371c14892e882370cdc2738e69099e396c35485970b36066429e870b0b16371a008c4f10aba18b427c8b4104c2004432785e50c9e010410987af16820db409e811b1c8e385c1af817b082617fc6fb417b8226166c2cc886910e620bc086880914820cbc09c82790d4605e455484c68237084c3d78b4106da04f419b859b0b3217ec8e8886f11ce199408d810f098e175c35185cf0da21c2c325827925ce370a08dd1d110de))) (q (q (ReplayFast.packedGroup 6 0x104004933710d6223c43788e710d221d43f285f10a8a034c14c80d508d237dc21185d30016003402d80591b7229d4369843b01ae18a45e3848e839737640d7c009007a0204020933710d61f9c2a28edc81a7034c433808082f700442b68edb09a63b02069c0d302f61c2c0d7886b0fce00f404080090a8a17c466f417b90d61f9c040817b0012151491e417b81a605ec0d7c873101221a43f281af0102010409880110ada37dc2698de10c6605e40e5815b1bc9072e2ce807d1c7a374c2cb859b154a177c1518dba82f7034c4398809035e020402080110ada37dc26987351bc237946a58dc681a707b40d7817b039602042fd886907f201f42e98df10ba207f41518dbb048e034a0fec1af0ba602042fd886907f2166c2ce8bc91796263420d88ce83db21ac3f3817b039602042fd803d1a4200220e5c1af1ba5045e1be8a40807b045c040840900fa00442b685970b3600f40e58eb50a7a066426f84c902f207b20e5c07d002215b42cb859b051a18d429e819909be13240bc81cb010235ec6b1820d1ab9072e04081cb1b3230846c741cb8102072c1618df6839702042ff928b05ce3b1a0d7d2e9010103be0408131081212ac27b403d81de00f408b88810c6900f63858081002215b43d087af0e7a138426481af1b5236ac6db828d0d52357401e91f6835f02040d78a750d52396c61085d2835f02047348c211bed05ee58d807c823305ec04041178b36165c08b81190f31069603182a3258d046628f866c822f147c33440ef8426081c689408181de045c3d987a10d3a00442b680ef0102116c08b85ba810303bc0d2811701023af475d8eb50bea046413f8eb0834b06bc0774119810203bc08b8ebd0d5200442b6845b1aee01f458d8e8f09fe13ac6d481150072090425a40ef8ca23a1a069c613119d0206374859b0b2e034c3cc80110ada13b426f8213040e068203ec0110ada03bc03e8d3904c2116c68f407d81de07f46a48081002215b4204807d1ab21c6c0d284d5023101f603e804301de02040e5827d267607f46a480110ada134c6a288e910d221cc44a8809084a352c698834d1a45072e07781cb1a3e098607782ab00f9072e07780110ada072c22d8d3883fb01f4040828f01de06bc69c81cba5d201f20d7c01109ba15b20d2c0ef039635643548d4481df06940fe808100fa0a54008856d25d2138426e8d9f1d16060407741a5810201f414a80110ada06949748e7f08b60a220d2c7af0f4207f439e8213040e06940d740ef810201f414a92e9002215b42fe8b5904c200342bc80551e36002428080ef09d6368a0fec0110ada13a40fe42899dae0b9c6bf41fd810201f414a92e903fa056c73f41fd802215b4269808100fa0a5401a828909d24ba473e81fd1b3e1fdc4588d4a85130044276856c83fb2e345ce850080fb00442b6807d1b1e13b403e8d8f052234a46f28081002215b46fb85d30e3613ac4d08dce80fb0a446948de5002215b4098807d0512134c5a081fd1bed0a266948081052237940c3807d1b9e00cc0988de10c66045494582890ffe1704082843680fb34a401982911bca02040c380110ada09fc6f08d4b0ffe20043f288950fea22a45c6807d09d237da148cd29010200442b682e50542060426e870b1b9e0a4400487351bee174c53a42a185ca1c2c6948d8f0542002439a84e51bee373c2e989a085cb00442b6939709c2363a161d2f91bc10a8669480810542151431380110ada37ac6b1845b1b9e2f6c16187191bed0aae1738d54852300442b68dcf0be24a2c6f084d3168237dc0e88dc2851b004422c856c85170044229856c839734a469c80430395046669486c9051634e402188e910de239c434810d10e6343c69184f70956046435581d103960054216428b9a5217f4008856d09d613446918d45007e1aa408a8241096a13fc69d933b01de00242a287170b224c32120c1150d52227c44a880911de16f409c420d8bfe4a2a0fecdc31b1e373c0c181d0833f00442b68de109aa363a09acc890a462c32040c20704260904098819d1a6a371c008856d042e166c10681fd1496067c09a84d301022c7c72d80ef1b9507f6008856d09be07f213fc01109a215b2120c0110ada085c1098207041a366412084e11495098601a8b548103002406a808124f5090610982070a3e0694008856d09da07f673480110ada165c2cd819f0992138429e8e5b1b32137438586a914ea392a0cfc21704261e842cb859b040e08343d7873d033d07b66d48ebd1d624be473d41d18bf64a020e5cd3923ee35620d7c5970b361e6208cc59b0b3234c49838d44822f004422a856c810347c404040d3802215b426f84e91cfd020601a805304fe020203ecd110d5200442c683ff020a015429684b5084214ac03e8715022e046406984890456494c2d6417d9682391a0adc01109be15b208dca331462148451b41059bc213fc1ff4011820a056c277801101aa002408d8dc71c9605ee2f9859e823700440ad80d5020a139c0bd811b02f200242cb859b051605f20adc10502f6046c0bc85970b3614f4082801100121fb40ad810502f6165c5804105823605e40d7810516820d5a0d7c1af1166046a0d7cec5023606bc0c28de50236004476281af030a1ebc10980d504aa0dbc004828b0a8a16642f98d25104e4b9c3f38e7f09ae178c318837d18a5) (ReplayFast.packedGroup 6 0x1f3c094c35706b604a41ea806d0672036a146c4a5180a0c9a145c0490136180c12486490a721f5414587ad27d90a2e124802d0c06192425286ba85131c140428248850f060414d8a78850316d42d98201172d09fe10192de84fb0f8c0b4806c82970f940b5822f029646b40ce8091077505060a08151044d098611b80df00d9095e5e78a51179a2054243424d87ba1ca2124c6030c950906035806700d9086e0418387109a1fda0e6c4ef1f7a135c893811509d244b4271912b0c06012400e86e9219e061410d8279205a151c78d87ff0b8222540e6911d05b211447b0421b8c962fdc04e938304da129423c861712c9078662a837d164503e608080f902d249d4036838f033e07841c280b5038d086607f810c842f0f7c232813d023a11ca109c213042e061c0c18f7c842f3be40c28ef0842729ec77f420d8d2a01f2103d01708b6402a004c0090ac507f6004852483db002423a4099801202620f3c009061503a600480e88007002400141e180120d9a0e8c0090809072e00486e68363002435041af8012086a0cfc0090ddd05f60048ba082f700245bc414b8012052a0b1c00902c5058600486bc82b7002435a414780122eda09ec00917ad049e00491d2823f002456f411d80121b0a08cc00903c1044e0049374821b00241bd41058012049a077c009246d035e00491c881ab002431140d380120d52054c0090e61029e00481b0814b00248fd40818012047203ec0090f6d01b6004821880b70024300869d16f101661188146807b0edc39e401588d20154449849280230024036842e801f002432c82f280170e5c1998b8e801337ac040807d002215b400780150bfe010c00584d5007a002408c92e911d2035414b886f11ce01640cc8e5b1cd21fb47204059807a002400a808102324ba413c80a700fa01149b6403d8b3a01f471e80110ada005400584d50102010c02287b325d223a4434810d007a3a4c13d8e05049a018c09e81a506ba1fac02c8e32807b0054040804311d221a408692e90516002c01e805b1c0e09f4729405b802215b426a828b1d4601f402287b3049a018c09e81a506ba1fac71a80598242187a01ec0150102010c47488690fca00f4713805905b6385202cc03d0102005402188e908d221ac447800b00fa1ecc10b81a5235201f4008856d03ce011401e8081013e03ac61184928017002c7624015810200542fb8df0802b0a2c005803d010200442b6801500123b142a284d51bb2102c43487e500b20a64234841f020a13846f24059810200f420588690fca0a2c6ec807d1c4e36ba00ac59d00fa38f41458045001600f404087b3002a04f40d2835d1ba637646c7819f081611a4434810d10ea1fac0548dc31b7e048405783d8802b167403e8e3d1b76374c145803d0102376420591e91c4d003e6b18d85010200f4242840905a2016c6b4400b8016200c145800f1c56168c6c2400f80160a2c40181ca8017003c08a8081002a167403e80591c7a010401e83f9002215b42cb859b0b32034c7578d1b1d3e11a4005840d01ae21a465c8cb7197627ac2838585014a2f1c66040d382b602040078041081a21cc40480d31d4a352c72940d381020104007840d10e620242ce807d00b238f40698d4b1c9e002e040800f00821034434889510ea1f9401e84ff08d2002c28940d382b618d2007c0150b3a01f402c8e3d0102010401e80110ada03bc2fb921d10d21f9443a811301a6134c7498ea308d2389c329843d1c16003c582817b0822396a069c11301020104077921d10d200547578ecd01a605f2089c015086a0a2c0d7828b100600442b684d302c103be00a80110ada3ba42698ec681a7044c01e80150b3a01f402c8e3d1d3e11a43f2810d10ea389c0058e1701a60cba005c5c70b8a002a069c35d0279005600a80810bf61b242cb859b01de1aa49458d1514e900560f685b7010217ec020841310de239c439880910d2043402c862701a601f403985970b36166435581d10226047c20c88bf066229d436983db1bb608743dd8015159e10b41128cf083db02042fd8041082621a443a859d00fa016471e859b0b3207b40fe8207049219541068213051635aa109c03d090a166c2cc85c30152163c2348620841b02042fd8041082621bc4738869021a21cc02c862701a60fe435581d10226106453a86d3119e0f6c3dd8257002a10b448b420783da02042fd8041082621bc4738873101221a40868011040e1aac0e88113117e0cc4369821d0c99002e21e800b0845081e0fe82db0b4907f604085fb0082104c43788e710e62024434889500b2189c069807d00e6045435491cf13164a2c176851314ea08743b58ace83db0b9c16a80bb007a121404084091b7e016e401845e80b3034c004805910060a2c02d8281039736fc6b182d51be1016e02c828b086a035402d81af9dd2362416a850280b7002406a80590516200c0d7805b01de072c38b8ed71c4a0b546bf41af81020104004933710de239c38c8d570d52072a02dc51f00b20a2c401805b035d072e01e80810082002499b886b0fce17c42a2862b14ea1a2435585b6835f00442b684c902c335ec71082d51d8d016e02c843501020104004933710de239c439880910d222542f8807d00e6045435491cf0a36262c9458513043a153c0b0881080b3072c0d7800901a60a1c688803d0102)) (q (ReplayFast.packedGroup 6 0x25a1edc451062319f47c682e11e39053e0a7834c85a315042df85c11aa2469c258414f829e0a342868059054638f4301804908220c4422d857b17ce0f6c31c80570d3a102c3ee841512220d7c20f82d106ee1b32188c059051a104420e814f054609e471e804908462f9c20d80570d3a3f547e88f950f3a1f7427f851523262a641888c8888474a5c5e885b3012e1e743ed88ed0645106e02c82a3051a1074208814f086e0124301841b05461684211443784f23e2c7bc8f891f0e168427f85df082a11ec43d837d11710a062b885a1050232ea20ec14f051a016471e8603009210747e384e91c7a3efc7e08fc30b4210441518423883e108694b85b50b66080c3cf87db0602351a20fc4150a1a0a8c71e8be7081618e402b88ff06be32341bb8c54883b01641468e3d1f7e10447e0871b0829053e71e814f08423e020a7c41d09a2135c14680590846114420f814f0822105438d8fdb1f963f7c0afc5a108d21a3465e815f197510569b98753082910b63ed869c883f3e147c78f8308221c6c20f442389ae0a3402c867d1f0a3e3c78e84110e3603c4550441f88d232fa20ac15f19ad104632181ab17cd0a361a68059012638f4024828d09c6135c2748479082a030422884110412155420e841f1f163e047c38f830b4211a42a08cea883f107c210c2db1f89107e16d8c3f1fa63f2412781730ae1107620d8f888823145c37484110f32106e16d8fd6882b0a3427484e308f2135c02c80931c7a11dc28b84110dd21e6416c8f2088233e2c7c08f890bb23e1a146c28d0822105433e8411051a105402c8291187d1066092806c852303ec06080f70112024c15186030092093c92d831505222cec0e0806d02e6049420b8c1103ee0de220bd25b1d2a4fc42ea865b036214f45cd8644882b01641518e3d1f163e347c08f791b16091c30982cb1ef6093c1708f1d01ee030422880fb062a3e0c08280bd1f0d10467c782db1fbd0a3671e84d108b6137422784770a2e19f414641fb83f614a2207c5fd0d521012206c37d06ee2c32202c87f10f620b48d584048817025c3cc80610a2d101625a82fb800a094a01ec079007908ee28682a300920bec29b8efd04761e7c1b9802908050bee28682a30092025c70e802300be0f6417d87ad0c2a218432c853500f22b421ffc603099614f4317879d06aa0f721afd2cb0f3a1c0c1af43f997ce121428680971c3a0184194836f03aa1e741afc35506250ca62f08c8c8647276c191832914990c8e643848b191d0c3618693ae80b30d7c02c8299013a0b4c5f3802d00be018c19783f907fe0c36191848906190c8e1918c8c87ff2f5404e43f997ce02745ea93ae861b2a5c5e4830d181d0f6e7eb82e11e410d9e15f836717490f063cc874886bf0d7c22d8299071f0e3c23c802d010e38f403080d100be018c197802107822e943cc82bf0e910f0614c802d004a018c02f832f071e0fd47ee86370faa1a741aa87ad0acd0e3e1af845b005a38f403080d100be018c197838f0743319c136438f810e2e6c29e8737270a3c121c2c33b06f750241ea435f8c060a64016802100be018c1978e3d00c203440438beb021208f41af8f3d06cf0afc1d385d50d7619221afc0630a7a1e645d1825b0513405413d908081a3180c06882890c96132c30b851c86ab19bc34e405985320cc402c834d9f0a053e16d8fce80b300b414c84eb09ca11e426c84ef01d6018c02c905722da45a48b2909101361d9c3b9814e813717f42b7898b000a00ec4778f6b112a114428d854122b90166275829909ca11e401680871c7a0184144879909de009402c80eb07ea026c3ea873d066f1eb434e409b9c7a00b403082890f32018c14c86030c92185c5a8814f01362dfc66583c119110cc6016805f00c60cbc2f5402784da1c74013432fa3822a3c180430b8a462b52179cbd108f202720a7c14f1c7a00b4030828900c60a64179830b21222f3414c802d00c642445e98b4f0aca45a422d8768861700b40438063053238f43cc809b199633145bf8bcb0aca0c2c1fa8c8881370cbc2918b291582026c56a432f979a2e0c66c809b865e40f427f905509ae1364268905f1f0a416404d877123610cbe147827b20fd0c2e45a8283051e3f92179c09d05e62a645518a4314a22a742b2852115421c745968a87103629c20a7c02d0532053a179d09114a1053e0128059013a053c030880485db1d942b542e58ad2034a168ca7109123142161ca45150d0aae5518cc109123362150c3eb0ab10a6614c809d08aa0a842548695244200b4031805f238234ba150c4a1036e09b201cc3fb00710a6601680250092018c01184a5151e100c1368101240e3f7214bc247017b17d432983fd0a821aa446885c9110a46ac2c940398d5217d405080390ca602f2146cf851f063e247c385711f01073e98e8af904d9026e82c81cf1e6500b60168049051a138c374826d172a0a2c30d926d094a026c0aa86171c7a4d6430a85d5052e3a5434e87dd0e922a1448c93cd06061b6a14bc26d094a026c11b847703410a3601680490516176c04d81550a0a185c11b828d04da14e46898a4f0e7a0c9c3ec80c1095e0d5c1ea839708ee112c1d042958aca157c5c042918212116c06084f5020a00c2146c02d00920a2c2ed809b02aa141430b861b0c2a175c8c2828d26fa129411b869d0f46) (q (ReplayFast.packedGroup 6 0x184c4d788250146405c04d851f0075028e2fe8d248137406c80b9015017a132c8094039807e01640028e3d09a2116c22a84dd0072028c08b900f20fa439404d90e2822f0fec23481230ca617d408b8f291e863d5c122805d0c261aa424b4123a03643f488290870bfa1aa427f805d0c261014213411788d238a44458883105a21dc2fc8e271fc100e683f90e11eaa435487a803921d900fe02c803f08a2113c17184d703f5028623c840a80b3018c30d82a3051500fe0028e3d00b2028408b84e309ae053c86a901121c243c487790ed007e150427f81150966227c4168a7321e9045e0a790f6814313a422a90f680b30164274845b04a5016603a80051c7a016487590d320fa394487384e309ae439487185a109fe00ec08a85df08f611b443d91ab115a12cc21285290a56150c0bf8b2a80b338f402c825309c6135c05080a3a01a0b647a940a188d2028416c901700764052050cf591eae048c7ad40599c7a102400980a100b2138c80e82db221d028610382db2211004e009900c80b311a48ec803b890a028a002ce3d00b20a8c002803b029e0284140815f08b60a347d28fad1f62138c08b415f800a00ec0af428d89ca13bc26c910721be43fc875812322150a06228815f82be13bc129d01d221e0b9c7af415f9efa3c7c1738fae81433e9c27790f68077001402c82a31c7a00ec050815f029e3e9c83f90d509d61364123861321e243b405e90f482bf43840a7c45718b90286228844b0ed100ee002803b0142057c8738451029e405a0afc4eb089e3e920a7cf5b05ce4422050c0a11f4a3df4228867c814313640508c5d08a203c616d90e88143157416a900e8077001471e803b201a3df427284eb09b2405480b8123202500ee1fe800500b20a8c71e82450bfa0b6401d80a10d5203c427590db210611a402e86132212194c24b40f19e3e116c7d640a181423ea42688fac814313ac26c90fa807712140028059054638f42ae803b0142045c26c90d701e243e2051c5a10145045e2ae84851f563e8c078c5a108d2028e65d84790841028627284cb1f5100ee02c8245000a0a8c71e803b09ca3e447d18613017a3eba01dc059000a0a8c71e855d048a004c0919081082a4412009c2db21b9001602c82a304f238f40a784e509d613bc26c80130146001401d85fd05b6028407886a90a82045c8ab871b05da23bc47b8895105a0bec25b41178a8210d415182791c7a11a40919099022e32e465f8c470aa5048e2348485050103c6242917322a21c6c1a640a1a2b245ec84e9177013713fc20785de807738f401d82db230100ee242803b22a645d40af917880770b6c242915b051a45fa002c013029e13bc00282db22de115c17140058146004c0a784d909d6139402c82791c7a00ec16c85fd0142094c00282db0136115c7b88f6f01e21c6c3549292813717f404d91670e3613fc3549293096902862fe88251052225447382db01e2115c04d80a122cd03c60788f711ede150416840a18e36390201dc03b0142115c16d914a81430b6c7b4403b8bfa10d401d80a104a62094414887511ce0bb438d89ef087e455a08bc12310fe05543f8811716390d3623485a1197e06ac65d40a38026053c26c84eb1c7a028c16a82db22910bb636886d50d52453c3b89150813745ac8b291690ee2026a051c0130146053c26c84eb09ca0164151827905b60b542fe915f211e458435484ff080a47d216ac45103f50b4635484ff096107ee79e82ed248103c616c8f728147004c0a784ef05b6458c22882e28027053c26c84ef09d6139402c82a31c7a004c05181fb208e41cc8338f3f1fde41bc829844b20be41dc2d080f10d1a177c21c849483f738f40a784e509d613bc26c8013014607ec20d8f3883f738f40a784e509d613bc26c801301464e0471e814f09ca13ac27784d90026028c0fd82d11e6907ee71e814f09ca13ac27784d90026028c8cb86a91c7a01640a784e509d613bc26c801301460a8c38d84ff03f60d342258f3320ba0b543678ff911de15ac44a853e869b3cc4170905083f713fc35485a10a52229c45487e511e2177c3678fec8147115c228905120a64134824904b209e40ec38d84ff0b421aa40fd86ce8027053c26c84ef09d6139402c82a31c7a004c22b80a3208e41cc833834d20dd028e22b83fd0146416482190631fd241c423486a9048e017430986530bea125a051c45707b64104822903d207e1c6c34686530bea1dc435486cf0146198a1edc45707b6419482a90610d1a11a438d8cbd0c8632fa1edc3db20da3f9c12384158c2602f21edc6a90a821c6c27f84b1112e225443b88ef0d9e46c47138fec8027053c26c84eb09ca01641518e3d07b6004c79b8f391e4a3cd479784ff0a821aa420a4013829e0f6c26c84eb09ca01641518e3d0836004c8209045207e1c6c32986a90d9e46d46a8401380260b46170906480271aa4168906d1fce194c2fa801285a31aa42a0871b09fe0b4494984b088370b8483844158962225c43b85de87b713bc171434da0be0a362348280829f053c22b8310829f053c265828d1f0e0b6c7e9428d9c7a0164151814f09c613741ed828d1f163e047bc8f8f1f06091c30980bd1f190a360a784dd09960d3414683db0092118420a82db1fb1105616d82d7187e027c6d88fc91f7a07740f185410aaa03bc54d840b97a2) (ReplayFast.packedGroup 6 0x323462a837719ad0186244818d14e1017e1f0833902c600c202dc0270056115c5a4845108b6009431c8059000a04c4301805b09ea017c049850d06be0d6c1ab81230d8a0e5c337865e80bf00ac22d80050262016c27a8457004e009402c8603009201cc70e8097019a05ec1ad805f00c2232c089812280e7116c27a845717f2012404480c105221d243cc84bd02ba00c202dc02b08ae116c0138bf9005a2d2422880bb004a004c02c8005026238f4313804909ae016c2a980730f321d244f9824f015e029404f80fb01ee49b49be831516763a5411081c106aa01b43dc83a5024a0d441d780a7016627bc0678469209a0b6c8b040cf891a325a059c4411a01029e0538b0b01a1029e2208cd0814b00ac22b845b004e2fe40248e3d09ae016c01680730f321d2405784511692154c364801300b2180c0648a9b012e05ec02f8b3b267a1bb405383290556157c16682c280e700ac22b8027169211440128639000a04c43018049012606ac28686df0626197c05780a4805b00ac22b845b004e009400281311c7a0124343824f015e00b427184d717f2016c039879901260296032809e80e745ac16d905680cb0c9c402402d8056115c34380af24b6116c05d8027004a09e40098059000a04c4301804900e60a4404f817b03924bf499e835706b60e5c09688cb205e2cec27a80ef019e147c04b8179026e2004425802d007729c45508377150d00b618e838d005a03d41158c8c805b1ff44638c01191900ae012802700b20014098802d00562f5443c937b1c3a080c79e83c5167500ae002813100b20094013802d0a1a18e4301804900560f948ef86752382100c1058203041e017c059809706e613742658533025e00ec03285dd068a0b02032c31324ae196c106846080771afc19a8708805700140988059004a009c016850d0c7238f430180490056112c34a86930076387404b8061022e263c79e85dd05760294384806509c6135c28b411780c223b41b481d50f4a0c4c32f8333057500ee0248005026201640128027005a1434045803b175a180c31c802b0d261a541f1811d0626112c96587a50cbe021c15d802908aa05a40d78b7d157e4d2426384f5069602865f28a62810f0cfc15c80308077009c002813100b20094016923500264dac1bb8305063a296a015c005004e00ac02b869c805704c43e78f3d09fa11842748587005500b6252808924da4df40248f3d049e13f4282846109d21614015c35b228a0d5a013c059000a04c4301804910c219142ea803b005a00ac6088087131e3cf401480b7057a009c23080a109d20d6a043c005026200ac43080591822021c016803b0946180c32285d51e7a2f9415e80a106b62a240e640a187c20f341ce87e1023d00ae043802d0076180c32285d5004a004c02c8049005638741918769131e08ec2544087805a00ec012809301361da4254803f8476351a016c03b0c0619142ed85d510c2009402c80050262116c01f8093011600b4024809f1d2a1dbc11780c30776000c20181ef09960e5c0b7403f88ae116c01d86030c8a185c2ed85d70baa2184012801300b200140988049010e0224608850501f6030474a8315076a1a1c01f8b6d01424aac97684e30f460d5c0928128810f19142ed85d50056277c19180230d0e100c74a403b8c06191430b85db1c7a012494b803b247e1c445ad84a91c3a0334043403b90c201640f28c110076115c30186450baa03c67078f3c8077218402c802503ca304404983df0c06191401d811f07da4a5c30b85d51c7a0124103810901e24f6408b82ce840f218402c802503ca304404983df0c06191401d811f07da4a5c30b85db0baa38f40248e9501ee030418a8965020a1d2429e81730a3907963018645252e175402484a917ce07949d2868683cb4a5c0bfcbe709521da2043c0491c3a2594078919680771e6c9c29221240a38744658ba91e7900b617e8d46804b0a64198802509ba0e3a012c1e500260cc40fd802d010e03ac71e80250532016400280490076185430b918512162c6431b817f04b6095a0fdc3f526fa09b20f2c2990c0600b4010805900be0cbc1b38686813712141698be70136021c01641ab8c06143436f836a831b0ddc161405b8a2e1454108879d0f4a1eb4395805a82ff061419e417b8a1a0d041b7802b0f3a0cda0b7c023025e05944ef415f816a0e4a0a7c16f068d048e26b812d06ad00ae015806102d2025a08bc6450f32176c126870508ee3872078c049099614f428e862f08ee025a068c1e516ed02f649689311121026e04982d317cd00fe2068c4307062bda015c18d06de185c3224027835630c401580da8027016471e8603002609e4016829900be018419780d118ba116c228803f09c6132c0138087019203ec20b83a1010e008c0128021173614f439b869d0f4e1ed41c4855301de1fcc1cc81c6804f02741698539004e192c5ea8609061a41fc87090f121ea43dc14b90ec807f004c13c8299005a009401d8c5d08b60bcc71e806101a2016402f832f004200140988049051200fc04387990c6e319a01fc09d100a033201dc603049219243ea8355007900e6298851d0f3a1e943d687b10d3a05ea009c01308a23172009c0130072053c808403985b6053c87a4013807200fc02c80051c7a004c01d80f1201d00ee01d8fe105b6421a01dc469048e))))) (q (q (q (ReplayFast.packedGroup 6 0x115c889804300c22e4c88b889d106621c44744053a69e44840299113000a114478a911d01e601d454b8b930129014e845827b269e0bac2ff80d51e2a014c77240d59c7a30bc88b40d1815e007417a82f70106169c068845725d2444a068c01d015e0bd417b80830b4e3c5489080f325d2444c228847f223a2eac54b809588d2445a041c0450546018c9b480d10129014616d82d7001e0bac897829301064d3c84580d501be0c0402b870b01c220bc46c805081c3360c44e8f15154e445a06dc4590149035616d82d705b23d840078083269e422c06a84572226010c897860f05260094341806081ab0b5c16d91210d3601d2041c08305b60b5c16290a9001e44bc2f9829305b23d8406d8f15006a035488984571e2a44bc890849f222e114425640d581aa036e17b82f5225e0a4c05783e5008a03f41ec8aad01f64484082868f224e4ba4889845b08a244b488e8541037e333a041c2db05ae0b647b082c52152020c34d84572226003c17b82f5015e007406a804500c603669b480d793be034611781e681070b6c16b82d91ec2020c22b911301a203562048a6e80d702bc06b81df00d60432068c2db05ae0b647b0806323962d6c4ef4083801e0b5c16d912f22420b647b080832226114423f807481071a3c12a829305b60b5c16290a905b23d841758dc110e621ac3fd88370fce11ac0688f1501e6295c041832b04c6062453b40d1815e4da491f91ca819f02e425d8bba81730c5c18c8a868167037c07d80630db249441ec81bd04f9021e1f282f70c36021a052c0450406039411381ef027e277a043c645076e034a030c061095101d65f38061a44e472a02ec2c700b900fe8118469204100b61e18c92804b17c4706401380e20a5460d83051925003e007801300ea13f401680eb010e018477d80a5205a009415280b308ae407c01f8c071756249c81040b380c200941528075014a4fc4043800f09fa408c0168711204a03845d580b92041018603a84fd001e021c811802d0e22004c05293f11d2a03f407085d5204a1e240309020814b0b74043c02d0e2201d400782db014a02cc78282a5010e13f488e93f1224203845d59117017311a46078305190d029616d802d0e2201d427e800f002602cc9f88e9501fa447407085d522421e2488b806188d2018405240b385b20b6c0078f60807f00fc01640a7846e0422016c075001e00b405382ad054a186c05c80b305b902e630d82db05b23d84059ce950b9a42c443c83f10fb21912053d0b1014e2d6c91f8e1d26d20b72053c00f05b60b6405390b0815b064c0cd806c814f2d6c91f8e1d26d23d82052c5a9177901d60078075031d028e6018ae70706306204dcbab015a4d5a03ac00f058a07c2039c6430faa48cc3a780d504ed003e16382d7001e017616f900080b730341848cb280732df470e819300d9003e0128be5015e0aec74a85d527e2003c16b82df007213f41f4805b00ba03ac3888061054a3c0c0398017009609dc7c6835d0302086a039c2df05ae41445f283e900e60374134806f0906411403a810b010f1294982407581fe08dc82e8469193631141be8b0e80e700740188277037a0cfc06c4061815e0aec00e80450112070403980d880bb2f949f880af0576016c16f82d71bda003c1f4801d00c2351c02e9369008a06e406c921b00ea08bc0ef85811f1a0614836807300c614f455f93ce80eb0aec0dc801d01de01ce19c803080bb01845f280af05763a542ea82df05ae37b4007801d054a3c0c02e80730b0206047c693350096076c06c8241010e051a039c065019a0c9c0dc924f04820dfa032c017009646dc13b405d97ca02bc15d8e950baa0b7c16b8ded03fe080410180d901ae3e340c08581045e027c00b805c80c32f9405782bb1d2a175491f83ef013e4da40ff8017054a036402ec33304ed016e5dc805b110e351a02dcbb9007f1c449824025804a00b201cc2830536320c7f681a51e0500b669788791ae5003e00782d705be406a012c7111e09004e007828f05060a6c14e8fe31df60694815400fa0120b6c867400580261ba40078025002600ac1fa80890c760014098804906ae0d6c1288505005a0f541cb83390676070406d80310802111c05c402d8c0616143e683430f05003e0028131004a004c015800f018203dc07d845101120124374835704a20e4c1d98315024a2ecc03684010f56197a007c45708b618ec127925b0522003c03c402b804a004c32180590c0601240158e1d012e00b406689e900461434333840306c22b1c1bc402d804a004c0168485082100b600980250c861da42549297007d00ae01280130c8601640028049013600ac3b48455036e12a2015c5390e3a04c40158ed11a8d00ae28680650199009e5ea887926f6387446540138056115c22d8027004a00140988e3d0c06012402d84e30996004c04980c1173614f401c815d02e5004e015845708b6009c024801317a24bf470e80cc80271434013802b08b6115c5a4805b09c647bc22884cb0aa6147c01680750176009431c82790026016400281311c7a180c0248a9b0556028c0bc8bd506be0d6c1d780730ea61f145858061026e2f743ff8801116220bc425882919160172051c50d00920ffc04b40738a1a0fe41af807280bb1f143a5855f15662b84460870f0146234c8218fe90c220174178825e80e7) (ReplayFast.packedGroup 6 0x42662e870b001a0c4407283d518421d9c3718a8b232904161748f2c81eb03d4007c2eb0366003c95e40f5855a03f406a815701120f9406f80fb021a0034153826705ee0bac0d983e501ca0f5437582e481cb0bac0d98397056a01e41ab40e18cba490403c8cc881ab0ab404980571822098c06a805d18b9035602b8c1104c60ab412a809301fa00341d7805d1d9221f487980d481b7240447d88c9108240e41b18c5481b314f4287845909f1035e17581b307ca0ad41cd831300da257c0bb40a38146035662b8189191d028e18f80a318850346044808f05660e5c0fb40cf991a0c7c66a40bd98ae0c8453840b999ba0c7c64940b395420c8466d40a5814a0c7c66340a5826a3232051c757108902868ea853c812b033401091c5085d021e1be8b148107080c1078141033901fe1028215021501d610481c1035d01c61828b6680a7028c182805280c31e8c3da8698802b00546fd405d817a0c7c029405b93b60c74029d3cf1619010e0c8819700d901067d78f130306441201bca4715022abc55b81bb14cd00d678c9105005f061c0c08fd6805b1c1c0ba81630701005605e831f00b60c2400a402584aa09c40368341028d003e137800e803b1a6c6fd80bd063e0c248798c0d002b0df45f8400f80ae14241bc400d806e00d4007800d269e01848e08203261e0144050802f015e0a9410580db26d100360218879002a003400e800f014200bc05782f5006e0bdc01280831df6010c01a902d08ae407c2fb83e500d6025405c9009008212642098bab10e640843fd8656804b010c00783e5014200dc01782f500d6025400a803508ae003480f804105ee124481580b90d0612640128bab0c1a4082006c04310f20b7c00a801d001e028401780af05ea00dc17b803508ae0f940358095008600340418f030d2a186c028826304ca18fc5dc8351023a0c4c32d82b500fa0ec4016870880a302e4221402da036052c1f481811619003616f928909221f3c05c802d001a011403180d6801b07242f69075206e3c0c006804118fe21cc95d8809208a04ec099811520c9010e00780a1006e472c06a85cb04ca2d6c4ef8050806f028401a800f01be00dc18080ff0f3e0fcc93680fd054a4bca01bc035094a00da01fc27507760d040364037814200d407f80fd001e037c075802f002a0f9422b871125e609940868095006e402477d902d203e17dc1434037805e028400783e5006a03fc06f871125e60994086809501fa005416f8f03006e015480d904507d206049958b0d02d6067201bc0a1006a03f400a82df1e0600fc22b9037006e186c07f800f01be03ac01783e525e609e4132807f021a406c3fb809507d20604426838d06b61c2c214403f814200d407f80fd001e037c075802f002a0f9401f8efb205a40ac14f868b179e0994086809500662bf41d19020807f028401a80fd01d6005416f8f0320ea0a7c24d8bab208a115c02a85ed279640da01ac0a1005e02bc0078087006a00fc9a7804326d2014c5f391c10416161c0524053808a49c42c1879f13be008e01183d88087003c01f8035014200bc05780df01f649b495b83010f3e014c1f992f2807f028401a8045005e02bc007801d05ea0bdc03180d9005e003c17b80a1006a0114057803f0d362d7430d82a301662e94160403f814200d40228015007e0c7c18d8f7505464db40e78bba807f1c4401f8015001e4bcc647809304c62c9462b8375201100fe00a800f02a60b7c64783e9203500d604380a1005e02bc00a800f00864d3c03880750cea470434d8b490d3a092c0678b930f9e4ddc31c803500ba3bec01f80f3152d01d6007934f00e9021e00a8d8080e3003c02180a1003a037c0da92b706021e9c13793eb06f1010e0178015001e0bdc021869d16ba092c3e78071017200d477d902501e62a845438a5104c629c41bb9008806b0b7c781905d01e600d2038c00f1c5a00bc17a9287036a03ac02182f70d3a1f6c3e7879d04962d745a48683014200540168efb205a409404380d1203e116c2288559205211fc0388295198103462fb86b71209021e050802f015e005400e8467175600fc32e844900b2031c8e3896501a1010e021808701ab186c00783e5014200bc17a806b23960fc43ec87930c89021e0218051855a172a021c02f001e0bd490592871c5a01440178015001e00749798263008640b481290090d1a3fda021d2f304c60b7c021802d0762406c18f82b5161a021c32093ce80a3003c9058050805b03540168b7681ab0efc1de8b8881a3005483682df204d017632e844900b2154432e924100b21b141d4402f802a01740c7400d8bda40dc781907520da0a7c0c18af1005e21cc00687fb080d025600a8f8d05be3dfa035c0af00d64cd202cc0af0cba49040e2844880a30ab49794043970a0ef4647402b805601649a7403595460efc5434015801e007416b82c505b60b647b090a900a2010c06f801521160c0413d826f006a0de2029c7a7003a011407d808903820ecc1d4403581be02bc59d934f006a444c22b8005036a207201ad08b269e03ac17585ff01aa487c78a4015801e010c075805105b60b5c16c8f6100a6444c22b912100b23c542d3920b006a114423f911d1756445c2348015063e321a029d2e9051e433a021c05105b60b5c16290a905b23d8400782eb01a24d3c845827b00a6)) (q (ReplayFast.packedGroup 6 0x274a00ec075003a003c0a6414f83660c240b4414d87ea4c12096d1b3063e0c24604412b817e0f5a00ec131003a024c03a401d803a01d6007927f00e902f61e282ba803b0074006812b07be08f41e29297025a02f43cc9196825b00740959297001a0f7c11e83c5017a14f2077cac9160e2bbc59e81bb168902f60078f3d054e4c4c0ba81ae8137196c0a64075801e2a7a00ec00f026200740498d47001a0f3c9b4801d001e04c40498d4704720034022902f015609f405892f1013e015c51182a70c4a00b62418098803b00b400e800d07a204aa016c131008a003c0068d47205e38744ef83df119603ba012ca5f0a2207f200ec13101fa03ec044800f235e0a9c012801d252e04bc04d800d0262011494b80fb270a1e74097812d017a0954138800f078a00b413b85d700e904b609780c10e5102f6266814f0a3901d609880fd0d0e015c40a8b6d025e0584022815f017a04b403a89ab029f03040b9412d89c240c40a7835680eb01d41ab812d09f101d60a483f708b900760078131235e0a9c012816104aa09c407b80fd01f60224022800d003a09ac0e883d5005a0ccc0e083ad025e1e6c3b1875f0b720c4c22d8f10804b095413880f701f6011403a8e95015e00920b5c1c102e601b20b4c1b3060a278208dc11b0a7905860b090a5058a406a0b0c2db1d85027e04f80af078e0aea0afc2db05963ffc7f88719200503a681780e880130114817800882bb06cc18483031329055e02b8491216104c60078131055a12fa0a6c39d0579052e1028215020504c6098814b047a481c02b885282970ab40078f04828b4df41ea414182822a041838bfe82830c841848a5c826b4a4409a413fa4320c841848a6a827747b41908309144d04d653b830717e904ce00683af026600dc1838c2d186a2d9c1128bfe826700341d78321061228f45358a5d044a2992098c2ad001e4ca2097c53d078104ae0079304804b17540124071825601c45bd412b863e0c245af412987560b6c77b4067a78a080c9ec85d5028d003e09480672572003c4e58050822f1e6c1d6406780ce045c38e8057092204a6007812a824b049418c831b1469008e0108022822f003c033811702a6027208bc067022e07d400781290fb24a242e5412980ae12442e541178252019c09782f90922045a097c12f001a019c1e292b6825f019c00782f7092204ae2e5812982a6019a041c90b18b9019e007806701061a6a093c4311ff90496512832115b9048e58b8bc08233147c4314117801e172a041c051094a4bca033d2f3001f003c03381171395019e007811723be099c953806701c6082c33a82eb03660034091869b25121e6c3e783d5028a0494041809102323cf4226865f1dd60c4a092c00f022e477c9538067055a19ec79e4123801e045c8ef92a700ce083c101820b05d606cc944879b075a0ab479e804500bd045e0078bfd001e19d42488116823b0f140064023802e008a08bc117055a003c33a800d023a022c04882a704ce0bd4091812505d606cc775812707aa0eec619412785d606cc15a82b307360464189412585d606cc1f28127032a02040a6839b016a070c0e3412385d606cc61b81e303cd04760078117055a003408e800f0cea2ee4802811f80b6317206ac00b01a9047633a83e50cf630dc02381e301dd046e28784f882330c9c5b24117a5c2003a043cc49010e32ba089c7990a7a465a070c16109f100be0178ef3030a3c6205ed183178902ce24280b301ea02f451f920119a9025e2c28462809310cc2204047873607741ea402983d630da007c2eb03660f94006800f00520a9c156929704ce099405c81131a563cf4177817f00921c743ec8e1d012e2ea4023807d18de03847fe411585d606cc1f282b307360c9c0364049a52e05fc79e88f905d606cc1f2800d078a49047fe849d0092488411c8091235a1e7405a8031025631c2024cf3d2482317470e80970582006c02380490bba0d1c188846306ae137c8cb871f030a2c9a089c04513be40bc910823908f904262a5832113ae046a07aca2f06422c92073cc3f0d21035616085dd068d02e607382f5013312a45f3868680f3232c07789de80bb46b49954029a396003e0a9800f055a024c04c82a704ce098c79e805d01ea48942428c5d0112037c17581b307ca0034084839f07960f4c036924101aa00a415b817700f22f0c39f879b0b62144471c800d075e3b2406780b91fee08a4330831f1291035606f82eb03660f9418a811901a9042615382f704c6099c0448093011e037c17581b307ca04041ec82b7056602d403c83d500da1f345e181768203037c1f28081022603941ab86e307a903d662e8d2b02021da43478ff680bb3174049805c81ab11544ab400f81320ab404480df05d606cc1f2800d01f6003c08680af062a044c1538267016f0bac0d983570c0a032437686df07aa0ad4189409982a60bac0d9800d01aa003c07a8d2b054e317413381050212026415b80b708c607a4188807905c6181c8e8831310de1a8c4738d56813303d40848231055a0bac0d980d5001e0a9c17b809301be0f94006831517520464089831118ba3b240c2919701320d5a084c0f5020a042406a411382be1062084c2ad001e0a9c17b826304ce317469580890126023c06f83e5001a3fdc3478769020204241a780810e7e0f6429880b50395) (ReplayFast.packedGroup 6 0x1a017c22d015e29f40d8401f87ca4a9433f801d845a06c200ac0d506ad004610982db005e0102003c22d27e206c2002c007029e003c0068015003e190400882a31e7a4c149a78c11000a1eb43cf837924961cd4068837b248247e2008c01f002a001c0a7800f001a052c00e80df1bfe3cf40088b4b00e9004600a80070022041c25180a5232d007e00a8011000e003c02b877f00720a8c79e8c1127b22fac0894015800e053c007800d0192030400a82a301f60c5400f806f0c76007408088ea803f030418a80f701f60f8c1d2935f072601b200ac0c10192031c0088007029e003c0068015003e0f9401a864100ea0a941bd837905ee09949678030806b4eac41c853c803f005428f80c90176001c0a7800f001a0ebc6fd8071043a007c152825504e201d43d3837b27e204a40b0818101ce0d241d680350352121425181d3281204b44098235118616ba00fc01500224eac00380150022053c007801f0019014e09481610302039a027c35709be1b7c376845d06260f5492b8bb4803f1e1406480c70a7a007c11f92ed02160f5406e805e806b01fc0da80750f4e4fcc1bd401f818203243bf853d057e128c97692d1036a045c1ea40158022001c00a930501be14ec00f845701fe128c76480a50e922d2c0068749045a037c1f2827901d6003c60880a904ca01540868034803f00440078015000e4c1406f853b0c82030406480c7029e00343c2801f0062013c1bd837916964b3a027c0c7000e053c0608011001e005431d930501be14ec3c2801f00620f9432080c9001a4af4172814901ca0f5200ec0072609005602b8007001e4c141f280df18224af413282670c8a1804301801508b2086427d401590720072008c007029e003c006804f046203249fb801100a60a8c00a839f000a2afc38586410dfa1cd408282e30bf602141f280df18220de403687a70d461444363834923c20c42042cf3d001a13f423183cb03d20aec15e825d06ad014e02780c9000e08c4081801381be4c12008c04f01924fdc003814f001e004415180151c7a190437e8515260a30441bc879f27bd004602780c927ee08c400788571c22052c045801300220212027c0a30a62028c37e800f0c76013c003814f001a014c151808f1e7a02b424d87890e524c1460882b306f502b60078477010a38f49a7930480a7028c027810710ae126c02980848147013c045801580ae001c00782a3157e304400a8c5c8117041c251801c809f001c0a7800f018e03040b9804f05460c5455f82b100df001c00780570efe304474a801502c1013e027853100dd01d6320872f0c76034c0d883d50ebe1d8c200406f809e14bc00e4063a38e12e42ba91bd07a9018615a83dc809f001c0a780c7018205cc01c8085009e126c029cbab0549013e0608007029e031c0b9800f002600e437e80850c82003403f81b5009e0dec3cf82a50e7a2eac53e922f0721013e0b980850dfa034c1ea8359054a018c04592bc8073001c00e84a310724c1200ec057000e00341d7887d019e3b249828c1104c6095405140138c321c12003c00f0c86015c252842d001e190c009853d0a3e007406080c9018e129405d8057001a0ebc34e8b490f461f3c0a2800701f603dc0b5824f04a206cc1d68305035227744f382c912e1001e252800f0c86015c34e879d003a030400680c90f9e031c009804f00ea0e540da87850a7a051425c863f0c7200e46309031000e15ac95e805302c1013e25281b50f0a0034064800f0c86015c34e87cf028a1e7429e80c1018e18fc31c89ab00735034152806300de4ae415a804e8027007406080c9018e1294007864300ae003434e879d0f461f3c0a28075072a004c15180fb01ee30440b580530f324762009c00d003a0324252800f0c86015c34e87cf028a01d43ce80c1018e00e422d8451180e4afc0308729025e0e5c4b28785072a18e400980b7003e0524018401380a6004a030c00f0c722e4c031842a8073003c03a801d094a190c02b869d0f3a030406380610e52259401c812e80ab0b6c0568eff00aa410201cc00d003a0324252800f0c86015c34e87cf028a06d43c2879d0182031c03a83950c7e18e413c80eb054a00e415a801f009f0c4c018814916c900e613b8053009e00e2030c4a5036a1e140078075001a0074064864300ae1a743e781450f3a030406380bb0c7e18e41d780e90f32111428c84bd006201bc608827300c20532074c785072a1d2404582a4815b0b6c0d3903327963bfa045d357265601bc15a8519006213141894063854a4e9c9ab4061860a304c60a8c19228e2d8201cd1051e1e1ac4868401d95ea003c32180570546304479e84fd180e00144cf400f82620074007861d003a003c994937d1e090076098800f001a00740af80390d36018403c808b01d2018c05640e9808a064c0cd849901d1009e01390b080f301148178e1d00f100e600e80390a3e02b44f18bb8815b057c00e800f02ad01ce60c83071541018e153806300e500e601c919680cf2f54858403982be0074098800f001a1a6c0308f3d00722ee434c879d0fb605a40c9819b054e06bc1cb839b25a6019c0564169801e057c098800d1c3a14f415f82bb0baa0e5c15391d5278100e63378371074e4f641cd803882bf4b8400e414d94c23242009c013220101ce1538e810f6201ca03ac1b3060a))) (q (q (ReplayFast.packedGroup 6 0x2bac5608b2306260ad458183d114722ca200dc00100164dec10192a7001e2bec12a81ff267a092c24288f917aa1f741f2864300ae18fc31c80050a1a189c00683af0176115c22c806b045a113403e82a10de2005428f853d02360f7436482b50032006c5c38cd719a231e45c589b48037006c48080db11923004591401b8e4a1c843e281e080332a845388a2f147e2a7200ac0bb001a0ebc0088b2715822c8c59087c514a9002e00c80150002006c013827f04b2002a013c00107ca001428681971e7a0a9413282f5008602d401a400b8036006428f80150002003c32180570c720014313800d075e09fc18092a704aa09941578eef18ba00ec18e80f31922310c6468c010dea1f1446288c1108623f442887210d920d5c196800b06ca07e4635401b80320004007864300ae14f400d8707265d006e00a800f0c86001408f4019a82200548cb8019004e3bba00ac00f00020034002864300ae2aac739801b034618fc31c850d054a09fc6268263254e005422b804d0d3a152423e4015801a001402b8aab1ce6143400a800d045a001402b8aab1ce60f9400780330d2a116403e803f8a661c240ad80e0806700140068057155639cc28680468037003400d800f0c860004152803304ca001402b8aab1ce600fc0298018807f003429e80050486015c55583e50a1a0bd406583528037003c32186390c7e00041528263006614f428f8265001a001402b8aab1ce602ec1d7801b254e014c0b0820b164e276c4df8063063a0124043401b95560334026801b048639cc286822d05ea011c34a80d707aa1bb401f40478d3a1f3c1ea8047072e013a019c00d000a015c5558e73002200660028b0d063a28ba000c00100663cf400c8005001a2f5470e80bc806700cc00280668067142c0078643006614f40008f3d001a026c02b800521620f7c3ee807d0e0e0f1498982a480670004007864300ae465c260800500ca00cc2938072806700140254027830e3172000c005004e003c321805700321f7434e84a100324cf400c8bd5001e18e43218005001a01bc29e80011ce60d2401091d527f50006007801917aa190c037853d001a001428680570fba1a7422c844d00da18e402f848507be18fc13c920503fe0804150817d062614f428f83e70176015c00683af078a4774094805302c2039c32f8ac500661e9428e84cd14be0d5c1a3835d070e213c40387f9026e000409c807b02220c1c1928aec80df003400780050c8600643ee863900be2f5403280111ce6008405782a504ee04643a4406d8fba0f7c31f863907721e0c1e4815b23ba197c1894065800a28bc1838ae680bf471404a80172485012e54e8307182900fe22c91ef07a9006600290b0802b030c927400580be037c1f28015001e01b479e803f000a01940ae80550602186c928801901f2029a00cc03f000a01b4007805f01be019402a83010c3649441fa83e5002a3cf400c800d27062ea409e81b10fae012c8cb406d802a017c0fa8065000a4bca01fc065000a00fa032c05f00ca12945ae4065801e017c936861b2572037c1f28015000a0034032823725aa2fcc5d2808d04c2045405a82c080cb003c02f84a725720054002937d174a01940418019270604641609197274e14f2032c01515e9017e007800503f63c12025cb0900960c5c18d8a948097048c025831f1525012e5698523177d00fe136800e802b003c00a800503f50056002800f001a005401f804b07ca017c07e80650c362fcc924826d00aa00bc95e406581be0154180405f846e037c943804504da01541808aab07b2186c0cf9250809708dc06f83e5257249b433a861b17e601b40a18046807f005406f83e5000a075c007800d009608c405f81dd018a00fc180926d00a900fe30d8241007d012e00a800503ae003c006804b25e501561379412809749b495c80af094e031c252936d0e862d743c2879d0f9e497c1ea8601072e0d5c1b68557233e25940b891d8804b1b640294015800a3c12009c00f0efe4662002c005047a4dec00783f500ae004c00a800f0efe03c40064013802605540124031985a30d41648b66804b0304007800507ea08f49bd879507be1dfc9c2879d252e004c0a98031054a00341a4804b1d2a04bc8ea8024806303dc0408314804b05cc9ab91390e5100560fa82a31821004e002800f07ea0054009800d0efe054c0784015a6fa0012009c0130126503406380c10509004e0028153000a4a5c11e937b07ea0f7c0078031011203dc3bf8e95025e1e54095800f000a0fd411e937b00621e543bf8e9507be039c00a9297025e05849c2879d0f724de405d8013030a1d2406080f7011e022401281730a3a01b430c83930c8a18041ab4031819200149c287b9252e4de411e937b017600548ee80530025005608e8004802703bc009830915da2bcc57182230aca1984487401381de0c2455d4005800a00c400a801325ad005600281550062053c00282370126003c00681a304fe46dc1c5818b042205940b38055054a099c00a86410e6a01d41ab838506f1005602b8645257a2aac300801480ab00140c58211012608dc8db8c4d001e010615280398c36051a018c005012600c457a403582a20aa2018c005012607cc252800f0c86015c0028093046e18e434e807f250e06d43c2879d02c60374a0682a5028e01941c04007a4b6) (ReplayFast.packedGroup 5 0x3ff405a805c8033004c006800b0002001400188f9078a05fc059934a8027002c02b800300020014007800d00260a8c02282fd0efe4e92009c2a5001a002c1e2805700060004002800f0efe02e43b791a8800f0a8c003400b800200148e54007a69e05fa001c001000a351c94b80050002351c1ef800d0006001c903871d0fb2387410180791e7a05fc04d84fd074e120c637807c800f003c00182a3000a00046a383df001a015c0038f3d18ba13f400582390efe004c0bf93d90736120c8d68480801700141878d47001a04ec1be8135157e0f3c084800a800f00140008057001e000c6a383df001a0114817809f000e08e41e79369016202ac8d684810059001e00680051a8e0f7c03c4003800a00046a3800313d21c7409d80071dde31740c3800a800f00040028d4700061c7409d800f0c76003415280190022001c02940199ce60d24010846504ed000e00180050002351c1ef800f001a006411c82a51e7a006c0118191035e087c1cd8038804731348db8038803708e41ef91fd245a00e200cc003000a00046a3800d02763bbc62e8187079e002e0028d47001a0f141e8813305c20062001c0bb000a00046a380030a3e002c91087d30033001409f8d47001a0ebc1e783c5026605043308037060e00c40d68b6680170014000830f0006003409d800b02c2014c1be8349014204d2005c0051a8e00341e291dc800700140008d4707be003c001813b047247f491680408007001400680111ce602bc0948161030e1d22000c00100320004007800b054647040718203001a3b4c3218057004618fc31c80050a1a000c00d8159004d006e007800b00020a8c9a786430c7218fc57d800318ba470403480e304060014286919700360dcc02d402780020014007800b0056190c31c863f05462bec0018105269e4704034820f23be0034769850d004e05e40488199044e0c440878033248200a42314033856a0e5c5d78312805300341ea87811ce20b8a013c53d00c615ac2318097206201841ea401b841e080c151811906d202440d08121044d000e00691df2382038c5d4934f041e015c0118005001e00ac1f2850d186e00a403c8e73008a000c113801b08ba1a5403e816d00ae00fa00dc0590986495a005c001001600663ed92dc80170004005824b090a23e45ea800f0c7e18e432180050a1a00341d7937b267a07fc1008203254e006c7778c5d003203b40138033030201dc18884e509ce041417185fb168e21bc4738035170e335c0ec86d4806b0ebc0f0837d16d60f440ec8c588067147c1d78b2715822c8c2198b2107d6471c1e292410ab5009e15780050a1a00348cb8799030e)) (q (ReplayFast.packedGroup 4 0x5409283e51ce60024008401584061f64286863d0c6e19d495391c1042e152400b886c8027000c1f2800b001e0004002800d1226004c33a809d155639cc008801d00a5002e006800500ae000c5558e73000e000404e800b2352014c101937b0249002e00780010016001c00180190c3600340028057155639cc1168015252e0f7c3ee824b00fa115c35c80d88033015c007800d06020bf4101937b002b191c1e2876e8013232c004401380260c7418c8ad28027001451683171449002e006800500ae000c5558e73001e0004136809d000e1f741259297240a12140ff820304664a9c22c822d089a156400a40078002001402840038002001425f4001800a000400380030e3a472a001c00f000e000c1f28001000a00340098f3d0032002c94b920702fe080c33f934f03620e749208ffd0a624caa00cc0131e7a003c00386410c76000c1f28001000a002c94b92070fb205fc101867f269e09940f6873d0df21bf492b81268027003c003800307ca0004002800d00f20a940059297002600bc00f80988027001400080f5001a003c003800500060f9403c86410c7614340088e7315561e7c33c803c800f001c94b800a800f000c0008005001e004c003800b003208e40098f3d00060a940078001000a00343bf817f078a0bd41f292410582) (q (ReplayFast.packedGroup 3 0x1c00587d900060f940048001000a1434007800d252e19d431e8637013a3cf477782170d822ea40d8807d232e317437e818705362b6c1858ad680170004007826d0012000c0039297001e002c29e8001174a001404e8eef1e7a003462e829b00220c440c08ad480230f141a491d505822e7c30d86c0801700240028001000e02747779197252e317414d8a828013000c1f2800b001e0004002800d00261f649028015024a005c73980090022014c397822d00aa01f200bc001000a0034007800b0006004c3ec9205002a049410183e5004202bc768802505fe0d24232401180020014006800f0016000c00987d9240a) (ReplayFast.packedGroup 1 0xa003c0008003000e2964489400780062f5400340038002000c00285ca8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31763 : (runProg 6 (evenMask 217) (s31763,get4 s31763 0) p31763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h82 h88 h90 h92 h100 h102 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R (R Z7200 u82 82) u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R Z4588 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5452,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z6252,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3661,(R Z7338 u92 92),(R Z165 u36 36)⟩,⟨Z974,Z4846,Z974,Z974⟩,⟨Z2028,Z5702,Z2028,Z2028⟩,⟨Z2855,Z6558,Z2855,Z2855⟩⟩,⟨⟨Z397,Z3863,(R Z7678 u92 92),Z397⟩,⟨(R Z1180 u88 88),Z4990,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2197,Z5864,Z2197,Z2197⟩,⟨(R u127 Z3056 127),(R Z6761 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,Z4184,(R Z7851 u118 118),Z579⟩,⟨Z1412,(R (R Z5152 u36 36) u100 100),Z1412,Z1412⟩,⟨(R u102 Z2388 102),Z6088,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3222,(R Z7044 u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3465,(R Z7239 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4732,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),Z5486,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),Z6328,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3716,(R Z7423 u92 92),(R u1 Z201 1)⟩,⟨Z990,(R (R Z4866 u36 36) u100 100),Z990,Z990⟩,⟨(R u102 Z2070 102),Z5739,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6604,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3980,(R Z7716 u118 118),(R u65 Z440 65)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R (R Z5016 u36 36) u100 100),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2248,Z5958,Z2248,Z2248⟩,⟨Z3092,Z6896,Z3092,Z3092⟩⟩,⟨⟨(R Z614 u92 92),Z4328,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1491,Z5211,Z1491,Z1491⟩,⟨Z2465,Z6134,Z2465,Z2465⟩,⟨(R u127 Z3251 127),Z7103,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7260 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z794 79),Z4757,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1899 102),Z5597,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2688,Z6440,Z2688,Z2688⟩⟩,⟨⟨(R u102 Z277 102),Z3758,Z7583,(R u102 Z277 102)⟩,⟨(R Z1074 u86 86),(R (R Z4911 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2116 106),(R (R Z5767 u36 36) u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2955 113),Z6656,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4034,(R Z7761 u118 118),(R u90 Z488 90)⟩,⟨Z1274,Z5053,Z1274,Z1274⟩,⟨Z2300,Z6002,Z2300,Z2300⟩,⟨(R Z3122 u92 92),Z6917,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),Z4468,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,Z5264,Z1516,Z1516⟩,⟨(R u49 Z2511 49),(R Z6182 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),Z7140,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z7278 u82 82),(R u65 Z116 65)⟩,⟨Z941,(R (R Z4803 u36 36) u100 100),Z941,Z941⟩,⟨(R (R u102 Z1974 102) u118 118),Z5646,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u22 Z2768 22),(R Z6480 u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3799,(R Z7660 u92 92),(R u79 Z335 79)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4936,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R u106 Z2175 106),Z5823,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z3003 106),Z6699,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4104,(R Z7810 u118 118),(R u15 Z519 15)⟩,⟨Z1364,(R (R Z5092 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2352,(R Z6035 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3164 127),(R Z6990 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,Z4542,Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5306,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6212 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3316,(R (R Z7176 u82 82) u92 92),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R (R Z7227 u82 82) u92 92),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),Z4648,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨Z2594,Z6268,Z2594,Z2594⟩⟩,⟨⟨Z173,Z3668,Z7348,Z173⟩,⟨Z978,Z4851,Z978,Z978⟩,⟨Z2039,(R (R Z5711 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2871,Z6567,Z2871,Z2871⟩⟩,⟨⟨(R Z403 u88 88),Z3873,(R (R Z7683 u92 92) u118 118),(R Z403 u88 88)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5000,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2212,Z5869,Z2212,Z2212⟩,⟨Z3068,Z6783,Z3068,Z3068⟩⟩,⟨⟨Z587,Z4210,Z587,Z587⟩,⟨(R Z1416 u26 26),(R (R Z5156 u36 36) u100 100),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u106 Z2393 106),Z6100,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3227 u118 118),(R Z7048 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,(R Z7244 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4738,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1808,Z5497,Z1808,Z1808⟩,⟨Z2665,(R Z6342 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z213 1),Z3726,(R Z7442 u118 118),(R u1 Z213 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4890,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2081 u100 100),Z5743,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2920 49),Z6620,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3992,Z7723,(R u65 Z449 65)⟩,⟨(R u24 Z1202 24),(R (R Z5020 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5964 u82 82),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3097,(R (R Z6905 u82 82) u92 92),Z3097,Z3097⟩⟩,⟨⟨Z618,Z4352,Z618,Z618⟩,⟨Z1496,Z5219,Z1496,Z1496⟩,⟨Z2476,Z6144,Z2476,Z2476⟩,⟨(R u127 Z3255 127),(R Z7112 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3581,(R Z7265 u82 82),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4766,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z5604,Z1923,Z1923⟩,⟨(R Z2696 u100 100),(R Z6454 u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u102 Z288 102),Z3762,(R Z7635 u92 92),(R u102 Z288 102)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4918,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨(R u106 Z2163 106),(R (R Z5777 u36 36) u100 100),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2965,Z6670,Z2965,Z2965⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4046,(R Z7774 u118 118),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 Z1320 90),Z5058,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2313,Z6012,Z2313,Z2313⟩,⟨(R u63 Z3126 63),Z6933,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨Z1530,(R (R Z5269 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2524 49),(R Z6190 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R Z7150 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R Z7283 u82 82),(R u65 Z127 65)⟩,⟨Z951,Z4811,Z951,Z951⟩,⟨Z1978,Z5651,Z1978,Z1978⟩,⟨(R u63 Z2820 63),(R Z6492 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z349,Z3827,(R (R Z7665 u92 92) u118 118),Z349⟩,⟨(R u22 Z1096 22),Z4958,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u106 Z2179 106),Z5827,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6712 u118 118),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4130,Z7823,(R u79 Z544 79)⟩,⟨(R Z1388 u92 92),Z5100,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6044,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3183,(R Z7007 u118 118),Z3183,Z3183⟩⟩,⟨⟨Z716,Z4552,Z716,Z716⟩,⟨(R u24 Z1617 24),Z5310,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2540 113),(R Z6222 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z7184 u82 82),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3439,(R (R Z7231 u82 82) u92 92),(R u1 Z13 1)⟩,⟨(R u79 Z752 79),Z4692,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5467 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2606 49),Z6284,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z181,Z3691,Z7378,Z181⟩,⟨(R u24 Z982 24),Z4856,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5715 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2880,Z6579,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z411 1),Z3880,Z7693,(R u1 Z411 1)⟩,⟨(R u24 Z1190 24),Z5006,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2219,(R Z5886 u82 82),Z2219,Z2219⟩,⟨Z3080,(R Z6826 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z595,(R (R Z4216 u36 36) u100 100),Z595,Z595⟩,⟨Z1468,Z5182,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6108,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7056 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z7250 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4745,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),Z5505,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2671 u36 36),Z6412,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7472 u118 118),(R u65 Z227 65)⟩,⟨(R u22 Z1025 22),Z4899,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2104 u42 42),Z5749,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2930 49),Z6632,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,Z4003,(R Z7732 u118 118),Z459⟩,⟨(R Z1260 u26 26),Z5044,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 Z2271 106),Z5980,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3108,(R Z6909 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z632 15),Z4364,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u22 Z1502 22),Z5245,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2497,(R Z6162 u118 118),Z2497,Z2497⟩,⟨(R u127 Z3259 127),(R Z7117 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R (R Z7270 u82 82) u118 118),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4774 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1957 102),(R (R Z5609 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2700,(R Z6461 u92 92),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R Z7647 u92 92),(R u15 Z308 15)⟩,⟨(R u22 Z1083 22),Z4925,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u106 Z2167 106),(R (R Z5781 u36 36) u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6676,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u90 Z499 90),Z4072,(R Z7785 u118 118),(R u90 Z499 90)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5065,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2339,(R Z6022 u118 118),Z2339,Z2339⟩,⟨(R u63 Z3138 63),(R Z6944 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z690,Z4512,Z690,Z690⟩,⟨(R u90 Z1539 90),(R (R Z5275 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2528 113),(R Z6198 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),Z7159,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z139,Z3639,(R (R Z7288 u82 82) u118 118),Z139⟩,⟨Z965,(R (R Z4828 u36 36) u100 100),Z965,Z965⟩,⟨Z1990,(R (R Z5666 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u127 Z2837 127),Z6524,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z369 24),Z3843,(R Z7669 u92 92),(R u24 Z369 24)⟩,⟨(R u24 Z1136 24),Z4964,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u106 Z2183 106),Z5853,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3018,(R Z6731 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),Z4146,Z7834,(R u79 Z555 79)⟩,⟨Z1393,Z5125,Z1393,Z1393⟩,⟨Z2377,Z6066,Z2377,Z2377⟩,⟨Z3194,(R Z7029 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z721,(R (R Z4568 u36 36) u100 100),Z721,Z721⟩,⟨(R (R Z1654 u88 88) u92 92),Z5432,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2544 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,(R (R Z7190 u82 82) u92 92),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R (R Z7235 u82 82) u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),Z4712,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5471 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z6304 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3701,(R Z7390 u118 118),(R Z190 u100 100)⟩,⟨Z986,(R (R Z4862 u36 36) u100 100),Z986,Z986⟩,⟨(R u102 Z2059 102),Z5729,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6588,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z424 1),Z3885,Z7707,(R u1 Z424 1)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5010,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2238,Z5942,Z2238,Z2238⟩,⟨Z3086,(R Z6876 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z606,Z4248,Z606,Z606⟩,⟨Z1479,Z5191,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6124 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z7077,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R Z7256 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z790 79),Z4750,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1892 u38 38),Z5587,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2680,Z6426,Z2680,Z2680⟩⟩,⟨⟨Z244,Z3742,(R Z7484 u118 118),Z244⟩,⟨Z1069,Z4903,Z1069,Z1069⟩,⟨(R u106 Z2110 106),(R (R Z5763 u36 36) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2946 113),Z6644,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4010 u36 36) u100 100),(R Z7752 u118 118),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1267 90),Z5049,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 Z2284 106),Z5992,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3118,(R Z6913 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4432 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1509 22),Z5257,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2504,(R Z6170 u82 82),Z2504,Z2504⟩,⟨Z3264,Z7123,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R Z7274 u82 82),(R u1 Z101 1)⟩,⟨Z935,Z4783,Z935,Z935⟩,⟨(R u102 Z1965 102),(R (R Z5616 u36 36) u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2739 113),(R Z6470 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3793,(R Z7655 u92 92),(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4932,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨(R u106 Z2171 106),(R (R Z5785 u36 36) u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u90 Z2995 90),Z6687,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4084 u36 36) u100 100),(R Z7792 u118 118),(R u106 Z503 106)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5071,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2345,Z6028,Z2345,Z2345⟩,⟨(R u127 Z3153 127),(R Z6977 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,Z4534,Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5299,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6204 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3297 127),(R Z7168 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z158,Z3645,Z7296,Z158⟩,⟨Z970,Z4836,Z970,Z970⟩,⟨Z2016,(R (R Z5670 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u127 Z2847 127),Z6540,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z386,Z3854,(R Z7673 u92 92),Z386⟩,⟨Z1171,Z4986,Z1171,Z1171⟩,⟨(R u106 Z2187 106),Z5857,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3045 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,Z4172,(R Z7842 u118 118),Z565⟩,⟨Z1402,Z5144,Z1402,Z1402⟩,⟨(R u106 Z2381 106),Z6079,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3199,(R Z7037 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4578 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z6234,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R Z7195 u82 82),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R Z7201 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z4628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5454 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z6256,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3663,(R Z7339 u92 92),(R Z166 u36 36)⟩,⟨(R u24 Z975 24),Z4847,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2029,Z5703,Z2029,Z2029⟩,⟨Z2859,Z6560,Z2859,Z2859⟩⟩,⟨⟨(R Z400 u88 88),Z3864,(R Z7679 u92 92),(R Z400 u88 88)⟩,⟨(R u24 (R u22 Z1183 22) 24),(R (R Z4992 u36 36) u100 100),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2198,Z5865,Z2198,Z2198⟩,⟨(R u127 Z3057 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z580,Z4188,(R Z7852 u118 118),Z580⟩,⟨Z1413,(R (R Z5153 u36 36) u100 100),Z1413,Z1413⟩,⟨(R u102 Z2389 102),Z6092,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3224 u118 118),(R Z7045 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7240 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4733,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),Z5487,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),Z6330,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R Z7429 u92 92),(R u1 Z206 1)⟩,⟨Z1006,(R (R Z4867 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u102 Z2071 102),Z5740,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2912,Z6608,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),Z3982,Z7718,(R u65 Z441 65)⟩,⟨(R u24 Z1199 24),(R (R Z5017 u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2249,Z5960,Z2249,Z2249⟩,⟨Z3094,(R Z6899 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4330 u36 36) u100 100),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1493,(R (R Z5212 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2466,Z6136,Z2466,Z2466⟩,⟨(R u127 Z3252 127),(R Z7109 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7261 u82 82),(R u1 Z45 1)⟩,⟨Z810,(R (R Z4758 u36 36) u100 100),Z810,Z810⟩,⟨(R u102 Z1900 102),(R (R Z5598 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2691,(R Z6444 u118 118),Z2691,Z2691⟩⟩,⟨⟨(R u102 Z282 102),Z3759,Z7592,(R u102 Z282 102)⟩,⟨Z1075,Z4915,Z1075,Z1075⟩,⟨(R u106 Z2119 106),(R (R Z5774 u36 36) u100 100),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4036,(R Z7766 u118 118),(R u106 Z489 106)⟩,⟨Z1277,Z5054,Z1277,Z1277⟩,⟨Z2302,Z6006,Z2302,Z2302⟩,⟨(R Z3123 u92 92),(R Z6920 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z659 79),Z4470,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1520 22),Z5265,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2514 49),(R Z6184 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z7141,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R Z7279 u82 82),(R u65 Z117 65)⟩,⟨Z948,Z4808,Z948,Z948⟩,⟨(R (R u102 Z1975 102) u118 118),Z5647,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z2774 u38 38),(R Z6484 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,(R Z7661 u92 92),(R u79 Z340 79)⟩,⟨(R u22 Z1093 22),Z4954,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u106 Z2176 106),Z5824,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u90 Z3004 90),(R Z6704 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4108,(R Z7817 u118 118),(R u15 Z531 15)⟩,⟨Z1366,Z5094,Z1366,Z1366⟩,⟨Z2358,(R Z6036 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3165 127),Z6996,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z711,Z4544,Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5307,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6214 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7177 u82 82),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R (R Z7228 u82 82) u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z4676,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5461,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2595 49),Z6272,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z175,Z3670,(R Z7351 u118 118),Z175⟩,⟨Z979,Z4853,Z979,Z979⟩,⟨Z2040,(R (R Z5712 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u24 Z2872 24),Z6568,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z404 u88 88),Z3874,(R Z7684 u92 92),(R Z404 u88 88)⟩,⟨(R u24 Z1187 24),Z5001,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2214,Z5870,Z2214,Z2214⟩,⟨Z3071,(R Z6791 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z588,Z4212,Z588,Z588⟩,⟨(R Z1418 u26 26),Z5167,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u102 Z2394 102),(R Z6102 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3228 u118 118),(R Z7049 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R Z7245 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4739,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),Z5499,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2668 u36 36),(R Z6344 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3727,Z7448,(R u65 Z221 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4892,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2083,Z5746,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6624 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4000,(R Z7725 u118 118),(R u65 Z450 65)⟩,⟨(R u24 Z1207 24),Z5030,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R Z2264 u36 36) u42 42),Z5968,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3099,(R Z6906 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z619 15),Z4354,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1497,Z5221,Z1497,Z1497⟩,⟨Z2477,Z6148,Z2477,Z2477⟩,⟨(R u127 Z3256 127),(R Z7113 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3582,(R Z7266 u82 82),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4769,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1951 102),Z5605,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2697 u100 100),(R Z6456 u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u102 Z291 102),Z3763,(R Z7637 u92 92),(R u102 Z291 102)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4919,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨(R u106 Z2164 106),(R (R Z5778 u36 36) u100 100),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2966,Z6671,Z2966,Z2966⟩⟩,⟨⟨Z496,Z4048,(R Z7780 u118 118),Z496⟩,⟨(R u90 Z1321 90),Z5061,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2317,Z6014,Z2317,Z2317⟩,⟨(R u63 Z3127 63),(R Z6934 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z678,Z4500,Z678,Z678⟩,⟨(R u90 Z1532 90),(R (R Z5271 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2525 113),(R Z6194 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z7151,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R Z7284 u82 82),(R u65 Z128 65)⟩,⟨Z952,Z4812,Z952,Z952⟩,⟨Z1983,(R (R Z5653 u36 36) u100 100),Z1983,Z1983⟩,⟨(R u63 Z2821 63),Z6496,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z353,Z3829,(R Z7666 u92 92),Z353⟩,⟨Z1129,Z4960,Z1129,Z1129⟩,⟨(R u106 Z2180 106),Z5828,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u90 Z3009 90),(R Z6714 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z545 79),Z4132,(R Z7825 u118 118),(R u79 Z545 79)⟩,⟨(R Z1389 u92 92),(R (R Z5117 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6052,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3188,Z7017,Z3188,Z3188⟩⟩,⟨⟨Z717,(R (R Z4557 u36 36) u100 100),Z717,Z717⟩,⟨Z1629,Z5311,Z1629,Z1629⟩,⟨Z2541,(R Z6224 u82 82),Z2541,Z2541⟩,⟨Z3325,(R Z7185 u82 82),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3452,(R (R Z7232 u82 82) u92 92),(R u1 Z15 1)⟩,⟨(R u79 Z753 79),Z4696,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5468 u36 36) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),(R Z6286 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z184,Z3696,(R Z7381 u118 118),Z184⟩,⟨(R u24 Z983 24),Z4857,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5716 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2891,Z6580,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R Z7695 u118 118),(R u1 Z414 1)⟩,⟨(R u24 Z1191 24),Z5007,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2224,Z5890,Z2224,Z2224⟩,⟨Z3082,(R (R Z6827 u92 92) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z600,Z4224,Z600,Z600⟩,⟨Z1470,Z5187,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6112,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),Z7063,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z7252 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z4747,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,Z5506,Z1817,Z1817⟩,⟨(R Z2672 u36 36),Z6416,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,Z7474,(R u65 Z232 65)⟩,⟨Z1063,Z4900,Z1063,Z1063⟩,⟨(R Z2105 u42 42),Z5750,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2932 49),Z6634,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z460,Z4004,Z7736,Z460⟩,⟨(R u90 Z1262 90),Z5045,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2272 106),(R Z5982 u92 92),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3109,(R Z6910 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z634 15),Z4368,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,Z5254,Z1503,Z1503⟩,⟨Z2501,(R Z6164 u118 118),Z2501,Z2501⟩,⟨(R u127 Z3260 127),Z7119,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R Z7271 u82 82),(R u1 Z91 1)⟩,⟨(R Z888 u26 26),Z4776,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1959 102),(R (R Z5612 u36 36) u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2706 49),(R Z6464 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,(R Z7652 u92 92),(R u15 Z309 15)⟩,⟨(R u22 Z1085 22),Z4926,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u106 Z2168 106),(R (R Z5782 u36 36) u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6680,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z500 106),Z4076,Z7786,(R u106 Z500 106)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5068,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2342,(R Z6023 u118 118),Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z6973 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,(R (R Z4514 u36 36) u100 100),Z692,Z692⟩,⟨(R u90 Z1545 90),(R (R Z5276 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2529 113),(R Z6200 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R Z7161 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R Z7289 u82 82),Z141⟩,⟨Z966,Z4830,Z966,Z966⟩,⟨Z1996,(R (R Z5667 u36 36) u100 100),Z1996,Z1996⟩,⟨(R u127 Z2840 127),(R Z6526 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3847,(R Z7670 u92 92),(R u24 Z372 24)⟩,⟨Z1148,Z4965,Z1148,Z1148⟩,⟨(R u106 Z2184 106),Z5854,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 Z3024 63),(R Z6746 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4152 u36 36) u100 100),(R Z7835 u118 118),(R u79 Z556 79)⟩,⟨Z1399,Z5126,Z1399,Z1399⟩,⟨Z2378,Z6068,Z2378,Z2378⟩,⟨Z3196,(R Z7032 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z722,(R (R Z4570 u36 36) u100 100),Z722,Z722⟩,⟨(R Z1656 u88 88),Z5439,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2545 49),(R Z6230 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,(R Z7191 u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R (R (R Z7236 u82 82) u92 92) u118 118),(R u65 Z21 65)⟩,⟨Z758,Z4716,Z758,Z758⟩,⟨Z1782,(R (R Z5472 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u113 Z2624 113),Z6310,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3703,Z7391,(R Z191 u100 100)⟩,⟨(R u24 Z987 24),(R (R Z4863 u36 36) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z2060 102),Z5730,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6592,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3902,Z7708,(R u1 Z426 1)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5011,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2240,Z5950,Z2240,Z2240⟩,⟨Z3087,(R Z6881 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z609,Z4320,Z609,Z609⟩,⟨Z1481,Z5192,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6125,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z7078,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3555,(R Z7257 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z791 79),Z4751,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1893 u38 38),(R (R Z5588 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2682,Z6428,Z2682,Z2682⟩⟩,⟨⟨Z247,Z3745,(R Z7486 u118 118),Z247⟩,⟨(R Z1070 u86 86),Z4906,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2112 106),(R (R Z5764 u36 36) u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2947 113),(R Z6648 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4012 u36 36) u100 100),Z7754,(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1268 90),Z5050,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2287,Z5996,Z2287,Z2287⟩,⟨(R Z3119 u92 92),(R Z6914 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R (R Z5258 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2505,(R Z6172 u82 82),Z2505,Z2505⟩,⟨(R u63 Z3265 63),Z7124,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R Z7275 u82 82),(R u1 Z103 1)⟩,⟨Z938,Z4800,Z938,Z938⟩,⟨(R u102 Z1968 102),Z5628,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2744 113),(R Z6472 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3794,(R Z7656 u92 92),(R u79 Z328 79)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4933,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨(R u106 Z2172 106),(R (R Z5786 u36 36) u100 100),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2997 106),Z6688,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4092,(R Z7796 u118 118),(R u106 (R u90 Z504 90) 106)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5072,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2347,Z6030,Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R Z6978 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,Z4536,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5300,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6206 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),Z7169,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z162,Z3647,Z7302,Z162⟩,⟨(R u24 Z971 24),Z4837,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2024,Z5693,Z2024,Z2024⟩,⟨(R u127 Z2849 127),Z6544,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z390,Z3858,(R Z7674 u92 92),Z390⟩,⟨(R Z1176 u88 88),Z4987,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2188 106),Z5859,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 Z3049 127),(R Z6753 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z568,Z4176,(R Z7844 u118 118),Z568⟩,⟨Z1403,Z5145,Z1403,Z1403⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6080,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3200,(R Z7038 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4580 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5446,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6236,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,(R Z7197 u82 82),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R Z7220 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z4636,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5456,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z6260,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3665,(R Z7340 u92 92),(R Z167 u36 36)⟩,⟨(R u24 Z976 24),Z4848,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2030,Z5705,Z2030,Z2030⟩,⟨(R u24 Z2866 24),(R Z6563 u118 118),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z401,Z3866,(R (R Z7680 u92 92) u118 118),Z401⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4997,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2203,Z5867,Z2203,Z2203⟩,⟨(R u127 Z3061 127),Z6776,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z581,Z4196,Z581,Z581⟩,⟨Z1414,(R (R Z5154 u36 36) u100 100),Z1414,Z1414⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6096 u118 118),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R Z3225 u118 118),(R Z7046 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7241 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4734,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),Z5494,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),Z6332,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R (R Z7432 u92 92) u118 118),(R u1 Z207 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4879,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z2072 102),Z5741,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2914 49),Z6612,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3984,Z7719,(R u65 Z446 65)⟩,⟨(R u24 Z1200 24),(R (R Z5018 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2252,(R Z5962 u82 82),Z2252,Z2252⟩,⟨Z3095,(R Z6901 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4332 u36 36) u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1494,Z5214,Z1494,Z1494⟩,⟨Z2467,Z6140,Z2467,Z2467⟩,⟨(R u127 Z3253 127),(R Z7110 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R (R Z7263 u82 82) u118 118),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4764,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1906 102),Z5600,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2694 u100 100),Z6447,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z284,Z3760,Z7623,Z284⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4916,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2125,(R (R Z5775 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6664,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4038,(R Z7768 u118 118),(R u90 Z491 90)⟩,⟨Z1280,Z5055,Z1280,Z1280⟩,⟨Z2303,Z6008,Z2303,Z2303⟩,⟨Z3124,Z6929,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4476 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1527 90),Z5266,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2515 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R Z7143 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R (R Z7281 u82 82) u118 118),(R u65 Z118 65)⟩,⟨Z949,Z4809,Z949,Z949⟩,⟨(R (R u102 Z1976 102) u118 118),Z5648,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2806,(R (R Z6488 u92 92) u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3814,(R Z7662 u92 92),(R u79 Z343 79)⟩,⟨(R u22 Z1094 22),Z4955,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u106 Z2177 106),Z5825,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z3005 106),Z6708,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4116,Z7818,(R u79 Z539 79)⟩,⟨Z1367,Z5098,Z1367,Z1367⟩,⟨Z2364,Z6038,Z2364,Z2364⟩,⟨(R u127 Z3166 127),(R Z6999 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z714,Z4548,Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5308,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6216 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7181 u82 82),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R (R Z7229 u82 82) u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z4680,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5462,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2597 49),Z6276,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z178,Z3686,Z7357,Z178⟩,⟨Z980,Z4854,Z980,Z980⟩,⟨Z2050,(R (R Z5713 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u24 Z2875 24),Z6572,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z405 u88 88),Z3875,(R (R Z7685 u92 92) u118 118),(R Z405 u88 88)⟩,⟨(R u24 Z1188 24),(R (R Z5002 u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2217,Z5871,Z2217,Z2217⟩,⟨Z3073,(R Z6822 u92 92),Z3073,Z3073⟩⟩,⟨⟨Z590,(R (R Z4213 u36 36) u100 100),Z590,Z590⟩,⟨(R Z1420 u26 26),Z5178,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2401,(R Z6103 u82 82),Z2401,Z2401⟩,⟨(R Z3229 u118 118),(R (R Z7051 u82 82) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R (R Z7246 u82 82) u118 118),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4740,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),Z5503,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,Z6348,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z225 65),Z3729,Z7456,(R u65 Z225 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4897,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2095,Z5747,Z2095,Z2095⟩,⟨(R u49 Z2926 49),Z6627,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4001,(R Z7728 u118 118),(R u65 Z452 65)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨(R (R Z2266 u36 36) u42 42),Z5972,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3100,(R Z6907 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z621 15),Z4356,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z5236,Z1499,Z1499⟩,⟨Z2478,Z6152,Z2478,Z2478⟩,⟨(R u127 Z3257 127),(R Z7114 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,(R Z7267 u82 82),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4772,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1954 102),Z5606,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2698 u100 100),(R Z6458 u92 92),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z294 u86 86),Z3764,(R Z7639 u92 92),(R Z294 u86 86)⟩,⟨(R u22 Z1081 22),Z4920,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u106 Z2165 106),(R (R Z5779 u36 36) u100 100),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2976,Z6672,Z2976,Z2976⟩⟩,⟨⟨(R u90 Z497 90),Z4052,Z7782,(R u90 Z497 90)⟩,⟨(R u90 Z1324 90),Z5062,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2318,Z6015,Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z6935,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z684,Z4504,Z684,Z684⟩,⟨(R u90 Z1533 90),(R (R Z5273 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2526 113),(R Z6195 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z7155,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R (R Z7285 u82 82) u118 118),(R u65 Z129 65)⟩,⟨Z960,Z4826,Z960,Z960⟩,⟨Z1984,Z5659,Z1984,Z1984⟩,⟨(R u63 Z2826 63),Z6500,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3830,(R Z7667 u92 92),(R u24 Z365 24)⟩,⟨(R u24 Z1130 24),Z4962,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2181 106),Z5832,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6726,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4140,Z7826,(R u79 Z550 79)⟩,⟨(R Z1390 u92 92),Z5122,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2375 106),(R Z6054 u92 92),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3189,(R Z7020 u118 118),Z3189,Z3189⟩⟩,⟨⟨Z719,(R (R Z4560 u36 36) u100 100),Z719,Z719⟩,⟨Z1648,Z5312,Z1648,Z1648⟩,⟨(R u49 Z2542 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R (R Z7186 u82 82) u118 118),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R (R Z7233 u82 82) u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),Z4704,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5469 u36 36) u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2621 113),(R Z6288 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z188,Z3697,Z7383,Z188⟩,⟨Z984,Z4858,Z984,Z984⟩,⟨(R (R Z2056 u36 36) u38 38),Z5726,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2902,Z6584,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z415 1),Z3882,Z7700,(R u1 Z415 1)⟩,⟨(R u24 Z1192 24),Z5008,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2236,Z5918,Z2236,Z2236⟩,⟨Z3083,(R Z6837 u118 118),Z3083,Z3083⟩⟩,⟨⟨Z602,Z4242,Z602,Z602⟩,⟨Z1471,Z5188,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6120,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),Z7064,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R Z7254 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),Z4748,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5507,Z1871,Z1871⟩,⟨(R Z2673 u36 36),Z6420,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,Z7480,(R u65 Z237 65)⟩,⟨Z1064,Z4901,Z1064,Z1064⟩,⟨(R Z2107 u42 42),Z5751,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2940 113),Z6636,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4006,Z7743,(R Z481 u42 42)⟩,⟨(R u90 Z1264 90),Z5046,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u106 Z2280 106),(R Z5984 u92 92),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3111,(R Z6911 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z645 79),Z4426,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,Z5255,Z1504,Z1504⟩,⟨Z2502,Z6167,Z2502,Z2502⟩,⟨(R u127 Z3261 127),Z7120,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R Z7272 u82 82),(R u1 Z92 1)⟩,⟨Z917,Z4780,Z917,Z917⟩,⟨(R u102 Z1961 102),(R (R Z5613 u36 36) u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u49 Z2707 49),(R Z6466 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3773,(R Z7653 u92 92),(R u15 Z315 15)⟩,⟨(R u22 Z1086 22),(R (R Z4927 u36 36) u100 100),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2169 106),(R (R Z5783 u36 36) u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6682 u118 118),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4080,Z7787,(R u106 (R u90 Z501 90) 106)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5069,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2343,(R Z6024 u118 118),Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R Z6975 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,(R (R Z4516 u36 36) u100 100),Z694,Z694⟩,⟨(R Z1550 u86 86),Z5288,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2530 113),(R Z6202 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),Z7163,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z147,Z3642,(R (R Z7290 u82 82) u118 118),Z147⟩,⟨Z967,Z4834,Z967,Z967⟩,⟨Z2001,(R (R Z5668 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u127 Z2841 127),Z6531,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z375,Z3848,(R (R Z7671 u92 92) u118 118),Z375⟩,⟨Z1167,Z4980,Z1167,Z1167⟩,⟨(R u106 Z2185 106),Z5855,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3025 63),(R Z6748 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4160,Z7836,(R u79 Z557 79)⟩,⟨Z1400,(R (R Z5128 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6072,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3197,(R Z7034 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z723,(R (R Z4572 u36 36) u100 100),Z723,Z723⟩,⟨(R (R Z1657 u88 88) u92 92),Z5440,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2546 49),(R Z6231 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z7192 u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R (R Z7237 u82 82) u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4720,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1783,Z5484,Z1783,Z1783⟩,⟨(R u113 Z2632 113),Z6316,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3704,(R Z7393 u118 118),(R Z192 u100 100)⟩,⟨(R u24 Z988 24),(R (R Z4864 u36 36) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2065,Z5731,Z2065,Z2065⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6596 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3934 u36 36) u100 100),(R Z7710 u118 118),(R u65 Z434 65)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R (R Z5013 u36 36) u100 100),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2241,Z5955,Z2241,Z2241⟩,⟨Z3088,(R Z6884 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R Z612 u92 92),Z4324,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1482,Z5209,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6130,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7080 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R Z7258 u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4753,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1894 u38 38),Z5593,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2684,Z6430,Z2684,Z2684⟩⟩,⟨⟨(R u22 Z261 22),Z3746,(R Z7488 u118 118),(R u22 Z261 22)⟩,⟨(R Z1071 u86 86),Z4908,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2113 106),(R (R Z5765 u36 36) u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2952 113),Z6652,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4020,Z7759,(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1271 90),Z5051,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2293 u100 100),Z5999,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R Z3120 u92 92),(R (R Z6915 u82 82) u118 118),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z656 79),Z4452,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1514 22),Z5260,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2509 49),(R Z6174 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7126 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R (R Z7276 u82 82) u118 118),(R u1 Z104 1)⟩,⟨Z939,Z4801,Z939,Z939⟩,⟨(R (R u102 Z1971 102) u118 118),Z5629,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2745 113),(R Z6474 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3795,(R (R Z7658 u92 92) u118 118),(R u79 Z331 79)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4934,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨(R u106 Z2173 106),(R (R Z5787 u36 36) u100 100),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u90 Z2998 90),Z6692,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z512,Z4098,Z7798,Z512⟩,⟨Z1341,Z5089,Z1341,Z1341⟩,⟨Z2348,Z6032,Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R (R Z6980 u92 92) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,Z4538,Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5303,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6208 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),(R Z7170 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3649,(R Z7335 u92 92),(R Z163 u36 36)⟩,⟨Z972,Z4841,Z972,Z972⟩,⟨Z2025,Z5699,Z2025,Z2025⟩,⟨(R u127 Z2850 127),Z6548,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z392,Z3860,(R (R Z7676 u92 92) u118 118),Z392⟩,⟨(R Z1177 u88 88),Z4988,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R Z6757 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z577,Z4178,(R Z7846 u118 118),Z577⟩,⟨Z1404,(R (R Z5149 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u106 Z2386 106),Z6082,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3201,(R (R Z7041 u82 82) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4584 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5450,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z6244,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z7198 u82 82),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R Z7222 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),Z4640,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6264,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z172,Z3666,(R (R Z7341 u92 92) u118 118),Z172⟩,⟨(R u24 Z977 24),(R (R Z4849 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2038,(R (R Z5709 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2870,(R Z6564 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R Z402 u88 88),Z3868,(R Z7681 u92 92),(R Z402 u88 88)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4999,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2204,Z5868,Z2204,Z2204⟩,⟨(R u127 Z3063 127),(R Z6777 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z585,Z4204,Z585,Z585⟩,⟨(R Z1415 u26 26),(R (R Z5155 u36 36) u100 100),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6099,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3226,(R Z7047 u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,(R Z7243 u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4736,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1791,Z5495,Z1791,Z1791⟩,⟨Z2647,Z6340,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z212 1),Z3725,Z7440,(R u1 Z212 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4882,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2076,Z5742,Z2076,Z2076⟩,⟨(R u49 Z2917 49),Z6616,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3990,(R Z7721 u118 118),(R u65 Z447 65)⟩,⟨(R u24 Z1201 24),(R (R Z5019 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2261,(R Z5963 u82 82),Z2261,Z2261⟩,⟨Z3096,(R Z6902 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z617 u92 92),Z4340,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1495,Z5218,Z1495,Z1495⟩,⟨Z2475,Z6142,Z2475,Z2475⟩,⟨(R u127 Z3254 127),(R Z7111 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R Z7264 u82 82),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4765,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1907 102),Z5603,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2695,Z6448,Z2695,Z2695⟩⟩,⟨⟨(R u102 Z286 102),Z3761,(R Z7633 u92 92),(R u102 Z286 102)⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4917,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2135,(R (R Z5776 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2961,(R Z6668 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u106 Z492 106),Z4040,Z7771,(R u106 Z492 106)⟩,⟨Z1287,Z5056,Z1287,Z1287⟩,⟨Z2304,Z6010,Z2304,Z2304⟩,⟨(R u63 Z3125 63),(R Z6930 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,Z4484,Z669,Z669⟩,⟨Z1529,Z5267,Z1529,Z1529⟩,⟨(R u49 Z2518 49),(R (R Z6188 u82 82) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z7144,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R Z7282 u82 82),(R u65 Z126 65)⟩,⟨Z950,Z4810,Z950,Z950⟩,⟨Z1977,Z5650,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6491 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3823,(R Z7663 u92 92),(R u79 Z346 79)⟩,⟨(R u22 Z1095 22),(R (R Z4956 u36 36) u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 Z2178 106),Z5826,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u90 Z3006 90),(R Z6711 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4120,(R Z7821 u118 118),(R u79 Z543 79)⟩,⟨Z1381,Z5099,Z1381,Z1381⟩,⟨(R (R Z2369 u38 38) u42 42),Z6040,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3177,Z7004,Z3177,Z3177⟩⟩,⟨⟨Z715,Z4550,Z715,Z715⟩,⟨Z1606,Z5309,Z1606,Z1606⟩,⟨(R u113 Z2539 113),(R Z6220 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,(R Z7183 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,(R (R Z7230 u82 82) u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),Z4688,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5465 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),Z6280,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z179,Z3690,(R Z7375 u118 118),Z179⟩,⟨(R u24 Z981 24),Z4855,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5714 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u24 Z2878 24),Z6576,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z406,Z3879,(R (R Z7687 u92 92) u118 118),Z406⟩,⟨(R u24 Z1189 24),Z5004,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2218,Z5874,Z2218,Z2218⟩,⟨Z3075,(R Z6824 u92 92),Z3075,Z3075⟩⟩,⟨⟨Z593,(R (R Z4214 u36 36) u100 100),Z593,Z593⟩,⟨Z1447,Z5179,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7052 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7247 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),(R (R Z4741 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1814 u100 100),Z5504,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2670 u36 36),(R Z6404 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R Z7459 u118 118),(R u65 Z226 65)⟩,⟨Z1023,Z4898,Z1023,Z1023⟩,⟨Z2096,Z5748,Z2096,Z2096⟩,⟨(R u49 Z2929 49),Z6628,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z455,Z4002,(R Z7730 u118 118),Z455⟩,⟨(R Z1259 u26 26),Z5043,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 Z2269 106),Z5978,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3105,(R Z6908 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z622 15),Z4360,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,Z5243,Z1500,Z1500⟩,⟨Z2479,Z6160,Z2479,Z2479⟩,⟨(R u127 Z3258 127),(R (R Z7116 u92 92) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3586,(R Z7268 u82 82),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z4773,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1955 102),Z5607,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2699 u100 100),(R Z6460 u92 92),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z300,Z3765,(R (R Z7641 u92 92) u118 118),Z300⟩,⟨(R u22 Z1082 22),Z4924,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 Z2166 106),(R (R Z5780 u36 36) u100 100),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2986 u42 42),Z6675,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z498 106),Z4064,Z7783,(R u106 Z498 106)⟩,⟨(R u90 Z1333 90),(R (R Z5063 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2319,Z6020,Z2319,Z2319⟩,⟨(R u63 Z3136 63),Z6941,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z689,Z4508,Z689,Z689⟩,⟨(R u90 Z1538 90),(R (R Z5274 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2527 113),(R Z6196 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R Z7156 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R Z7286 u82 82),(R u65 Z130 65)⟩,⟨Z964,Z4827,Z964,Z964⟩,⟨Z1989,Z5662,Z1989,Z1989⟩,⟨(R u127 Z2834 127),Z6512,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z366,Z3842,(R Z7668 u92 92),Z366⟩,⟨(R u24 Z1135 24),Z4963,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 Z2182 106),Z5833,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6729 u118 118),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4144,(R Z7832 u118 118),(R u79 Z551 79)⟩,⟨(R Z1392 u92 92),Z5124,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2376 102),(R Z6056 u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3191,(R Z7025 u118 118),Z3191,Z3191⟩⟩,⟨⟨Z720,(R (R Z4565 u36 36) u100 100),Z720,Z720⟩,⟨(R (R Z1653 u88 88) u92 92),Z5431,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2543 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z7187 u82 82),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R (R Z7234 u82 82) u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),Z4708,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5470 u36 36) u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2622 113),Z6292,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3699,Z7389,(R Z189 u100 100)⟩,⟨Z985,(R (R Z4860 u36 36) u100 100),Z985,Z985⟩,⟨(R u102 Z2058 102),Z5728,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2906 u118 118),Z6587,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z421 1),Z3883,(R Z7703 u118 118),(R u1 Z421 1)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5009,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2237,Z5930,Z2237,Z2237⟩,⟨Z3085,(R Z6867 u118 118),Z3085,Z3085⟩⟩,⟨⟨Z604,Z4244,Z604,Z604⟩,⟨Z1478,Z5190,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6123 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),Z7071,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,(R (R Z7255 u82 82) u118 118),(R u1 Z39 1)⟩,⟨(R u79 Z789 79),Z4749,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1886,Z5508,Z1886,Z1886⟩,⟨Z2678,Z6424,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R Z7481 u118 118),(R u65 Z239 65)⟩,⟨Z1065,Z4902,Z1065,Z1065⟩,⟨(R Z2108 u42 42),(R (R Z5762 u36 36) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2943 113),Z6640,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4008,Z7749,(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1265 90),Z5047,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u106 Z2281 106),Z5990,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3114,(R Z6912 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z646 79),Z4428,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1508 22),Z5256,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2503,Z6168,Z2503,Z2503⟩,⟨(R u127 Z3263 127),Z7122,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R Z7273 u82 82),(R u1 Z100 1)⟩,⟨Z926,Z4781,Z926,Z926⟩,⟨(R u102 Z1963 102),(R (R Z5614 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2719 49),(R Z6468 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3774,(R Z7654 u92 92),(R u15 Z318 15)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4931,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨(R u106 Z2170 106),(R (R Z5784 u36 36) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2994 106),(R Z6684 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4081 u36 36) u100 100),(R Z7789 u118 118),(R u90 Z502 90)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5070,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2344,Z6026,Z2344,Z2344⟩,⟨(R u127 Z3152 127),(R Z6976 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,Z4531,Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5289,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6203 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R Z7165 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z152,Z3644,(R (R Z7292 u82 82) u118 118),Z152⟩,⟨Z969,Z4835,Z969,Z969⟩,⟨Z2009,(R (R Z5669 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u127 Z2846 127),Z6536,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z380,Z3849,(R Z7672 u92 92),Z380⟩,⟨Z1168,(R (R Z4981 u36 36) u100 100),Z1168,Z1168⟩,⟨(R u106 Z2186 106),Z5856,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3037 63),(R Z6749 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z562,Z4168,(R Z7838 u118 118),Z562⟩,⟨Z1401,(R (R Z5138 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u106 Z2380 106),Z6076,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3198,(R Z7036 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4576 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,Z5442,Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R Z6232 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,(R Z7193 u82 82),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R Z7238 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4724,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),Z5485,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),Z6319,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3706,(R Z7395 u118 118),(R Z193 u100 100)⟩,⟨(R u24 Z989 24),(R (R Z4865 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2066,Z5738,Z2066,Z2066⟩,⟨(R Z2910 u88 88),Z6600,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3976,Z7713,(R u65 Z437 65)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R (R Z5015 u36 36) u100 100),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2242,Z5956,Z2242,Z2242⟩,⟨Z3091,(R Z6889 u92 92),Z3091,Z3091⟩⟩,⟨⟨Z613,Z4326,Z613,Z613⟩,⟨Z1490,Z5210,Z1490,Z1490⟩,⟨Z2454,Z6132,Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z7102,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R Z7259 u82 82),(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z4755,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1896 u38 38),Z5595,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2686,Z6432,Z2686,Z2686⟩⟩,⟨⟨Z275,Z3756,(R Z7567 u92 92),Z275⟩,⟨(R Z1072 u86 86),Z4910,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2115 106),(R (R Z5766 u36 36) u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2953 113),Z6655,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z486,Z4032,Z7760,Z486⟩,⟨Z1273,Z5052,Z1273,Z1273⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨(R Z3121 u92 92),(R Z6916 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z657 79),Z4464,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1515 22),Z5262,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2510 49),(R Z6176 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z7138,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7277 u82 82),(R u65 Z115 65)⟩,⟨Z940,Z4802,Z940,Z940⟩,⟨(R (R u102 Z1973 102) u118 118),Z5638,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R Z2750 u118 118),(R Z6476 u92 92),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3797,(R Z7659 u92 92),(R u79 Z334 79)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4935,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨(R u106 Z2174 106),(R (R Z5788 u36 36) u100 100),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6696 u118 118),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u15 Z518 15),Z4100,(R Z7806 u118 118),(R u15 Z518 15)⟩,⟨Z1343,Z5091,Z1343,Z1343⟩,⟨Z2351,(R Z6034 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3163 127),(R Z6981 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,Z4540,Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5304,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6210 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3300 127),(R Z7172 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3651,(R Z7336 u92 92),(R Z164 u36 36)⟩,⟨Z973,Z4845,Z973,Z973⟩,⟨Z2027,Z5700,Z2027,Z2027⟩,⟨(R u127 Z2852 127),Z6552,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z394,Z3861,(R Z7677 u92 92),Z394⟩,⟨(R Z1179 u88 88),Z4989,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,Z5863,Z2191,Z2191⟩,⟨(R u127 Z3051 127),(R Z6759 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z578,Z4180,(R Z7848 u118 118),Z578⟩,⟨Z1411,(R (R Z5151 u36 36) u100 100),Z1411,Z1411⟩,⟨(R u106 Z2387 106),Z6084,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3203,(R Z7042 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4586 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5451,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6248 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R Z7199 u82 82),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31763 ok31763)
