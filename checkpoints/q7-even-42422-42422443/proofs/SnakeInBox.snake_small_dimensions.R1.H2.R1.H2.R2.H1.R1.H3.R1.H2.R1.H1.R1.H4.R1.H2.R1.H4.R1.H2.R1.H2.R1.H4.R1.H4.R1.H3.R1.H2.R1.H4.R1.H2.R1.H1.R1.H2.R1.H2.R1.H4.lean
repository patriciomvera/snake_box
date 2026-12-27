import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s25403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966985670696) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 819750794793762862) (lf 57727112241189) (lf 57727112241189)) (node (lf 13826064528) (lf 909834889686761540) (lf 13826064528) (lf 13826064528)) (node (lf 8121147447) (lf 8560118005998136262698) (lf 8121147447) (lf 8121147447))) (node (node (lf 4899086345) (lf 117660831105100) (lf 4899086345) (lf 4899086345)) (node (lf 31339638579221) (lf 9298140907827865796680) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675162) (lf 8560027915313891016712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 8560280153176907939914) (lf 2105595) (lf 2105595))) (node (node (lf 1187983) (lf 810733699934355484) (lf 1187983) (lf 1187983)) (node (lf 16644513974) (lf 1004393985764278284) (lf 16644513974) (lf 16644513974)) (node (lf 1892455) (lf 7305676342096147333132) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 10805813397) (lf 119852807847976) (lf 10805813397) (lf 10805813397)) (node (lf 8486430125394151096454) (lf 1062972118612672548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554573168874) (lf 882786896731209748) (lf 138554573168874) (lf 138554573168874)) (lf 3424599))) (node (node (node (lf 1597575) (lf 109962102112300) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 963869282075770932) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16309248211) (lf 1044943978019749958) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259286072) (lf 8707854088174666743850) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9597722763) (lf 1135043458626453624) (lf 9597722763) (lf 9597722763)) (node (lf 12148056213) (lf 9150566962934502342742) (lf 12148056213) (lf 12148056213)) (node (lf 138553297944732) (lf 7305739390291907379208) (lf 138553297944732) (lf 138553297944732)) (lf 8658067569)) (node (node (lf 12013707411) (lf 9150666010240467468316) (lf 12013707411) (lf 12013707411)) (node (lf 16980074653) (lf 860277698713649172) (lf 16980074653) (lf 16980074653)) (node (lf 62129454243881) (lf 7305793435686459179020) (lf 62129454243881) (lf 62129454243881)) (lf 3195187)) (node (node (lf 1564827) (lf 810743593928343596) (lf 1564827) (lf 1564827)) (node (lf 15638012103) (lf 1062972118746890278) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 8560054952304818077732) (lf 1974385) (lf 1974385)) (lf 3228003))) (node (node (node (lf 4630814725) (lf 107214463828020) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 981884780365316150) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 122610311200856) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 882806687940509752) (lf 16980599019) (lf 16980599019))) (node (node (lf 81000834017446539126980612) (lf 1116971880478507024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135801968320663) (lf 860268901815189512) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 1044909887320686600) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 12282159251) (lf 819754091852234792) (lf 12282159251) (lf 12282159251)) (node (lf 1441222253865320504) (lf 1004418175557320724) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1080992019110461640) (lf 1044912086343942156) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3547567)) (node (node (lf 1400995) (lf 5100797996) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 1044957720505810986) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2105585) (lf 8707745998485074772004) (lf 2105585) (lf 2105585)) (lf 3506545))) (node (node (node (lf 4764917767) (lf 109962102112320) (lf 4764917767) (lf 4764917767)) (node (lf 32439150206995) (lf 1117010363385823296) (lf 32439150206995) (lf 32439150206995)) (node (lf 729161) (lf 7453115184498247565320) (lf 729161) (lf 729161)) (node (lf 139105067180253) (lf 8707755023276515573828) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5301985295) (lf 85764860084252) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542185) (lf 1004413776705437704) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 7231862344203410636812) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 6107144219) (lf 109955995140136) (lf 6107144219) (lf 6107144219)) (node (lf 11953940561512599404548) (lf 1004403882979688484) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 7453250299084138692628) (lf 16846250155) (lf 16846250155)) (lf 3342667)) (node (node (lf 25841275035655) (lf 136347495530540) (lf 25841275035655) (lf 25841275035655)) (node (lf 1695823) (lf 1062972119552196658) (lf 1695823) (lf 1695823)) (node (lf 16712097973) (lf 7231952430489609371686) (lf 16712097973) (lf 16712097973)) (lf 3473791)))) (node (node (node (node (lf 286727) (lf 117660831105064) (lf 286727) (lf 286727)) (node (lf 31338833158153) (lf 819754092523339828) (lf 31338833158153) (lf 31338833158153)) (node (lf 16107765904) (lf 107764958036036) (lf 16107765904) (lf 16107765904)) (node (lf 16712130791) (lf 7748515309948968140842) (lf 16712130791) (lf 16712130791))) (node (node (lf 79174032212100) (lf 136347495530563) (lf 79174032212100) (lf 79174032212100)) (node (lf 12416622771) (lf 1135020364117164108) (lf 12416622771) (lf 12416622771)) (node (lf 6241869901) (lf 8560036922513145774088) (lf 6241869901) (lf 6241869901)) (node (lf 2056439) (lf 1062970465587003480) (lf 2056439) (lf 2056439))) (node (node (lf 1187981) (lf 900805692481929244) (lf 1187981) (lf 1187981)) (node (lf 67623924949035) (lf 882810539720867852) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 8117333081340843999244) (lf 6912794663) (lf 6912794663)) (lf 3326245)) (node (node (lf 14832345237) (lf 1117005965339246632) (lf 14832345237) (lf 14832345237)) (node (lf 48933166964805) (lf 1004400584578973734) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211023) (lf 6272640672762163413028) (lf 7584211023) (lf 7584211023)) (lf 3473755))) (node (node (node (lf 1597587) (lf 117658683621420) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 7896134304032744914996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832787605) (lf 1004418179181199434) (lf 14832787605) (lf 14832787605)) (node (lf 136905775456441) (lf 7748461271151486107698) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11476787339) (lf 702640711807500304) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 9298276023513268551766) (lf 1499191) (lf 1499191)) (node (lf 193522637176920) (lf 8117396129536604045320) (lf 193522637176920) (lf 193522637176920)) (lf 1056889)) (node (node (lf 1220629) (lf 100059182366760) (lf 1220629) (lf 1220629)) (node (lf 138550948823196) (lf 860280997248581652) (lf 138550948823196) (lf 138550948823196)) (node (lf 66527500509225) (lf 8117450174931155845132) (lf 66527500509225) (lf 66527500509225)) (lf 3424567)) (node (node (lf 1826967) (lf 819754091852234796) (lf 1826967) (lf 1826967)) (node (lf 13490495625) (lf 882810541734133802) (lf 13490495625) (lf 13490495625)) (node (lf 1657386792662171752) (lf 7305739405685070168100) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3211625))) (node (node (node (lf 13221568645) (lf 963877534721294388) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 963880277192015936) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 129757338239064) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 891813887195267128) (lf 16846315707) (lf 16846315707))) (node (node (lf 702640716170477700) (lf 9150404794865009737744) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651826838) (lf 1004393985495842824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 8707908112678497615880) (lf 1876131) (lf 1876131)) (lf 3326211)) (node (node (lf 14429905047) (lf 927840484519739432) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 1004423673115541524) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 8707908114877520871436) (lf 1925227) (lf 1925227)) (lf 3260741)) (node (node (lf 55528894308389) (lf 136347495432236) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478159274122) (lf 882810542271004722) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332435) (lf 8117477209723059650596) (lf 8255332435) (lf 8255332435)) (lf 3424633))) (node (node (node (lf 10134560903) (lf 13086851136) (lf 10134560903) (lf 10134560903)) (node (lf 63225610002451) (lf 1135039055815114816) (lf 63225610002451) (lf 63225610002451)) (node (lf 67626072694859) (lf 8707493781512778776584) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224653533) (lf 8707773037675025088580) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13892722831) (lf 1080949679992406044) (lf 13892722831) (lf 13892722831)) (node (lf 66524279119913) (lf 122604674023432) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315693605) (lf 8117306059743079727116) (lf 7315693605) (lf 7315693605)) (lf 3522833)) (node (node (lf 12550643867) (lf 119852807749672) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 1004411579561197604) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722712109) (lf 7305712375291212873748) (lf 62129722712109) (lf 62129722712109)) (lf 3359055)) (node (node (lf 56628540137479) (lf 1117005965339246636) (lf 56628540137479) (lf 56628540137479)) (node (lf 1504262753983447054) (lf 1004411580903374904) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2072825) (lf 8560118003799113007142) (lf 2072825) (lf 2072825)) (lf 89619861700624)))) (node (node (node (node (lf 1106053) (lf 98960543219756) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 98961147297844) (lf 1400875) (lf 1400875)) (node (lf 63228026183699) (lf 1044957722250641476) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880247) (lf 8560181056392919564330) (lf 16577880247) (lf 16577880247))) (node (node (lf 109960827576454) (lf 981902379597906006) (lf 109960827576454) (lf 109960827576454)) (node (lf 99517816152213) (lf 1080983764853276748) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718605853) (lf 7305676339897124077576) (lf 68725718605853) (lf 68725718605853)) (lf 2023663)) (node (node (lf 1319057) (lf 927827290380402716) (lf 1319057) (lf 1319057)) (node (lf 16845856947) (lf 1004413776973873164) (lf 16845856947) (lf 16845856947)) (node (lf 15638257831) (lf 7748434228663000907788) (lf 15638257831) (lf 15638257831)) (lf 3162411)) (node (node (lf 221199) (lf 1117010363385823272) (lf 221199) (lf 221199)) (node (lf 48933166964745) (lf 1004411579695415334) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194343) (lf 8560036937906308562980) (lf 16175194343) (lf 16175194343)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 95668450885678) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 9298140896832749518900) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810629) (lf 1044957722653294666) (lf 1810629) (lf 1810629)) (node (lf 141303956185273) (lf 7305793456577180106802) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1155085) (lf 79169132494864) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 122604673818632) (lf 101717107957927) (lf 101717107957927)) (node (lf 23623368792) (lf 882780299661443080) (lf 23623368792) (lf 23623368792)) (lf 1056833)) (node (node (lf 10537312389) (lf 5100634152) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 860288693830090772) (lf 1564735) (lf 1564735)) (node (lf 108807751456828358694338600) (lf 8560181039900245147660) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391803)) (node (node (lf 10805813393) (lf 963869282075574316) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 909832139498405930) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 8560118002699601379364) (lf 16175194349) (lf 16175194349)) (lf 3178861))) (node (node (node (lf 11074183301) (lf 100066497396790) (lf 11074183301) (lf 11074183301)) (node (lf 1966254) (lf 117653516156992) (lf 1966254) (lf 1966254)) (node (lf 1108007568553853078) (lf 1062977070374420584) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 8560199078488010473528) (lf 2072701) (lf 2072701))) (node (node (lf 85771370446980) (lf 9298059812248247402512) (lf 85771370446980) (lf 85771370446980)) (node (lf 3825655861) (lf 1004400582565707784) (lf 3825655861) (lf 3825655861)) (node (lf 1892515) (lf 6789068428839538032652) (lf 1892515) (lf 1892515)) (lf 3293449)) (node (node (lf 3825377289) (lf 1135006070465789992) (lf 3825377289) (lf 3825377289)) (node (lf 1630403) (lf 1062972117538930708) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 7305649324896429572116) (lf 7181262891) (lf 7181262891)) (lf 3211591)) (node (node (lf 88255274414894044026257412) (lf 981894675969933356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59929625469003) (lf 1004413779524010034) (lf 59929625469003) (lf 59929625469003)) (node (lf 2056435) (lf 1062939679261392932) (lf 2056435) (lf 2056435)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 119859854393408) (lf 13355835527) (lf 13355835527)) (node (lf 100617462112403) (lf 1117002666804346952) (lf 100617462112403) (lf 100617462112403)) (node (lf 12765696388745191309338) (lf 8559955857719852957704) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2072797) (lf 8560280149878373056580) (lf 2072797) (lf 2072797))) (node (node (lf 13892706439) (lf 900805692213264412) (lf 13892706439) (lf 13892706439)) (node (lf 8120705081) (lf 1044957718224109576) (lf 8120705081) (lf 8120705081)) (node (lf 15638241477) (lf 6789149493632830849036) (lf 15638241477) (lf 15638241477)) (lf 3490073)) (node (node (lf 51129237020685) (lf 109956263641128) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 1004418176631062564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792233005) (lf 7305739396888977145876) (lf 68726792233005) (lf 68726792233005)) (lf 3539279)) (node (node (lf 127005875364007) (lf 1135024762163740716) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714439) (lf 105015709204536) (lf 16040714439) (lf 16040714439)) (node (lf 2039989) (lf 1044926379995103270) (lf 2039989) (lf 2039989)) (lf 89620667007004)))) (node (node (node (node (lf 1597573) (lf 102265520603180) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 1080962874132135988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512453668770955282) (lf 1004413780866187334) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9150697582724241866934) (lf 8560199070791429079082) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033271307) (lf 1135024766928781398) (lf 5033271307) (lf 5033271307)) (node (lf 12416622741) (lf 1135039055815114828) (lf 12416622741) (lf 12416622741)) (node (lf 16980353243) (lf 8707628889501600137224) (lf 16980353243) (lf 16980353243)) (lf 1958079)) (node (node (lf 3422740499) (lf 1116978477548535836) (lf 3422740499) (lf 3422740499)) (node (lf 138001260044443) (lf 1004423672578670604) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 828739303156154380) (lf 16577781927) (lf 16577781927)) (lf 3359023)) (node (node (lf 1319063) (lf 1135026961187029032) (lf 1319063) (lf 1319063)) (node (lf 57729259970569) (lf 122606687289382) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 7305676355290286866468) (lf 16040943791) (lf 16040943791)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 981880387217866798) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 927841584031465526) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960373522580) (lf 1004423677276291154) (lf 120960373522580) (lf 120960373522580)) (node (lf 8389615675) (lf 7748542335944778924082) (lf 8389615675) (lf 8389615675))) (node (node (lf 42334217707533) (lf 1116971880478474256) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669479) (lf 122610311200831) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 909801897425715208) (lf 876647) (lf 876647)) (lf 141304157634800)) (node (node (lf 1237015) (lf 136347495268392) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 891817739512496148) (lf 516143) (lf 516143)) (node (lf 136904835915977) (lf 8560199054298754662412) (lf 136904835915977) (lf 136904835915977)) (lf 3440961)) (node (node (lf 352291) (lf 963870381587218476) (lf 352291) (lf 352291)) (node (lf 58829979639883) (lf 122606955724842) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177961) (lf 7748515306650433257508) (lf 16175177961) (lf 16175177961)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 927843788759089210) (lf 4764803079) (lf 4764803079)) (node (lf 1966224) (lf 138546787221568) (lf 1966224) (lf 1966224)) (node (lf 729175) (lf 6272523563778688778248) (lf 729175) (lf 729175)) (node (lf 1711438235534458972) (lf 1062950674377670712) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 3154255887) (lf 1134986279256686608) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 1004410478170505224) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 8707529812508821061644) (lf 1990851) (lf 1990851)) (lf 3260685)) (node (node (lf 1261056277933637652) (lf 100060658843688) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 11953940561512800755778) (lf 1004396186398179364) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906726059) (lf 6567788569145960087572) (lf 15906726059) (lf 15906726059)) (lf 3162443)) (node (node (lf 1026919682161262724) (lf 113254932774956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458639373) (lf 1004423675128807474) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 7453250308979743342630) (lf 16846315699) (lf 16846315699)) (lf 3506557))) (node (node (node (lf 1122313) (lf 963880284506996808) (lf 1122313) (lf 1122313)) (node (lf 8929061900174174208146) (lf 8043744296414825070664) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407855819) (lf 6789140484234552836104) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 8707908146763358076998) (lf 1007735) (lf 1007735))) (node (node (lf 149534722342924) (lf 1080949679992438812) (lf 149534722342924) (lf 149534722342924)) (node (lf 12416630964) (lf 1004384090159480844) (lf 12416630964) (lf 12416630964)) (node (lf 15906676901) (lf 8560036924712169029644) (lf 15906676901) (lf 15906676901)) (lf 3408159)) (node (node (lf 10537361557) (lf 1080973869248479272) (lf 10537361557) (lf 10537361557)) (node (lf 118210990497927) (lf 1004423674189283364) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824868412175078228012) (lf 8117396136133673811988) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3277139)) (node (node (lf 1035927981061849222) (lf 1117024657037197356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181585) (lf 1044957721445335096) (lf 13893181585) (lf 13893181585)) (node (lf 1135043461781422260) (lf 7453286339975785627690) (lf 1135043461781422260) (lf 1135043461781422260)) (lf 963877533110681628))))) (node (node (node (node (node (lf 90117) (lf 10939269160) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 9298086850338686091310) (lf 31338833174537) (lf 31338833174537)) (node (lf 131955221397648) (lf 1004413780731969604) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986896983) (lf 8707691958588081111082) (lf 7986896983) (lf 7986896983))) (node (node (lf 40134926016521) (lf 119852807847971) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 9298276015816687157320) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029609626) (lf 8707601867903835865096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 8707854105766852788298) (lf 2105583) (lf 2105583))) (node (node (lf 9731940489) (lf 9150395794262824747036) (lf 9731940489) (lf 9731940489)) (node (lf 16644513972) (lf 1004400582834143244) (lf 16644513972) (lf 16644513972)) (node (lf 7047274567) (lf 7453250294686092181516) (lf 7047274567) (lf 7047274567)) (lf 3195173)) (node (node (lf 10805813389) (lf 131948912148520) (lf 10805813389) (lf 10805813389)) (node (lf 8486466154191170060422) (lf 860280998456541222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138554371817700) (lf 8560199058696801173524) (lf 138554371817700) (lf 138554371817700)) (lf 3490135))) (node (node (node (lf 1204363) (lf 109964249595948) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422562) (lf 981883680853688372) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056095482002) (lf 1044957722384859206) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445145505848) (lf 8707908131370195288106) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403029131) (lf 702640709391581200) (lf 10403029131) (lf 10403029131)) (node (lf 1482917) (lf 9298140915524447191126) (lf 1482917) (lf 1482917)) (node (lf 1827035) (lf 7453313342881852227592) (lf 1827035) (lf 1827035)) (lf 1056893)) (node (node (lf 12013723795) (lf 9298275991627431346204) (lf 12013723795) (lf 12013723795)) (node (lf 16980025501) (lf 1004392886789505044) (lf 16980025501) (lf 16980025501)) (node (lf 66528037642313) (lf 7453367388276404027404) (lf 66528037642313) (lf 66528037642313)) (lf 3309875)) (node (node (lf 1826971) (lf 819750793317302316) (lf 1826971) (lf 1826971)) (node (lf 13490512009) (lf 860285396771553322) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946281) (lf 6789203550022498926628) (lf 62129856946281) (lf 62129856946281)) (lf 3309923))) (node (node (node (lf 9463472261) (lf 900827139937992756) (lf 9463472261) (lf 9463472261)) (node (lf 11745452175) (lf 9150512902146787754038) (lf 11745452175) (lf 11745452175)) (node (lf 12618104419557713788950) (lf 127556167467096) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980599003) (lf 8117450199120411656248) (lf 16980599003) (lf 16980599003))) (node (node (lf 81000834017453136398098442) (lf 7379508356586416799760) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7010591510958326464662) (lf 1004384089891045384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 1062924286098604040) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 14429642899) (lf 98960341893160) (lf 14429642899) (lf 14429642899)) (node (lf 175930450911294) (lf 105013293285396) (lf 175930450911294) (lf 175930450911294)) (node (lf 1117020816129425608) (lf 1062926485121859596) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178821)) (node (node (lf 1466531) (lf 113254932676652) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 1062972119015325738) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 8560181053094384680996) (lf 1990771) (lf 1990771)) (lf 3539313))) (node (node (node (lf 4765048839) (lf 109964249595968) (lf 4765048839) (lf 4765048839)) (node (lf 63225878454323) (lf 1135024762163740736) (lf 63225878454323) (lf 63225878454323)) (node (lf 991321) (lf 630578720528236552) (lf 991321) (lf 991321)) (node (lf 16980599021) (lf 909834882774548548) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731956875) (lf 85766202261532) (lf 9731956875) (lf 9731956875)) (node (lf 4362543157) (lf 945860934235734024) (lf 4362543157) (lf 4362543157)) (node (lf 7047258181) (lf 7305649320498383061004) (lf 7047258181) (lf 7047258181)) (lf 3440913)) (node (node (lf 6107389979) (lf 5100797992) (lf 6107389979) (lf 6107389979)) (node (lf 15369576645) (lf 882810541331480612) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 8707628896098669903892) (lf 15772246187) (lf 15772246187)) (lf 3375437)) (node (node (lf 56628003282983) (lf 138546787221548) (lf 56628003282983) (lf 56628003282983)) (node (lf 61028197556295) (lf 882810542673657912) (lf 61028197556295) (lf 61028197556295)) (node (lf 2072819) (lf 7305739406784581795878) (lf 2072819) (lf 2072819)) (lf 3506559)))) (node (node (node (node (lf 548871) (lf 131952334995496) (lf 548871) (lf 548871)) (node (lf 57728185999397) (lf 7896026217641687826484) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 122608700555332) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 8560172049193664806954) (lf 16712130775) (lf 16712130775))) (node (node (lf 900799099506311300) (lf 136352529055820) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416622771) (lf 981902372551442508) (lf 12416622771) (lf 12416622771)) (node (lf 8389369947) (lf 8707610875103090622472) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 1062977062656868440) (lf 2056431) (lf 2056431))) (node (node (lf 10805715081) (lf 7896107269240841109532) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957909018) (lf 1004410478438940684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040927463) (lf 8560054939110678544396) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 14832345229) (lf 1135020364117164072) (lf 14832345229) (lf 14832345229)) (node (lf 57729259987013) (lf 860288695038050342) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 6789149506826970382372) (lf 7584210991) (lf 7584210991)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 131952334995500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 8043744285419708792884) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728709) (lf 111063492919370) (lf 1728709) (lf 1728709)) (node (lf 17249018089) (lf 828760193877082162) (lf 17249018089) (lf 17249018089))) (node (node (lf 11476885643) (lf 9150287701274697891856) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 9150666044325327929434) (lf 31339772796967) (lf 31339772796967)) (node (lf 23623073880) (lf 8560117987306438590472) (lf 23623073880) (lf 23623073880)) (lf 8658034753)) (node (node (lf 3556941843) (lf 102258474057768) (lf 3556941843) (lf 3556941843)) (node (lf 16912957596) (lf 1004396185324437524) (lf 16912957596) (lf 16912957596)) (node (lf 108807751488355205487820872) (lf 8560172032700990390284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473719)) (node (node (lf 1564815) (lf 837768490630152236) (lf 1564815) (lf 1564815)) (node (lf 128106595131529) (lf 1004410480452206634) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657395039200723052) (lf 7748461263454904713252) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3228009))) (node (node (node (lf 10000375941) (lf 981891933230809140) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 1117002666804314176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 1044957723861254236) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 8560181064089500958776) (lf 16846250203) (lf 16846250203))) (node (node (lf 702640716170477700) (lf 900799095143661584) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653868811560468630) (lf 860280996443275272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 6051198665889813790732) (lf 1925351) (lf 1925351)) (lf 3424519)) (node (node (lf 1543675913) (lf 963869282075574312) (lf 1543675913) (lf 1543675913)) (node (lf 614467) (lf 1044940126843371540) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 6272631656766815633428) (lf 7315742795) (lf 7315742795)) (lf 3293509)) (node (node (lf 88253503491431971867082756) (lf 138546787123244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458688581) (lf 1004410480989077554) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255332403) (lf 8707773020082839044132) (lf 8255332403) (lf 8255332403)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 113260637044800) (lf 11208302727) (lf 11208302727)) (node (lf 63225878437907) (lf 1135043453861691456) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033349713947) (lf 6051198663690790535176) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249050861) (lf 990899676335767620) (lf 17249050861) (lf 17249050861))) (node (node (lf 11745222795) (lf 1116978477548240924) (lf 11745222795) (lf 11745222795)) (node (lf 8120639541) (lf 990896930509520904) (lf 8120639541) (lf 8120639541)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549)) (lf 3293461)) (node (node (lf 14698127515) (lf 131948912050216) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 909832139095752740) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930637) (lf 7748434233061047418900) (lf 68727060930637) (lf 68727060930637)) (lf 3408207)) (node (node (lf 88859811120685952419553314) (lf 981902372551442476) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13893198023) (lf 1004413779926663224) (lf 13893198023) (lf 13893198023)) (node (lf 16980582581) (lf 8707691956389057855526) (lf 16980582581) (lf 16980582581)) (lf 107212047908880)))) (node (node (node (node (lf 1138821) (lf 107214463729708) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 927840484519837748) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668972421186) (lf 1062957277017636932) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 8707755008982864412714) (lf 16577781975) (lf 16577781975))) (node (node (lf 109960827576452) (lf 1080981571400237142) (lf 109960827576452) (lf 109960827576452)) (node (lf 12148170917) (lf 1117012562409111628) (lf 12148170917) (lf 12148170917)) (node (lf 8389369933) (lf 7453250292487068925960) (lf 8389369933) (lf 8389369933)) (lf 2023647)) (node (node (lf 1204243) (lf 963856087936237596) (lf 1204243) (lf 1204243)) (node (lf 12550758555) (lf 1004418175020449804) (lf 12550758555) (lf 12550758555)) (node (lf 16040911047) (lf 7231952416195958210572) (lf 16040911047) (lf 16040911047)) (lf 3309867)) (node (node (lf 188431) (lf 1135024762163740712) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 1004413778718703654) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194319) (lf 8707610890496253411364) (lf 16175194319) (lf 16175194319)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 107214061174830) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 9298276004821570879540) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14832672917) (lf 1062972121162809418) (lf 14832672917) (lf 14832672917)) (node (lf 1153058410315186360) (lf 7748515314347014651954) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 24740152582155) (lf 900799095143464976) (lf 24740152582155) (lf 24740152582155)) (node (lf 101717107957911) (lf 122605479125012) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877)) (lf 17249050873)) (node (node (lf 12147990677) (lf 113254932512808) (lf 12147990677) (lf 12147990677)) (node (lf 532543) (lf 1004403881905946644) (lf 532543) (lf 532543)) (node (lf 108807751488355205487591464) (lf 8707754992490189996044) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3350935)) (node (node (lf 10805805200) (lf 1080962874132037676) (lf 10805805200) (lf 10805805200)) (node (lf 50033081294923) (lf 1004413778987139114) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194345) (lf 8707691955289546227748) (lf 16175194345) (lf 16175194345)) (lf 3244397))) (node (node (node (lf 13221798021) (lf 1116999922186387510) (lf 13221798021) (lf 13221798021)) (node (lf 16107552912) (lf 119852807848000) (lf 16107552912) (lf 16107552912)) (node (lf 9076798001593970114710) (lf 5460866824533992112136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711438235534573676) (lf 8707773031077955321912) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 85771571798148) (lf 963849490866470928) (lf 85771571798148) (lf 85771571798148)) (node (lf 66524279136309) (lf 860288693024784392) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 7305577262904345001996) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 5972860937) (lf 837769590141796392) (lf 5972860937) (lf 5972860937)) (node (lf 1663171) (lf 860278799299035172) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 7748371182666264117268) (lf 16040960235) (lf 16040960235)) (lf 3260743)) (node (node (lf 98967120789636) (lf 1080973869248479276) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132458688525) (lf 105015306551346) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990867) (lf 8707854084876131860516) (lf 1990867) (lf 1990867)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 131952334995520) (lf 11208417415) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 1135017065582264392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439179) (lf 8707529810309797806088) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484317) (lf 8707854102468317904964) (lf 16980484317) (lf 16980484317))) (node (node (lf 13892968591) (lf 85767007600668) (lf 13892968591) (lf 13892968591)) (node (lf 8120639529) (lf 1062954524547579912) (lf 8120639529) (lf 8120639529)) (node (lf 15638241445) (lf 7231871351402665394188) (lf 15638241445) (lf 15638241445)) (lf 3391773)) (node (node (lf 1279072873654468628) (lf 927851479636181032) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 118211393167559) (lf 105014367027236) (lf 118211393167559) (lf 118211393167559)) (node (lf 110016824881924623630630988) (lf 7453313349478921994260) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162451)) (node (node (lf 819750800901554310) (lf 1080983764853276716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893165199) (lf 122607895248952) (lf 13893165199) (lf 13893165199)) (node (lf 2072805) (lf 1062940778773020710) (lf 2072805) (lf 2072805)) (lf 783715955829489692)))) (node (node (node (node (lf 1138823) (lf 102259078152236) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 1116991671687970868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 1004418178912763974) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 8707773023381373927466) (lf 2039929) (lf 2039929))) (node (node (lf 5033287691) (lf 1080983768276009050) (lf 5033287691) (lf 5033287691)) (node (lf 1515701) (lf 1135043453861691468) (lf 1515701) (lf 1515701)) (node (lf 14832853149) (lf 6789203534629336137736) (lf 14832853149) (lf 14832853149)) (lf 1827007)) (node (node (lf 5570453523) (lf 1134992876326453276) (lf 5570453523) (lf 5570453523)) (node (lf 9224227823600260169882) (lf 1044940126306500620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 8117396131735627300876) (lf 15503777959) (lf 15503777959)) (lf 3457327)) (node (node (lf 1564833) (lf 1117024657037197352) (lf 1564833) (lf 1564833)) (node (lf 57730333745161) (lf 1004423674323501094) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911055) (lf 7453250307880231714852) (lf 16040911055) (lf 16040911055)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 1116999921649516590) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 1116992771199598646) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 1044957723190165586) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 8707809056576439468082) (lf 8255332443) (lf 8255332443))) (node (node (lf 42334217805837) (lf 79169132527632) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 127558314950719) (lf 135802102669463) (lf 135802102669463)) (node (lf 942183) (lf 8117477194329896861704) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 450583) (lf 138546786959400) (lf 450583) (lf 450583)) (node (lf 1564859) (lf 1004411578487455764) (lf 1564859) (lf 1564859)) (node (lf 136904835899593) (lf 8707773006888699510796) (lf 136904835899593) (lf 136904835899593)) (lf 3473729)) (node (node (lf 417827) (lf 1080963973643681836) (lf 417827) (lf 417827)) (node (lf 99740291233317385855918146) (lf 990896932791222314) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974509) (lf 882795692824231972) (lf 1974509) (lf 1974509)) (lf 3408241))) (node (node (node (lf 2617368583) (lf 963872585778118714) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 963883575726948416) (lf 1466419) (lf 1466419)) (node (lf 5973401673) (lf 6789032397843495747592) (lf 5973401673) (lf 5973401673)) (node (lf 16980599021) (lf 8707854095871248138296) (lf 16980599021) (lf 16980599021))) (node (node (lf 5301739535) (lf 9150548910053085855760) (lf 5301739535) (lf 5301739535)) (node (lf 3825655849) (lf 891817738707189768) (lf 3825655849) (lf 3825655849)) (node (lf 1990819) (lf 6125057699778824273932) (lf 1990819) (lf 1990819)) (lf 3293453)) (node (node (lf 1261056277933637640) (lf 1080963973643681832) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 11953832472922519257092) (lf 860285396368900132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040943819) (lf 6789149498030877360148) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 1026919682161262724) (lf 117653516156972) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551661581) (lf 1044940128856637490) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 8560054953404329705510) (lf 16309182643) (lf 16309182643)) (lf 3359103))) (node (node (node (lf 1140924423) (lf 1117002669690388552) (lf 1140924423) (lf 1140924423)) (node (lf 8929061901273685835922) (lf 8855401035659521736776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 7231862342004387381256) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 990902974870650954) (lf 1007727) (lf 1007727))) (node (node (lf 149534722342920) (lf 1116978477548273692) (lf 149534722342920) (lf 149534722342920)) (node (lf 136351858475188) (lf 860277698176778252) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876165) (lf 8707610877302113878028) (lf 1876165) (lf 1876165)) (lf 3473695)) (node (node (lf 10537361549) (lf 1117002666804314152) (lf 10537361549) (lf 10537361549)) (node (lf 127008023109831) (lf 1044940127917113380) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399416036) (lf 8560117993903508357140) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293523)) (node (node (lf 8486322024707295297670) (lf 1135039055815114796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174932113) (lf 1062972119954849848) (lf 16174932113) (lf 16174932113)) (node (lf 2023543) (lf 7748434245155675324458) (lf 2023543) (lf 2023543)) (lf 1080953531236483100))))) (node (node (node (node (node (lf 90119) (lf 13086752808) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 9150548926545760272430) (lf 57728185999399) (lf 57728185999399)) (node (lf 16107815056) (lf 945863686705791044) (lf 16107815056) (lf 16107815056)) (node (lf 7986667575) (lf 7305793452179133595690) (lf 7986667575) (lf 7986667575))) (node (node (lf 4899282953) (lf 131952334995532) (lf 4899282953) (lf 4899282953)) (node (lf 31339638464533) (lf 981897974504865868) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 6789149491433807593480) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 8707908148962381332554) (lf 2105567) (lf 2105567))) (node (node (lf 9731940489) (lf 819740899189112860) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 860288693293219852) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 7748398199865981878284) (lf 7047274535) (lf 7047274535)) (lf 3227941)) (node (node (lf 10537312397) (lf 136347495530536) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489704943750) (lf 1004396186532397094) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554573168868) (lf 1062930883168370708) (lf 138554573168868) (lf 138554573168868)) (lf 3359067))) (node (node (node (lf 1335435) (lf 10939367468) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 1116991671688069172) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832787653) (lf 1062958376529264710) (lf 14832787653) (lf 14832787653)) (node (lf 16712130793) (lf 7231952437086679138354) (lf 16712130793) (lf 16712130793))) (node (node (lf 11476770955) (lf 702640709660016656) (lf 11476770955) (lf 11476770955)) (node (lf 1482901) (lf 9150666042126304673878) (lf 1482901) (lf 1482901)) (node (lf 1827031) (lf 7748461248061741924360) (lf 1827031) (lf 1827031)) (lf 8658067521)) (node (node (lf 12013756563) (lf 95660598984744) (lf 12013756563) (lf 12013756563)) (node (lf 12483723420) (lf 860278798225293332) (lf 12483723420) (lf 12483723420)) (node (lf 66528037642281) (lf 7748515293456293724172) (lf 66528037642281) (lf 66528037642281)) (lf 3391797)) (node (node (lf 1237135) (lf 837765192095219756) (lf 1237135) (lf 1237135)) (node (lf 128106595147913) (lf 1004400584847409194) (lf 128106595147913) (lf 128106595147913)) (node (lf 70926084186217) (lf 7748434241857140441124) (lf 70926084186217) (lf 70926084186217)) (lf 3342691))) (node (node (node (lf 10000343173) (lf 107214463926324) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 963872580610555962) (lf 16040452267) (lf 16040452267)) (node (lf 12618104419557713690646) (lf 127558314950744) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980598971) (lf 8560172056890246201400) (lf 16980598971) (lf 16980598971))) (node (node (lf 81000834017453136196747268) (lf 819734301314039824) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9076653869361651925158) (lf 860277697908342792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 8560280116893024223240) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 12282159239) (lf 900818886352863272) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 122605479329812) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465800) (lf 8560280119092047478796) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195205)) (node (node (lf 29140078370853) (lf 117653516058668) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576127045770) (lf 860288695843356722) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896979) (lf 8707755005684329529380) (lf 7986896979) (lf 7986896979)) (lf 3252619))) (node (node (node (lf 79187223900077411688054791) (lf 5100797987) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32439284424723) (lf 1135026961187029056) (lf 32439284424723) (lf 32439284424723)) (node (lf 1794139) (lf 8117197971152999383048) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 8117477227315245695044) (lf 17249050861) (lf 17249050861))) (node (node (lf 9731956871) (lf 900805692213231644) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023605) (lf 1004418174752014344) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258149) (lf 7453223273088327909388) (lf 7047258149) (lf 7047258149)) (lf 3457297)) (node (node (lf 10537361555) (lf 113254932676648) (lf 10537361555) (lf 10537361555)) (node (lf 1026930679425286276) (lf 1004410480049553444) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 6789203541226405904404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391821)) (node (node (lf 30239724199943) (lf 963883575726948396) (lf 30239724199943) (lf 30239724199943)) (node (lf 43435743043599) (lf 1004410481391730744) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990837) (lf 828753596807315494) (lf 1990837) (lf 1990837)) (lf 10939293740)))) (node (node (node (node (lf 155659) (lf 138549404860456) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 9150404814656219037748) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026216531) (lf 1004423676336767044) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 8707746001783609655338) (lf 16712130743) (lf 16712130743))) (node (node (lf 900799099506311300) (lf 138549404860492) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170901) (lf 1117010363385823308) (lf 12148170901) (lf 12148170901)) (node (lf 6241869853) (lf 6789167505832317108232) (lf 6241869853) (lf 6241869853)) (node (lf 2056415) (lf 8707908158857985982556) (lf 2056415) (lf 2056415))) (node (node (lf 10805715081) (lf 9150485866255372320796) (lf 10805715081) (lf 10805715081)) (node (lf 12550824107) (lf 891817738975625228) (lf 12550824107) (lf 12550824107)) (node (lf 16577798375) (lf 6789203536828359393292) (lf 16577798375) (lf 16577798375)) (lf 3211559)) (node (node (lf 8117288054694580748428) (lf 981902372551442472) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 1004403883113906214) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 7231871364596804927524) (lf 7449731119) (lf 7449731119)) (lf 3318163))) (node (node (node (lf 1089541) (lf 136350381572140) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 9150548929844295155764) (lf 59926403964965) (lf 59926403964965)) (node (lf 14161584277) (lf 122609103208522) (lf 14161584277) (lf 14161584277)) (node (lf 17249018041) (lf 8560118010396182773810) (lf 17249018041) (lf 17249018041))) (node (node (lf 13624369291) (lf 79167790317584) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 9298239996915272777818) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 193522637176920) (lf 8707691939896383438856) (lf 193522637176920) (lf 193522637176920)) (lf 1056881)) (node (node (lf 3557007381) (lf 4295327784) (lf 3557007381) (lf 3557007381)) (node (lf 138550948823196) (lf 860285395295158292) (lf 138550948823196) (lf 138550948823196)) (node (lf 108807751488355205487820840) (lf 8707745985290935238668) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506487)) (node (node (lf 1826959) (lf 98960341893164) (lf 1826959) (lf 1826959)) (node (lf 15638012041) (lf 891817740988891178) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723048) (lf 828752497295687716) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309929))) (node (node (node (lf 11074117765) (lf 1135014320561684532) (lf 11074117765) (lf 11074117765)) (node (lf 16174669969) (lf 1135017065582231616) (lf 16174669969) (lf 16174669969)) (node (lf 999917328870719638) (lf 1062972122370768988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 909828285704781880) (lf 16846250171) (lf 16846250171))) (node (node (lf 79174300680324) (lf 79169937997840) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515577) (lf 1004396184519131144) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 6272559594774731063308) (lf 1990887) (lf 1990887)) (lf 3178761)) (node (node (lf 5972877333) (lf 981883680853491752) (lf 5972877333) (lf 5972877333)) (node (lf 680003) (lf 1044957719029415956) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 6567779561946705330196) (lf 7315742763) (lf 7315742763)) (lf 3342661)) (node (node (lf 88255274378863047984037892) (lf 109956263641132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551710789) (lf 891817741525762098) (lf 59928551710789) (lf 59928551710789)) (node (lf 7718199347) (lf 990882084149723172) (lf 7718199347) (lf 7718199347)) (lf 3506553))) (node (node (node (lf 13355786375) (lf 113262784528448) (lf 13355786375) (lf 13355786375)) (node (lf 92484965266054652776169490) (lf 963880277192048712) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12765561280206010400794) (lf 6789068426640514777096) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16980484317) (lf 1044942872669519940) (lf 16980484317) (lf 16980484317))) (node (node (lf 13892706443) (lf 1134992876326158364) (lf 13892706443) (lf 13892706443)) (node (lf 4362543145) (lf 1004423672310235144) (lf 4362543145) (lf 4362543145)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (lf 3326229)) (node (node (lf 14698373275) (lf 136347495432232) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 1004413778584485924) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930605) (lf 8707664924895688933396) (lf 68727060930605) (lf 68727060930605)) (lf 3457359)) (node (node (lf 88859811084653856798556166) (lf 1080981565829988396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 945860937456959544) (lf 16040714443) (lf 16040714443)) (node (lf 2040037) (lf 8560172046994641551398) (lf 2040037) (lf 2040037)) (lf 89619861962768)))) (node (node (node (node (lf 1204357) (lf 100066497314860) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 963869282075672628) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470404365078690807826) (lf 1062972120760156228) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 909820589123387434) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 1117010366271782998) (lf 1138699) (lf 1138699)) (node (lf 12148170901) (lf 1135026961187029068) (lf 12148170901) (lf 12148170901)) (node (lf 6241755165) (lf 765686709349597192) (lf 6241755165) (lf 6241755165)) (lf 2023615)) (node (node (lf 3422724115) (lf 981870486714155036) (lf 3422724115) (lf 3422724115)) (node (lf 16845856939) (lf 105012756414476) (lf 16845856939) (lf 16845856939)) (node (lf 16040911015) (lf 7305739392490930634764) (lf 16040911015) (lf 16040911015)) (lf 3326251)) (node (node (lf 516119) (lf 1080983764853276712) (lf 516119) (lf 516119)) (node (lf 57730333745221) (lf 1004418176765280294) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194287) (lf 6789167521225479897124) (lf 16175194287) (lf 16175194287)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 95668450983982) (lf 4630585349) (lf 4630585349)) (node (lf 1351139264859291684) (lf 837769591349788726) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1810581) (lf 115461539430482) (lf 1810581) (lf 1810581)) (node (lf 2056315) (lf 7453376416366379712562) (lf 2056315) (lf 2056315))) (node (node (lf 24740957921293) (lf 79169937801232) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669491) (lf 122606687084582) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 891787498916200456) (lf 876645) (lf 876645)) (lf 17249050865)) (node (node (lf 12147925125) (lf 117653515894824) (lf 12147925125) (lf 12147925125)) (node (lf 516155) (lf 882810540257738772) (lf 516155) (lf 516155)) (node (lf 108807751488355205353373736) (lf 909804096448970764) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375425)) (node (node (lf 303139) (lf 837769590141796396) (lf 303139) (lf 303139)) (node (lf 58829174317131) (lf 1004418177033715754) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974511) (lf 7305793448880598712356) (lf 1974511) (lf 1974511)) (lf 3309933))) (node (node (node (lf 1105927) (lf 102265520652346) (lf 1105927) (lf 1105927)) (node (lf 16107552912) (lf 131948912148544) (lf 16107552912) (lf 16107552912)) (node (lf 5973401673) (lf 6051162634893771505672) (lf 5973401673) (lf 5973401673)) (node (lf 1711438235534573660) (lf 990893079266000952) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1171471) (lf 981863889644388368) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 1004403881100640264) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925315) (lf 666609716570521612) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 5973155861) (lf 100059853537320) (lf 5973155861) (lf 5973155861)) (node (lf 1728707) (lf 1004393987374891044) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 738671708655091732) (lf 16846266603) (lf 16846266603)) (lf 3293511)) (node (node (lf 125356406513826) (lf 1117002666804314156) (lf 125356406513826) (lf 125356406513826)) (node (lf 59928551710733) (lf 122607492595762) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990835) (lf 8707908128071660404772) (lf 1990835) (lf 1990835)) (lf 3391869))) (node (node (node (lf 13355901063) (lf 131954482479168) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 7896134315027861192776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139083) (lf 6125057697579801018376) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 8707908145663846449220) (lf 1056891) (lf 1056891))) (node (node (lf 1187857) (lf 963856087935975452) (lf 1187857) (lf 1187857)) (node (lf 94300641436780481776877608) (lf 1062972116733624328) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1941733) (lf 7453232280287582666764) (lf 1941733) (lf 1941733)) (lf 3473693)) (node (node (lf 1279072873654468620) (lf 963880277192015912) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 127007486189767) (lf 122606553071652) (lf 127007486189767) (lf 127007486189767)) (node (lf 110016824881924623630630956) (lf 7748461254658811691028) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3195219)) (node (node (lf 1035927981531652258) (lf 1117012562409111596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8781650092016033906830) (lf 1004423675531460664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072757) (lf 8707908129171172032550) (lf 2072757) (lf 2072757)) (lf 107212853215260)))) (node (node (node (node (lf 1204359) (lf 10939269164) (lf 1204359) (lf 1204359)) (node (lf 129204361715851) (lf 1135006070465888308) (lf 129204361715851) (lf 129204361715851)) (node (lf 16309215443) (lf 122608834773062) (lf 16309215443) (lf 16309215443)) (node (lf 70926621024345) (lf 8707809052178392956970) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5033385995) (lf 1117012567442522202) (lf 5033385995) (lf 5033385995)) (node (lf 12416622757) (lf 9150548944137946316878) (lf 12416622757) (lf 12416622757)) (node (lf 139103053766813) (lf 801715506368626696) (lf 139103053766813) (lf 139103053766813)) (lf 9445859000902036996286)) (node (node (lf 10134659219) (lf 8043744272225569259548) (lf 10134659219) (lf 10134659219)) (node (lf 12550840477) (lf 1044957718492545036) (lf 12550840477) (lf 12550840477)) (node (lf 9076870068535266164902) (lf 8560117989505461846028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506479)) (node (node (lf 1826977) (lf 1135039055815114792) (lf 1826977) (lf 1826977)) (node (lf 13490512069) (lf 1044957720237375526) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 765702102512386084) (lf 16040911023) (lf 16040911023)) (lf 3162467))) (node (node (node (lf 2483200005) (lf 1135002774548742190) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 1135007169977516086) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 1062972121699680338) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 7305793459875714990136) (lf 8255135803) (lf 8255135803))) (node (node (lf 80999653353768227677749252) (lf 900799095143497744) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617327796375) (lf 860264503768612872) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 8560199052099731406856) (lf 942187) (lf 942187)) (lf 3187075)) (node (node (lf 712727) (lf 900815587817930792) (lf 712727) (lf 712727)) (node (lf 1564855) (lf 909832138022010900) (lf 1564855) (lf 1564855)) (node (lf 136905372803273) (lf 8707809035685718540300) (lf 136905372803273) (lf 136905372803273)) (lf 3506497)) (node (node (lf 1351843) (lf 1116992771199516716) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 1004423674591936554) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952553) (lf 8117450188125295378468) (lf 17248952553) (lf 17248952553)) (lf 3457393))) (node (node (node (lf 4764852231) (lf 963877535123947578) (lf 4764852231) (lf 4764852231)) (node (lf 32439284441139) (lf 1117005965339246656) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901719) (lf 7231754255613330292744) (lf 8120901719) (lf 8120901719)) (node (lf 16980599005) (lf 8707908139066776682552) (lf 16980599005) (lf 16980599005))) (node (node (lf 5301723147) (lf 9298140877041540218896) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136297) (lf 1004411577682149384) (lf 66524279136297) (lf 66524279136297)) (node (lf 8929278100447367282850) (lf 6272631652368769122316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221)) (node (node (lf 1261056277933621256) (lf 1116992771199516712) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 97926681079912863791333380) (lf 1004400584444756004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 6567806583544469602324) (lf 16040943787) (lf 16040943787)) (lf 3260747)) (node (node (lf 1368103) (lf 119852807847980) (lf 1368103) (lf 1368103)) (node (lf 59929625468941) (lf 1044957721042681906) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980582643) (lf 6789203551122010554406) (lf 16980582643) (lf 16980582643)) (lf 3383707))) (node (node (node (lf 2751537157) (lf 1117002671837872200) (lf 2751537157) (lf 2751537157)) (node (lf 1482805) (lf 9150548940839411433544) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675210) (lf 7305649318299359805448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 909375) (lf 1044946171204403274) (lf 909375) (lf 909375))) (node (node (lf 149534722326536) (lf 1134992876326191132) (lf 149534722326536) (lf 149534722326536)) (node (lf 136351858475188) (lf 1004392886252634124) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876133) (lf 6789167508031340363788) (lf 1876133) (lf 1876133)) (lf 3490079)) (node (node (lf 14832345243) (lf 1135017065582231592) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489772093634) (lf 1044957720103157796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399416036) (lf 8707691946493453205524) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342675)) (node (node (lf 31338833174565) (lf 1135043453861691436) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174882961) (lf 891820491177246788) (lf 16174882961) (lf 16174882961)) (node (lf 8121147507) (lf 7453313361573549899818) (lf 8121147507) (lf 8121147507)) (lf 1116999920441557020))))) (node (node (node (node (node (lf 155655) (lf 10939367464) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 6863008549512073887796) (lf 57727112241161) (lf 57727112241161)) (node (lf 131955221397648) (lf 1004418178778546244) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130803) (lf 7453367404769078444074) (lf 16712130803) (lf 16712130803))) (node (node (lf 79791760605864921497911300) (lf 136347495530531) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387139475112869908) (lf 1117005965339246668) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1810525) (lf 747672310840082440) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 1044956066809086040) (lf 2105535) (lf 2105535))) (node (node (lf 10805715085) (lf 85767007764508) (lf 10805715085) (lf 10805715085)) (node (lf 32439015923739) (lf 1004403881369075724) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986798631) (lf 765688908372852748) (lf 7986798631) (lf 7986798631)) (lf 3309861)) (node (node (lf 121506572181645) (lf 138546787221544) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 860285396503117862) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 8560280123490093989908) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 1597579) (lf 113260637044780) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 1135006070465986612) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1810643) (lf 1062972120894373958) (lf 1810643) (lf 1810643)) (node (lf 16712130745) (lf 7305739413381651562546) (lf 16712130745) (lf 16712130745))) (node (node (lf 13624254603) (lf 702640711002193936) (lf 13624254603) (lf 13624254603)) (node (lf 12148056213) (lf 9298239994716249522262) (lf 12148056213) (lf 12148056213)) (node (lf 1827023) (lf 828737104132898824) (lf 1827023) (lf 1827023)) (lf 8658034801)) (node (node (lf 14161436819) (lf 98959536521256) (lf 14161436819) (lf 14161436819)) (node (lf 16912957620) (lf 1004393986301149204) (lf 16912957620) (lf 16912957620)) (node (lf 62129453998121) (lf 882782498684698636) (lf 62129453998121) (lf 62129453998121)) (lf 3408183)) (node (node (lf 1564823) (lf 963865983540641836) (lf 1564823) (lf 1564823)) (node (lf 15638012101) (lf 1004403883382341674) (lf 15638012101) (lf 15638012101)) (node (lf 13577380161132323242088) (lf 7231952429390097743908) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178857))) (node (node (node (lf 11074084997) (lf 927840490224205876) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 109956263641152) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 129755190755416) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 8707746009480191049784) (lf 16846315739) (lf 16846315739))) (node (node (lf 81000834017453136398098436) (lf 7379517363785671557136) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9076653869361651925142) (lf 1004392885984198664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876163) (lf 8707854069482969071624) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 14429642887) (lf 98961147199528) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 990896931314827284) (lf 565315) (lf 565315)) (node (lf 1117024664621449416) (lf 8707854071681992327180) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227973)) (node (node (lf 29139809902597) (lf 131948912050220) (lf 29139809902597) (lf 29139809902597)) (node (lf 1053962173196812426) (lf 1004403883919212594) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896947) (lf 909817290588504100) (lf 7986896947) (lf 7986896947)) (lf 3375481))) (node (node (node (lf 9597689991) (lf 10939367488) (lf 9597689991) (lf 9597689991)) (node (lf 63225878470707) (lf 1117024657037197376) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 8559919828922833928200) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105597) (lf 8560199085085080240196) (lf 2105597) (lf 2105597))) (node (node (lf 11745239183) (lf 85767007567900) (lf 11745239183) (lf 11745239183)) (node (lf 3825639465) (lf 105012487979016) (lf 3825639465) (lf 3825639465)) (node (lf 7315693637) (lf 738667310608580620) (lf 7315693637) (lf 7315693637)) (lf 3490065)) (node (node (lf 10537361547) (lf 117653516058664) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 891817740586237988) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 7231925398996240449556) (lf 1941613) (lf 1941613)) (lf 3457357)) (node (node (lf 56628003266567) (lf 981897974504865836) (lf 56628003266567) (lf 56628003266567)) (node (lf 1504262753983479822) (lf 891817741928415288) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16980582629) (lf 8117396146029278461990) (lf 16980582629) (lf 16980582629)) (lf 89619861667856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966985670700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 900818886352961588) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 1044942878508122180) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 7453376411968333201450) (lf 16577880279) (lf 16577880279))) (node (node (lf 109960357789828) (lf 1117005970372755534) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482931) (lf 1135024762163740748) (lf 1482931) (lf 1482931)) (node (lf 68725718605901) (lf 7231889363602151653384) (lf 68725718605901) (lf 68725718605901)) (lf 2056383)) (node (node (lf 1187977) (lf 9298059818845317169180) (lf 1187977) (lf 1187977)) (node (lf 12550824091) (lf 1004411577950584844) (lf 12550824091) (lf 12550824091)) (node (lf 15638257863) (lf 7305712370893166362636) (lf 15638257863) (lf 15638257863)) (lf 3309863)) (node (node (lf 221207) (lf 1080981565829988392) (lf 221207) (lf 221207)) (node (lf 57730333745223) (lf 1004410480183771174) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194347) (lf 747687704002871332) (lf 16175194347) (lf 16175194347)) (lf 3375457))) (node (node (node (lf 872488965) (lf 138549404860460) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 9150566944242804670516) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728661) (lf 1004423676739420234) (lf 1728661) (lf 1728661)) (node (lf 16712016057) (lf 8707691962986127622194) (lf 16712016057) (lf 16712016057))) (node (node (lf 13624500363) (lf 810727101253877776) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 9298276037806919712880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 23623368796) (lf 7453367386077380771848) (lf 23623368796) (lf 23623368796)) (lf 8657969217)) (node (node (lf 10182836931262867980292) (lf 109955994976296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16912908444) (lf 1004400583371014164) (lf 16912908444) (lf 16912908444)) (node (lf 108807456308923179341512744) (lf 891789697939456012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277113)) (node (node (lf 8191210140627507527822) (lf 900818886352863276) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044945627757707400) (lf 1004411579963850794) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657395039200706664) (lf 8117396144929766834212) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342697))) (node (node (node (lf 13221601413) (lf 837769597188259894) (lf 13221601413) (lf 13221601413)) (node (lf 1425552) (lf 113254932774976) (lf 1425552) (lf 1425552)) (node (lf 1108007568553951382) (lf 1062977068226936936) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 8117477220718175928376) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771571798154) (lf 1116971880478670864) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737953558581) (lf 860285394489851912) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892547) (lf 6567707499954620760076) (lf 1892547) (lf 1892547)) (lf 3211529)) (node (node (lf 5972877321) (lf 1080962874132037672) (lf 5972877321) (lf 5972877321)) (node (lf 1614019) (lf 1062954525352886292) (lf 1614019) (lf 1614019)) (node (lf 8255266891) (lf 6789140490831622602772) (lf 8255266891) (lf 8255266891)) (lf 3162439)) (node (node (lf 88255274414891845003001860) (lf 963880277192015916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 1004411580500721714) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023667) (lf 1044925280483475492) (lf 2023667) (lf 2023667)) (lf 3539321))) (node (node (node (lf 11208351879) (lf 117658683621440) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 981894675969966152) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12765696388745191374874) (lf 666607517547266056) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2072813) (lf 1062957271447437380) (lf 2072813) (lf 2072813))) (node (node (lf 11745222791) (lf 85766202294300) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023593) (lf 1044940126038065160) (lf 66524816023593) (lf 66524816023593)) (node (lf 1908965) (lf 6272640659568023879692) (lf 1908965) (lf 1908965)) (lf 3424537)) (node (node (lf 1286173) (lf 138546787123240) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 945860936114782244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722466349) (lf 7231952420594004721684) (lf 62129722466349) (lf 62129722466349)) (lf 3490127)) (node (node (lf 88859811120682653817520134) (lf 1117010363385823276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197967) (lf 1004418177973239864) (lf 13893197967) (lf 13893197967)) (node (lf 16711983285) (lf 8707773021182350671910) (lf 16711983285) (lf 16711983285)) (lf 963877532305375248)))) (node (node (node (node (lf 1335429) (lf 100060054863916) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 981883680853590068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512451469747699730) (lf 909835989198389318) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 8117477213021594533930) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 1117010368419266646) (lf 2885787659) (lf 2885787659)) (node (lf 12416622757) (lf 1117024657037197388) (lf 12416622757) (lf 12416622757)) (node (lf 8389369885) (lf 8560054936911655288840) (lf 8389369885) (lf 8389369885)) (lf 1958111)) (node (node (lf 5570207763) (lf 1080949679992700956) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 122604942458892) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 7453313345080875483148) (lf 16577781959) (lf 16577781959)) (lf 3391789)) (node (node (lf 1288063580033433614) (lf 1117012562409111592) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 48933166948361) (lf 105014501244966) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943823) (lf 7231889378995314442276) (lf 16040943823) (lf 16040943823)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 963865988708352046) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 100060658925622) (lf 1433647) (lf 1433647)) (node (lf 1613973) (lf 122609640079442) (lf 1613973) (lf 1613973)) (node (lf 8389615707) (lf 7748524321546269409330) (lf 8389615707) (lf 8389615707))) (node (node (lf 42333143965709) (lf 963849490866176016) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107859607) (lf 14965997631) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 8707754990291166740488) (lf 942181) (lf 942181)) (lf 17249018097)) (node (node (lf 810733704834072708) (lf 131948911886376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 1004410478975811604) (lf 516151) (lf 516151)) (node (lf 136905372803303) (lf 8117477196528920117260) (lf 136905372803303) (lf 136905372803303)) (lf 3408193)) (node (node (lf 319523) (lf 100059853537324) (lf 319523) (lf 319523)) (node (lf 43435877294091) (lf 105014769680426) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175177961) (lf 7453367401470543560740) (lf 16175177961) (lf 16175177961)) (lf 3342701))) (node (node (node (lf 2617319431) (lf 107214866481210) (lf 2617319431) (lf 2617319431)) (node (lf 16107552912) (lf 136347495530560) (lf 16107552912) (lf 16107552912)) (node (lf 8120901719) (lf 6124949611188743929864) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227553884) (lf 1044936275599753272) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1140973575) (lf 1116971880478769168) (lf 1140973575) (lf 1140973575)) (node (lf 4362543159) (lf 882810539452432392) (lf 4362543159) (lf 4362543159)) (node (lf 1925283) (lf 8559955859918876213260) (lf 1925283) (lf 1925283)) (lf 3244301)) (node (node (lf 5973155849) (lf 900819985864507432) (lf 5973155849) (lf 5973155849)) (node (lf 1613893) (lf 860280998322323492) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 8707601874500905631764) (lf 15906726091) (lf 15906726091)) (lf 3342663)) (node (node (lf 125355399856260) (lf 1135017065582231596) (lf 125355399856260) (lf 125355399856260)) (node (lf 59929625468997) (lf 990896933328093234) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880243) (lf 6789167522324991524902) (lf 16577880243) (lf 16577880243)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 138551552344128) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 9298086864632337252424) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733373595) (lf 6272631650169745866760) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 1044943972181147718) (lf 1056879) (lf 1056879))) (node (node (lf 1224988445433233416) (lf 981870486713892892) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136901614297269) (lf 860268902083624972) (lf 136901614297269) (lf 136901614297269)) (node (lf 15906676933) (lf 747674509863337996) (lf 15906676933) (lf 15906676933)) (lf 3359007)) (node (node (lf 86322065875085) (lf 981894675969933352) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 990896932388569124) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016382146554406048989228) (lf 828743701202665492) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3227987)) (node (node (lf 1035923583015338118) (lf 1135026961187029036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174932169) (lf 1044940129259290680) (lf 16174932169) (lf 16174932169)) (node (lf 1876149) (lf 6789203553321033809962) (lf 1876149) (lf 1876149)) (lf 89620667269148)))) (node (node (node (node (lf 1335431) (lf 13086752812) (lf 1335431) (lf 1335431)) (node (lf 129205167022219) (lf 7896107282434980642868) (lf 129205167022219) (lf 129205167022219)) (node (lf 14430134419) (lf 1004423676470984774) (lf 14430134419) (lf 14430134419)) (node (lf 66527500640313) (lf 1062942977796276266) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5033517067) (lf 1135039058432458864) (lf 5033517067) (lf 5033517067)) (node (lf 12416622741) (lf 9298140911126400680014) (lf 12416622741) (lf 12416622741)) (node (lf 16980353181) (lf 7231952413996934955016) (lf 16980353181) (lf 16980353181)) (lf 8658067577)) (node (node (lf 10403094675) (lf 9298140883638609985564) (lf 10403094675) (lf 10403094675)) (node (lf 16980074677) (lf 1062972117002059788) (lf 16980074677) (lf 16980074677)) (node (lf 1908841) (lf 8707691942095406694412) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 1269911) (lf 1135043453861691432) (lf 1269911) (lf 1269911)) (node (lf 110514274869385) (lf 1062954526560845862) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040714415) (lf 8117333094534983532580) (lf 16040714415) (lf 16040714415)) (lf 3195235))) (node (node (node (lf 4630683653) (lf 98966985769012) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 7896107283534492270646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426781003847) (lf 120959097602136) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 7453367412465659838520) (lf 16980599027) (lf 16980599027))) (node (node (lf 81000833945388945089052676) (lf 79169937834000) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135801968418983) (lf 1004379691844468744) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 8707773004689676255240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 5838921751) (lf 1116988373152940072) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 1004413777510744084) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465828) (lf 990868890010189836) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522881)) (node (node (lf 1368227) (lf 109955995140140) (lf 1368227) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 1044940128319766570) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974505) (lf 8560172045895129923620) (lf 1974505) (lf 1974505)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 1116999922454822970) (lf 2617434119) (lf 2617434119)) (node (lf 63225610018867) (lf 1080981565829988416) (lf 63225610018867) (lf 63225610018867)) (node (lf 8120901705) (lf 7305541231908302716936) (lf 8120901705) (lf 8120901705)) (node (lf 2072827) (lf 891820484265033796) (lf 2072827) (lf 2072827))) (node (node (lf 5301723143) (lf 9150666003643397701648) (lf 5301723143) (lf 5301723143)) (node (lf 8120639543) (lf 909832137216704520) (lf 8120639543) (lf 8120639543)) (node (lf 1876069) (lf 6789140486433576091660) (lf 1876069) (lf 1876069)) (lf 3375377)) (node (node (lf 3959660571) (lf 1135007169977434152) (lf 3959660571) (lf 3959660571)) (node (lf 11953940559313576148996) (lf 860288694903832612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 6789167512429386874900) (lf 16846250187) (lf 16846250187)) (lf 3293515)) (node (node (lf 30239724216359) (lf 131948912148524) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285601153036) (lf 1062954527366152242) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2040051) (lf 7748434242956652068902) (lf 2040051) (lf 2040051)) (lf 3408255))) (node (node (node (lf 2751602697) (lf 113260637044812) (lf 2751602697) (lf 2751602697)) (node (lf 31339638579237) (lf 9298122893429356281928) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191345281055680184474) (lf 738665111585325064) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889000144529899582) (lf 1062960569982320714) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 9731956877) (lf 783712102170083356) (lf 9731956877) (lf 9731956877)) (node (lf 136351858475188) (lf 860278797688422412) (lf 136351858475188) (lf 136351858475188)) (node (lf 15369543845) (lf 7231889365801174908940) (lf 15369543845) (lf 15369543845)) (lf 3522847)) (node (node (lf 88521223348365) (lf 117653516156968) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 1062954526426628132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957302051044) (lf 7305793440084505690132) (lf 131957302051044) (lf 131957302051044)) (lf 3359063)) (node (node (lf 22542605918217) (lf 6715425586424339398702) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107815112) (lf 1004411581708681284) (lf 16107815112) (lf 16107815112)) (node (lf 8121147479) (lf 828755795830571050) (lf 8121147479) (lf 8121147479)) (lf 10939105320))))))
set_option maxRecDepth 524288 in
private def p25403 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d2e3c987c98f961f227a4c2f305e20b7c4aa4f478a2214fa7a2c06b1e8701140444f4189fe3c4a79fc4a50c260ddc2284f3d894a3a5c79a861308a13b9635a8ee51e66137279dc6b1095a3bb41a140938096024a51dc04700d6022238ac7330e29257651d82ed05ae257251dc96d05b628ea79ccf331e693cde00e80889e6b01ac0fc4f338a32145434e426f837609ba772c6b51dc93cc627c81d68da31e343684f2f837e14440fa4f2d8ac602bc1134f298d3e19520edc1bd09fa0a4c0ed4e7789c614c2736c59d0b32137210cc1b9012e086272fce771cda0e4c72f4ed5845e3b5273bc399071a39da69bcd3702ae054c6684d379a32054466a4d299a6e3ca469483cd1a8d3ca669b8f29079634b2795c39909c60d7a794c3d11a6f34ec69b83d71a453c9e6468d5f02a637fa506ce951e4e28241788a0c9e4f0b5c16f8a1a9e4b014409b4f238d121a043194a919522122c54c4f218d421952739c3d3079e39ca78fc03b06c13c760dc809f04313c660de8f1886c3139c1b04ed587b6139c2a683470372025c01d8ed48e971e343a541d989fe014c0ec4f1b89fa17e2375c78d0dd5074e02681d29e3301340ed4f1789ea19bc2fc4f158e9a1bb639986ec9e27014c0eb4e978a363a5a788c6a10c6e15ac24786570b561f543eb87ba9e1f1a8c1a143418d4a0d02786c6ad095d3c260de82a71e11034e06986b30d3918c61a884a7094a0e12314c6290c621a72785c09f042d1c7e3e8871e9e1301440ec4f079e0e08241018d8c9e0f37840ff8da69e0b049c21142ad866e0ab2367c6cf0e893c0e19983409e0300d41ae41f7837e01dc12481f69dff0ac474b4719814e0f0a379c7350c831f7438c463f8f221f5c37940d38c8218fc26e40cf819e004c0694efd837e07da77dc0a707893a5e0df8e969df313bc2f4853e9def13bc317853e9deb05842384ef3814e0f1a778c3411ddf12bc776c73d0f2f1e643cb4eeb89e63ba602681d69dcf0cec3268ee58b1e1a72771c4a30676193c34e4a3785da0b6c51b4ee189ca073a768c50900c60dc23e9c0870e061b3e3e986ce8217042c7684edf8212033276ec6450d393b6e36387049db308347484ed78ce616021acc34706b13b3e26384c107460e02764c1b5007208c40e84ec78a9615da086c04302193b161a383608f67153411785768ef30d742bc87598e8e1b1e3e287b28d7b03d41f9c5a104a5043608180cc821713d472c8ed7021a0fcc27e8dad09f6390402081b509ea396426f84c9098e13045f88bf30d7a0744748827d040208346f28ca700d61b1c0fc81f71bfe091c3ac8d77050638ac15e87790056049408581ae8ef315341a384df0992131400a804304f2346418283db012e08641ae87119d921c423acc4c9098e0114015811d0217042c04446bd87e613f46d684fb1c8201040da84f51cb2137c26484c317e22fcc118822d1a3237fc11282270482090c1868de51c5608040e7827d050635dc0258185020d04361f984fd1b5a13ec7208041068e06d427a8e5909be132426384c309820e1c1c58399021a39246538d7700da0e041f083eb1c9a0f3476b86bd1bfe1b1c0e78283044e0c3471546c7899213041008ec68d7b152c04f822d077a3a443ac85270d7a1ec42bb43f389fa36b427d8e4100820d1c27a8e5909be0fcc363835d070e3b3a363c4fd1b5a13d472c8ec5012a006c27d8e41008206d426f84c909821d0c3a586bd0d8e1c443838e91040237940fb8241046e1de46ff43f3879a0f6c72680a71a31043627d8e4109de395c26484c709822fc45f9838707160e647248ca700da0e0402283f300560474086808a9daf1c1c363874b09fa36b427d8e4100820d1c26f8ed71c9a0f341b04ed789fa36b427d8e4100820d1c2778e5709be131c260835f070e0e2c1cc8e49194e0fac03683809dab086438886bd0e860d82769c61702920b1a767cecf1da313bc72b4ecf8036004c1cc8ca71d9b043c0464ecb9d22149c2bb4ec98fa21d0a763cde5048207da762c22d046237fc0528d189d871d643e88700839b00ec0dc822b09d60732760c10501153afe30b8149089d1b8606d85790aee1a8432a80fb0faa1f5c37046f9832e1e1c3eb86f89d7b1894315869c9d77013c1b24eb98de21e643e64eb78c86120275ac4f303a9024e05280c88123024c00880908c330d4c30c4eb3823a04da755c54b07a215e230cc563015e0f1208fc0a504820892083c1370046047408380c8823b047c08e81ae8893112430c470b9d561c2a758c4a70b3e0fd2727c1c3052a393a3aac78d0ea93abe12082529d5b1f443ac474f8d7a1d3a755c7d10f4d1d9e3df87669d531f4438847798a9a085a361c6c30ef11ea6281836e8d7f1afc3d44ea589e23a923a8c6bf0ea11c8627981d68e1b1c343e987209d4f1f4c3864ea5869e0e9c1b24ea3837a074a750c34f073a0d923afc6c70ebd075e0de81d69d3f1f443854e9d837a076a74dc0fd0dcb1e542c2c7bf0dc9051e0a18147005516062c284c30b0105060a2814100553a66321816b09013a5e03b81f886870ccc1a14e9585d60b8c1688a3a9c9f04842ea82769c7f38fc72183cf1c9d38fe1e983d91c7d3a4e22c8a8c9ca73a4c72983db1c7d3a4e1ea83cf1c8d32d61c58399072a32d2748c1b503990d6e1a3835a9d1f3a3c6a183d91d113a3e1ed83d71a7d) (q (ReplayFast.packedGroup 6 0x8f22a2c5450982151a7f5c0b71f4a1b9407c4fe9827e18140cb872d05591b2e36580f88d8b03ec36f85850d8a1e540a684b09fcf106c2274fe580ae07ba7f1c561044d3f8631b86569fbf125c24989189fbb1db43ca4fdb824209ca7ecc14908a13e463518f909faf0d541a9847e9fab064c07d47718f1e12ba37ac01d026d1b26364877082e703ec37a81729fa7106c75f4fd18dba1d327e7c5311f9b1afc3a2406780ce02227e5cf0109593f2627e81d48f031e043c94f719ee20f9a7e3c2351ed93f1606d80f89f873e5c1af416582ca059c0154f63835e0af412546cb8b0a1b2a374c7870ed5020e29380830dd105762588f6302b93f0606285790dba1eda7dfc6a506853ef6307869c9f770ecc7dcc58d07cd175e2eb869c9f6f163411e4fb580a23a727d9c5311f631afc3814faf8e7a3eb63cb84b09f5700ec0624f719ee203e27d4c0d901f13e9e348824a9f4b125c7d1c6a3095d3e862ac82229f3f1e8c39b434381720d0a7cec08101f53df67be85aa9f3702042308f9989623d8c0ad4f978e121d327bdc08108c203f474cc6e50961341e32086de946718f41d98470945f3c0c7bd815a945b193c2424a25883612121a1c343046a03e250dcd070462387a31fca33144a18fc50d86b11f121cf43cb8ee10962122451784a31d32106c22c8a2c9f2b01ac77e4f938d46124c2b88f919e1612ba7c7c2350685120e0b584829f1b146c1c14f8b84623b247c2cedb0af116be0b6864f090516a62d786770b511c5e3578342846b1b9c39e42338d620d0c39b8717046608d41ee8ee09207129420d8e988c7f240c31f8f849f131ac41a14f87808e3a727c2ca1b1dc31ac47704f8381b63b927c0c58501f53dfe35685891efa16b27bcc7a50b5918fe24a8a2482eb05d431f84ae8f871cfc3e14f61866a1d0a739c0471ce528ce5198f611ef13df67b984b09ef71bc439e4f799466286c3528eef1e1d3dde1768f029eeb12bc7b9c7970f813dc63b486de9edf043c0484f3d8b1a08fa79cc5111e691ba607d86e90b591bd62c286f49e571b0c3a44f1f8c6e11ba785c6571e031e8c3c84ef19e1a3b9637280fa9dc33bbc1a14e9b8e961bda739c4f31d3901a605c8e9b095d019e0338069035d257636086f68fc713b429f47e1832e1e7a3efc0f90b561ba637487c28fbb006c04447db81b603ea3ebc0471d451f5624b84ac8fa306fc77241078096041a3bcc3470ef11f2e0df8f388f8b06fc79e433386663bc23dfc3d51ce51ef61ed8f1e8f7300d479547a99e9225721a0c33306810d861a383608f330d1c780478d8aa23c2a3c5c3490f510ce60da8ee0823f070408f426d837609b20e5c1b5039508f619c823c843706e410d42178372085a1b6c34906d90dc61a48370855f0cdc15741ef836e07ba0f5c1b703d507b60db81ec847f0ce411f43bd86960ef20e7c1b5039d07460da81d086bb0d1c1ae4741807e0d6a20bc34d082d0dbe1a4836e88270d342094415869a1052364c7410d911cfe3a0873e8dd31d0437441978f32065a3b7c7990edd1cce3cc878a8dcf1e6437346f18f321bc2007c733001d1c2639987088dbb1ccc36e46d38e661b4a360c78d0d811b6e3c686da8ef71e343bd47a58f7e1ef23b6c7bf0ed91c6e3df871a80cb1f2c03247818f961e023d1c7d70fa91e1e3eb87868ecb1f5c3b247318fae1cc2392c7d70e491c5e3eb87168f3b1f743ce46c58fba1b123c2c7dd0f091dfe3ee877e8ed31f743b4472f8f721cba3adc7c50eb51b5e3e286d68dfb1f4437e43358fa20cd23b9c7d10ee519fe3f0867e8f431f7c33f479f8fc619fa3cec7db0cfd12fe3d084be8dff1e7c25f46fd8f3a12fa37dc7a5097d1bde3d184be832f1bf40cb46cb8df6065a364c6ff032d1b1637b819680cb1b2c032400f8d92003a360c6c5001d1aee360800e866b1aec007430b866a0c2a1dfc34b077d0eee1a583ba88330d3420c4eb789463ada79ac1bf1e693bfe28d8efe83a706f40e94f6d8d623c0a78ec5511e391c661a987189e0b176c7824ef386a63bca764c4e91d913b3e0368ece9d6b06f475a4efb86a63bea768c3491da13aee1a78eba9d33127474c424b867e092a0eac1bd03a90fd625383f484430704110422583820892111c1c104450d961a7836488fb128c23e43c986a60f221e1c35307850f061a983c0858b0cf416242c9867a0b22165c33d05950c6e19d831a83f306fc0fc41f5837e07d20fdc1bf03f5089e0e0822684e7070c1394277838609da211c355084507ce0df81f287070d441c14453894a114a228c4a508a1113e252844e85870cf416142c7867a0b1a13dc1c304f509d60e1827484f3070c13c4229838208a21c2c35107090e061a8838086fb0d441be437f86a20dfa1e2c35307890f1e1a983c688971294225444d894a1132242c4a309091206251848088ff128c23f44838946120a7abc3511ead3dae27c8ee89e5b07047964f6989fa3c220ecc1bd03b13afe2528ebe9da70cf47694f67809e3a927b2c4ef0bf13d8e3c986ef8f961bba7b0c493144907de28d81f69ebf00fc1af4f15825e3c541af4f5d89de14fc26685f89eb701fc63c47838f321e0a394c7cb0e513d660358077075d3d5e03b851b070903be07780eb00550d7e1a3835e9eab006426381d69ea71ac42564f518982075a7a7c5110a853d362c8858f09b9) (ReplayFast.packedGroup 6 0x407a239c04104d73f0c0e741fb86760cf419f81fb04d611cc25f801d04f613340fa44bf867a0cfc0f94473a0c60cf419f8bc9179a2d6c5ef81f308e6132c020833b067e006c0358229159e2e8c10686d1045a3a42239c33d067e07d2221c33b067a406c5e4426b86760cf45ed85d5051e09d20fdd06306760cf419f81bb03f6303c6108b7b189e0d1c80c8aef071a40dc58d83db0f321d0c3a687091d921f7c0f981f50036132c28082290dfa15345df4269812e03020fdc26904d607ec80c8ad683f707ec80c8af283f712fc37f907903f6153422141fb897e1bfc0fd85cd08e51bfe80c8ade88e70104831833d067e07cc0fa90190f06006c2658adb15c61d3c1e3838b0e8611cc1ae83d715d507ee25f834703f606ec37f87510f07418c19e833f03e607d480c80550036132c56d8adf078a0e2c1f0878a897f01041a381fb03760ec41e6854b0f0628d43ef86f70df612fc3a587090d8e3b2c1ae41fba0c60cf419f85010a0607ec0358ada8f071a3c19d8699067a0cfc3c184cb0aca07ec00d8220946b0f34020906303a21c1c3a5835d0716406456d47df86760cf4131825f14691e0e19d833f045a088c221d019159509ae1349019158909a60dd906306760cf419f8443041a07cc0fa8b6316ce2dfc02a801b099614041a38035073208a45ab854d04d22dac1e283e10f161d3c3a887430dfe1e642e68b7716dd09a62a6834703760cec19e83cd013e0d743a186fd066a09ac1348a348887418c19d844317fa2d9c612804107321e0c60b83cd06ba1d3438483391d2209f41418231167240cc5864783873201048319079175a08b435ecfc31d21110e19886bd16c62dfc3c1844316d51e0e01a8503072601641a481bb079a152c1ae87430e8a1d3c83a86fc888700d4281839300b20d240dd833120f22d5c2a687df0f5a1bdc29785310b9a172c2e386a70b462dbc3cf878316ee0d743a1874f08860dc25bbc3d7084e2dda3efc03507261d2c1af46d1806a0e4c383874b0f320f6c1e686d08d7b140c1c9805900661af460987df0e021c0c3a786bf06e214c422e8c088fbf0cec19c8e9104fa0a0c59a83250462061458446bd8d7a0e4c3ef87988d7b00cc281839300b20cfc3a687450da61afc04386bd0a5d1f7e0198503072601641a487b90e861d343a2874f0da61c2435f878b010e3a44297853101b602e4353856f0b121f7a368c5030726016438087070e061d3c36886bf0f16021c29780db0b463dc283cc33b067e41de2b180af045141d635f878b06e217342e585c70a5e14c42c484430d4e1e0c3cf475393fe1d4c19f833d098207d2837cfb10a5d419e00883649f5b15441de4e938876115c7494be789960f1257fcfad0e591d4e4ff906306761a1c19e8695067e419c1b2838720320e9c0f981f520d6015400e84cd0a0218cc13d87a9178a2f9c5698bf108562fb483785cd06e21d4c3618153166210b457f8beca0e72c9462350718d861d4a7d9c4e51f660ce2837cbe7087a2fb2836c6b109120cca46dc45911b541ae19e9069860217c417c5067867a0cfc00881f2a0cb1b043835063867a0cfc28d807703f53cbe19e833f1e5d4186265801b03f53bce2ab8ef28117022c82fc01b0195417619f824e964b0cfc2dd810904a927fe4ff8b24a0b716fc1ff505981321c1c36d80c4a0af0fac30c505580da0e0a5c5c09f0aa20efa4ffcb8b13fd414e33785b90b01414627d8b9780920ea41b24b8b85362e5c5c5504f83160cec338832aa09b0cec1954b9782aa2e5a825c33b067a412609385db04f5411e0248364964b2c9415289fea08b16e41285043a042030212bc33f04ad4106026903f89fa075a81ec103049d407619d833f203940ee261801303ad40e64e482d7137940de19f90358212093a7d0c33b067e3e82819c185064940c627c8f18a05f025c062502d80a23a8a810c6d70e09407e19d8326a03b02941104b9f8c360bf25c3c3930a0601641b84b838716140c73b4b538b9a2bfe08d841693ff27fc80e8b8693ff3f245a9833d203e0cf419f902113fe0cec5038fc916a626a41098b83044608842ac80a5173e08c457f502b82de0ca2752c0491d4940a6087824ea04f19bc1935021867a0be481042578b7e095a810d0211716409616d82d71285408e19e82f8a04340745c3833d20422d4c80fc27f203d408680e8b87067a3da45928281203f0be45c5501d86760cf480dc5d504e9406619e833f00d607ca221c45d0885405e02083590bb33e5c74845d78bb2175a80ac6390cad404e27d8eba8bc7178c2f98e6ca02303847dc4d8187b63602807c3951ced40360ac86ef0f2612c2805c16d0c9e1202804c08102b908d611a8f02a00f185416547a18d46122c25746058c0a04fc1574443827a17fc22147318e621e82554c4eb06bd09c62318459155105060a0802b04e20b1a802ccad02a635f2741c2df1d05400e16f813b0c020aba7fec4611ff940067fd87cd9f5a1f3247bc48b092e23da229c14908a53ffe31b8f909ffb11642318a7c9ff717fc3104e8382763fba732cd290f7e39941ed8e829ff3118c7494ff79cfe350c1e78e6e9feb15bc2b589fc923f124c24a8489123d3fce20d844a9d1f3a3c7354ff1875a15127f7c6a908c63e627f6c6a505c63c0a7dac33b02d206ba148c2911f693f3e7e7835c8a8f1564112423d8de6))) (q (ReplayFast.packedGroup 6 0x3da457e8201041a2c0455f907980d6011483ac10f0111412e57c8b1d0d0a1a4c825861b0c6617c401f902509c60d7c3a286bf17061d3437690630cde414c57e820116020cbc0b7812f05062c0c835c2b105f1412e57c803f204a138c1af87450d7e41ac5c1904b160e0a6c31f8f1720a6175457e8283160541ae2318b16a0c712942518113022e04545898b030bb6108a830c3551e094176154826ea0a713e4827c29703a9412e105820f15fa2afc798c0471e6140f65878f5716013c2627c8f08a04f128c25385570781409625284a7070e0e641c58abf161e406e036837e9707138c25284a717062c3c7ab8b010a0a14c41c3839906fe01b455f4f8d87960f6458846598d461962146c54b09ce0a327b8c0771f193b7635b86328d6b1ad476e4f5186b23d267e6852e9e5f0e54271861f040a14c246dc46311b53bee03181ec9de7090477e4c2181320f4c6104c998456326276dc50f07013b2e20b8ec1800e0dc2753c67317bd2fb6321847c97bf15642c14bd7863e089a5e2c5590afd151e1208546977716ec2bf4ba38aae0f125a7c4cb1df92d2e2b183c6968f02641ea80c0967b0c3413c4ae38132152c5714b318a060e4c02c836e965b1534117821896530ac40fc4b058a0a3f9257bc503072614c2571c3d507792b5e1ed835c88a7185c22944b7898613041f5838100360f12232c04103a10bf6753870284af0a9419d81891d81022e17e8ae3045241ac19d8465203a022c13e8ecb204e12da045c4eb0082095c383874b1d8a022c8278b4715ae0f2c5a58b3c8117095c0458bc502aa2f4a12bc4eb0082095a045c11509d601040fd87010e0e1c7c375874b025e3b141af808b05562bdc137408b82de2fc41c3839701162b4a57bc5cd15ee109c2308495187d2bde5f681551869119657b8465160912de25b8b4f05062f7a25bc4eb008212dc762874d0e122e8c5968b29045a2cc25d1c28317762e8a25bcad7096e0a0c5eb4bbb845a2f5a56bcb4707ae2d3a25bc22d07ae2eea17ecae3045207ec19d833d17922c2459a803d0506045425b82ab17c640745d48ad70e1a304c11681d10e0e1bac097816f05360ca42f482fc8e1b0cec3864ad7867613a4609870d8536409a25bc1fb067e12dc0ff903d15ad12de604803d050604540fd84b7067a40745d4870d039e1c0438f826d042605544d48af385362f8a386c4e915be414c60944b795e61c040e784b7096609bc38681ea95e73a7c38f8af297b704240674b4b8cde300220cc11b08312cc6275804103f60cf40e88e9104fa09fc1008b3105f618bc5a54bd789d601040fd833d17ae0f5c762874d0e120744748828504022f1417d862f17b53b2e19d818b1d8319c419444198b9a1062607c3cd0a9615e2600c4f5179b155c2c1425783f60cfc0e781d10402095c12747cf8e7e1f3a5b7c7cf0e7e3c0a5adc6ab1e052b8e1148ae320d62d7a590c16f06492bee233841895c72d6c5718afb16422f340fd82ab085e2dbc5b985cd023609bc391877b08b2105a5e6c33b04fa40ca579c1eb097609ba045c105011508a619d833d04522bbc57d85d504f600540118ede95df0cec19e85d5052609d2571c15516e508a612d822909d60a3c221422984524172565c01500460332560c54d0aed2af600d80cc8117010c045452d802a032e01180ca851b3b143ac857685170d7c795841684530a34114810915ed08a6145822908ca07ec02081fd050a073c38381510dd60a14020810320960cec19e852d15c511960aa8b1485170424582833b067a1754145827484af40740fd81ff067e040c1288aef159616e41168af284530a341148c0f16122cd412b825b08860a2c5f1815102062b5a146c33b067a0a347ed427389a6160a114c33d1c9e08a41398af700820d1c0fd850504020cf42328ac100ae0e643dc87430e9a1d1474f87090d7e07bc19c8e7705a609f430d82fd1661119602081fb0a0a0804232835f0e8a1afc5e6852e88cb0e545a14273845209cc02081fb04020ce4383874b068e0cec19e84650baa1ee41af827b157a0e1c5bbc015003a3b32232c04103f6080419c87070dd62ddc089812f02de1192296c117025e05bc2ea827b08cb00540118109019509ce19d833d04fa406a114c25b045209f42214229a09630141a68b0903f6141410081b706760cf419f852d04e63f6c13a811300462cd42e184d3007a08a419c8ba90e021dcc37e84190a9a15442328c131de63002296c1fb040214b419c803d1d730a3459a4c4f80863b025e6c5a1067e040c12a4b25964a304a296c1fb0402141438186bf1612313c29685a102122f32627c33d05163d245f14c2584623a42610c467077d305e76d857697fb03142488eaa979b0cfc12a4bbf961208ac5d44bad89fe3ba25bfc5030a5d27fe0e78f9706b907ee4ff8f2f03f503460c280d096ef0cec19e85d504f52dae04b8099175241e46004b0d806a0d7c367808683f727fc58681fa96cf1d3c5abc74306bd2ce610787450d7e0b7c73b47118e220d7258dc2df05e226da586c33d067e07cc008833d067e3d440fa4aeb8022075a3a9c22320c208820fdc75303f62b7e56f84e509c62d8a56fcc0f09d62dea0fdc75313fe07ec19f85bb04a12b6e26084cb0afd2b3e75c8158946b168429747df8aae3bea3c1c5bb08091bfe81289408da3134c2fc44bf8cde) (q (ReplayFast.packedGroup 6 0x2dc411580c50cde0a948154b4d8baa048414a8278967b0c1410c8f0904562dc2370c4a5094e2eac5d98bb517722ef4271803b079e119c1ca90a70e861d343a287471d5a1dcc36e86bf0d8e308420c8b1d097212f45d28bc30826175414a843d175e3c2478b8f5716b2186c5c282011ced18f62178437094a128c55d87770dc2302c6038c03181a119c3df863c8dc3003459e8c4108d30e542348f6916f111a66178c3901320f6c1a387bd0e863ab42a583bf08d22b8c3a386c70e9a1b7401d84e10462405c5a3820d0dc12cf61a387bd0e8e1b1c3a686dd0e863ab41ed803b001a138425284a7163a30a46168395167a3da45b6901704022e4c7ab89db087a306259ec2311ed22db258ec0990a9630841df8af104623da45b84af181322ff23bbc4a5094630cc6268c49187a30541e784670c7b1164545435b872a3102153cb9317d62f4403dc2b11c9d00366118b1d001a01ec5a68f6915e101ee153807b184612940ce81a3094604a41ad90bd182218f462284df09d605540a9877716f90a9e0068c23163a0a9c578cb7d045608c45e08c511577156437cc4f51775003603d90bd1822308c58e803b15762df4275800d02de1be45a6842f086a30ec6258c45210a421c84b90170e861d3415287730e1210642328bdd05ce393c0908bf905622e7409b46f9801a42f46088abb16fa13ac6118b1d007604b406b8707188a1d2c84b835e801b42f46088abb16fa13ac0068b4d0df218f603d90bd1822308c58e803b084e30ec6228117212e0d7c3a187730c792aee27e82a7001a2d34622815502a61dde5fc8af1053a3e1a37cc07b094a128c611819d001a068c1adc18d0eee2472006c07b217a30446118b1d007610bc21a8c3b18963114842909706b61d0c3a687730dba0314006863d88b21052153c07b217a30446118b1d007605bc31e8b4d085e10d41538f251876312c6228121210a425c5ee835b1e56106231ec07b094a128c09682a3188a116451540d789d6119203dc0d71896311421a8b4d02aa2fe403d829b0ce242a203dc0d71896311421a8b4d02a62bc42138c3b022e42f46088c23163a00ec845807b079e0d6c3a686dd0dda026409780c5017e09f407a863d0df21f5c5be46f984fa10d45a68c23163a0a0c1158bdd1782175459e463d988a10d45a6815315e2110600a8f3681af42f46088c23163a00ec845807b079e0d6c3a686ed094a128c2338c3b06aa3c1421785d317ba2d34211811502e20054097827d218901ee61890a118462c74618909b1782025c0dc90bd182200ec1a38abb00f6312c21a8b4d188a053408b902718a20f6c1b087430e9a0cd436e8097007608bc76a80c50182058c31e8ef501ae1be203dcc23163a426c5e08097211642f4608803b210a0d6c3a1874d0dda1b7403d8b4d08823144273822f0a9a03142488778888342146118b1d21362f0404b90bd182200ec25184a70aae11041e480c50026008c0b7908d854a04da03dd08518462c7404b81b9217a304401d834702e2045c097902f017e0cd413e822f045601ec6288b7d15e213d47c3508ba17a42b46084c2398463112818c4a3094e1c6221fd0bb087d308e6118c4b031640c283ec74f0ee6105c20a84bb07660db2818cc23189642f4608903118a2422c2f4907d2165422e611909d189540c625190aa9847128c253908520621d0c3b9908b218e430c217804b187610f41528c23211a04da863d08520621d343768487217a304425284a302de06145a68439007e05540a983551e0a2fe45788bdd0536010c08a812f218b0a0c7518b7ca117421481887430ee6430c025908b054a061409b508b885e30ec0898121211540c685e8c11212e0d6c3a0835900822d342738b7d18a20a9c8185085a17a30441e59084a187128c24390bd087212942e98423003a2d340a98af12183010c85fc105011142f66228437169a054c8288af0a1771ab43518572a173018c284836ea1172f742e68416973b2e74022908b15e142de2318a9ca16b042420050b3894a3fe27a5cf4b0c451dde22c8c448eb70f342a587770d861d6c3a483bf00060d82858c3a3203542be03686308777152c1e884670775422e0ff908a873f1294253839ea15b425c62250ab8ce6128284bd0970712308a480c901091a288a1cfc06d073e0dfa854c16f065d429e1e78ec4a14b014c74e50a39d8a3e5c23250a19876427e25284a3094e0f0c1e0802309a6108a84ec4a30941426e25184a7015e158c1e4509984fa1944194444184563c245be443f888210fc1f283e30fc1425e25284a7070e0e5c1bf806d15e13a8602984ff1d4141f683e83cd186119de33b84aea12b0a6c1935093861a0c9a848c4a509464182847c4a50946129c1be837f0996006c1e4508d80460074090863117ba132c20c83c908ce30c22ecc0410bb23b12845cf6916f942262ea8278a10f0f647625085a0fa30c27dbc0e11f6d420e25284a31516122c5475081894e100283fc04703b508f6070858d0479061e0c380cea0fb128c2538719204e2c741ed8c509ef33de4781507b9ee616b27bccf790e75412e3588637091640961a08f8d9f3e19525c1c3990726302c60e837f06fa0044260836484e72c7458b904b1706186c30f8b07053e13d433782731e2d2e0e825907b163a40942718b830f5a1d2c1ac90271f1a10d458c507b963a) (ReplayFast.packedGroup 6 0xd2474c8701184a2ff41008c229d33153475486fd165a17341828b4d17952b363da86db205e05bc09b4189805e426c6258b2b21362f0c0068c5103123a6401c84e51d422ef456687070e96421c21b8baa9d430034272909b0946129c1e084a10a9210cc3288bab17720e543bc4e9987ba0f6c5de8433175506260b780392136128c2538189177a0f7456687070db6031404a83c2959b00e42728c2517fa0804566907917093146118822b1785312e813802e988b3f341af4c3b894612840b78ec51fa20312153c2a70e8930c6087840498472b6483c8b8e98430e643cc4c118a0a015c10381ec97fb139476c4bdd89ca3a4259ccc271eae2e820e6c399167100be0e68435005d2f4614c832e9783043c2004bb38a0a140c336cb551eae2da22fec3cf072a0d72212c6b11e063bb47a944119fa20d72017c1cd167e00bc5a28431166e00341e7838b06ce104430d90b288232cdc01d800d09c60d743a286bf176a129c29585a107fe101408783ae851b0e3c5a2402f967e07340068b3b17820a3459b802f16a213dc1ce84a5094e419c1bf402f894e12947ab8b27073e2b0c02b8207005e10945a081b701320d2c5da84e10a9610443808c251d422c8a208c33508221bf2146c00d167e0f3c01d84e3039a2f04762828d0ca217f43368b508bfb1d1c36387431d5a1d2c59d8bf9079e138c25384a51eae2c9c0db834b176a152c57185730dee18ec5ee428d967e0f3c01d800d09c63b143a286bf0e863ab43a58b3b17f207345e084a7094a3d5c59381b701320d2c5da8ab317a21bdc1de863b051a2d445d985310a5e1a9c2c485fc851b073459f8bc1094e129459d8f57164e06dc0068bb5079e00ec2718ec50e960d2c37b863b051a2fe625284a7070e0e641bf806d15850a3625384a516763d5c59381b7176a0f3c01d84e31d8a1d2c1a586f70b861d0c7568099077a1d1435f8bdd051a14ac29782310c3608145918b3305363c6a5eec4a7094a2cec7ab8b27176a2acc2d185a50bfa0814100820716662c8c56182971d9e07522fec7450d7e1d0c74f85310bfa1e7c3b783e901be03840f64bb3840a08045d94bd1879e2f042a5854f0772121c2538f9115112f0604c8487001a128c5e08431166e138c01d83cf093e3b1454a87431d5a0efc2a5854f1f212f065e08431166d2f060068b450132128c271803b079e0e541ae87431d5a0efc2a590ab16a12ed625284a70a0a140c5938f5716752ece599905316452e761cd838f15860e7c59d4a7d894a116453e4b7d894a129c282850317263d5c60c46c98d920f9a59ec4bd09723b2a58ec40f06d60cd2586c0db1d3203ea578c4a5094e14142818a9d971e3d5c5ff4a8d80b20e2c27184a7080203d458649f7894a129c5cc8f57183923de022877780d6023a090c12104f11d7607a85a108091c5625284a3094e2a8454e83b315191b8625284a70a0a140c2accb9b1eae307a19cc055094a129c7ab837f17360e8c02b8aec865b15642be42959ee616aa0e6c0b1001a06740d181cd16922cfc0c6829516a20ce4370871508562cdc271803b210e0cb43a14715969202c40ce81a3031a2d0423384a311ee19bc4fb46e187a609f4370877305462c8c27280390aa21c1c3a58ec5166e10ac1478b4108d22cba370c27d0e0215441518b228aa3139401c81d0867307345a48b3f016206740d1818d052a2d4400685510e021b8413e82a305362c8c599803904160ce2370cb49016206740d1818d052a2d44337832e8aa313d4058819d0346063459f8b490cde0cb41518b2304562f7c595446988ce1062196c66f0ee63ab41e9832d08d22d042338c2108321544597863d861a2caa234c66f09ea1a3425281a309460d54782842b0ba60c6c59b8b451e2e07042ac84e300763b141ca861b09ba15f43a285010b420a9e35f852a852b02641e9800d094a128c270854b052a2d0421585d3166e108c01d8ec5002a1d0c3a687471d5a1b7436383bf15e208c481f8b22852b152c1a5800d08ce30843b0875d1d5a1c5436187430f6210643de8b2f166e13ec1538b2b052a08c47898b22852b13847558651061a0a52153c00d09c208bc5968eab060a194414ac28f065107360068437085e18f437081cd0eee08bc2a68295169a0c1410c8ed50e26301c6018c0d0ebe308214ac54d09c2025c0dc842f086e0a541ee82a71852300c5e885cd00763b143a1874d0ee62e72153c2a7180e119c610875d0d8610645e542a787ba00ec76287430e9a1d1c75686dd0d8e2c7214acc4108d230320e6c00d086e10bc31e86e1012e06e40e68c41187230bc606834d0aa2138c01d83cf1d8a1d0c3a68ea90ee60a545a68bd90236173420b800f0dfa10f402a85010c62307a14ac30504323c241158b78839b003421b842f0c7a1b8404b81b90d0a1a4c59e8c29185a300c271803b07b23b143a1874d0ee61c245be84bd173a2f442ea82951e123c5c5b68633039a0b3410082a6973b10bc614834d185a1294253811b082e003c21e805518320dfc7ab8b9300ae0e8c5704b7d8ee63aa41a6809703722df45a68bd10236173420b800f0dfa10f402a85010c6230625bec30504323c241158b6c967b154459e8c0708ce30843b0875d0e2a1b0c20c8bcb169a0c1410c8f0904562d9259ec55107a6025c271803b1d8a1d0c3a68ea91d5a1b746108b3d1ed2)))) (q (q (ReplayFast.packedGroup 6 0x9ac5598291073601e408984a5094e147c7ab87230e620a0c01781eb13ce061421b83af08c629f42f48bd08e47054c029426b8226147c13f828104d51bae14885030a0a1bac0ab8ab28dd71bac0a982908ddb0ac413b801d16511bae28185050a02147c01781eb13ce393c15880d117211b8625284a71671044e2818505022627da0ecc29703b1128610681ce88270aa41588bcf022a09ba135c0530e6108665c8812f80d62ca2089c5030a0a12cc25d8501094a128c0978b2b06aa3c14217842b0ba62ed45788423007e0e54089801d06be18c43a1815317222b745e7871f04d504be5ab85030a0a12ec280851f043213ec20990a50e62168c231863f022e00f40a98af9073e2e4479a82a905622f3c13787230dd604bc0b785e9065d104e14d8b5684d7417479a421996ae12cc25d8af1072a086421a8bb5022e00fc1af87430e9a1dcc3768417025e11740b7829b094618fc2f484a084332bc41ca840b0a06141425984bb0972147c3708439025200bc029804513ce1cc410c804104d62b341eb85210e861d1c3b986c70ae6122c22c841296af14142818ab30a3e2d5c0298731041607ac4fb84b304d610dc578426b80820e541354b578a0a140c59fcab302aa27da59ccbcf1eae2e22595c4a5094e2e547ab8c1a95f312942538add1eae2b22566c4b30946129c1ae83cd0e322df2068c04b0c62006c0684ab3894a129c5f48f571719291605280d093cf1294253903c8ef33a7c366475d840208345644731894a129c5d9467f8d0a1a4c3198f1684e710cc139463da0fa1d3c76045cb894a129c80d45a5894a128c30f843d154109ce1398b0a8b4710dc0f5404583d600bc219804488cb040c7a241eb805e2be40f58b510867129c2dd840e877b13dc75d430b8b4214aa0f5c053164600bc57c800d077a07ac2fb830b166e013c218903116922cfc1e8842b08662d02185c3bd09ca128c253804106161c1c3a5835d079a1c6459f430b84fa13940e7820b05362cca0f5c465001a014c59184e5036a2ed40178af90616130426184fb166e0d1c0208551167e0f341ae87430e9a3aa474f86fd0e12168c595811f164e08040e780a5044e089411b830d165e097c0f545a389ca06d4116878d1d222ff411b820115863e5459345518946129c05383c888cb152c2a68b3f21362caa1dec75d166e2e745a2430b801a014c591802f15f21294251830b16820d5478285d3084e10ac2118b2f166e00540118b4502120ef42728b4907ae0d643a18ea9036a2ed41a386fd0e9a1c242328b2b0b96171c3a286bf00822acc25280c90aa2073c2978e7704c609fc2d185a50c361e742fc873508ae0c847818a448aa308045938241049d11961168f1d04c61192185c053164600bc57c800d06162cdc0278431169240c459f83d10867119c25284a306ca2a2c5a2843d073a2cea185c30b077b40c459f430b80820d3427281b5176a2acc1e6835d0e861d343a38ea91d5a1bf438486c70b8617242e285cd165e10cc2a88b2b013e08b478e878d077a0efc2bb8163061616342d287308aa3029476f4433802a010c13c8ac317fa08b431e440f82121012206c38f0716302a029cf6900a5062614b8ea280a700bc8208af8808b09cc21b8b0a805f00bc813840d168a00bc206800d0312011484d8b2b0a9a08bc04b84e108622cdc01d83db0eba0a82022c045081a2c8c27e84a50946014c5a085d3084600540eb4053831210345a483dd016206740d1818d008a2c8c27e840b0872014c25284a306ca0e7459d843d15161234489440d83120114017909b001a3da45ac840d16f2103c21b8b64881f2dd401d83dd0a9a08bc04b84e1072a1de41ae8ed50e861d3418287730dba2d340628b5d092210642178b70881b426c5ac854d045e025c270843316ca00ec1ed8b75072a0a863bc865118750a46282850313ed0a367e68e7684d30e548078fcd06b906260068b510312138c21b8c14831300340178b51008a2e042178c3d21362f0c14682190946129c1e085490986062460a803b16ae0d340dc86fd0b9a0a445f0418985420762022c02f001a312c0c4826916a20864022909f1879086625284a70a0a140c59c4045808a426c62884e5036a128c25382190a920f02022c0972136314401c84e50946129c36a87011d2215445fe820104fa2bd45d080451e8a03d405e816f0786008c09b4219869a3aa437e82190b9a0c145a68be0851b0e1c8478c27071e3122134c189005e426c6258c51001a09a4566840d070e423c1468b3a881b129c25283b115662ed45a0840d164e3d5c59d854d012e00e427281b50cfe0834561810f081e10041ed83a9166d19fe1a6854d09ca06d474887010e063aa43a786fd0d7e085c2e485c50a5e168c2d2867f0e361db411f901100ba0dba206c34d0a9a025c01c84e5036a129425184a704023a4438087031d521bf435f82170b92171429782390476169433f876d1f72279c20689e4959b427c017475d97f20e2c59d440f869a129425184a713ba27644ed840f06d610344ae426983121534017909b1896314401c800d09ca128c253909f07860f04009801b0046132c3188e990eba30947648bfd040209f45668437184615dc2d08527080a0d7407a874d0dba09a23aec54d094e1c1c38286db0d8e09a43ae85769d330f6c21b803909ca06d45ff8af1180e) (q (ReplayFast.packedGroup 6 0x147c003802f00a601140f58b4d00c2393c158842f0312138c068903107722d845f78bfb17d6010421e854b079a0d7c3a1874f1d5a0dc400283bf08ce10d45fa43b98126147c1858007005e014c0f5840d008a10bc0308e4f056240c45a681890d261a1431983b916e22db42d28467086a2de21dcc61f09c60344020820b06db3114807418989c62c5c5ba8c4917e640c4020820b185a0f341ae874d0e123a44116830d1771017624a848d151500262e98422800f01840c484a50946001c2e98423002a18f2003c30b01261034271803f06be1d1435f800700120344295852f0c360bcc05f8bf2801316840048188800f06241858093081a138c01f835f0e8a1afc068800708ba14ac2d08009894e30c2003c5c503120c2c049840d09c600fc1af87450d7e1d0c3a780d106da0dc402e80070012118c29585890d5a12bc3c787910ed21e8c1f385a10ee60d2425284a30cda04141dc8a8b082a0f3c58943b9894a0ee41d986fd0c7642cc2f48f21151d19b625384048b8b04a4243843883130c2c049840d09c600fc1af874d0e1204a41b3851f075e17142438439094a128c1aa8f050ba6108c00a866d15d22f540a88bf303122dd414184a08cdb128c2e984a5084600541aa8f0502aa054c56a8ad103122b1c14184590536287a2e2c5c5084e31042fec15315d9171604983670a3e0ebc185840d09c600fc1af87450d7e1d0c3b9874f0bfa054c57281170b8917f60498ae902a22fcc546820d05422dd22e2c0d108c6054c22c852b15ca2ac41b684170b121ab42e285c90f3a1dc2185cc0b0bfa0c2c0a98ad886171294251830b180e174c211801500c218f60359074861717f40948c0b01261294205843d053a2d94185815517ca0a6c21c84871dc228522fecc0b0126103403083670a3e00bc0f58b0b085e301c21e8435181a17f430ec26b075d17f625284a314f2119c8188c028b4717542fc446b89fa0a8c0ea446589ea2f121f1c77f0f8d0a8627e904e817f0a6c18140619732024c28f838f00c202fc5c782a108ca168a150c4a50946129c01781eb160210b48188b95172610f453a8a79076629b205fc51f07c6138c049838f06be1d1435f806101260e3c06884a708c614ac2d083fe80c3024c1c78367094a128c28f82a1172619b45c783af09c601841f1835f0e9a1b7421781eb084e174c5cd84230796005400e846b160202640b880bf01ea0222235c4a300c21294049866d0a3e174c211801d06ce0ebc00a90be87c700fc020805316a901863368b8f09c6024c1c780d1172a10f403087750d861d443a4837100020d7a030c093172a10f428f82a1172618f4580802f022e105c20a85c50c7611ac04982a1172603441c7866d171e138c28f802f006e17f43a1874f06da0f8c1b8805d00c21d1435f8367075e2ad42538c3101a2187231ec093087a19b45c784e30a3e0a845c9838f01a219fc1e68ba10c7a1d0c1af803f008919fe04983670a3e19b41d78105087a2e3c27182a117260e3c55a834901a2129c1ac87430e8a1d3c75686bf06e20db459e8009000a018402e83e30dfa0efc2e2863b08d6101430ec5a10a56065c30e879e8cdb0ea421b8ac90a3e054c0f542a181260e3c28f866d204e2e84270843121362e148138ba10a9a40c4580822f012e00bc01b8b8f07b60a82336c51f20622c040178b9b21362e14049838f06ce147c3368b8f075e138c01f835f20621d3458086dd07b205c4817822b053a2d52336c3a90b47054c56444658862024c1c78129094a06740d18b9b08ca10ac580818d172a05c421e890a88cb40c45c984a5094610c45cd83a908562e5421e846714f10c2e141828504fa41445c78be520d62f2a089c7550e0d024e0898af90a3e024c185805302a627da185c4a5094e19b2049c51f061607ac049842f1655024e1a6830b0a3e07ac049843708c9024e185851f005e279c0f5811315f200cc25284a70f7201143a6870917fa168c7ab8c27045a06145d781090125168e28f830b03d600bc4f3804b174208b45228b8488cb12942538a9c861727dc089815315f1044e10c811316d21394209838707522ffc4fb8041021e0d7c3a286bf09ca034412c84630615104e0879080853b0a8c3eb42698cde15f210cc3a30b95044e08984c1025f011c0eb4113a15e044c370812f20fe2da2097c1130dc2086455990af1722034428f84e504160a7413e812f03d6175421b84350cfe2ffc60f8c2700820f5c4fb861f04d10a76857851f08262ffc14e85a28827044c37082191566082c272909116560d348578041039e1c1c381874b0d7e104c4f390a70f7a30648138c268827044c37082191566082c27280d1094e041420284010b420e1c297429d82261b8410c8b3e822742bc5c8806b03521a4c12d8113058e07e2089d0af17223cd47ca811316d20a4614e87d68227044c01e828309ca08dc5c8829113ce09045d7822b012e07443808ea90e3e085c25e841285232e44135c06b2181044e5c8851f04d5034628f85010a0a140c0688af9215e2e44089826b805e07ac23289e6843342bc10c41138a0a140c0688af9022609f42808b91025e1f5c398412f85060a14370812f15650346089827d0a06141428086eb0dc209ac5c88631002203441418ea30e61034628085050a0609ac5c8851f005e07ac06889e684d7141428186eb0dc2) (ReplayFast.packedGroup 6 0x2840d74bf98aba0892055c0ab035d2fde1788463092a10925e8c01b0701288e249848b1445188635486209787126c2104a858c022a12411c823104213721f8c51307e1142e2858540959f04ec3008ace8fa30b8c31f46998d321a2c34b86911e9a1f440e081c31785051616382c5028a3bf25e1cbc305952ece34f8bb2979f067c75b4bc5889610ac1d74bc3833e0c6a5dac1bf03860b125d9c4970c4318842564baf8aa615fa5d0c0330fa61bda1ddc59b07751086210854e973b396472083db1a3104b609d82d102592e661aa835108952e5658d90388bb7070c1aa85db09b92e4e6e1838d1b7d148e2918529126d1f260a384508cf336146c08cd485c31ac42498eef05c20d02310c7930f221f243d186210cf23ca25c8c3dd1a4d1ba638a86e90e452e3e17889f697131a8c7cc4b8585e20bac4d646598926196224ec6b109263bbc7f64483893a120a567cacf0c412df635484b096b3052416546599f9619624c8c45913212d5e3d18658969b125c2124333892a0cca57fc6a915fd2cfe2ff84448e531ab425844a98d5a12a2157c729055d2bfe801846315fd2a3672f8a8c967b0e641c98db4967311842318a4a96571ab43e584b09653394c68f8d13079a345a58eccc9197a0f546334b07879a0d82582c0330dee0e4c02c87d2960305241644afd88c212c2372ccc91cea0e3473c40f78dca03da57dc5091df527be23189ee95f33a146a483cf1ce9000e01c800320423a42578cec3077d2b962138ebe959b3f341ac4aa588b22a92517c6ab145d2b2603981f88193028c0644ab79b8233b41e78dca956b15b452c4ab382da0c6a061c0c31b9637041e58dd2956301dc77e4a3380e628ca551c56d0ade261a54ec0570d9d1c2e2828c110e1614ba3e7cf030f9e188a546ccc1196a32c2545c4630c021aa42588793150b1f243104a7d88c2247253ac6a908c612c2522c01120bd2906171892c93df11644f740c982f603223aac3cd0f31032e02580ca8e1f1c3c3aa8ed094670adc0fc43f187e201dc1c0412d825a40324fbc4631239279e0c580ce93070e4c1cc8e60923b1ac4485cfaf1ed9032e0c280cb026d23de22f88959e9612c2063c6010c45030e0618dbd07a236da061c3cd07ae3722001c0c70006030a367c0350d9d0e961d2806d1db5220e1d680908d9f021c36787988f971e543d285a68f8f1f1c6db83d519c11f1e1ed83cd19c91ef605280cc8ef300d41cc805718221de404347b9808603323dac937130615c44ce47ad9e920d723cec01b04491e3622b90008eff122c7ff477b88c240223bad0190f95128627284a08ee300e4612426989ea09a23afc03b214d018627180608d6b0cec35a4751853e408a3a4c5051e5d1cc62738c0e8e4703847dd471582c628ca31ec4eb0c79174e11785d28def00cc5fe46eb840e2c12370c3470f791b0e1a387b88cff06e43c6466d8252014a31ec04106b91876193832f02d20c6a2fec4e318410dae275836a8ba7025c2a682168b9b185c7ec45c98a16143434e45c58a223bca2a8c49b0aa1169630082ac87d312bc7ee83e88aa3106c2a7c16b090111a603a837e8333067c0cc818c80e301c40d7443f83f608040fe8bf68847175c13c428b88ae0a2a20ac45911290a1e12e82868777165c26e43b98d620cca1dac56d0d4216aa1b6c5a1080d0dae02090a286170294113428b8d523fea0c4c74f0dfa0ed4598406187163d7a003c093069206740d184a3094e147c003842b00c2062458b8c37005e00dc0948431031a31040b882b1051630b484d83c3204e2ee404a8c49037208bc1ee80c5122a244458e86d48517119c1e989148313147c003828b09f610c421b81888517024c0308007033a068c243828b087a10dc0c6805d85621294251805c85631294251891309122472145c061000e10ac27d851f16260ac401740618a3e001c27d842b00c2024c21b828b03d60ac65cb815315c90a2e27d8431086e06240f59031087a2e5c145815315c10a2e25284a308ce2a2c2498463154617a438a418983d62e5c2fe406180c213842728c491ed62dd2030c007012640c4616842b186e06241a480d100c217242a786f7036a06ec5ba8bd50526074a030c51f000e10dc0f584fb012610c4620842b186e062403080d105621ed48188c2d08ce0d24251836d07a2220c37b85cd206230b41e8811708ce2adc1a484a50946129c5458a8505160dac5cb876115d200c421f809d001d0626003842b186e147c21b81eb022e10c46209031185a119c27d806101261dec3af818908d2105425e828b056310cc624428b97aa40c46168467156e128c1e883bb077e0f9404e8b9715d205447f48bf3056229020c4c11715f5001e049834901a2128c253851f081a0c2c2718007005e014c0f58045085e06241458b1716ea312461b8bd5036a01042e6836d0dfa1d0c1ae83cd0e3230b21b6c5490a961544616428b8312147c00381eb085e014c017830b09c6024c206836d16062c4c57e85cd023610f4020828a86db001c185851f00a607ac2718093081a01841a4836d08c623dc1dc87ad0e96108c020835e88471ee456343b989c6034429585a1094e0424203436d812601841b3851f0c39062628f800703d6024c206804500a600bc18580611c9e2d3415881890772138c0688afd160e0104105861f06d90ee6049840d0616))) (q (q (ReplayFast.packedGroup 6 0x1e642e28f6081373ee46008c2f1fba2bb47e68fc3181a13ac0208347036a2ae40588433189a1d541e687430b8a04247f189ff181e09f40658b491f5a052c19a809d01361b2a7f1cfdd15da3ec60ff82090eee2e6c5fa85110b7e3bda2e2c05500ae1ddc2e28b9a9803426c5de822d1f6230046264fdd894e3f7460f84a521613f767dc8fdd0eee003410080d11f9a3f0c60684eb1fc618f43a187451d3e1afc57d852f046e168408782529fc7426c61783cf163202940864fdd875a129c7e88b19020a3f662df84069fa313bc118822b189a2ef433785b706593f367e18c0d070e3f2c57685cb183e0e246204fcb870e12942538399071a00345168c1e9f8713ec6208b97086e2bb40a98b489f7710dc5a44fb9977a08b41158fb3963210cc6264fb1845a19bc6264fad822e04547d64faf801a08043bb4fad97b2424461c4f698d4a15b47b48c3a9f33010401f8d4c9f2f139410686f71f622bda7c7c60b08953d7e2f685df09b92d6e1478ed2945b143c1be45d18caa3e7c5ad44218ba21082325cf5f09b905b60b68a2c8c8f191c32584dc8c1f143430784dc9c1709045584e05814e03323c0c54b077d07362828743039a3a7c7f244458e521e042224c8f867a183434e4c81838a15b46d94b4b815e2d2a63ec07718f931ee00b802501992e4e7028e0b0726323a59ecc7b167a2e4a63ec51b070131ee6408c7b071631f27c6c61308a13e1e18a8fe29f0b132c26185429efb13dc1b24f75852e3ad279ec51103f1173e2e885cf0d391916322831a97e7038479e4bf197e62fc40d7490b8d5e242a7b9c6090c0e13727b4c67b0ca5188e2ff845d0c452dbe29e8edc967f01fc11ac23501f50b9609e845d167d0a2e35482e516de0a2a795c3a31e553d8e339818c9ebf00941e34f4b867a0c043d4843f16bd310e0fd8b730402310a7a4c60b08a13d1628b869c9e7706fc1254009801210e279bcf8f01f93cbe2c48c3a9e5701b40464eed8d4a3e347f647c18abe0f023b7c5550af91c767db90110ede1c7211ec23d1f111dde003800c87570eac02487768b4f13b426585550c5214fa247d065039511c61d985890d4215ac24786370b4e1f04399876f08e206441f343ed87da1862760c5270b5116c62d88eec97fb13ac760429385262ff2250c03309411dc627487709787191c5e144838c86120a580c61716012ac628d8ab09d9f0cfc7b145938b3e164c1284dc385da27026cbcdc30e512a5e2318a969b2b3b3c17982ed14ad33fe1188d94895b1aa4256441588c61052670cce1046208bc6cb4ce199fe08b46704f298ab60f02711cdd51c463522047c017003e023a730c3730b99145603585148903067c24049ff89d601044ff4e1f88c2398250dca1b1c3d3c9623189389e4331dc76542958d5a0a542544a5f88b2297a78ec45914a116ae3568f750b55376e4b082f112f526462318990987730ec55247cb8d5a1f2c2574cef8a9615346fe4c7798b233bc63b8dda9e370ee44df4f1787722582789c4e5072601640e74c5798ce081462b495992c60b5c4ac4c8b925a0bc449c475b995a37ac723875b1cb9320e6458db31e26320a645cf171e2607f46454f17995a07fc6f54f138412080c6c94e039b66347c1158e0299df08c46774d9d9982321c1008c7e98ef08bc76c4c5998ee3162677c1ff19dd286e50d8d9d045e339a782c3b912c531de117823118ed387e70f8d4304563742765cecb1bea37540ff8cc89d973b2c641820119153b2e1068eca8e2f30ec38b4efb923a24b2779cc5f0716319a61dc7c31875027e04f8fac9ddf33ac0ff8cf89ddb13dc5d7495d80c6257276dcc570402319a76ccceb040e336a06bc0d709d601047e14ed588b225fa767c98505e2258a765cd93040e3752750c2ef05ba26da6c8c0d71f2e18f263acd911912320463a820518f13226750820b03fa3222750cea119553646765820f040608246c84ecb9d86362c1038db09d8708340ff8de89d83139c2718dd49d6f139427484eb1ce9145628a8efc9d430804642477984023eca3adc2070ef110663ad84189cbf07fc72f4e9989da150273ccca71b5a07fc6f24e699e7624b2732cde51cae081c6534e6188c625ea6edcddb040e08346c44ddb9b4207fc6ed4c5998b208b462a4cef845a33ba711c22b1c4532666348c991905397e02b81ce943708b450d4d5589d2073a3e9cd5502a236b20e7c0330fa6073a729c2311f093726646822d18f1370e356907a94730b7c51c4dbd9cba08c46d84acf85be2b3a6c0c6ad1b0136d623189e09b0315bc7be4d2f879e34a6275901699ab12a47b985a8996b0e346984c518d5a3df2625c6b109623bb47c44c4588c2275261dc6af0b5530de31b8161092211ba618c4f50b451e36354878c984b156c1f683c08f7f34a473287bf07ba0f647344175816e12540ba47d580c607ba395c69f08c61f5238dc71b0e550cce358833281ef03dc25748958d5217fc22b88949193060c0d948c591920bc416f88c49193233c16b88c887d31a8c1f44a0588b22812611cd2f07263502610ce491cae0e2c7204c1b9cba34741ed8e44954b1abc781487b88c221ea51fc46315491f3e2ea82768d571aac3e7487d883e113a43cc5cd1ff904ee09e813b147d1f265cc87c888bf21f422f845710f121f644b845510f9303e27386ce97fb175478d40a38146) (ReplayFast.packedGroup 6 0x2c5401d83db00b62edc27380c502de0cec1518324818b08bc19d902f0dba1edc151809500bf1944193405b867e0cec83b8c2b079a139c1a381fb036e0cf480e8b150076026412b8b43022a016c8268671187e05c447f89050ebe07947b0405b867e0cec83b8c2b03f6407458a8257168607a41e681a703560cc40cd81a102de0634338850717e20aac20c805b04620c9c1518b7280b70a041558115013200ec1e6854b09ce0d1c0db80c50daa1b6436e871f1d5a1bf419a872f0f6e09b41df8ae30c76171c02f805b03c21cc40b1858d04ca1f82283c671067642520f4c33f067641dc12b8b43022a407458a8c2b079a07ec28381e903ce1062283c33f067641dc615809900760f34273834703f606dc007874d1d89106619e833f1401095e6158257187e10bc61a84670831123e26684c50a85110e2528fbc880f13142bd43ab941a0d021cfc241169e047a055c1f503e6132c3ce40a9844202a4055435b90d2219c015434d85e21f4219cc4d70992160a17ac4ed053215ea16ec2ed14cd0a6626584c30a7d09be26884c90a7d072e0e08f3a83733afc74b41978b9a2ac4580411999c238346e0822b1a59002e01c81cb0e023aa42e982390a9a13a438286c70e3e3a7c38481b715821a8408c81ef0016017c0dc86fa823312ec283826f0f3e04640cb42658d4a1a7c17a41ed88d62d8c0f682dd05320ce45b5803906b62cd422181fb067a0a0c1a6826513510d6e2358b63067200e45b582dd053207b40fd833b067a3f6c5e4834d04ca26a413f875117c509960db826504ba077c0f28811091d0d3619e833f134209744d1433985ba0a64235833b161240cc04542dd88d62d8c16e8b09203a2ea41168b24853311ac14c82a501150a6613e846b16c60cfc01c82991d920744609904515bd0a6619c8bc906b6045459a833d069a11ac5b181fb05322f8c0fe892886b71c042358b6300722dac19e834d102e0cfc4d181fb036e0cd40f08928869b0ce45e481fb05562bca19cceb904fa0ce419e833b2092069c34a8c09089e11644dc4339867a0cec82481fb034e1a5419f833903be30242278459134d0ce619e833b209230141a6846b16c607ec114803916d6045c0db833f03961c0419a81e5124907b62358b6303f606dc19d833d067e07b419c8b35011600f45b582dd134a206c0ef81e506b609f40e58701066a045408b8bc9209230121adc46b0672022c16e8b3516c60cec4d5828308850ce60f681fb06760cfc19c89a503be24aa19cc1fb06760b745848229030a2f2419282ab05322f8a0f6c46b06760cf44da82dd0452022c0f68bc885bb11ac5b180b104622efc7d08c1283db0cf419d846b16c607ec0f6829917c607f44a941ed867a0cec4da846b16c6281c192827f030a2f8c584870d0462304a0dcc5c70fc1052e2df8250813b13a460b877081371aa429482dd11ed02562a6857880a3014439040019f86303404d800d06b63f0c606800116f2026c029803f001a138c1af809d0e861ddc7e18c0d0946129c0dc8095078630bc1e783cd1f65027604e814b15d906e67e18c0d00022de404d8053007e3eb41a381b7066a0ce40318c1e8297000414e8b78813b3f0c606809b001a138c0008b7900a600fc1ae87431f5a0d1c203809d185e426c8188bbd163206e404b8334813b101c7e18c0d01360034271800116f2014c01f835d0e863a7c7d680d1068e2ae43bb81b7040e07b419a86cf0296036404c809d0d95026e0008b791d6a00041518b7880f706dc4ae4001894e00041ff83870d823ebc00680010756303404d84a70752101457680f5080e2e82000c00109d2139462685b9001900062d0807b0756303435d86d700023d9c00640018756303404d80d10a5e1e9c3d7874f0e123a4437b8001007a2bb45a4839f085a307c61c8371087a310236bc07b094e0e1c85a46c180f60eac7b38c0c8d7701ec1d58c0d1ece3eba1d5c07b013613ac1d58aed1f961aec2d086c10dae1e6480b874703fe1b1c5cd85b9189a2b042bb8bbd0a92047a36bc4a3094e1c6461785b7079a3132360c6bb0b420eac5768fcb09d6026c0068faf01a241bc37b46bb80f6129c20743ab89d6010403d809b075600347d780d11d221c0c35f86bb0a5e1684253810508091aee1c3838b0b96307a1d5c07b094e04141d68fd880f701ec57683ab1f5e0eb403d841315d90eae03d8aed0946129c35d8c0d075630bc1e084c3172d0eae03d8aed0d7630341d584e51d4a00321d5cb19013201ec57686bb181a00e404d81b51d221c1c1cf8c1f06923eec7d686c100c61ddc1d58b9a8d772c6401c809b09d63a44383874b0ebe30bc3709027189915662df840480f701ec203c4a5094e015c02c855880f72c64203807b185e0f3c60684371692054c620407b8072128c25390270782427c1e18c4d0996130c61c8013012a006c27483db0c620d3403d8c0d183e1d5c1b283a7188200342e2c43d170d101e58c86bb185e426c5de80970b8a30342158c39069a101a35dcb19069602642e28c0d080f101c7d68fba880f00e404d81b5094e1b0435d87070dae1bdc06080f5001a16fc1d3840680f7026c0da8709001e3a447d6811b03fe08245a48bd9173601ec5fa45c5813613ac7e58fb1202d026e0da8fc3181a0d1c02084eb1f9a3f745768c01185e3ee404d8b191fa200bc04c83cf1f5a)) (q (ReplayFast.packedGroup 6 0x8bc2bb87590f310d6e2338b8a852b14243ea4255804e006476f402187ce21dc40f84cf076a20cc12a886d052a1fd42388461005200840138019091a12ac3c787690e460d6a12ac47108c209541da883307f621d4434858b1b010a56238846104aa0f9c43b83b510660d4c24188710aea21b41fd887510d2162c244881f0ade0a522bac3e710ee15d419088568aeb0ed4419835307ce21dc241887100520084013801906b61224374447184aa00a401080270032218c1fc835b07ce21dc23884cf90e2126433b447190da0f9c43b83b5106612241d987230dd21dac3b488570f0e1e3c23883210fe911c677a867503d909561da825500420064014802706b60f9c43b83b510661fac06c8471090e133c43683f710c6118425587950b0a127c3fa80b701f1133e3f583b510660d4c1aa881f01723ea42ba86df04261da442b87230b0511c630085bb0da90f9e1f388690ae2207a1f3c86909261a8c1f38f0b09263e8a1f3c35306aa18e42e343b5876a1fd42bd886d07ce207c434849508e20ff443a85890ade16aa238c57b07ce09341ff43b587ce09341f3881f0dae21dc43a857b10da131c26a857d03620d4c1aa88051eaa0ed40b6816910e221a42fe856d099e0d4c1d984711866372c10582410d76042470143b5903e21dc43a86a10b12215c43483b51e221eec43887a30af2121c35e46d787ce0d4c2418871103e15ec436824d10ea20147aa86d90dae21a4120856f0766372c70d8109045634ea36cc4c709aa15fa36bc353090621c408788690ade0ecc6f78dcb03fe32fa2fecf5510ea207c26384d510ee15f42b6810f0bfa21c424d85788bfb201443a80290042009c00c8ecb0a3e17f236ac34f06a61efc43446d18ada16242d546cb857207e2360ced9041a3bba35ec56d20291aee19f8247146606ba330c4d9098e0d3c1aa866108711a0e014834f00320d5421c85f1026d19de1a9835517d91806013801901990f9e1f388710c0219dc351849910ed19de3f5857b10da180424386770cd212ba33bc7eb0cee21a21f3c601090e1fac2bd886d10d2036c1d986830ace0f9c1ef86778172207a1f3c7630ece1da43ca867707cd1a0e2bd886d10d20ecc3f5802709aa0d3c00c8353103e03344028f55017212dc69d81c5045a15c44208d0317ae21da300c8690c02009c00c80cd069e0d4c2dd87be8cd31e542c28fc48cc304cc2fc463b8c162e62300c57b080917f6238835a8af7167c2bd45c790ae18dc2c1c16d10e115ee1a8835301e60fd22bcc16b1fad15d67e28d071f6d141e0798eb0897f15ac2d544b78f8e2ada25ac461128911d623089ae88e719a4330869c8137180404d446f88de339401d8db688df00e40208d228833145c305905485a30b8c16889548683125c1a08b570e6d0efe2a985550d390dae175894284cb13ac13243318d6618ca184c4c30da1049e0938ebe860f0a1411242ab8c1621f2146c6910d0618ca136ceb717fa37042708dbe84cb010435e425788c623aa11dc463130908e628b860b0709038e07480e3078908a60a4838480cb019419a422589d611ca10bc03b012e030436a86dd1d521d3410b84b506b907b624684ae83d315bc24a85aa83cf042c29f8e5683cb1e140c8846e83c30784040808511590786497807f1179074630b8b5883730e6414685fc8357193418d41a183723d5a0cdc55f08ea0f1a0b1c3eb18f902be05785630449031623a87c0817b16fc2a24095896e0fac1b2801100262f9c1c0408b8b7e1022041c3e11661017e05a8f3680b70834582400b811602546218083187e058c6238b7300be2c5480e8bb7045a002c0f6804f09d2016c19d8325064e06143288b43007a3a4438286c71d5630ac0538ede812b017c58a800b1ece07b202fc33f03a22edc04b808b16e600e40b18c47046203140cd87070db602f407a833b00b6025427487050d8e09542d0805f0ae9066e0458b7302c6311c02d81fb034e06ac0cd81a1067a1dc40fe8c4317e218bc17d41d182c6311c0458b73046200e42748095018a016c19d833f20ee30ac193809907aa19447e0416380b612fa062c05b06762c8204ac33b067e15342a58bb720ee30aa045c00b1e8207b2041c00b086207b202dc05b162a0a8c5b9808b188e3e845db822b0105022e1518b7300b62c54118808280b7016c041c29b034e06ac0cd81a1067a2fc42f88b9480b740745db82a316e608b4839400b834e06ac0cd81a10016311c02d80951686020c14b8bf102a2022a041c00b188e020c05880950676066c0d083251ec60c9a04ac00b188e3c2402d408b9e622b9a041c00b188e016c7b58b1480b70d5c0418b1501160a9402d40838016311c337808304fa407a041cb730016311c7d08bb7045613ac02081d10e0e1d2c3af866f09ea2f34615405b867640ca005c35706760cf40058bd315de08a42ea8b7307b609d4118827d06d5002e81b805b176e1534273834703f62c541ed803b045e025c0628b73001605bc81786d50db63aa43838b2d0ba6058c0e8400b80b62edc58a80c516e6025c117803b07b61534273834703f6069c19d81ab0662066c0d080951d522cb42e98307061208e411d81631d923e2c38387050ca21b6c3a586c7065203041ae857705361a840418bf10556002a0b1c1b704c6098437e81e70669025619d87010f62074484c8094818b) (ReplayFast.packedGroup 6 0x322219cc04108cd098e0528f86812b0e7404a40ef801e08dc01280ee84c30b4c542423f8d461962119c5891655084e1048ec28393083478941c785d62a2a070c109038e03840de81bf03820ce42df810f1e41071e41280e1105e124c770881c81c300940e181bf038e0f8c1fd823304262074413858d01c208fc0ef881503a20724414423387c60fec0e18321004a06fc42a88590b1a038411f81df109e074442d84591895072626d84c909ae13441fe8c4b08aa208a0e3c025046e093c01283fb038e207411e8826838f0fec19181c7004a06f40df81c1038a36240ef83fb0386007c0de81bf09a207040e4885110d607441c2886f1b320da41fe8860839300947c482330e6a19047db887e838f009441f823d108d01ee0e481c704c6098403d423f9f121bcc11f43e3804a08dc12743b597e60fec41341cb846e094206ac23707e500962e883b501aa039c0e585870212043c1268025105620743568f891dc21c5c39d87a50b5a147c23783dd104900962e880d5076a06fc087824d037a132426b84d1004a21cc433857f0ade3b2c77b8c82804b0ed406a80e703960424087824d099200945d78484804b0ed406a8f890e761e9477086b10ba2039c0e585870212043c12683e30bfa16b401284d7078a221424484950926226c3fd8483113d17f60de84c9037e070428f8207041a31dc5d78d928ba30ed406a80e70396161c126880b0ffe200c38b856f100d167e1018d8e882b070c0df81d106860bdc20a4343838606fc0e8857b0829035612c80d51006007c0de81bf0382005c2df85bb103a02247658c7b18ed035612c8f890e7a1b9c77086b1076a06fc0e085950b7616fc12580d518f6174407d859f068517461da848707c6007c01284d7002e1f9c3f4859f090a02341d483c50f7e1fb21a1c7ff0686201a2cfc079037a06fc0e086c11d960f7463b88248af31914192423581b608d226ccdeb1cba08046d944c79bca080472b4485837a07040af446f837a06fc236c6c11db6315222fccf119be07fc62d445385da2cfa1f1c0f30b3e072a1dac831106a0d543f98c4b1dc2124c244883d1072240c22c88368757162438b4355892a3b821a9c6a10ada194a1a8c59904950d3e231862083db16240f64345840e08346c742e58c460f8c172433784820942194c50509ca080429843078c121472156c04901190a1e358823484bb125c1dc40f7892a02dc07b4255892e195a0f6c6af1ef106ee6d68e59045a37fa0bac6ad201905b66e48cac82bf316464c411b8732384206fce3f1a3500863518f531e023f82007c021001e312a014cf8316f9009e1788a2e80330b9c179863e801f00a41a7801906aa003c21c8129211a0d54007834f004e10e431d81330cc2009c31d835106aa114c1908a0d06a20d54013844d173204e42fd863b08a6118c429863f10be097415687270e4a0a1a013c459001e118c44b86830bd217c42bc8899109222442458306801f09547aa845902be18ec007802681bb16243e5402788c6222a007c02702be05b41a88b990d220d4c1aa844d034a0fd40cf8689090a131c19b81390c76121c1a2834f08c6227444783b308de003c3c487850eda1e3c80884af10761ac41da400f82c206ec77a846d0cf6046c5a986c90efa037406f800e82db118c1a88b990d220d4c1aa844d034a0fd40cf8689090a18ec22984870ffa2274447849f09b20ecc450878f0f361da43c2873f20221c5441d885f076a0c741d5415f890e19c444c8329112e1a7c22f815f0ff2126c44886370042202417785d082bf226434f848706a60d540f6816d10ba22040af863902ea1fbc1fe8f910ad6224a0f6c48703d90ca633885f10042121c42483290bf907b644886a9113218dc32a87d90f2e07b226cc49f0f422282263c35106aa18ec229846310a5009e013827d0c0218ec33884d9098e17e2300c0270ce209f424380210c020ca61a9835502da126c194460188b217f644888990c6e3bb22a3c27d0ce20cba183c899112218dc7768020804f121c26c8029098e0d4c1aa8671086a151c2fc884d004e09dc13c816d061a212c31b8307059a008426ac6a520490c1e31d884906a20c1c21e84d50bfa36a40aa8d508bfb18ec424843d06a217f468a815519a517f6306863b10920d4422d884301ae2dbc11582310b02384a26ac34f06a238f40aa8d7e860f0d541a783071c1234946dc822b10250c1e30683550bfa0c1c6d581551aa50c1e4218b6f098e13541aa80d7060e34142be822d1a7917f631d845510910c1e26384d506aa210c06b8b6f045608c42be8e1c804f0c1c013454785360a3c013430789b2131c1a7835306aa0a6c2fc863b1092151c21e8e331a220c1c71c4547869e0d441a98e351c62343c183c3cf1089009e1a780271ace05547124027860e17f40138f99071218046b28d4d199e035c112822b046207f46ae8d6d0a8e3562300c43d004e18040aa8da28c030e2427580d706be1d0c3a681550e9e1c246868ed11d9208ac6ee8e2f0a8e37da2fec3511ad205547134307804e0d3c1a883551c66369471b8d111ad638a41c4830701ae07f411582311bbe37ec2a38e3a8bb308c468c45c7875a15022c1c5bb04b115ee30682c48aeb13ac3af44cf89d61762255cff70956398c1ea8d2689570f341ed8d3488e3152c1e6857688cf13ac74843e789ce))))) (q (q (q (ReplayFast.packedGroup 6 0x18062f187770bfa17fc79c82cd050a0ba45ba45ff964e0a145aa45e3859a09f4018800103521a4c0ee82c90bfa109c2ff828504fe07ac5a28b41165e175413b8431003a2cdc2f184eb00822cec1c48b670a6517fe2fe8b7502aa2c8a2fec031086a00022f7ca17091628720edc277002a076a2f1c4a5094e143c1c245e1821e220a2e8c43d0a6641c45a945cb85ce0b8c4b045c78a2215022d6c4a5094e28b22cdc40d094a129c6058bff0736406c56c4597987a14cc61345358c5e02fa299c43d1da1125e25284a70a1e0e841be443388b2118453f440f8b963072174c15302aa2b520b8c1dd0eba081c563405d807a1de2018c05d0062128c0b882e906960bb40c442e982e200c419185e9069a295c1758a1082e305c419180310946420c22c849682e300c425281711ff217a422c908282e300c40b8891d142105c62198031094605c42438189081e0ba2219c433006224742f48a56892f24741a54433886600c4231891d12c5115e46c848b11a910ce30d89f70062121c25189c106960c8c5088303038a2d84207c19d03463ad40e9866d031902360218abd01190d2e529848b14b106264c3848b130101760c48031094605bc1a5805d091a294c2518c4b08ae17a454942e9838a2dd20c4c03100ba0d2c2fa85e9031224643c682e911cd0ede175878c869700c42518335866a246c2458914866b123424b8a948563288c513427397aa0a0c5ba41898062128c480417193ba122c4f1404589a613142bf4031808a05c42998031074e062425383fe808b062425383ff07960f441e98045182a10cc5854045874e00c60b8840f07a60ac413982b102e2103c1e981890062129c1ff839d08662c3a018c2b102e2103c1e98189094e00c41ff83a908662afa018c2b102e2103c1e9800d03121ddc0228031040e06dc1c980590696129c20280f5010e1b343a78b31076e0cd4219906285630ac40b8c4a3094e409c0b883c0881f103c299c535180630cc1ec84331621103e0c484a707fe0ac41d48ae1185a10cc5888153005d0ac60c484a7081e0ac20c4c4a3094e168429983c1031216fc00685bb056230cc084853509c210041c3839d075230b460c8ae10b2e08345d68b6c8b2f0034068852f0f4e1d3c2e281530b2e30a227fc05700b2024a0c4c189094e128c29983c10b7642d415841898b76129c2518533078216fc00683cb07a20ac460a83a915ea06241068bad170106261e884a7094614cc1e083cb182a0e7461383a915ea0ac41fe83e30b7e168434d86970d1a1a143498189076a14720c4c00d03122e0427f8f190bca02220c4c0d1070e06242e183630111165e21681ea83130d2c0da84e50a5e06243d3458d983a0e7460545338b7614ca2bdc011157914ce34b868d02e2159415885330a6a30cc1e58c148a6b0f5c1e88c028a67013c2618ebb07fa1ef2158c2b1163e0f4c61942b187ba0f4458841718996128c253909f0e320f0c00d86310a66121c0ce81a3086e063429a8c4916a230f458f8c27087a05c41584535890e068c0ce818d07ba2c3c58b8b13087a0172299c533182a0f74585453387ae0f6458f44d189123c32233c59b0b2e134221fc43f08cd13763518f9a89b70a6c5ad42558d4215b412a40678086019a26bc493077113462f785e1011112fe22c90b6896713bc31785a28933124c77044858d5a16b2241c0170ffd01c603a807088df14ec29c8088882b124c78643bb8b1215bc38b43b583ba3ccc288877681e303c4015432588363f9c24c8bce8637029c02780cd09ee155c1fd857e85ef124c25f42e58e1e0a52165c5110b8d085629a84b30a65077e2898f44801f003c7af41cb801e192a0e1c00f0c8d0706007860e82cb003c0b241bd801e3dca0a5c00f0775051e00785e28283003c0a04145801e39b2070c00f1e99034e00780d2811f003c0a3402b801e00aa044c00f09b901ee4f781c500cb118c31f4027801e3af42b08f5e803f01943a14017804a08dc12780170296007c16a881c803f052c0138025046e094440e8f6d0e6a19041da4017804e052c00f81bf002e2054047880f05960514173807b03821fa404480e0811f052c0df81c3102a07444148025046e0854416807b011e093a070c07f1909023e0a582f301c217d404740e188ba0c7418f87f1105e2d3440e402780f6009c1fe83e2811f0384195407b83960092013c07b004a077c0a584c909a20b9403d81bd037e023c0138c7485cb150c40a8215838606fc17b857a83c735ec1008d4e80f70c6c01281df0296070c00f81bd037e005c40a880f03a220a4165857b028a20b400c845d00f607040448e7883830384192407b804a077c40a8145103206fc0e1857b105a074441487e503c606f40e0882b04de14943538e011c5a34746d882e5042a025c03d431b804a08dc81a4027829606fc0e1802503be20540e88829027a0b3417b881d105a105401385ff040e1aaa0a5c31b004a08dc0a54145804a08dc0e181bf09a207040a242cb804a08dc1278025046e0b2c07082508597003c012823704a2136c0e184c9037e0be41818325065e183434c82cb03521ad218dc025046e093c0848025046e09440de81bf03820c6c63b85bb1d950c6e0128237205105161618145033e1a2418d446783f62dec1028b5e87e714f43058edc86d333c41008d1c839b080c0e642138426) (q (ReplayFast.packedGroup 6 0x24c003843d00ba00f4018800100a601843a286bf084e1ddc148874917dd024e02e803d022e00341ca84e3012605c40028b6900a600fc1af87450d7e1d241488be882e3086401e400580ba00141008224822f129c01e83ad1781001e08b81eb094a05c40e7800d043626441398b6d0402001a139c03d00a605541488bea8437129c25183c30036004c83a803c839f12940b881cf1ff905c602e8389007a001434284a50d2605c431983ad0be2287a0b8c005094a17c450a82cd02e1045e00284a5094e28a42f8811683d712940f58ff903d6001425285f1144107ae25284a30766118c55084a5094600142f88a2a83b73b2401c9042839b104c01e417180620ee208bc4a5094e12fa02ec1db007a129460581711ffa0eb425281db007a045c60581711ffa0e1c1488b650062000421a8b37000a00343bb80d108c601720b8c1db0062000408b8435166e18bc0b84117822e076c5f284a5039a3ff40e7800d0eee08144c841cf875a00f20e6c5f1007a0014342869308c618fc3198461075a0ba20b8c1db1816003410d80d10eee00f400286850d26186c319805d05222d9201ec171007a2ba4018800102aa07320b8c1eb006200040b88431007a073c1048005044a302c0f5c1570079073e2358ac7007a055c5ba403d807a073c0b88ae908d62dd425381eb04e609d42ac800c84eb13ac00284a701a2083425087030d7e28d42024273800a129c605858d074e0034202820d094213942d0825b8e061afc5bf41eb839e2ba42358b75000a03d40f58c0b0b1a0e9c0e4800c83d7073c1fe817115d211ac5ba803302122c5c0f587070e962aa20f5c005006200047648ed71891073e0b88ae908d62dd42538273000a129c06884ff041a128427281cf0e0603d435f836d0a5d05c657484a5094e0e1c0b88b83001900f612d81eb007905c61c38274807b00c4000843115b205c41c4803c82e311ac5638005044a0a6c0b8862f074905c6235800d02e21dda0f5c25b03d60a6c1d2c00500c907ae317815303d50d5e22c8a4885d3001425282c988b2287a13ac4a720b509ce82d800c84b706740d4825b035a068c1748bf084b717f459941138c360c0a01ec387043600342d68add072e2ffa002c00504fa00c400084270ce2178c01e811303b6096c259800d0eee09cc5b88b7516ca00fc271835f0e861d3c299860084e70a84002425b84b600f400282a116b9044e018800108620e1c00284a50226086c006862f1ff9086e1c383950b35044e01e8031000219c4002825b04fa2f545ba8c0b09660a4410d800c807b09cc006811303b600f41c3859b072a086e1cc8ae8807b044c2f1827504e6086c01880010bc600343bb81130592080427280d1007a19c413e835f0e8a1afc194852f0c361684186c30904d10b2613a82c9157e054c58b42c984020a0457a815318910a0611883db1a5109d656c81531815044e1398777001a080410d80310002109c13a828103b62c2c6038c0b0592130427a90af182a2ffc3b881130a650b2613a825b03b62f2c10d8b0b00620004139800d05021ddc10084e501a2178c01e867104fa168c30d85310f5e1c247488771045630545ef8baa850300c400083870862166a13ac273001a0d5c13a8387081a0e54207427584e61ddc0068201043600c4000867104b609f413a8bd5162e09941159093177109d61398777001a080427280d10436178c01e8031000219c4213827d06be09943a1874d0e8a1d3c38486bf065214bc30d85a104ea30c42d184c1215e165c1188b130a662c3a13ac2730eee0034100821b04b62c0c3b8822b17c211945d242738a6a001210dc0310002062c2a341db806210c400041cd886a2b0a08bc031000210c46054005839a096c5e3827d006200040d484a50d26128c25385d5000a00343bb81dd059209d413b8023003a045c5b08671061a08045d381db0982130c27d84f5070a0f245f28bfb17d22fac1e6822d071634a20edc6850d2618cc2d14117839a096c5e385d504fa1a4c0d480050eee077416481da800b073425184a504b62f1c8308bef0bfa2ccc0d181ad035206745f8811704fa00c4000869b0d1a1a14253843117ca00fc1408b6105d20e945f4843d07122aa43a18ea90e9e1dcc2998417171a12f425d83b506e23e540028237043642241d68b7684370c14186821b174d07ae0188001086a07aa12dc5e30506096c0e6827d035a06a40ce81a30d2609cc1638b6109fa13340068bf1092e2e3479e80111d39125e0e6827d1ce62b540188001084e2fbc24b8be907221742266c1cd006200042138bef05062d840d681a9033a068c00384cd17d217fc5f844cd89fa147c0e68031000219c413e81ad03521a140ce81a30d262fc431985f9099a42bc17442738bc60a0c12d8031000214d400682a1084e1ddc1398b710bfe18063008153158d180610c8b688bff0e3c2e845e3839a17f4599853503d50a4e00886f4839b178c0e6828184fa3ad20e6c777059a1a4c2f180530502003413e803100021a1431984310ce21f5c1498ad11796073436145e385ce178c142815516e9178e01880010bc610d459145e3894a129c16686930352178c1648f570062000421384a30bfe10d42188b4516822cec59b843d0712264c4c682650c6e3e4c4bf45ff806219c400045e38bc61ddc2fe85ff1e7218045a281571585) (ReplayFast.packedGroup 6 0x128e48e89be88d3177432f85e701c214ca04dc91d136e26fc4e4809b1259047608e80be836305a4193411d894606c41fe806f07f604042da85bf023a0a6c25d411d8d6e120c313829b064e0be408e8061056e11a4183800e8c43126c1e1459188b2276a2afc5910abd185635286531f3e3fb2308cde1040e327a25dc32709760be2307c77f12d1180613b861c8bff11644c945fd930e1dfc4c0406f8b7601ba1bcc4e306f1178e6f08da7040239122ebc205041636321b4c36919bd16b6265838486fb0104282837c877f08b41188d0a86fb08041df4379959a14aa189c37900550b3e17982ed1495084622c8a6c83e7330c1048dd080e308c4723406f821207cc2df807100de0ff41fd810f020216d408882110be23f2211ec91d12c1084635b819d042217c43068633059a197c1678327065e3c8415b811c84231adc0ce85f102be286c32f8391064e0cbc13a8311023a31f40e8846883e701bc03886b7049a16d40f9819c80df04241898fc900e20ff41fd831300de043c2df821102be08f417c82fa859f25c44b084d70bd225f211ec565128a25841678956842316fc35b82f902be286c31983910c12182c1be827480df0c4c03883fd07f6043c2df824d022216b435b8211047a0be4037423d92c225cc11e893c8b5b0c4c08785bf049a01c435b83fd07f60be431986090c160df42eb85ad086e10c42f48169065d159610782091c461566675822f1b41151e22c897486ff312c4b743138be201c2112c37d06fe1304575411b89fe046c117842280e311ac038422383aa3a8c2618013078908861e0903b078502a66ff8e59045e3462038c10f02120fec1fe824d020216fc2da85c1022201c40548a1b10f2387c63e8f2081530884054833d03e60c4c2ac40a9867a088c05485610a8d088611085ad044a3ff42b24225867a08922b2c31f086e05042b28d37046207aa2b2cc7f0462318a21fcdcf041e31fa110c619067a088421f822582920894769443f9ffa12ac6ca831e844318642b28223044221e4265801b1dfa31d425585d480e301c4180810906331ea417dce0305f608bc67f42fb99be08b467e4071822217042df810f049a04241fe831905f601bc03882fb1c3e0c7e72c85d91b590c662e085b50b7e043c126810907fa0fec18f406f98ea10fc2988753063201ba18fc29b063d16b61118221098616b2298cc75087e14c22ebcb3d084608c427f431f83e61ea418f8c751e9614c61da81f4863f07cc30c8e1f0baa2ca42eb801304420c7c18e85310ae239622ebc10b06c917564c28b8f12c51596111822109962f4225dc1490239129e48e8a46858f129c16344b3897612ca1d2c56501110bd61d282f48ba311644b3446f8c9a192423745cf89da15fa1d2c3a50fc5172605383f48b5b004c1b245a7879639fa093c1271da5166e2878f8c86770cec01e84fd80c213f2228c695034e11422cbc1cd0af907ce2b081f282e3048c0b8458f8c9e2aca033c0430192019a2c6c5050a06378a2afc58f001d156601b8547857600f20f9c315044501be03781f289ff13fc77983991969125e6d984971af914ce359819c882f3a8c0ea8011082d14c64b7897d0a62067453e82d712bd14c6476896f133e2fdc4c3452f876a07e227fcd211a560e4c62e44fd8c920222221c4430c260222010c48b004113de22c8a6285bf0b7c53544e19846318a266c04d0f7912f61fb8f56828305046398155198512ee69b8c5302aa318a259cd3718b5129e30a8611011112962af803c89470a6c1974497850638ba239c6270c5a00f222ac39b071e317a21ec6630cd600f2211c6e5130632cc1c58cb682372e4c211811b1921108e1c5838d192d0b7e16f8a3c882f13040fc44138a321b2a0a0c15702a23612051c6170292028c0a0431b86361f7a207c04f0f79103627b90468793013c06643bf89c61eb20c6c18d19da1384675418d89ca13a46a44169836205a40c643b386760c7c18a86b9030d0e9633181868703297416b8a4286b7285416b8a0a83b708c40ed43358a962bc218bc8b308aa22da0b8c17104ed09d613a83171a6608ac7094317845a08c468042e98b66142a16cc283050a38aa13acce31b8a08bc6cc42739b3e33a41178dd281df06c408e40af81de092a039c241015d01be039806f006d089618b8036839f0f2c1ad4165806e05940e7421b8c1618ca0f5c1eb043308640ab81531a9d086663c815518d507ae3e98c7e80e33a544a0863f05b2250a000c00100e1019e000806683bf00040ef41cf80023aca0e6c001077d06be00084728153000405441ad8002108a051c001014506a600085ce834700042d3419d8002323a0c3c0010b9105c600085d6823b00047da411780023b3a083c0010ee9034e000862881a30004069409380023af2030c0011dcd0176000811c80a70004083403d80021a7201bc001035d00c600080710701009e000855d004d00be48f8334801b00e401b8d4e800f138c1af400585e22472000c001070e0732000c00700ba00f40d681a9033a068c0e683a3075a307400680d1000201843a187451d3e1afc3bb800516ea0a445f882051cee0b7c14a4001807a00c40008b45005e2c5c0828186800f001c02e8093071200f41d680530b7e3fc2029c5f105d1001e02e80930712001c21e8053001a00c400084270eee00145b84053801a))) (q (ReplayFast.packedGroup 6 0x302001c21302423f24315862500061684037853707c6078463c8ca719522b4c04d8475001e050c2a48061039a009c23c9089195a32346518c9b09d20f44141857718da1ec421b842f1d5a327c0e78ca48007189431584ef042604847e485410a22143c0018e7901363e3c2158631072e0e2465040038a1e14447e48927126e1ab4230800b1caa329c6d68de51c92061c0198081071a196c7208e591ece13a468c8e9107ba1c040018e9f025a0a52109c1211f921c2c1468f230bfa01bc35b8edd033a182c23e86d7062e084c0428e9719560e3c650447d8216329c6d68e57073216ec7208e591d76176218bc6d7062e17a42f6808108f917f6090870b1f921184232c10b194e36b472b83991c823aec68c8231045639642328dfe88fb32a46558395071e327c65080951d7610ac6518c5b08fa0f4c11885fc8e173f2423082e98c4a18ac277800b1b5a0ba404983b51cb216e432d43b5846208b468c82631bfd0486090870f0b9607d67e4870b0dd207d40f08c7f041616fc66041f58e161adc38c8c75051a3c8c1da819d1d2e07d454682410b7613ec75d8a1a8e3316fc385470f8b960484374870f06b70a3479182e704b21adc1ad8edc8e2b183476e470f82421c3604586e99f9201bc374870b8e1a12ec104820b0e163302386cc7f041e080c6e78d8f0e1713bc2e346f383f613bc31586250a16150401e85110cb6320a364c14901dd04862e586f30dd23f240908927115e020463f870b0b7617a4364470b8102253c3568f7b046208ac661846519291c1604089271f9231fc00584ef0c56189417485bf007a253c32d86ad198608c47bd41218dd2048422d83119e460a3417185e905a20d4c35b819c82431bcc3748fc9050a078409042858dd21c1213fc56d0b51048631584ef001631fc174828504fe024c0d48c6f193a0c44090470585c617a42df83528de701bc37486f3129e1ca43cd873f0dea1bee2f489508deb3c3c4a146f38dd2116c2f482e300de0d4e4b5896f0e5215b43c88c510f4619ec1a946e988c2172a372c4f50d0a17a42be46df821607543168f4f1cf11b6608581d50c591b5e36b839b072e36c47a08e448daf31e46558f41072a327a291c1e1127224bc03785230a8a395a175c2eb12f51b562a8832e8d97143c2a046c9915e25444a286a30d8702047bd8c7f0462330a2cfc59f18fd1b064ad856d12bd194e07380ef057a0cdc30e435b833a182c1ad42798b763962092c12504f1116e32982e714810d6e22d835a867f2a8c3da4251867e093e128824e8d7b02fc087809104b217042da824f07460f8c2f086270be20be41838469064e018400746bb94fe122c53c437b86f60022276c3b908b2271218ac315064d0dd60378580839711e40e583750d5509460378250861f116446942b385660c3c01b42f5853213b417a866b0af91ae62158f8e82f7060c0bd8036807f00fc78a41258246049235ac06f0d3717d42c046878d2a1a1c31946998cba061a1e5c55d001d037e71f80df0d360f2c68b42eb85d62512298c6990a6117ce49789d50a4a274a228c3c51651051e2f9865f028e199c22842d185ce0b4232dc4f5039a196c2be46af88b227b2183c1f1060d156e173855a8d5711e41e04653935a0bb4493455b85da2842253c211094d12961e384798ab6129221cc4790871172e32985cb05da283a1b5c019069b0d341b5896c8d4f067429746a588b2296a2aec5610aba11ca350c19d05f11a7e19e860d03991a762c0833105f20cf4332469b9c7e344a34cc6991c8a0e247254699871e0e5471e46978d0a173a228c4510885068e0d185ce8d27370c498468d938e19b6176893685bb0b74336896a85bb0bcc16e46858996130c2a0468393c22e3c4e046779896238a33aca3712b119b6178899a859f0b3c6ed466589ea199432ac1cd0afd101e26984068aa7118c4fc451793be24c429289e088bb12ac1818b290f52006432a42a789c60a9c1af444988b226c21f3c3db07cd103628b844882e3069c0b842ab875210320a1c14305550ed60ee83b487cf15341f3409d84620272002c45d0009068e2a981a28cc7081c3854661923a270232cc2f3119d176e76981f10bb5195e00987dc8c5318a464543a580de0f8c1d242c78d521a8c53542c3858e06fc16146558b9a2642329c5cb12891936231887a8c9736b4132c2651c81049609280368c9311840428ca68c8f327c1ed8cac889f339c1ea8dc6811f023c227464588c6118453843a581c20e92320c64118c20f34634464187b60f3c65f421188c2084231dcb850fa2272231cc93915fe24a2298ce571c92042c610839309472e5c6534443888600f21fec0ad078506b61888289035903be19780ef064d0fee2e6809a868b0b3448e424d8d622bf2112c2ed1239076e6ce83451be207fc6e7409b88c2026a08ec09703b5026e22c89ce80df16fc2e0810f07fa0fec08e824d00de026c496892f08c2312a04dc5310c52179c251809b044a2ac43168f411519089663a8b011e82089461045319dba3c8c235860d0a6115e62bc832e83f707ec31c820303fa2b1216acea113920b544de463983f62b4c0ff8b5e8c633c1c64f462d9b5a395c1068ca68c530bcc17689c88c4724c47348493092a24ec19188e08bcf118c62244bb841207f464343b583f60ed208ec11d00de02fc241846920d1) (q (ReplayFast.packedGroup 6 0xcf409385d0828717a43158625000614e429e853b002211640a1880b12d626744c7800f209626540e18fe7033e069c23c8a248287005c0088003030e050c0b6896e828718ac29e853b02e21dbc196857d0d3e101c0a18600830f17440c385fe82e315b465681531afa0e840b8416d8a7a147c0f6816d0276262a013c56b1261005e0088003124e24b42f4893b0a7a24dc7f6873d0f2e105449840118006004400b8fc90c5a31d40cb8f23051a1834299824f16de009a0cbc2e705da0b6c50441458976167a013c65304b100460018011004e3f2422d8c75028a3a5c1d786b90b2217a422c84ed092627c20a2c0271f9231d4008828d1e46000c3068533049e2dbc12382590d9211242c88459138a0b844f841239ab607fc63640279d6a000c29c853b00221894091802682770fe412c412383f617742418144804f048c008845b1d6a000c29c853d0a7607ec2ef813b03ea120c12c824f001e009c07383508277116428f86af13e22714414904b03da27ac09d89e4829717740a2c14501a1048e008845b1d6a07ec001853d0a3e049c091413b8386052c049412384b21abc1fc8459138a07b44f240dd8aca057a008c00300222dbc29e86b70d121a4434a86070c1a3f2463a85e9049e0904353801d0c010046008800302760a347918fc902460bb416d80dd1412082c22c8219142a10bc75f413b8022000c75a81fb02460bb416d8a0908b2049c50a412385ce004206ec2ed05b6286450484590a66285450e8e611fa615b450985ef01b900467e481fb0006048c0378b6f0a7a1adc344860d18ea14bc12782410021048e2f48fc9002e3c8c63a8259049e0cdc12380ef0c3a048c15e87ce802f3f240fd8003002e04ea093c53b06862c040cb8ed3024e3afc2ed90890b3211bc0494145828a093a0face9715923d220e7c3a10b9905b67b6873b0f4a09fa008c011003616ec06682fa829f042417d413b849e14ec2ef85e9028a024c237832681371d3c7688d8a80c30cdc7e483f9021210dc17d83af1eb208e434e400380c204ec03080030136116c4978461090e1094496409b80c2026c4d7845b0c91026e030809b029e01bc0f082e7194d053e04d806108b6042c0ea862d0b8e39e204dc0610136182c0a785bf1db9053e030809b00063f242f68427025a3e3c3658c74817b086463a84290259018603080031f92053c70f80bd128a0d340b640bd80c2053c70f8fc9000602f41b5816d8016042c1098545091e3d942a185bd0d3102f670f848712f61aa40e784ad12ea1e4c13080bc829f01841b58fc903f6018400186df1ffa1934213812d18ea15147c2848f1eca13bc2de85b30cba110a030c14f00c2000c0b6828d1e4607d411e84b504c61adc0ce86fe84c7121c4a784a90f361cfc37a867112a108f6030814f02da07d4230831083eb07d4374835a82db053c00184870a3e13bc0b6823d096a1c1400588af00de142c4a7809319aa19742b68950847b05b4142806082db1c34030414f8b96018205ecae512ad0186030810b03aa02f4109870b017b018408581d50006121c05e842512c102f66d6810b194e39e431681c50a22150403f806f1185018623080bd0a8e17a44be8143128a000c7e485df0bda109c21a8ebf04ee0184791814f12f215b43008ea7092d02f60018fc900c231d421a81eb038a0b24213812c8007000c05e813b8bce18ec65386df0a4502f6001836b027602f40018fc902da084e23e846482db387c03281c50dad04ee001813b00320baa09dcfc9000602f409d8e550dbe05b20e7c97b128a0a2c4b0416d928a25ec08583b712ea25144bd81c712ae3f4c0938ed312ee168c844848d0642239209dcffd1c3e01940e28c75025a10bc0f5412d9d7e3a5c225844d0a322b2205ec003017904866d683b51cb1000e7e48121000604b4497813b1e4618b404d85e913ae26fc82586d513a104ee7e48003025a24bc0fd8821024213bc09d806f0a6e078465485df0bd203844eb80930916070c4e8413b8c4a13bc7e48003025a24bc09085410a22143c73c809b039e3fcc2f481eb13a2275c2458ca903fe379a096c00302423f24096816d0b421adc0a78ca71b5a18b472b84e50276198c11b824e829f3b7430585fb1e460a3435b819d00de151c1648c75038a07741ab8c791eda01fc0a78739055e231a0b6c12d000604847e4816d0c5a08f209dcde5128a1a1c791828d0c660674305895712ea04ec30286a70e5a007437887cf05b205620b6c12d1e46000c090816d0a8e25e4305833112fa25842b6904b068225dc2a888e482db04b479180031f9231d40b681c50592182c19885df028609641278337048e03bc0a48600830f3db47cf8f6882db3f2410c81211b5e04b463a8f23000611640b686b304b20cdc08080ef0c3a0af4727416d8d0e3c8c14686330d4e182c149842f0a9e17a435d412d80060484030c5bf1f920ba431584ef0a82144403081fb0de6061c096821902da073e2878171885e3e3a0b6c45914f615b42f48432825b04b4118822d03fe117c1318dd6825b159c63c816d0462098c62d406189de150428785110a163f24174862b0dca151c4a289790b362c047c781710bd210bc4be856d092d000e090861b1f92084c0018461021639546538dad1cae07841cc80330dee3e5c07a8e410e0e392404a8ebb0db6393468c809907a6) (ReplayFast.packedGroup 6 0x18ac2f58596829735f46af822f19a104ae2e681f481ff347462d820719e102f60c28bda80fb051c03e40b3956a295203ec017016631d405e8219024e01f411683371e4d02f600b80b3017a04ac63a40bd8b02000c2f88323017a118c230890d16720d5432240bd84b20fe40598017000611642f88c7508c6094407f83af085a04b451f8ff914c20eec25f40b3800602cc0a58219003208b47938011053202f427783b30a7d052e152800282430964090824e828f0a8c001412b866e053c12c401f82ae055400f81ea824f19bc2c041218202092a07fc1f71d2e10f430b825907f23d5a07dc3b3044d03e608489e68187042412c40bd803207ac118822d09660c2c79340b38022024a03ece5d195a08346d9401f841631c200cc1412009005e00880171322387c00184630166267c00f856d0476160403e8019028102ce4c88e1f047601f419188ea80fb15bc24a81e901763c342c4858b0f22262449f876506e6141c1d883de803f118c00880170006267c2b6823b0b02105417b8cad0f2219ec0a987a31afa095400cc13311d500462f880038022006400f863b0166000c2df86d88007004400f863b016601f465380190b42000c1c38939124e02f472b86f709ca1c0c35f8b7f024102f628f83a1038e225449485cd126902ce008801f0c76006403780031e4a0fdc03d846300fe27a406d8287139101ee23188c0803f00441b5801e80a729d405c8668803f007c03d801900de1684001838700fa395c1fb85bb1cb208c41168d191bfe279c30c840f1caa39341d78e4107a2382c1be8de4803f00441b5846300f6006403785a10022000c1c3863f01f207140298f411d46074c0ea902d075e004c01684df098613e4259836707ee0f1459488d7150e2224443807f0166036c65580fb193e31b437182a706be05340958505003d014e00c806f0022000c02981fb18ea31e40f5812d00fe10b41d78373088e16ec2e080bd08361aac06188d681f3004400c806f1172000c1fb823b131202e406d80f90b0a1cec7b6896c80f716fc00c40539322236c03d8f5a80333f240298011003218ec001838701fe329c03e8e570c5a1bdc49c89270e021d3c1db8b87024339241ce826481ff014c00880190c7627bc7928c7508c60346096841b13ea278424483b91391018624587a11de21e3c0c887851e3d014e00880190c76000c1c3805301a2004400c8003070e18ec029846301fe024c4f0806119060e9c084863107b6117a07fc011003227bc137829900060e8412981471eb901862778f4680a7147c49c892708c6042c0f38f470a1e379472481c7112a0b92010c2091981006600880530c7e008400c846302160754030862c81a3042c030cf471cf1014e010801100323f2401081c500fa118c01081c518f201fc0f581fb00c2004403e8a3f11be034454b8053093e240c6d784891555014e02989210176337a068c061002200840e2807d147e2abc06880bd1b5e124c54b40d1804207140088061155e01f40498db30ae22a5a030c01106d600840e2806100fb042c0ea8dac80a703fc0294061804207140308fc9043101860308021038a0044001902d18f201f412c8459086e369c0688db30ade0d847fc8743085e3afc3b98dab1c9e2d4c6d140d1886e40b40fd80930cca31d41d78519085e04b47ac83f90709024e14c85ce80c300840e280111f923d741868db11b6632042928ff515350086008836b0022008431f8b8f12850086010801100c2024c090406180220084049810b03aa36b406880608243266c085899d17660d3c4748487091617e4210899481a31ab408583090b460b0c16c813920190186356810b03aa36b4030830d0b46396416c8acf0d8101860b6899e804300441b580210022264400b80611322118c4b68f6d0e7a1e5c11d833309a223ac481899680c3005c1868463133e15b472e8cad02a635f421a842f086e396c0968e47092637ac28281b88043004414c899100063d7477c850d0a1e3cfc192844b034e10ac12c83f90212199411d83c108b9005e231899a80230044010801708b63bea00bc0210022005c4a386fb0ae2034200bc003002e01845b7860d00420b442d08fc9070e395c6538dad09ca093c11b86631bca09046ff822d04f10186010801100c2253c37d856d01a308fc4a340618bd20184010801102e1018601080110bd20182049c2591f9236b43378e590462042468c40618b020cfc72c4021802e004400185e900422544493845912960fcc305894f178a15b44a1837307562522010c0110bd2008449d892d093a24c2010c011000617a401083f30bfe174424c8ed4804300442f4802105a20b8c2e8896b12de15b47e9860e8043005c791801108b200844b5899d131e412c36a89948043005c0088003030e182c34e833f195a054c12782591afa08dc07a8061086e1d6a00bc0110006147c29d853d0a72005c093800b024220044a78625004203442c38d968043147c29d853d129e2004005853912a215b411989491286164c010809303862532090c121024e002c00b80030a7214f429d801105a218345da814b02e30b8c1a94121824e005c001853d0a763ad4090416d8ada160472c41218c56002c31286551b5a002c0908e59012608c41168d191bfe02940a1c24517f1049e00180110286049c37f8459039e252a093c2d105c6)))) (q (q (ReplayFast.packedGroup 6 0x346a049c743013636a2045c46106ad02167238e4307ba344a03dc2ed0cb101460cb82d10dfd00d62b58422804f16ec06140219b7a347200cc06f0801005e7448dcd046234fa005c6890c0e0e92002c21d0495000e00185f10032005c002800b0c523bec72b810b194e00840498f4103ae3ba412c824f02e2390401380131a3203d411b8dff0732085c1fc8b9d079e2e8c7264027994e395c72083990be5006600185f1002e002c2f389ef1e4a154c12c8db5000a002c314801700323d041fc8109004e14944f489c90b12034461d861107b6007a013cc1b1c8a347427c857f079e155c7284019849e00140058629000631d40b8812d0492106c088810908560fe407383af1d2e3b4c08b83fd0d6a2ca200bc0030be2005c03785a1000a002c3148ca7021607841c380190042024c7a08ee902e2390468c8dff0b760f9c72c4019801624e45c7892c802f000c2f885bb001618a400285e71b6a3c944f783f7002e3d0400c812d2082106c1108b2880333d0400c8c1b003e184432383db040e37aa00bc00b000a27bc7928c75025a10ac00589ef000a3c9463a812d083610742f380030bee18a46da838700de01ec128827d075e3d642e08e97088e072c59480a3043201fc06b8c9e800b001400182510b720532008c5b904b10016008851f0016000c00285bf0a8a00d47a084f10a8217ac2888017126e24ec35684b10f2a1e9401385a8806b00142df86850a8a002c24180110006022c0848101010a119c06380350e4213cc0098541037a144428783f502420f1c113862b1dc500d601a8051198632c41ed8c62818f002c3118002810b001482d405181ea09f400b803502e2330c6318c7f023a325201ac27d010a03241768085137d00162df813b0b7e00140288eeb1e82004428f800b096600d45ce8679028205441ed8cb0806b277c7bf89d8800b004428f800b000a14f401a83a7000a14f41c380110016000c13e80dd02120324349868d0bd6031a06ec0050a7a0962064cb9d1b5a364472040c783e615ac17689ca806b24dc39487950f4a12142c4813b126500160058011000a16fc28f85110c52079a002c0350016004400b8939126a00144964035806a14e400880c7074204aa063c0030bd6002c29e851f002e24dc49d87290f2a1e9412c85a9090a0fe42b5858913b100d6008851f001600d40ee85110b7e079c1d085cd05aa18e201ac0110a3e002c00b8b01127224a43548b1b0f9a031a008c00b000600442f885e680230e9c00880350e42004c2798eeb0b7e002c241829913de14fc0e0850f08963fcc6da83c7084e1efa01ac0110b7e002c2a289ef1e4a00d41d085cd05a900d600589ef087616fc2a283871e4a0a64001827d01920e842e680351e7a006c12c83f908a236d2064c00b13de10ec2df8545070e3c94001827d02120e842e680350af63cf201acc830c62035c2738c791b1636a401a8b671da1005e0a28e7880170044001800b0d36005a054c0bb0172228a00bc0030546005a049ce6501ba032464340178126002c00b800304fa03fc50d831f02e20b74127823702da3a2c6618df31ba2128417e8c108127002c049800b0a8a04d47a084f30a7e1c840098eeb0532005c00180a901c20fe41e284ab1b2902a607d80a8826b002c2a283a70016024c0058545070e005c001827d01fe286c0b88135028a096407a8147030e330c6f98e6f09d6397a0c3c23109d2318c72f8cf6828f31fc6dd8dd119ce363c27383db153904d66d68b9d1c8239e44ff40ff8212038612c800b800617c400182a30015037610282031981032610782031be1014e1e68e7a8017005c0298171001616ec50d40218c5a10fc10580208017014c0b880c90b7e093c12385bb00de005c00581bb059e1ea4067817b02923dc48098a8c819316ec2df80530006093c123859502e201bc00b800b03761ea446480dd009e032401b82c10b82312c01e80cf1b2a18d41918f9312de0bcc53540dd80de03840a4817b019d014e037801700a616fc0ed80dd0b76312c4b688b10d521b0a06ec1db12f62e3c4b0407d91720bc4458405380de005c001827d00fa05141fb85d5189625b4458805312c901f61c385a1194e36b46f28e790b7e395c27284a10a0a41ba00fc0ff18ae083c1018cf8802f051c00b4019809a01bc2da84cd019a02840c8401780fa004400b8019132231d400f817101b9007e00b85bb002e01bc008801900fa264463a80cf000604cc0b8801f0269038625e83ae8033006421b81868033038400b85bb096600641188218830f067c0708017002201f40c380ab1d2e0ebc70f80dd8b76037417d418798ea2c0470f83af06e616ec18c823b0c321ea459440e1802e004403e818701c210ac09640e1809e01bc0018c751c3e0d8c1e487bd014201bc1f185e501c20646125824e830f005c2dd8187025a10bc0c8819f89b6000a0c8c187002205c43d48134830f094403e8011002e01bc1f1800318ea2c0470f83af0b7616d42e083770bee033c09981a9049e1ea404481350486158401e840d02f505c6120824e826b0064793822d0431028e1f18133026a06cc051407d8b7e005e00182a3002e05c403e8c75000617d419b858101860372055c241015505c603e8003002213bc29f850d1e8e0a3c16287a882db15bc6ca414d829a0bd20a7c4e309ce39720a6c4ef0c4a) (q (ReplayFast.packedGroup 6 0x56c0c98f9c845f102c61b422183ce08bc1188d4a822708ac33f40778bc601dc08941fd844207f411983db1baa08146c9423399d6081466d422189b20f6c1b441fd83fa082c67c83db1be9015e12880568257094409541c784a2071a109c2510565082612883ca81a70944069402b84a200aa092c2510249080612884a483ff09442ae417b84a205ea033c25100cd07be128847282cb09440b2400184a2000202ec25100b900f6128803c83c73f9c20d848083a30ea400141cb8d1213f20dfc07f12c506de3058fe6827f139c1e687110cfd018e100850900c601040db84e7068e18f41be81bf1a5227fc3a18569045a1d3c74f86fd0f160dc457d82951f6e0b4c12f813f0e3616920e4c22d158106fe2718fce835f18f41ae84e31b6106b60f18d5a8347331c746839b1d11065e2ab8bba8317040c110415386ee0eba06cc0d9086e335a02cc05907220dba06cc4fb172e35040a98c66817b03641e683d5031634ac21880bc831703e405ec0d907a23a1c06c83d103160f5405e8d44831703641e88d87079a39c427d8b9702a6331206cc18b1a720f747408567086203620c5c109019e065c73383d703163a020cbc197086e360a0cbc4fb1cfa2e5c0a98cbc807313a401c418989ce11c2044c10f011103b608480ec815b02b40cb413b8d1e04ea061c4e70185055e1098fee825b02040634113835a36fa01cc3d501321dc419a854b07aa08c401c8491039503ee27287611d5a1c243d88bdd0a4e3b1a053c0431c090136053804d1dbd01f603e825881130ea41564087810e25a44cc84991301021e244818880ef175c2f140579e460a343534045808a11ac6cd404580de015c6ec80451c0e043c6498077070e074411e8e1880ef021c70780451c0e0e7402b8dd9010e383c0448077008a381c77f82331bf2251414184371ac1021e043808980ee015c6ec820d0111021e07d827d00b200cc03b80f5010e1b4c3d7812d1c3213940898af6825b01dc02b82551bb103ee03b80571bb203d40e4808880ef37f40878243192501160228e0f00ee0e3412d407784b6015c6ec8077041208346fe808984aa386203bc0451c1e01640848d0309d601bc07a82810d9e386c1ec8ed71c2d01160848d0303de04b41d08e190746324c10682811c36385402b8dd900ee146c0df806f1762055c022858109ea37f4044866b01f504b60f780571bb2146c09681a31c32043c649820d12e1068e0848d0300de068c4e6412d80ae37641f881091a060f6c70d83d91c2e015c6ec8f7100de06bc223812c835f2ec40d7858083df096c1cb8e14834708c474c8e1a80af043c6498057047e37f202bcc9303fe00cc02b80f50346386411e808704661b343698e9f0f5e1bac19482a9173d068e037862f0a8a0e1c019805701ea07fc04386cd1d3e01bc5d88ef70a0207bc15482ff04fa35540d18e1a84b7043c649425580de144477b4245859a000a121c2cd03f508fe0ab8e14847b0e6c70a42339c2a054c14f8d60844b0f8420140ed8b76013c1de831b159616c407642218cae043210ec06b189d004608780108433139410686f70726096a10bc0471d99014e0298e88811f1f24047831283a313c42e34039807241640e8420f821e000a103c4c509821bb200cc01907fd07de0fb88f9040e23f435188e111de3ddc39e8797082a23ca0fbc20f040e23f40fb88f2832b1a8c26e81950ef5083e10b88fb043223d416683f311e21184107421988b2083a10bc06f114a238410388fd0d46118c25887950b0a01fc1798fd51711084e3ca81931f01081e103820f91c20894477420788c617a447d42039fde05740cac193031e065436241fb80f2000a0fbc4d711dd07d635486a313f901c66d380711a2504ae7c3812a83e7156c4b182e3128d07ae01d84111f5507a60968fa70895079e6668cd9045a332a0efce8f03bb07745c88e6e83bb0f641eb8d4283a300e474840b3816615c40e841918322083425b41d789e20d920e9c3d11cc507462b78a68839f069c1cd815e81d324744e440e580de297a071c0e501d216b407141cd93f22e3c4e341cb89d2394c3b841c783be0e0a0e0c1d1200e0e120c8c641032106f605683c483730f5c26741b387ae169a0d6c1fd1bd906a623b83fc81b303641ea8e66806f094401b40d381a615120d3ce230ab20efc711419f8d4612c2002c33d0d560f0c1e082b90009065e23d83c2832332cc65783d518b9023e011841f011d05b61a5849302d900a64ec88bf005227820c3c58f056a3b8a0a6cfdf029a2a6a0b6c34b091229920b5c2b1144612245184151892612544764145828a115a0a6cfdf092a248a0a3c3b914210516249848911b904d609a838082871674183413b8d0204ea08ec6130239001607580048283121c3df413b8d1606b209ac2f1147104ae0a1803c823b0ddc22540ed87c60e740768404822f118c50240ff8cf616aa078c20d1a5103b61fa80ed01e103ee20981cc81bb037455240e782d611fa070c0b701f903763e185a881b30f3c1ed8e848187030c2bb40d78772270203ec24f0b6a092a018c0d91f7d00ae0008037006203b4015407b80f601f2068c91d1395002e304800a815302a447380b51169028605085c881931a8c16f40c7923a22ea061c75906b9028e45d82f11181026e48e896e810b021404d83d907b6396a04dcd1f07ae) (ReplayFast.packedGroup 6 0x35ba006c00d027635f2006c003001a334408289e7001500360fd800d1af602c42b38c6d002203240a580ed042e05c40658d70802331b4087800d1af60f6c01d84e70ace00446b980151ae20e2c0e987430e8e3aa4363802b139a357c0b88062802b0e8c128401198da043c0068d7b07b6002c243854b002235c41d182171a9e005457183e118fa06b41b6809c802b0f6c01d8ead01f61d0c0e9401181320f6c01d84e70716074c0f587430e9a3ab436e878115c62d1c0b083e502e500362df80748017000c14e800d001607ec01c8c6c801735e400e8cd1001635bc1ec80c91a9e35ec0088c6d073203c2008c10f001a0234204400d802235c46bc801d19a2002c6b783d90192023400685a10b7616fc6be8d7b023e353c69480c3035a152c0b18d728023002c6b78011071235da008c01d19a203240058d791ade0f640fd8c6d021e353c0088d7d002a13ac31e87430e8e3aa4363804f009a06b2027cd79003a33440058d6f07b2353c31e87430e9e0234277804e8073043c11e4015837235e2005c01d19a203240468d4f1af2002c6be8083007235cc04a8d71002a16842df8d7b20a208646364015801635f46a7801d19a235e40468083007235cc04a8d710ee21c043a780c9002a35ec8288c6d00b62cc407a8224802b002c6be8d4f003a33446bc808d010600e46b980951ae20d243b887011d3e1d3c27481b509e2171c0eb8ea51ab600546368afb0a120a5404f871d00b235da04fc2a91d52153459686fd060a099c2e1827b1ac9020e04f85bf0105027e6bd905102ed020e27885c71d4a048a005c01d19a2032404685bb1576002c34b8d7a801702347be80131abe0044636801d19a200346a78d790dee1c04383874f1d5a1b6c0418d7307a6027c00582248107004463680951746020c6b840c99a9e08c407c8d7c811b000c1c3801d19a200346a780110752043c1d680631ade021475b81af0e861d1c75486c7009b00446be801d19a20324015c7b301aa174a00ec02b1ade02341c3813b1afa0074084804d1a9e01040c28043075a018c7028d7304a63abc11b8d5f045a04fa0c2c1fb18d90136046813b00063bac1358062803b01bc046857b003a35c40158d6f1af204ec6be83d70b7e35ec28185a109ce0e1c0268f512082353c0d6822d073e357a09dc011000503b61cc838b18da085c6b8408d821207ec0468c6c809f16fc2e385411ab6143c6b882252171013627383590e8e1b1c28f857703122b0425c8d731abe3d440268073035900ae809802b01da35f2015cf671af60e746b88d77075231b401585c5085635d2015c109009e1ef46af8f671af60ea463687570e1200ac5d68d4e826f013c76f40c982e2357a008cf31026e00440d682ab1ade032408785bb081104de7988d4f02e2357c0138cd1045604dc12a8d7b00d60aac2dd86f915b616042aa855703f214cc3398e3f0a2d04de1248514823f0e546bb40f984562aec6af40c99a9e0e1c27a8abb004e065c6af8cd11ae608ac6974063874635c41d48d6f070e35f407c8d7d1ab635ec6a780c900c503e61c383a91ade0e8c6b880cb20823342065cd5b1af60f6c031829d1a9d03261ed8cd107ae03e46bc40c193d20bc44e140a18d620322025c5e9009501d6107825880970c8c1b5402f805e2e3c48340458982130c007402f80ea241c02289170096241416b8aa50e7a1e5c12689090d5a24643fb84591226182c2f685e9095e121c01781e3083604740e1404b809601d6483891d05da239a025c045122e246422c8461122624242e68ebf1fa639842f4836708162454488891b005e18dc2c487a107d207943c74045920e312c022891108c20fdc484404580de22a406d89070d62114c473403d82fe0c540f7400b81ea011406040098b7e032c004800b003201bc05080cd0096013c2bd8c4f00061adc31381ef049e141c0cd84390401002e065806f0be200241f1800b014a047c0868002801717b42dd806f007a189c00580a7000500f62f685e90d6e01bc5658b6f007a04ec03a818e819701bc1f1855e803b007400480be803b0e8c001400980de0024025801d07ee032c522852d04722dbc14f813681970614004401d8b7e1adc0378009003a3b7414f80ca803b0f8c30481c7003a2912004c009202600242da85bf0d6e01bc1f1825b0c4e17a42f885ed13ce0c9c565833b1dc60dec00c400980121adc2da83a300de0f8c00186270bd217c42f6833b064d002635b85b5073a01bc30483770bd217c41308acb064e3b8c004426180de279a12fc5b50079096e76e8419000508a61148397072a3322114ce75073632ca0e3c6890c16071a104c4551a620e4463341cb889e37420c7c06f07c60c9c0e5861c82bb1aa403f846305e6365c7f7815d0cfa064c0c786c48003043c1d7811102020fe40008229006d07fe1e983dd197d07c617c81f1024106ce22c846314c105fe333865f0079047e31381ff0412047c28e40538366014a0bbc20d18d901d6127814305f100ae11686f6803b01d400e804b02ee05fc0154255875a14442db8e9884a30fac00c4243817207da093c5bb024d001e1ca8006842f01b41d18216847f00ec0e9c4e715ad06ce0d981d31cdd014e0298e6a847b0eb42044097859a365433a860d16dd011604b8099008907f61768a4c80ef07f403b423381021e4c3ca86ef0b0a))) (q (q (ReplayFast.packedGroup 6 0x2f0c19385af2016193c20d8461094e0fe400182f90c320052007c109007206c409881010222017400080fb021e01bc54c8a59111a118c2308459153629cc54783f90c162a2404781ed0036059c28f816502a6052419387cf001e087c0d5400d80320004037800d077202cc7ff8a52801b0064000800d00de2a440b6856d0e2e19ec30a40198002278c33080d70b22121c245811f13b9003600080391422051c0b5891d090e116408f8a208003083c037805b00560b34022803901f6043c08482f9009e02b400c800d01ea000404583eb006a0342006c0ad0032164c01c82f900de003406940ad870e14d4000c04f0212011407d800101e9013e01c805b059a0424037802b008a03ec087851f009e00040a08f1b07f202b47e48190815b040c086404f870e149c027400180b600e417c8109008a03ec06e81df01160fe430c8000811700641f583fa800300e417c824f020203ec08783f9075e022c00080ad037a068406a408b80de093c01c808a81bb00e417c806f049e0b3407d810f090e3c6c1fc83af0c3206a4000808b8a2607c202dc10900b6022c02280fb03bd016e03780dd0116011401c849b021204745a58c2514360754751832702fa0484103801300b50036080803900de03bc18a800c81bb00e4197408b81ba038c04584f681c700e408080ef02920be2045c08b01ca0fe4352858905ed0376166891d0772135c243848902460b341dc8489008a044c243891d09ae03ec087810518763cbc06e85870a3e08a4071811f153e0fe454040e381f6043c21983f9075e042c30c8f5701c6092a08fc039023d041601c806f0209048e01c806f0ade04160828aad023f106c8058326823b03ec08484aa822703ec08481408073043c01c40f1875e006201bc129020200dc09c80f0821b25bc4b18965125a00943684103820624c2085c105187616242c58a02820b01bc22c8aa6820700941dc40fd87aa32ea07dc0fb014b043c2f480a481f7043c07d8039065d03ee0848437021e10c40b48039064d03e60c880f5817a2be2078c06f02b21bbc39c8f6d02ea2952076c8b101022582042c0850b06011404240df821e02143c180f1010a037c2ab80ed081103c62dd808481db0fdc13440d58ac60d42065c01b002641d2064c2970605030e2498068802b005430e404f924e24ec027892e816f118c0134083971e2932022c66f06e900ae4e3866d005627b422c891c8057271c015804504b2043c3178002808b011410d82cd0bd227ec4e384d713bd01162f489fb008a1a042a889c713e6122c1dc82e30be226ca022c1f7008a27ec4e3808313760b5c12e4083808a27ec0fb89c71e1e1cf43998149016e27e40db8082816f01144fd81f7138e3c3c39e87970e55020e75f822f13e5011602281cd0bd626ca022c1f7138e0b8c1dc848d13e6020c015cb8f13f1009605b8045004a00ac10740679ede000a015c3230bd20c0a012c0b7090e0114012858300ce012c0158084804b02dc0228323049e096411b802505f211a4181406784b20c8c03380090605019e0c180670005011605b808709262034061896f06fe2e3c2ff80890836154408e80450385030e4be846106fd02de0a884950bd2095c33b40b1890e3b8449640af8b0a03f2052c0bf0005018e1398063045a08c4684409f8b2a02ba04ec6b1058d01162648044813314940ae40238026008a002cf290009025610484e080cf040c033408d8076230405d88aa811325b4044899f1dc2124c4c2408992da3b844c28495091223ac4cb890312da264462540838c160c9203ac5f103e500ae0e884fb0055008e01180a5015d018e6a3822b1c41016e0d5858f078d0166093846b05f5013e351827d00b2116c027405984fa116c23080590e52242c3ca87a5138215ac7608efa80b324744e3806f1175013e230823315f901362dd80768083043c51d403b816e090a014c58f0785009e0fd8ca7009a01ac04480271cb200a4720810b03f6329c026812f1b5a0104035810f04a608dc1208dff037600ec0218c4f1c0a0e1c09f8e4c8077009c08581fb194e0134097810f0052094c12081bb1bfe08dc72c82cb1cae39046d684eb0082346402785d30e263aa43a587010f620d745ee85270391009e02681fb194e042c0148e41025e36b4087819702e2009c1298e4d1bfe346411b81130e261d2c2ba40298b76042c0fd8ca7009a04bc035803b0b7e170472b805700b2010c18f804f0052273429489e0805301bc1fb802880b301340fd8ca700d6042c09785bf0b82015c72c806f0b4239046d680411e563b3429883f700520e7c70281bb19de39341e680c28053042c0fd8ca7025e0c7c0278028807701bc0fd8ca71b5a016402180630076016c066406383f6329c10e804c80b339642d0804d1a32013c04e854d0a9637fc0398e4c809b013408581fb0945013603180591b5a07ec653810f0bc2131c2c18e591c820ce4383874b009a1b8468c404d80c601646d681fb194e043c2f084c71c820ce4383874b0082160c72c80431c0a0132031c05903f6329c087858300b6043418f405b863e02940dd405983f6329c085812e809f07ec653810b172e2e72026cb071c9900ee1c3864a806f05e40c0803680730a6c001402ba08e000a00ec22103ce355c1158d62802b084c0924011817a3a32006c2b70241002e005800d0862) (ReplayFast.packedGroup 6 0x7e01c8005849e165430c800480271a84181400f8ba217fc76a802509a9001618182f90d6e0012006c049052e088a000c009003e004c02c80010d6e16d42df800d000e003c2f4801901960cac1478028801b004c00140018026000c00f8013001201642dd85a100f23dbc00383a3070e0eb41d48001006e06340d3811904ea286c281861f0a5602243d5820b0d8e01440a6800c80a3002466e85bb19da15340c685a10ca215cc1eb867100c500de1518013003e00241b5805880271af405f801f0026093c2e085b505360fdc17c8005800a06740c38643064d004e2dd801f0012004c2df805f004e41a2009c01f001216ec7a08291052e3dd40ea8ea30986004c1e283f707d60fbc08d8027082e01a200fc01f0c320fdc7968b4b0c9e0fb482b85bf00e6019c0f78f6f01920c0c180831d10f2076c02e400180ba000402d82ef0069007e30c801f07ee3dbc122401f806e00d430c83f71ede415c00485bf003e25c4104891c806f00dc30c83f71ede007e00485bf00e6007c150846c806f009430c83f71e2e18641fb8f6f20ae00242df80371e8213fa01bc5bf004a3dbc00485bb00be415c01b80b9012900de1dc80508013002401b403f873600fa038c3550089013e4e1804f006a036c7f580f713961aa42f489c880bf073c50d405588c20152008c43120260042025cb8f0d62017c025406187ee001c0178079008a27643ed85850f2a29d47d289e10bd2278a024c29d0005011e65c8c6307aa330a01fc03f18ca31841e88c68807f07fc07e81a2802302f406c801107a63a1201ac047010200fc0418a571b2a00d201fc081008e00fc52787db0b0a1e5453a8a5700c23c740248a7514ae182c5b785e90be2296417c87a11fa6294a030c19f011500fe01f804712c60fdc52a809914ae0204030872900e21e4c0c986ef00ea056a030c04712c60fdc52a809914ae020478e860b1f1e102c7f98a5300c2022e2f48a58807f0fdc52a8047070e02044b1812710ca0d9c1d0837307d60e8c1ce8a511e3a32c46608cc3197204f4222872909ce14842a586030f2a00fc0574083808e3dbc52385e914b2091403e403d8c4e00f2040c1bf008d01f6040819480f7170412f40719dca1ca202dc06d005e278405a804a80472c741d480f4801300842df80090b82093c02d818b17b60c0c180828900460694075824701e6070409b80f080470084127859502f60adc15d8069004604aa01dc0bd1d150006000803a805b0004016400d80020032037c00101d901b6000808c80d3000403e40658002051202ec0010151016e000857a80ab0004063405380020c3a021c0430675014600088b0809f000445d404b8002235a024c0010809011e00088cc808b000445f404380020f8a01fc3471d3608fa01dc08d015200ec05d82ef114d003e1fb800e8073001c001403780de000c00380ce805b179c07480c7025a00d2013c02d004e00044b088cb137e01fc01a8a4b0bd2293435180c3148d00d60ab8a748063000445e85e713aa07843548202804f009c2f48027006216d40bf4031805a247430b8ffc805b0b3416785bf0e29009e00086b1004e00b416784d70c8a2472016c02d0be2172a016c0010d62009c1dc84d7091629bc00086b1004e135c7e984a6804f2344013897d14e607f403f84531e0608d40c987390e7a29dc37786e702b603840168433121e2a04305841b1fe6126c1f580e6805b41b4539402781062a0a010c00104b10076314845b0bd624ea003c06f0cae1ee400e800f000e16ec1fb83a900422ca431080de804316ec3eb800f075a0ea413683a300de195c3dc824f004e0e1c005868304763a4c032805900e20714120809306b1002e2e0800f075a0ea41d18027070e16ec2d0861b04363b742c8860d00e20084005858d06f1007600385bf0b6a170400cc36b00a23c8c0ce400b84d602ac17d4007800e17c4037800b1182028c05b400b801e0fdc00385f1003201e40058b0113de009c02580c103ea2c32005c0070be201e45ca802700160074015cfc70fb500764e48e83136d002e23189e8800f17c400c806f00f2003c00e8b01000e002c02588c501422c341fb81348017009c003c5bf049e04cc037800f003a195c2208019160217c43d485bb07ee10ec1c3816f0016001c83a809f00aa01b41d480cd0c322ca4015829d00e100ae007838704fa16ec0a78741007e1d0c08a874f005637a47688e4a8057003c1c3858d06e20a3c7134007801609f40b7802d00860124023826d00e2008417d8007063a00fc3a68227022a1c24269827b1c5e34347648da2803b003c1d6800f075217c400e8ff9053a17c400e8019036600ac2dd8077132100ae03788db00863fe43de8acb013e0c8c08b803104e10076013800f012e009c025800f0be216ec0378079075200740ee800c803b16ec03780a713ce014a00cc00f002a01bc135804102e201ac7a185bb0032066400e801b09b61f1200ec6291436055400e4019801e0054191826b049e091c0b880188037009c17d89ee8033121c037800f00f20e8c006802700b227bc21381e8801b18a403d800d1b290056035853d0d6e015a007c06f0121003604e806880030294000800d007207ca006c039065e00040378019001a121c1dc80b314b2295407f8f90801b042401c81b1000200dc01c811102020004087800f001a)) (q (ReplayFast.packedGroup 4 0xec001800909560764005800d1ede001c10682cd0bd2026c26b806e801b00142df85bb000200ec00180090956076400584e50c3616841c383a9000e00cc1068025042a1ebc3848e910862005a005c0090b76072a002c035068a000e0028002800f00242dd8046800b17047b783ad075201e400080090b76001c0058b29004612ac002861f00d6010402b8089041612da005cf6f07ee01e400480970019001e12780071ede0fdc03c8241000a00d401780970056012c7b7809700120a7400540058b6a17047b783ad0752001c03c8001001216ec59480050be20062002c0090b762ca401184ab0c3e022403682050009003602c802a800b33d467d83cd19e5000600283f700ce00342f88001000a0fdc00683eb05f20b34013805507f617a403e80d0801b001416683f7000200b400283f700020b340184005801a0a6c002400d80ce0744033800100060184001800101960f1426580670b7e003430c83a3000e07dc03c80090b76013c03880e10b0a1cec787801d1e6a00542e686290035007600485bb005201dc00e4005803e0014033401f806e001401c83a900f216fc00f800d0c32000400480290056021406281a90b8201ec08382bf0af100a60148009009a00ae01a80450056276201cc00108b500de00280028053002449880b10109) (ReplayFast.packedGroup 3 0x42000414d8002800316fc00186bd06060be435b860d0bd2093c2ca800109f60014003839d0286010c19340078016009a002c00305f20014000842b1d7e004410840018b7e093c006800306061adc2ca80130c6a001417c85e90d7a001c1668001001216ec00880f90f7e109c75f800e8023093c1fb80030606165400282f90bd21af400382cd001216ec01a8011002a00ac01e815e802b00142f48003059a01fc1dc80531fa60192008ced51e0a05240db8086801b000c00282f908c2009a005c431000a16fc00080090b7600fc00840078542000a002c003017e00142df85bb0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25403 : (runProg 6 (evenMask 217) (s25403,get4 s25403 0) p25403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h12 h48 h84 h86 h88 h94 h96 h102 h104 h106 h108 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u48 (R u15 (R u12 Z765 12) 15) 48)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4198 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,(R Z5434 u102 102),Z974,Z974⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z6538,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u63 Z3025 63),Z7431,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u12 Z159 12),(R Z4600 u102 102),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1291,Z5782,Z1291,Z1291⟩,⟨Z2344,Z6761,Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z7812,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5106 u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6040,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2594,Z6937,Z2594,Z2594⟩,Z3488⟩,⟨⟨(R u94 Z709 94),(R (R Z5280 u84 84) u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1814,Z6228,Z1814,Z1814⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7132 u108 108),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4274 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u86 86),(R Z5553 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2115 106),Z6590,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3094 u58 58),Z7484,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z221 65),Z4732,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1331 94),Z5855,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6820,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z440 65),Z5190,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1536 94),Z6102,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2654,Z6992,Z2654,Z2654⟩,Z3555⟩,⟨⟨(R u79 Z749 79),(R Z5313 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1850 104),Z6288,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2859,Z7199,Z2859,Z2859⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4380 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1156 88),(R Z5620 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2204,(R Z6676 u108 108),Z2204,Z2204⟩,⟨(R u127 Z3152 127),(R Z7647 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z270,(R Z4797 u86 86),Z270,Z270⟩,⟨Z1387,Z5958,Z1387,Z1387⟩,⟨(R u113 Z2525 113),(R Z6875 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3321⟩,⟨⟨(R u79 Z550 79),(R Z5222 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1629 u16 16) u30 30),Z6148,(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R Z2696 u84 84),(R Z7028 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5364 u86 86) u96 96) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z6340,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7255,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4514 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1241,(R Z5741 u96 96),Z1241,Z1241⟩,⟨(R u48 (R u12 Z2260 12) 48),Z6723,(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,⟨Z3211,Z7739,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5057 u84 84) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1405,Z6000,Z1405,Z1405⟩,⟨(R u49 Z2542 49),Z6907,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3393⟩,⟨⟨(R u15 Z622 15),(R (R Z5258 u84 84) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1737 u42 42),Z6188,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2744 113),Z7074,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3670⟩,⟨⟨Z923,(R (R Z5388 u86 86) u102 102),Z923,Z923⟩,⟨Z1977,Z6444,Z1977,Z1977⟩,⟨(R u122 Z2995 122),Z7333,(R u122 Z2995 122),(R u122 Z2995 122)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4232 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z984,(R Z5510 u96 96),Z984,Z984⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z6550 u108 108),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u127 Z3049 127),Z7447,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4615 u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 Z1315 94),(R Z5795 u102 102),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u48 Z2350 48),Z6776,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3253 127),(R Z7844 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5148 u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1465,Z6062,Z1465,Z1465⟩,⟨(R u49 Z2610 49),Z6942,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3496⟩,⟨⟨(R u94 Z716 94),(R Z5290 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1820,Z6244,Z1820,Z1820⟩,⟨(R u63 Z2814 63),Z7173,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4290 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,Z5560,Z1075,Z1075⟩,⟨(R u106 Z2169 106),Z6608,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3106,Z7572,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z232 65),(R Z4759 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z5862,Z1341,Z1341⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6825,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z459,(R (R Z5195 u84 84) u86 86),Z459,Z459⟩,⟨(R (R u94 Z1549 94) u96 96),Z6110,(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨Z2667,Z6997,Z2667,Z2667⟩,Z3575⟩,⟨⟨(R u79 Z753 79),(R Z5327 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1857 104),Z6310,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7229,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4400,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),(R Z5711 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2235,(R Z6684 u108 108),Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R Z7655 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4836,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1392,Z5968,Z1392,Z1392⟩,⟨(R u113 Z2529 113),Z6881,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3327⟩,⟨⟨(R u79 Z557 79),(R Z5227 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6156,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z7034,Z2700,Z2700⟩,Z3637⟩,⟨⟨Z879,(R (R Z5371 u86 86) u96 96),Z879,Z879⟩,⟨Z1923,Z6410,Z1923,Z1923⟩,⟨(R u49 Z2929 49),Z7268,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4520 u96 96) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1251,(R Z5751 u96 96),Z1251,Z1251⟩,⟨Z2312,Z6729,Z2312,Z2312⟩,⟨Z3217,Z7746,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z335 79),(R Z5070 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1409,(R Z6012 u108 108),Z1409,Z1409⟩,⟨(R u49 Z2548 49),Z6913,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3399⟩,⟨⟨(R u79 Z647 79),(R (R Z5263 u84 84) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,Z6200,Z1770,Z1770⟩,⟨Z2757,Z7098,Z2757,Z2757⟩,Z3680⟩,⟨⟨Z937,(R Z5395 u86 86),Z937,Z937⟩,⟨(R (R Z2002 u40 40) u47 47),Z6460,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u122 (R u106 Z3003 106) 122),Z7340,(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩,(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4259 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5533 u96 96) u102 102),Z1023,Z1023⟩,⟨Z2102,Z6560,Z2102,Z2102⟩,⟨(R u127 Z3057 127),Z7458,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4676,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1322,(R Z5808 u102 102),Z1322,Z1322⟩,⟨Z2358,Z6784,Z2358,Z2358⟩,(R u127 Z3257 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5157 u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 Z1480 94),Z6072,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2624 113),Z6965,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩,⟨⟨(R u15 Z732 15),(R Z5301 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1827,Z6260,Z1827,Z1827⟩,⟨(R u127 Z2837 127),Z7185,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4326 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z5580,Z1095,Z1095⟩,⟨(R u122 (R u106 Z2179 106) 122),Z6620,(R u122 (R u106 Z2179 106) 122),(R u122 (R u106 Z2179 106) 122)⟩,⟨Z3115,Z7588,Z3115,Z3115⟩⟩,⟨⟨Z247,(R (R Z4773 u84 84) u96 96),Z247,Z247⟩,⟨Z1369,Z5874,Z1369,Z1369⟩,⟨(R u48 (R (R (R Z2479 u16 16) u40 40) u47 47) 48),(R Z6843 u108 108),(R u48 (R (R (R Z2479 u16 16) u40 40) u47 47) 48),(R u48 (R (R (R Z2479 u16 16) u40 40) u47 47) 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u106 Z503 106),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨Z2671,Z7006,Z2671,Z2671⟩,Z3591⟩,⟨⟨(R u79 Z786 79),(R Z5334 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z6318,Z1871,Z1871⟩,⟨(R u104 Z2888 104),Z7235,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4426 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5719 u96 96) u102 102),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2240 u108 108),Z6704,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,Z7664,Z3177,Z3177⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4867,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u12 Z1397 12),Z5980,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u113 Z2533 113),Z6889,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3357⟩,⟨⟨(R u12 Z579 12),(R Z5234 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z7044,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩,⟨⟨Z889,(R Z5377 u86 86),Z889,Z889⟩,⟨Z1932,Z6420,Z1932,Z1932⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7285 u108 108),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4536 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1264,(R Z5759 u102 102),Z1264,Z1264⟩,⟨(R Z2319 u47 47),Z6745,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u122 (R u94 Z3222 94) 122),Z7763,(R u122 (R u94 Z3222 94) 122),(R u122 (R u94 Z3222 94) 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5078 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u12 Z1413 12),Z6020,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u113 Z2570 113),Z6920,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3437⟩,⟨⟨Z689,(R (R Z5268 u84 84) u102 102),Z689,Z689⟩,⟨Z1789,Z6212,Z1789,Z1789⟩,⟨Z2773,Z7109,Z2773,Z2773⟩,Z3688⟩,⟨⟨Z961,(R Z5407 u86 86),Z961,Z961⟩,⟨(R u104 Z2009 104),(R Z6474 u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 (R u106 Z3007 106) 122),(R Z7389 u108 108),(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4266 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,(R Z5539 u96 96),Z1048,Z1048⟩,⟨(R Z2108 u42 42),Z6572,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3068,Z7465,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z201 1),Z4692,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1326 94),(R Z5815 u102 102),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u106 Z2380 106),Z6791,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z420 1),(R Z5163 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1493,Z6088,Z1493,Z1493⟩,⟨(R u113 Z2635 113),(R Z6977 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3536⟩,⟨⟨(R u79 Z743 79),(R Z5306 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1834,(R Z6276 u108 108),Z1834,Z1834⟩,⟨(R u127 Z2847 127),Z7193,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4350,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,(R Z5600 u96 96),Z1141,Z1141⟩,⟨(R (R u106 Z2184 106) u108 108),Z6660,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3128 63),Z7606,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z263,(R Z4782 u84 84),Z263,Z263⟩,⟨Z1376,Z5938,Z1376,Z1376⟩,⟨(R u49 Z2514 49),(R Z6858 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z512,(R (R Z5206 u84 84) u86 86),Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6134,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2681,Z7013,Z2681,Z2681⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5346 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,(R Z6332 u108 108),Z1885,Z1885⟩,⟨(R u88 Z2898 88),Z7251,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4482,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5724 u96 96) u102 102),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z6716,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,⟨(R (R Z3203 u30 30) u58 58),(R Z7680 u108 108),(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4875 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,Z5992,Z1401,Z1401⟩,⟨(R u113 Z2537 113),Z6899,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3376⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5238 u84 84) u102 102),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1733 u42 42),Z6176,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2733 113),Z7055,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3661⟩,⟨⟨(R Z914 u84 84),(R (R Z5382 u86 86) u102 102),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1942,Z6436,Z1942,Z1942⟩,⟨(R u113 Z2956 113),Z7299,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩⟩,⟨⟨⟨Z141,Z4568,Z141,Z141⟩,⟨Z1286,Z5774,Z1286,Z1286⟩,⟨Z2338,Z6752,Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z7794,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z5085 u86 86),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6032,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2574 113),Z6929,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3462⟩,⟨⟨(R u94 Z703 94),(R Z5274 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1800,Z6220,Z1800,Z1800⟩,⟨Z2778,Z7114,Z2778,Z2778⟩,Z3703⟩,⟨⟨(R Z967 u84 84),(R Z5415 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2063 104),Z6484,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u122 Z3013 122),Z7415,(R u122 Z3013 122),(R u122 Z3013 122)⟩,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4210 u84 84) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,Z5487,Z978,Z978⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6540,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3030 63),Z7432,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z160,(R Z4601 u102 102),Z160,Z160⟩,⟨Z1296,Z5788,Z1296,Z1296⟩,⟨Z2345,Z6762,Z2345,Z2345⟩,⟨(R u127 Z3250 127),Z7813,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u88 Z391 88),Z5113,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6052,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2597 49),Z6938,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3489⟩,⟨⟨(R u94 Z711 94),(R (R Z5282 u84 84) u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1815,Z6234,Z1815,Z1815⟩,⟨(R (R Z2804 u86 86) u102 102),Z7149,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4276 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1071 u86 86),(R Z5554 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2135,Z6592,Z2135,Z2135⟩,⟨Z3096,Z7486,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z225 65),(R Z4751 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u122 (R u94 Z1332 94) 122),Z5856,(R u122 (R u94 Z1332 94) 122),(R u122 (R u94 Z1332 94) 122)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6821,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u65 Z446 65),Z5192,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1545 94),Z6104,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2664,Z6993,Z2664,Z2664⟩,Z3560⟩,⟨⟨(R u79 Z750 79),(R Z5314 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1851 104),Z6298,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2860,Z7215,Z2860,Z2860⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4384,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1158 88),Z5630,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2212 u47 47),(R Z6678 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3153 127),Z7648,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z271,Z4816,Z271,Z271⟩,⟨Z1388,Z5960,Z1388,Z1388⟩,⟨(R u113 Z2526 113),(R Z6876 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3324⟩,⟨⟨(R u79 Z551 79),(R (R Z5224 u84 84) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u30 30),(R Z6150 u108 108),(R (R (R Z1630 u16 16) u24 24) u30 30),(R (R (R Z1630 u16 16) u24 24) u30 30)⟩,⟨(R Z2697 u84 84),(R Z7029 u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5365 u86 86) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),Z6344,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,Z7262,Z2912,Z2912⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4516 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1242,(R Z5742 u96 96),Z1242,Z1242⟩,⟨(R u48 (R u12 Z2261 12) 48),(R Z6726 u108 108),(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,⟨(R u94 Z3212 94),(R Z7743 u108 108),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5062 u84 84) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u12 Z1406 12),Z6006,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u49 Z2544 49),Z6908,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3394⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5259 u84 84) u96 96) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1752 106),Z6194,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2745 113),Z7080,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3671⟩,⟨⟨Z924,(R (R Z5389 u86 86) u102 102),Z924,Z924⟩,⟨Z1989,Z6454,Z1989,Z1989⟩,⟨(R u122 (R u106 Z2997 106) 122),Z7334,(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4242 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z985,Z5515,Z985,Z985⟩,⟨Z2083,(R Z6552 u108 108),Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z7450,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4616 u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u122 Z1318 122),(R Z5802 u102 102),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R u48 Z2351 48),Z6777,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3254 127),(R Z7846 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u88 Z396 88),Z5151,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1470 u30 30),Z6064,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2621 113),Z6943,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨(R u94 Z717 94),(R Z5291 u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1821,Z6246,Z1821,Z1821⟩,⟨(R u63 Z2815 63),Z7176,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4302 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,Z5572,Z1082,Z1082⟩,⟨(R u122 (R u106 Z2170 106) 122),(R Z6610 u108 108),(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,⟨(R u122 Z3108 122),(R Z7573 u108 108),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u65 Z237 65),Z4766,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1343,Z5866,Z1343,Z1343⟩,⟨(R u48 (R (R (R Z2476 u16 16) u40 40) u47 47) 48),Z6826,(R u48 (R (R (R Z2476 u16 16) u40 40) u47 47) 48),(R u48 (R (R (R Z2476 u16 16) u40 40) u47 47) 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u12 Z462 12),(R (R Z5196 u84 84) u86 86),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),Z6112,(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨Z2668,Z6998,Z2668,Z2668⟩,Z3577⟩,⟨⟨(R u79 Z754 79),(R Z5328 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1860,Z6312,Z1860,Z1860⟩,⟨(R (R Z2883 u24 24) u40 40),Z7232,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4404,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,(R Z5715 u96 96),Z1181,Z1181⟩,⟨(R Z2236 u108 108),Z6692,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z7657,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4849 u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1393,Z5970,Z1393,Z1393⟩,⟨(R u113 Z2530 113),Z6884,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3343⟩,⟨⟨(R u12 Z567 12),(R Z5229 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6158,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z7038,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3639⟩,⟨⟨Z885,(R (R Z5372 u86 86) u96 96),Z885,Z885⟩,⟨Z1929,Z6412,Z1929,Z1929⟩,⟨(R u49 Z2930 49),Z7270,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4522 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R Z5752 u96 96),Z1254,Z1254⟩,⟨Z2313,Z6731,Z2313,Z2313⟩,⟨(R u94 Z3218 94),(R Z7759 u108 108),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5071 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u12 Z1410 12),Z6014,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u49 Z2551 49),Z6914,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3418⟩,⟨⟨(R u79 Z648 79),(R (R Z5265 u84 84) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,Z6202,Z1783,Z1783⟩,⟨Z2767,Z7101,Z2767,Z2767⟩,Z3682⟩,⟨⟨Z939,(R Z5403 u86 86),Z939,Z939⟩,⟨(R u104 Z2004 104),Z6464,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u122 Z3004 122),Z7341,(R u122 Z3004 122),(R u122 Z3004 122)⟩,(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4260 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R Z5534 u96 96),Z1025,Z1025⟩,⟨(R Z2104 u42 42),Z6562,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),Z7459,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4684,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u122 Z1323 122),(R Z5809 u102 102),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨(R u48 Z2362 48),Z6785,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3258 127)⟩,⟨⟨Z406,(R Z5159 u102 102),Z406,Z406⟩,⟨(R u94 Z1481 94),Z6080,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2632 113),Z6972,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3524⟩,⟨⟨(R u15 Z735 15),(R Z5302 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,Z6264,Z1828,Z1828⟩,⟨(R u127 Z2840 127),Z7186,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4328 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5586,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u106 Z2180 106),Z6624,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3122 u108 108),Z7591,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z250,(R Z4774 u84 84),Z250,Z250⟩,⟨Z1370,Z5882,Z1370,Z1370⟩,⟨(R u49 Z2509 49),Z6846,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u106 Z504 106),(R (R Z5200 u84 84) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6124,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2672,Z7007,Z2672,Z2672⟩,Z3613⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5337 u86 86),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1873,Z6320,Z1873,Z1873⟩,⟨(R u88 Z2892 88),Z7236,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4464,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5720 u96 96) u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2241,Z6713,Z2241,Z2241⟩,⟨(R (R Z3199 u30 30) u58 58),Z7665,(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4870 u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1398,Z5982,Z1398,Z1398⟩,⟨(R u113 Z2534 113),Z6892,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3359⟩,⟨⟨(R u12 Z580 12),(R Z5235 u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6170,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),Z7047,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3647⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5379 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1933,(R Z6430 u108 108),Z1933,Z1933⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7288,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4542 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1282,(R Z5760 u102 102),Z1282,Z1282⟩,⟨Z2326,Z6746,Z2326,Z2326⟩,⟨(R u94 Z3223 94),Z7764,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5079 u86 86) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u12 Z1414 12),Z6022,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2571 113),Z6922,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3452⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5269 u84 84),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1796,(R Z6214 u108 108),Z1796,Z1796⟩,⟨Z2774,Z7110,Z2774,Z2774⟩,Z3697⟩,⟨⟨(R Z964 u84 84),(R Z5409 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2010 104),(R Z6476 u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 (R u106 Z3008 106) 122),(R Z7390 u108 108),(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4267 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R Z5540 u96 96),Z1049,Z1049⟩,⟨(R u106 Z2110 106),Z6580,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3071,Z7466,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z207 1),Z4698,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u122 (R u94 Z1327 94) 122),(R Z5816 u102 102),(R u122 (R u94 Z1327 94) 122),(R u122 (R u94 Z1327 94) 122)⟩,⟨(R u106 Z2381 106),Z6806,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u1 Z426 1),(R Z5164 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1499,Z6090,Z1499,Z1499⟩,⟨(R u113 Z2636 113),Z6978,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3540⟩,⟨⟨(R u79 Z745 79),(R Z5310 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1838,Z6280,Z1838,Z1838⟩,⟨(R u127 Z2849 127),Z7194,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,(R Z5606 u96 96),Z1142,Z1142⟩,⟨Z2189,Z6664,Z2189,Z2189⟩,⟨(R u63 Z3136 63),Z7621,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z267,(R (R Z4788 u86 86) u96 96),Z267,Z267⟩,⟨Z1377,Z5942,Z1377,Z1377⟩,⟨(R u49 Z2515 49),Z6859,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3317⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5207 u84 84) u86 86),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6136,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2687,Z7014,Z2687,Z2687⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5349 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1892,Z6334,Z1892,Z1892⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7252 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4490,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1235,(R Z5726 u96 96),Z1235,Z1235⟩,⟨(R u12 Z2251 12),Z6719,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u122 Z3208 122),Z7683,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4892,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u12 Z1402 12),Z5994,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u113 Z2538 113),Z6901,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3378⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5244 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1734 u42 42),Z6182,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2738 113),Z7056,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨(R Z915 u86 86),(R (R Z5384 u86 86) u102 102),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1943,Z6438,Z1943,Z1943⟩,⟨(R u113 Z2958 113),Z7304,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4582,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1287,Z5776,Z1287,Z1287⟩,⟨Z2339,Z6754,Z2339,Z2339⟩,⟨(R u63 Z3238 63),(R Z7808 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z5086 u86 86),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6034,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6930,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3464⟩,⟨⟨(R u94 Z705 94),(R Z5275 u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1808,Z6222,Z1808,Z1808⟩,⟨(R Z2800 u102 102),Z7115,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3704⟩,⟨⟨Z969,(R Z5416 u86 86),Z969,Z969⟩,⟨(R u104 Z2066 104),Z6488,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3018,Z7417,Z3018,Z3018⟩,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4212 u84 84) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,Z5497,Z979,Z979⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6546,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u63 Z3037 63),Z7444,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u12 Z161 12),(R Z4610 u102 102),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1302,(R Z5791 u102 102),Z1302,Z1302⟩,⟨Z2347,Z6767,Z2347,Z2347⟩,⟨(R u127 Z3251 127),Z7815,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z5118 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1447,Z6054,Z1447,Z1447⟩,⟨(R u49 Z2598 49),Z6940,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3491⟩,⟨⟨(R u94 Z714 94),(R (R Z5283 u84 84) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1817,Z6236,Z1817,Z1817⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7165 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4278 u86 86) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u86 86),(R Z5557 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2167 106),Z6594,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u122 Z3099 122),Z7568,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4752 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u122 (R u94 Z1333 94) 122),Z5860,(R u122 (R u94 Z1333 94) 122),(R u122 (R u94 Z1333 94) 122)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6823,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5193 u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z6106,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨Z2665,Z6995,Z2665,Z2665⟩,Z3564⟩,⟨⟨(R u79 Z751 79),(R Z5315 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1854,Z6300,Z1854,Z1854⟩,⟨Z2870,Z7221,Z2870,Z2870⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4388 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1159 88),(R Z5657 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2214 u47 47),(R Z6680 u108 108),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3154 127),Z7649,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z272,(R Z4827 u96 96),Z272,Z272⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨(R u113 Z2527 113),Z6878,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3325⟩,⟨⟨(R u79 Z555 79),(R Z5225 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,(R Z6152 u108 108),Z1659,Z1659⟩,⟨(R Z2698 u84 84),Z7031,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3633⟩,⟨⟨Z875,(R (R Z5367 u86 86) u96 96),Z875,Z875⟩,⟨(R Z1920 u102 102),Z6402,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2926 49),Z7263,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3854⟩⟩,⟨⟨⟨Z113,(R (R Z4517 u96 96) u102 102),Z113,Z113⟩,⟨Z1247,(R Z5746 u96 96),Z1247,Z1247⟩,⟨Z2295,Z6727,Z2295,Z2295⟩,⟨(R u122 Z3214 122),Z7744,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5063 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1407,Z6008,Z1407,Z1407⟩,⟨(R u49 Z2545 49),Z6909,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3395⟩,⟨⟨(R u79 Z645 79),(R (R Z5260 u84 84) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1761 u102 102),Z6196,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2750,Z7095,Z2750,Z2750⟩,Z3672⟩,⟨⟨Z934,(R Z5391 u86 86),Z934,Z934⟩,⟨Z1990,Z6456,Z1990,Z1990⟩,⟨(R u122 (R u106 Z3001 106) 122),(R Z7338 u108 108),(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩,(R Z3911 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4250 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,Z5519,Z986,Z986⟩,⟨Z2095,Z6556,Z2095,Z2095⟩,⟨(R u127 Z3051 127),Z7451,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4618 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u94 Z1320 94),(R Z5805 u102 102),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u48 Z2352 48),Z6781,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3255 127),Z7849,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u104 Z397 104),Z5155,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u94 Z1478 94),Z6066,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2622 113),Z6959,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3500⟩,⟨⟨Z719,(R Z5298 u84 84),Z719,Z719⟩,⟨Z1822,Z6248,Z1822,Z1822⟩,⟨(R u63 Z2826 63),Z7178,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R Z4306 u86 86),Z35,Z35⟩,⟨Z1083,Z5575,Z1083,Z1083⟩,⟨(R u106 Z2171 106),(R Z6612 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u122 Z3110 122),Z7575,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4768 u84 84) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,Z5867,Z1364,Z1364⟩,⟨(R u48 (R (R Z2477 u16 16) u47 47) 48),Z6827,(R u48 (R (R Z2477 u16 16) u47 47) 48),(R u48 (R (R Z2477 u16 16) u47 47) 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u12 Z471 12),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6118,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2669,Z6999,Z2669,Z2669⟩,Z3578⟩,⟨⟨(R u79 Z755 79),(R (R Z5329 u86 86) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1863 104),Z6314,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7233 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4420,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1218 88),(R Z5716 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2237 u108 108),Z6696,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7662 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4850 u96 96) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1394,Z5972,Z1394,Z1394⟩,⟨(R u113 Z2531 113),Z6886,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3351⟩,⟨⟨(R u12 Z569 12),(R Z5230 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6160,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z7040,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3641⟩,⟨⟨Z887,(R (R Z5373 u86 86) u102 102),Z887,Z887⟩,⟨Z1930,Z6414,Z1930,Z1930⟩,⟨(R u49 Z2932 49),(R Z7283 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4524 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1256,(R Z5755 u102 102),Z1256,Z1256⟩,⟨(R Z2317 u47 47),Z6736,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u122 Z3220 122),(R Z7760 u108 108),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5072 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u12 Z1411 12),Z6016,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u113 Z2568 113),Z6915,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3420⟩,⟨⟨(R u79 Z660 79),(R (R Z5266 u84 84) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,Z6204,Z1786,Z1786⟩,⟨Z2768,Z7105,Z2768,Z2768⟩,Z3684⟩,⟨⟨Z940,(R Z5405 u86 86),Z940,Z940⟩,⟨(R u104 Z2006 104),Z6470,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u122 (R u106 Z3005 106) 122),Z7359,(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩,(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4262 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R Z5536 u96 96),Z1038,Z1038⟩,⟨(R Z2105 u42 42),Z6564,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3062 127),(R Z7463 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z194,Z4686,Z194,Z194⟩,⟨(R u122 Z1324 122),(R Z5810 u102 102),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u48 Z2363 48),(R Z6788 u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z414 1),(R Z5160 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1482 94),(R Z6082 u108 108),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2633 113),Z6973,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3525⟩,⟨⟨(R u15 Z736 15),(R Z5304 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1832,Z6272,Z1832,Z1832⟩,⟨(R u127 Z2841 127),Z7190,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4334 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5589 u102 102),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u122 (R u106 Z2181 106) 122),(R Z6654 u108 108),(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨Z3124,Z7597,Z3124,Z3124⟩⟩,⟨⟨Z261,(R (R Z4775 u84 84) u102 102),Z261,Z261⟩,⟨Z1371,Z5890,Z1371,Z1371⟩,⟨(R u49 Z2510 49),(R Z6851 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u106 Z505 106),(R (R Z5202 u84 84) u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6130,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2673,(R Z7011 u108 108),Z2673,Z2673⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5340 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1874,Z6328,Z1874,Z1874⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7248,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3816⟩⟩,⟨⟨⟨Z88,(R Z4470 u96 96),Z88,Z88⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5722 u96 96) u102 102),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u48 Z2247 48),Z6714,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3200 u30 30) u58 58),(R Z7678 u108 108),(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨Z300,(R Z4871 u102 102),Z300,Z300⟩,⟨Z1399,Z5984,Z1399,Z1399⟩,⟨(R u113 Z2535 113),(R Z6896 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3372⟩,⟨⟨(R u12 Z581 12),(R (R Z5236 u84 84) u96 96),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6172,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R Z7048 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3649⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5380 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1934,(R Z6432 u108 108),Z1934,Z1934⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7290,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4544 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1283,Z5762,Z1283,Z1283⟩,⟨Z2329,Z6748,Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z7766,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z353,(R Z5082 u86 86),Z353,Z353⟩,⟨Z1416,Z6024,Z1416,Z1416⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6924,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3455⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5271 u84 84),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1797,(R Z6216 u108 108),Z1797,Z1797⟩,⟨Z2775,Z7112,Z2775,Z2775⟩,Z3699⟩,⟨⟨(R Z965 u84 84),(R Z5410 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2029,Z6480,Z2029,Z2029⟩,⟨(R u122 (R u106 Z3010 106) 122),Z7395,(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩,(R Z4148 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4270 u86 86) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,(R Z5541 u96 96),Z1065,Z1065⟩,⟨(R u106 Z2112 106),(R Z6584 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3088,Z7477,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z212 1),Z4704,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u122 Z1329 122),Z5826,(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2384,(R Z6813 u108 108),Z2384,Z2384⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z434 65),Z5178,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1532 94),Z6092,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2645,Z6979,Z2645,Z2645⟩,Z3542⟩,⟨⟨(R u79 Z746 79),(R Z5311 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1845 104),Z6284,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2850 127),(R Z7197 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4366,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),(R Z5607 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,Z6668,Z2191,Z2191⟩,⟨(R u63 Z3140 63),Z7643,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z268,(R Z4789 u86 86),Z268,Z268⟩,⟨Z1381,Z5954,Z1381,Z1381⟩,⟨(R u49 Z2518 49),Z6860,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3318⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z5212 u84 84),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6138,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2690,Z7025,Z2690,Z2690⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1894,Z6336,Z1894,Z1894⟩,⟨(R u88 Z2903 88),Z7253,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4492,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1236,(R Z5730 u96 96),Z1236,Z1236⟩,⟨(R u12 Z2252 12),Z6721,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u122 Z3209 122),Z7685,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z315 15),Z4897,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1403,Z5996,Z1403,Z1403⟩,⟨(R u113 Z2540 113),Z6902,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3380⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5245 u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1735,Z6184,Z1735,Z1735⟩,⟨(R u113 Z2739 113),Z7069,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3666⟩,⟨⟨Z917,(R (R Z5385 u86 86) u102 102),Z917,Z917⟩,⟨Z1944,Z6440,Z1944,Z1944⟩,⟨(R u122 Z2992 122),Z7320,(R u122 Z2992 122),(R u122 Z2992 122)⟩,Z3881⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4584,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1288,Z5777,Z1288,Z1288⟩,⟨Z2342,Z6755,Z2342,Z2342⟩,⟨(R u63 Z3245 63),(R Z7809 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z5087 u86 86),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6036,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6934,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3465⟩,⟨⟨(R u94 Z707 94),(R Z5276 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1812,Z6224,Z1812,Z1812⟩,⟨(R Z2801 u86 86),Z7116,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3706⟩,⟨⟨Z972,(R Z5417 u86 86),Z972,Z972⟩,⟨(R u104 Z2075 104),Z6534,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3019 63),Z7426,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4218 u84 84) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z5509,Z980,Z980⟩,⟨(R (R u104 Z2081 104) u112 112),Z6548,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u127 Z3045 127),Z7445,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z164,(R Z4613 u102 102),Z164,Z164⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5794 u102 102),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2348,(R Z6774 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R Z7843 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5139 u96 96) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1464,Z6056,Z1464,Z1464⟩,⟨(R u49 Z2609 49),(R Z6941 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3495⟩,⟨⟨Z715,(R (R Z5284 u84 84) u102 102),Z715,Z715⟩,⟨Z1818,Z6242,Z1818,Z1818⟩,⟨Z2806,Z7167,Z2806,Z2806⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4282 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u86 86),(R Z5558 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u122 (R u106 Z2168 106) 122),Z6596,(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨(R u122 Z3101 122),Z7569,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4757 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u122 Z1334 122),Z5861,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6824 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5194 u84 84) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z6108,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨Z2666,(R Z6996 u108 108),Z2666,Z2666⟩,Z3574⟩,⟨⟨(R u79 Z752 79),(R Z5321 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1856 104),Z6304,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2880 u40 40),Z7228,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4390,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1161 88),(R (R Z5708 u96 96) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,(R Z6682 u108 108),Z2229,Z2229⟩,⟨(R u127 Z3162 127),Z7650,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z273,Z4828,Z273,Z273⟩,⟨Z1390,Z5964,Z1390,Z1390⟩,⟨(R u113 Z2528 113),Z6879,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3326⟩,⟨⟨(R u79 Z556 79),(R (R Z5226 u84 84) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6154,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2699 u84 84),Z7032,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3635⟩,⟨⟨Z878,(R (R Z5370 u86 86) u96 96),Z878,Z878⟩,⟨(R Z1922 u102 102),Z6404,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2927 49),(R Z7267 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4518 u96 96) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1248,(R Z5750 u96 96),Z1248,Z1248⟩,⟨Z2300,Z6728,Z2300,Z2300⟩,⟨(R u122 (R u94 Z3216 94) 122),Z7745,(R u122 (R u94 Z3216 94) 122),(R u122 (R u94 Z3216 94) 122)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5064 u84 84) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u12 Z1408 12),(R Z6010 u108 108),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u49 Z2547 49),(R Z6912 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3397⟩,⟨⟨(R u79 Z646 79),(R (R Z5262 u84 84) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨Z2753,Z7097,Z2753,Z2753⟩,Z3675⟩,⟨⟨Z936,(R Z5392 u86 86),Z936,Z936⟩,⟨(R (R Z2001 u40 40) u47 47),Z6458,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u122 Z3002 122),Z7339,(R u122 Z3002 122),(R u122 Z3002 122)⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4258 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,(R Z5532 u96 96),Z990,Z990⟩,⟨Z2096,Z6558,Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z7453,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4644,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u122 (R u94 Z1321 94) 122),(R Z5806 u102 102),(R u122 (R u94 Z1321 94) 122),(R u122 (R u94 Z1321 94) 122)⟩,⟨Z2356,Z6783,Z2356,Z2356⟩,(R u127 Z3256 127)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5156,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 Z1479 94),Z6068,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2623 113),Z6962,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3505⟩,⟨⟨(R u15 Z731 15),(R Z5300 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1826,Z6256,Z1826,Z1826⟩,⟨(R u127 Z2834 127),(R Z7183 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4310 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1086,Z5579,Z1086,Z1086⟩,⟨(R u122 (R u106 Z2172 106) 122),Z6616,(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R u122 Z3112 122),Z7576,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4770 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,Z5872,Z1366,Z1366⟩,⟨(R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48),Z6840,(R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48),(R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z484 u42 42),(R (R Z5198 u84 84) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z6120,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨Z2670,(R Z7004 u108 108),Z2670,Z2670⟩,Z3585⟩,⟨⟨(R u79 Z757 79),(R Z5330 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1868 u108 108),Z6316,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7234,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4422,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5717 u96 96) u102 102),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2238 u108 108),Z6702,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),Z7663,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4857 u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1395,Z5978,Z1395,Z1395⟩,⟨(R u113 Z2532 113),Z6888,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3352⟩,⟨⟨(R u12 Z574 12),(R Z5232 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2717 49),Z7041,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3642⟩,⟨⟨Z888,(R Z5376 u86 86),Z888,Z888⟩,⟨Z1931,Z6416,Z1931,Z1931⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7284 u108 108),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4530 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1259,(R Z5756 u102 102),Z1259,Z1259⟩,⟨(R Z2318 u47 47),(R Z6743 u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u122 (R u94 Z3221 94) 122),(R Z7761 u108 108),(R u122 (R u94 Z3221 94) 122),(R u122 (R u94 Z3221 94) 122)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5077 u86 86) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1412,Z6018,Z1412,Z1412⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6917,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3434⟩,⟨⟨Z671,(R (R Z5267 u84 84) u96 96),Z671,Z671⟩,⟨Z1788,Z6210,Z1788,Z1788⟩,⟨Z2769,Z7108,Z2769,Z2769⟩,Z3686⟩,⟨⟨Z941,(R Z5406 u86 86),Z941,Z941⟩,⟨(R u104 Z2007 104),Z6472,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 Z3006 122),Z7375,(R u122 Z3006 122),(R u122 Z3006 122)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4263 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z5537 u96 96),Z1046,Z1046⟩,⟨(R Z2107 u42 42),Z6570,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),Z7464,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4688,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1325 94),(R Z5814 u102 102),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u48 Z2364 48),Z6790,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z415 1),(R Z5162 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1490,(R Z6084 u108 108),Z1490,Z1490⟩,⟨(R u113 Z2634 113),Z6974,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3528⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u47 47),(R Z5305 u84 84),(R (R (R u15 Z741 15) u16 16) u47 47),(R (R (R u15 Z741 15) u16 16) u47 47)⟩,⟨Z1833,(R Z6274 u108 108),Z1833,Z1833⟩,⟨(R u127 Z2846 127),Z7192,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4346,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R (R Z5599 u96 96) u102 102),Z1129,Z1129⟩,⟨(R u122 (R u106 Z2182 106) 122),(R Z6656 u108 108),(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,⟨(R u63 Z3127 63),Z7599,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z262,(R Z4778 u84 84),Z262,Z262⟩,⟨Z1375,(R Z5934 u108 108),Z1375,Z1375⟩,⟨(R u49 Z2511 49),Z6854,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z506 u76 76),(R (R Z5205 u84 84) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6132,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2678,Z7012,Z2678,Z2678⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5341 u86 86) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1875,(R Z6330 u108 108),Z1875,Z1875⟩,⟨(R u104 Z2897 104),Z7249,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4472 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5723 u96 96) u102 102),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u48 Z2248 48),Z6715,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3201 u30 30),(R Z7679 u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4874 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u12 Z1400 12),Z5990,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u113 Z2536 113),Z6898,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3375⟩,⟨⟨(R u12 Z585 12),(R Z5237 u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1712,Z6174,Z1712,Z1712⟩,⟨(R u113 Z2732 113),Z7051,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3651⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5381 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1941,Z6434,Z1941,Z1941⟩,⟨(R u113 Z2953 113),Z7295,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4552 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1285,Z5767,Z1285,Z1285⟩,⟨Z2330,Z6749,Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R Z7788 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5083 u86 86),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1424,Z6030,Z1424,Z1424⟩,⟨(R u113 Z2573 113),(R Z6927 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3460⟩,⟨⟨Z702,(R Z5272 u84 84),Z702,Z702⟩,⟨Z1799,Z6218,Z1799,Z1799⟩,⟨Z2776,(R Z7113 u108 108),Z2776,Z2776⟩,Z3701⟩,⟨⟨(R Z966 u84 84),(R Z5411 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2062 104),Z6482,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u122 (R u106 Z3011 106) 122),Z7411,(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩,(R Z4154 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4272 u86 86) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1069,Z5545,Z1069,Z1069⟩,⟨(R u106 Z2113 106),Z6588,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3091,(R Z7481 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z213 1),Z4726,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u122 Z1330 122),Z5831,(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u106 Z2393 106),Z6819,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z437 65),Z5186,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1533 94),Z6096,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2647,Z6980,Z2647,Z2647⟩,Z3553⟩,⟨⟨(R u79 Z747 79),(R Z5312 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1848,Z6286,Z1848,Z1848⟩,⟨(R u127 Z2852 127),Z7198,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4378 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),Z5611,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2203,(R Z6674 u108 108),Z2203,Z2203⟩,⟨(R u127 Z3151 127),Z7644,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z269,(R (R Z4790 u86 86) u102 102),Z269,Z269⟩,⟨Z1382,Z5956,Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z6861,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩,⟨⟨(R u15 Z531 15),(R Z5220 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6140,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2695 u84 84),(R Z7027 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5363 u86 86) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,Z6338,Z1896,Z1896⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7254,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4508,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1239,(R Z5740 u96 96),Z1239,Z1239⟩,⟨(R u48 Z2259 48),Z6722,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 (R u94 Z3210 94) 122),(R Z7736 u108 108),(R u122 (R u94 Z3210 94) 122),(R u122 (R u94 Z3210 94) 122)⟩⟩,⟨⟨(R u15 Z318 15),Z4901,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u12 Z1404 12),Z5998,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2541,Z6905,Z2541,Z2541⟩,Z3392⟩,⟨⟨(R u15 Z621 15),(R Z5246 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1736 u42 42),Z6186,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),Z7070,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩,⟨⟨Z922,(R (R Z5387 u86 86) u102 102),Z922,Z922⟩,⟨(R Z1948 u40 40),Z6442,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u122 (R u106 Z2994 106) 122),Z7326,(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩,Z3882⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4590 u102 102),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1290,Z5778,Z1290,Z1290⟩,⟨Z2343,(R Z6759 u108 108),Z2343,Z2343⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7810 u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z5093 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6038,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2577 113),Z6936,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3467⟩,⟨⟨Z708,(R (R Z5279 u84 84) u102 102),Z708,Z708⟩,⟨Z1813,Z6226,Z1813,Z1813⟩,⟨(R (R Z2802 u86 86) u102 102),Z7128,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3716⟩,⟨⟨Z973,Z5418,Z973,Z973⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z6536,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u63 Z3024 63),(R Z7429 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4190 u84 84) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25403 ok25403)
