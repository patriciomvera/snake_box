import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s30070 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 221207) (lf 95667712540696) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 1044957720237375526) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 9002893894868871446548) (lf 7584210991) (lf 7584210991))) (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (node (lf 32438747504683) (lf 9150566931048665137180) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512451469747699730) (lf 122609103142986) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114357) (lf 8560172049193664806954) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805715081) (lf 13826023502) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740197) (lf 1080962874132037676) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057755) (lf 6936741458422261956616) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 945864778902536262) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893333) (lf 1080981571400237142) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648939) (lf 1004392886252634124) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 6567806579146423091212) (lf 7047258181) (lf 7047258181)) (lf 3375377))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 1826959) (lf 6862999526919656341528) (lf 1826959) (lf 1826959)) (node (lf 1477237857751449608) (lf 1004418177570586674) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1657386792662138960) (lf 8117333094534983532580) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11476770955) (lf 1008913528579162128) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 98967723868206) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14161584277) (lf 990907373118521426) (lf 14161584277) (lf 14161584277)) (node (lf 16577781943) (lf 9002893911361545863218) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 107214597963820) (lf 14161240211) (lf 14161240211)) (node (lf 134702859460773) (lf 8265069186607118663734) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101304989) (lf 7305739390291907379208) (lf 15101304989) (lf 15101304989)) (lf 1007735)) (node (node (lf 6107127819) (lf 8264825971336519286800) (lf 6107127819) (lf 6107127819)) (node (lf 33539064504365) (lf 1044912086343999500) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449944167) (lf 7305793435686459179020) (lf 7449944167) (lf 7449944167)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 15100813457) (lf 9298140881439586730008) (lf 15100813457) (lf 15100813457)) (node (lf 1810635) (lf 1004411581171810364) (lf 1810635) (lf 1810635)) (node (lf 8255332403) (lf 8560136017098110894116) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940485) (lf 963877532842246168) (lf 9731940485) (lf 9731940485)) (node (lf 92487031319405306755432466) (lf 113261912113206) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134471) (lf 7305541231908302716936) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 8560181064089500958776) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537345173) (lf 1135014320159031342) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669479) (lf 9298167937122211463254) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 8117450172732132589576) (lf 1843297) (lf 1843297)) (lf 1153058960071049438)) (node (node (lf 18143888187405) (lf 119856431841296) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091061) (lf 122605479264276) (lf 16980091061) (lf 16980091061)) (node (lf 8121098345) (lf 738671708118220820) (lf 8121098345) (lf 8121098345)) (lf 3162411))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (node (lf 98967120789636) (lf 138548935098396) (lf 98967120789636) (lf 98967120789636)) (node (lf 1071978770998050958) (lf 990899676537126980) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187077582389300) (lf 990883183661285414) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222791) (lf 981891931620196380) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834773) (lf 123159664394326) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 8117233999950018412552) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 990895278289190972) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 1135014320695902262) (lf 14429642899) (lf 14429642899)) (node (lf 1405189058262892568) (lf 1004403881100640264) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1990885) (lf 8117513223126915891208) (lf 1990885) (lf 1990885)) (lf 2105569)) (node (node (lf 103914654638229) (lf 8043708236831480463376) (lf 103914654638229) (lf 103914654638229)) (node (lf 581699) (lf 90166329475108) (lf 581699) (lf 581699)) (node (lf 1925323) (lf 7231952420594004721684) (lf 1925323) (lf 1925323)) (lf 3309881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 516111) (lf 113259898847256) (lf 516111) (lf 516111)) (node (lf 1035945575395639430) (lf 882798991828877354) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 909808493958610964) (lf 16175194343) (lf 16175194343))) (node (node (lf 79174032212100) (lf 107214597963811) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082649227) (lf 9298275991627431346204) (lf 102816082649227) (lf 102816082649227)) (node (lf 14430134419) (lf 1004423676739420234) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513076) (lf 1044928579018293290) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1812111379) (lf 14631329882) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995733) (lf 1008919572671741996) (lf 103915996995733) (lf 103915996995733)) (node (lf 1567320846489067610) (lf 765686708812726280) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599005) (lf 8560235114981610897478) (lf 16980599005) (lf 16980599005))) (node (node (lf 101715631349909) (lf 1080983770423492698) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001394393259) (lf 1004403881369075724) (lf 138001394393259) (lf 138001394393259)) (node (lf 6778560549) (lf 8117333081340843999244) (lf 6778560549) (lf 6778560549)) (lf 3178773))) (node (node (node (lf 1089541) (lf 3244381) (lf 1089541) (lf 1089541)) (node (lf 2214830097) (lf 8855247886883911794712) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 1004406083345154104) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194345) (lf 7231925407792333471780) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624369291) (lf 878287699444989976) (lf 13624369291) (lf 13624369291)) (node (lf 11745419407) (lf 136351119769646) (lf 11745419407) (lf 11745419407)) (node (lf 1810581) (lf 1098993765584724050) (lf 1810581) (lf 1810581)) (node (lf 66528440393785) (lf 1044932977064804402) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944596496403) (lf 119859854393388) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 8855419042361449857082) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810589) (lf 8117396129536604045320) (lf 1810589) (lf 1810589)) (lf 909407)) (node (node (lf 12550643867) (lf 702640709660016656) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 1004392886789505044) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912794663) (lf 8560181039900245147660) (lf 6912794663) (lf 6912794663)) (lf 3473695))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 352291) (lf 9298275989428408090648) (lf 352291) (lf 352291)) (node (lf 1810573) (lf 1004423675799896124) (lf 1810573) (lf 1810573)) (node (lf 16443662547) (lf 8560172045895129923620) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 1116999920173121560) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 136351656640566) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116066455) (lf 8559919828922833928200) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114409) (lf 1044936275599687736) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537312389) (lf 963877534721294388) (lf 10537312389) (lf 10537312389)) (node (lf 1107986675685277862) (lf 9298276025712291807322) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 106390194929471084095471648) (lf 7748524298456525225992) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8658067553)) (node (node (lf 51131384569869) (lf 138548129792016) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 1044916484390510612) (lf 516151) (lf 516151)) (node (lf 1117024664621465828) (lf 6789167512429386874900) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408175))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682161262724) (lf 1134992876326191132) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7583965263) (lf 1098986069003329604) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250566708) (lf 801734197529428010) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1187857) (lf 1135014318951071772) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 131956025983066) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033349713947) (lf 6567779555349635563528) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 9003056046445689634876) (lf 16846315739) (lf 16846315739))) (node (node (lf 7896026202252887867526) (lf 1116999922454822970) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1004411577682149384) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 9003001974662858768392) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 121508719730837) (lf 8265123208911926280208) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 1044957720103157796) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 9002839851673342902292) (lf 16846250155) (lf 16846250155)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1335429) (lf 1335429)) (node (lf 1319063) (lf 131951596797976) (lf 1319063) (lf 1319063)) (node (lf 4765294601) (lf 1004423674591936554) (lf 4765294601) (lf 4765294601)) (node (lf 16040943791) (lf 1098959680724140052) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 13087408144) (lf 1138699) (lf 1138699)) (node (lf 1053944578863022218) (lf 12482723884) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 115455096930384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 828760193340211250) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 16107724912) (lf 5570453523) (lf 5570453523)) (node (lf 134702322573461) (lf 8265105211006091182126) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810651) (lf 6936777487219280986120) (lf 1810651) (lf 1810651)) (node (lf 17249050813) (lf 990907372917112912) (lf 17249050813) (lf 17249050813))) (node (node (lf 12416393365) (lf 1117015865977405536) (lf 12416393365) (lf 12416393365)) (node (lf 138001260109979) (lf 1004411577950584844) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638241445) (lf 9002812825677532119052) (lf 15638241445) (lf 15638241445)) (lf 3326229))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 6509830161) (lf 8265069170114444247064) (lf 6509830161) (lf 6509830161)) (node (lf 14698537163) (lf 1004413779926663224) (lf 14698537163) (lf 14698537163)) (node (lf 1974505) (lf 9002812838871671652388) (lf 1974505) (lf 1974505))) (node (node (lf 24740957921293) (lf 107212584615960) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433745) (lf 113261777895476) (lf 1433745) (lf 1433745)) (node (lf 16443482261) (lf 1099000919389798492) (lf 16443482261) (lf 16443482261)) (node (lf 13872528070710259515496) (lf 9003056040948131495986) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182836931263069331474) (lf 138551552344108) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1499191) (lf 8265123242996786741326) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 7305757404690416893960) (lf 794719) (lf 794719)) (lf 2105583)) (node (node (lf 12550627467) (lf 8264843985735028801552) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 846758098034458644) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 1098955282677628940) (lf 15638257831) (lf 15638257831)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 1400995) (lf 100066027552796) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 1004411581708681284) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 9002902910864219226148) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 107212853051420) (lf 5301723143) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 123157785346106) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761433) (lf 6567707497755597504520) (lf 1761433) (lf 1761433)) (node (lf 141303956185273) (lf 882808886426894396) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3691192343) (lf 1080962877555081268) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 122608834625599) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 909801896888844296) (lf 843877) (lf 843877)) (lf 17249050873)) (node (node (lf 85837127663781805736280076) (lf 1008885487811002384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17248526521) (lf 1004393987374891044) (lf 17248526521) (lf 17248526521)) (node (lf 136355549880550) (lf 6936777493816350752788) (lf 136355549880550) (lf 136355549880550)) (lf 3227955))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 9297969746852769595420) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 122608834707526) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549875) (lf 9002839863767970807850) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389081661512728588) (lf 13087653934) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339638464533) (lf 136354475212896) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410684874907) (lf 7305649318299359805448) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 9002902928456405270596) (lf 16846119099) (lf 16846119099))) (node (node (lf 31338296188949) (lf 1008919577168183374) (lf 31338296188949) (lf 31338296188949)) (node (lf 16711622809) (lf 1004418174752014344) (lf 16711622809) (lf 16711622809)) (node (lf 1925315) (lf 666609716033650700) (lf 1925315) (lf 1925315)) (lf 3178761)) (node (node (lf 8117414157133615939732) (lf 85772107743256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 1004403883113906214) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2072811) (lf 846758099175309332) (lf 2072811) (lf 2072811)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 1269903) (lf 981868287690637336) (lf 1269903) (lf 1269903)) (node (lf 7047094341) (lf 1004403883919212594) (lf 7047094341) (lf 7047094341)) (node (lf 8855513644349823500462) (lf 6789167521225479897124) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033287691) (lf 837759150552727568) (lf 5033287691) (lf 5033287691)) (node (lf 33538124898317) (lf 15033172012) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728661) (lf 127550328922192) (lf 1728661) (lf 1728661)) (node (lf 16712130743) (lf 8560136024794692288562) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 8265123228703135580212) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853149) (lf 8560090965708674318344) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 1099005860212703312) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 1135043458626453624) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 122604942393356) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16443547845) (lf 7231970430594467725324) (lf 16443547845) (lf 16443547845)) (lf 3490073))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 15100813469) (lf 8855401009271242670104) (lf 15100813469) (lf 15100813469)) (node (lf 14698504331) (lf 1044936275599810616) (lf 14698504331) (lf 14698504331)) (node (lf 7852679251) (lf 9002839860469435924516) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887652997285959254020) (lf 878301993096364056) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16107552912) (lf 131953475846196) (lf 16107552912) (lf 16107552912)) (node (lf 65426781003847) (lf 6051162634893771505672) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710125199416) (lf 7305793459875714990136) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268876947) (lf 963877534318641198) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957927) (lf 9150593980134220103758) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 9002857859474782650376) (lf 1843423) (lf 1843423)) (lf 2056415)) (node (node (lf 1286173) (lf 98965710602256) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 1004411578487455764) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 6789140490831622602772) (lf 16577781927) (lf 16577781927)) (lf 3326245))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 10773348927599370608674) (lf 119857237147676) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 113813078204559) (lf 107758515519556) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 1044925280483409956) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 878304192388087836) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579237) (lf 123159127523406) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843353) (lf 7305577260705321746440) (lf 1843353) (lf 1843353)) (node (lf 2056315) (lf 909830484191166524) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 963877534855512118) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119897) (lf 1004384089891045384) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 945830694042075144) (lf 942187) (lf 942187)) (lf 17249018097)) (node (node (lf 103914386186389) (lf 8264952072126085890064) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105529) (lf 882795693293994020) (lf 2105529) (lf 2105529)) (node (lf 8255266891) (lf 8117369114535909539860) (lf 8255266891) (lf 8255266891)) (lf 3506487))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652258) (lf 8265105201110486532124) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62128917192721) (lf 1044957722384859206) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980582645) (lf 8560136020396645777450) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956873) (lf 13087719478) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299813) (lf 138555109113976) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675162) (lf 8117306057544056471560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889361469) (lf 1044942872669454404) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10330428896601853558792) (lf 981902377450422358) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67624059232299) (lf 1044957718224109576) (lf 67624059232299) (lf 67624059232299)) (node (lf 1597603) (lf 8117306059743079727116) (lf 1597603) (lf 1597603)) (lf 3178765)) (node (node (lf 270363) (lf 8264843990133075312664) (lf 270363) (lf 270363)) (node (lf 5839118407) (lf 91265841102886) (lf 5839118407) (lf 5839118407)) (node (lf 2072805) (lf 9002857866071852417044) (lf 2072805) (lf 2072805)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (node (lf 221199) (lf 98966247473176) (lf 221199) (lf 221199)) (node (lf 1035945575865442498) (lf 1099000915765919782) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960495) (lf 891794095449096212) (lf 7449960495) (lf 7449960495))) (node (node (lf 84122371432581) (lf 3506559) (lf 84122371432581) (lf 84122371432581)) (node (lf 25841543503883) (lf 8855446047466539712540) (lf 25841543503883) (lf 25841543503883)) (node (lf 12470512453668770955282) (lf 945866978798223434) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549861) (lf 891806190077001770) (lf 16980549861) (lf 16980549861))) (node (node (lf 720655664502898824) (lf 14362632278) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740181) (lf 1135006070465789996) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555816989) (lf 7231889363602151653384) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227422780) (lf 990900775847329862) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10268893321) (lf 1135024766928781398) (lf 10268893321) (lf 10268893321)) (node (lf 103916399648923) (lf 1004393985764278284) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258149) (lf 6789167508031340363788) (lf 7047258149) (lf 7047258149)) (lf 3440913))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 999887088542466190) (lf 7600869289869380583448) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1477237857751433224) (lf 1004423675128807474) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 1657395039200723024) (lf 8560054952304818077732) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13624254603) (lf 1080971122617221136) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 113261375242286) (lf 11745452199) (lf 11745452199)) (node (lf 16443400341) (lf 1004423677276291154) (lf 16443400341) (lf 16443400341)) (node (lf 16577650871) (lf 891810588123512882) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 107214866432044) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 8265123229802647207990) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101304989) (lf 7453313342881852227592) (lf 15101304989) (lf 15101304989)) (lf 1007727)) (node (node (lf 6107389979) (lf 8855121781696298680336) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 1044957718492545036) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986815079) (lf 882782498147827724) (lf 7986815079) (lf 7986815079)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 1843361) (lf 8855446045267516456984) (lf 1843361) (lf 1843361)) (node (lf 1663117) (lf 1004413780195098684) (lf 1663117) (lf 1663117)) (node (lf 7718199347) (lf 9002857874867945439268) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 981891931351760920) (lf 10537279629) (lf 10537279629)) (node (lf 102816619602099) (lf 117659958689846) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650899) (lf 630578719991365640) (lf 16577650899) (lf 16577650899)) (node (lf 16712130745) (lf 909828285167910968) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268876933) (lf 878304193998700596) (lf 10268876933) (lf 10268876933)) (node (lf 135801968418983) (lf 8855446081551400173658) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695248) (lf 8560172030501967134728) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 2105473)) (node (node (lf 33537050976269) (lf 123154966773776) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 945837291984273428) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860044900) (lf 8560027921910960783380) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244331))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (node (lf 125356406513826) (lf 810733698323677212) (lf 125356406513826) (lf 125356406513826)) (node (lf 1071978770998018190) (lf 1004423676336767044) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250681396) (lf 1098969576328790054) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892706439) (lf 1008913529384468508) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299827) (lf 131955757547606) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 8559955857719852957704) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 1044938474622943292) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 12282159239) (lf 12282159239)) (node (lf 12416639157) (lf 1004406080123928584) (lf 12416639157) (lf 12416639157)) (node (lf 1876163) (lf 8560235080896750436360) (lf 1876163) (lf 1876163)) (lf 3162371)) (node (node (lf 103914654638221) (lf 8265069165716397735952) (lf 103914654638221) (lf 103914654638221)) (node (lf 614467) (lf 122606553006116) (lf 614467) (lf 614467)) (node (lf 1925291) (lf 7305739396888977145876) (lf 1925291) (lf 1925291)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1106053) (lf 1106053)) (node (lf 778255) (lf 117657945423896) (lf 778255) (lf 778255)) (node (lf 8486466157489704943750) (lf 1004410480452206634) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 945837291111841812) (lf 16175194319) (lf 16175194319))) (node (node (lf 83572078723204) (lf 878285499884830736) (lf 83572078723204) (lf 83572078723204)) (node (lf 837765199679471754) (lf 11677319212) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16309248211) (lf 1044957722653294666) (lf 16309248211) (lf 16309248211)) (node (lf 2023543) (lf 1098971775352045610) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 15033720928) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460787) (lf 1008923970718318636) (lf 134702859460787) (lf 134702859460787)) (node (lf 1567305453124927516) (lf 7748398197666958622728) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980598973) (lf 9003056051943247773766) (lf 16980598973) (lf 16980598973))) (node (node (lf 10805780629) (lf 1117012567442522202) (lf 10805780629) (lf 10805780629)) (node (lf 138001394393243) (lf 1004406080392364044) (lf 138001394393243) (lf 138001394393243)) (node (lf 1908965) (lf 8560054939110678544396) (lf 1908965) (lf 1908965)) (lf 3227925))) (node (node (node (lf 872488965) (lf 3277149) (lf 872488965) (lf 872488965)) (node (lf 6509830173) (lf 9150395792063801491480) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 882806688410271800) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974511) (lf 7305712384087305895972) (lf 1974511) (lf 1974511))) (node (node (lf 13624500363) (lf 10939990040) (lf 13624500363) (lf 13624500363)) (node (lf 16040452263) (lf 138550143057966) (lf 16040452263) (lf 16040452263)) (node (lf 2007237) (lf 1099000918718709842) (lf 2007237) (lf 2007237)) (node (lf 70926621122665) (lf 1098976173398556722) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944596496389) (lf 131954482479148) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002839869819446395028) (lf 8043744299713359953998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353181) (lf 8560117987306438590472) (lf 16980353181) (lf 16980353181)) (lf 115457138689183988937637950)) (node (node (lf 14698127515) (lf 6641530507245635469328) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 1004393986301149204) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 945832893065330700) (lf 16040927463) (lf 16040927463)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 10469343260) (lf 417827) (lf 417827)) (node (lf 120959836651660) (lf 1044957721713770556) (lf 120959836651660) (lf 120959836651660)) (node (lf 16443662515) (lf 9002893903664964468772) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 1135014318682636312) (lf 3154255887) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 138550679928886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 9002641686692668473352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 1098979471933440056) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147990677) (lf 981891933230809140) (lf 12147990677) (lf 12147990677)) (node (lf 1107986675685277846) (lf 9298240000213807661152) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12987084341976450596896) (lf 8117459179931387346952) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8658034801)) (node (node (lf 85835946946058649289785356) (lf 810727101253910544) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 1044957719029415956) (lf 516143) (lf 516143)) (node (lf 1117024664621465828) (lf 6936741465019331723284) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 8043591149838238384156) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 1099000917779185732) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028083) (lf 6936804527508742930474) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361898509) (lf 1335340) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538930286629) (lf 136354072559706) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961242) (lf 6789140484234552836104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 891820483728162884) (lf 16846315707) (lf 16846315707))) (node (node (lf 1253401) (lf 1135014320964337722) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 1004413776705437704) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 9003056017858387312648) (lf 1892547) (lf 1892547)) (lf 3293443)) (node (node (lf 121508719730829) (lf 9298140877041540218896) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 1098968476817285156) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 7231970434992514236436) (lf 15772246187) (lf 15772246187)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 1597573) (lf 1597573)) (node (lf 1319055) (lf 136349643374616) (lf 1319055) (lf 1319055)) (node (lf 7047094343) (lf 1044928579018416170) (lf 7047094343) (lf 7047094343)) (node (lf 16040911055) (lf 8117513229723985657876) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 89619861700624) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 13825065004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810643) (lf 122609640030288) (lf 1810643) (lf 1810643)) (node (lf 16712130803) (lf 8560118010396182773810) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 16644333688) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 8265069185507607035956) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980353243) (lf 7231925392399170682888) (lf 16980353243) (lf 16980353243)) (node (lf 16980549853) (lf 1044950569250865232) (lf 16980549853) (lf 16980549853))) (node (node (lf 10805780617) (lf 1135030264486920288) (lf 10805780617) (lf 10805780617)) (node (lf 138001260044443) (lf 909804096918732812) (lf 138001260044443) (lf 138001260044443)) (node (lf 2007269) (lf 828739302619283468) (lf 2007269) (lf 2007269)) (lf 3375385))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 10805813401) (lf 9298086838244058185752) (lf 10805813401) (lf 10805813401)) (node (lf 15772278987) (lf 101161445752888) (lf 15772278987) (lf 15772278987)) (node (lf 2105585) (lf 6936804524210208047140) (lf 2105585) (lf 2105585))) (node (node (lf 9887580933094851559428) (lf 878297595049787416) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1974447) (lf 117659824472116) (lf 1974447) (lf 1974447)) (node (lf 16443285653) (lf 1099005860212703327) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710259515448) (lf 846777890384609336) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182836929063844724740) (lf 878300895061114926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 8855419053356566134862) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 846751502105542664) (lf 778331) (lf 778331)) (lf 2105567)) (node (node (lf 14698111115) (lf 9297861653864642740240) (lf 14698111115) (lf 14698111115)) (node (lf 68723570745373) (lf 1004406080929234964) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 9003056020057410568204) (lf 16040911047) (lf 16040911047)) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466531) (lf 102265050841116) (lf 1466531) (lf 1466531)) (node (lf 43435743043599) (lf 909834883244310596) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 909817290051633188) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 878297595318222876) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 131953878499386) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950551) (lf 6789068426640514777096) (lf 16711950551) (lf 16711950551)) (node (lf 17249018041) (lf 8560172059089269456956) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 1080971125033140276) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813337) (lf 122610311200831) (lf 31339772813337) (lf 31339772813337)) (node (lf 942181) (lf 7748542312855034740744) (lf 942181) (lf 942181)) (lf 17249050865)) (node (node (lf 85837127663780156267462668) (lf 1134986279256424464) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548449) (lf 1004400584444756004) (lf 1548449) (lf 1548449)) (node (lf 136355549880548) (lf 7231925398996240449556) (lf 136355549880548) (lf 136355549880548)) (lf 3309875))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 8043708243428550230044) (lf 127005875364007) (lf 127005875364007)) (node (lf 7584096337) (lf 1004418178912763974) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576181) (lf 7231970447087142141994) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035389081661512728584) (lf 12080930868) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64325255864357) (lf 138553498501216) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407790235) (lf 7453223270889304653832) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 909834882237677636) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 1008919579315667022) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116994424628740248) (lf 990866690986729480) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925283) (lf 6789140486433576091660) (lf 1925283) (lf 1925283)) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 6641530511643681980440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1876165) (lf 1004406082137194534) (lf 1876165) (lf 1876165)) (node (lf 16980517093) (lf 7748479269057321205780) (lf 16980517093) (lf 16980517093)) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 1826971) (lf 1008889885857513496) (lf 1826971) (lf 1826971)) (node (lf 5436383241) (lf 1004406082942500914) (lf 5436383241) (lf 5436383241)) (node (lf 1974385) (lf 6936741473815424745508) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 927848735286345744) (lf 5033517067) (lf 5033517067)) (node (lf 33538124849165) (lf 16107044908) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832787653) (lf 127558314950736) (lf 14832787653) (lf 14832787653)) (node (lf 16577880279) (lf 9002857882564526833714) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 107214061027372) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 8855446060660679245876) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103053766813) (lf 9002812823478508863496) (lf 139103053766813) (lf 139103053766813)) (lf 1056887)) (node (node (lf 3959660571) (lf 5756068777307456864272) (lf 3959660571) (lf 3959660571)) (node (lf 1126003273486385306) (lf 945832893937762316) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16443547813) (lf 846753701128798220) (lf 16443547813) (lf 16443547813)) (lf 3375389))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 10805780625) (lf 9298122867041077215256) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478159274122) (lf 1044957721445335096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 7231970443788607258660) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887652997286160605188) (lf 878304192119652376) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 6272523563778688778248) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130805) (lf 882806687403638840) (lf 16712130805) (lf 16712130805))) (node (node (lf 99516339626131) (lf 981891932828155950) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 8265123247394833252438) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 7305793433487435923464) (lf 1827035) (lf 1827035)) (lf 2023663)) (node (node (lf 15944730714125) (lf 100065222246416) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399665309) (lf 909808494965243924) (lf 103916399665309) (lf 103916399665309)) (node (lf 15503777959) (lf 6936714443421567451156) (lf 15503777959) (lf 15503777959)) (lf 3162407))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 123155772080156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405532684431) (lf 122608700489796) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867123) (lf 1098968476817162276) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 927848736091652124) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 131955220676686) (lf 31339638579221) (lf 31339638579221)) (node (lf 2039961) (lf 7453151213295266594824) (lf 2039961) (lf 2039961)) (node (lf 8389615707) (lf 8117477222917199183932) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282175639) (lf 981891933365026870) (lf 12282175639) (lf 12282175639)) (node (lf 1405154423445291032) (lf 1004392885984198664) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 106994141370981130044981282) (lf 990866690986868744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105593)) (node (node (lf 103914386186381) (lf 8855247882485865283600) (lf 103914386186381) (lf 103914386186381)) (node (lf 140750106329248) (lf 1004410480049553444) (lf 140750106329248) (lf 140750106329248)) (node (lf 7181262891) (lf 8560090972305744085012) (lf 7181262891) (lf 7181262891)) (lf 3178809))) (node (node (node (lf 1677795335) (lf 3359103) (lf 1677795335) (lf 1677795335)) (node (lf 1035923583015338118) (lf 9298122869240100470812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 1098987168514957382) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 9002857878166480322602) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88520417976457) (lf 12483584058) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524299797) (lf 819754091852234796) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029609626) (lf 8560027915313891016712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 1098986069003206724) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428900450345598984) (lf 981902379597906006) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665770) (lf 1098953083654496264) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8929278100447367282850) (lf 8560027917512914272268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 270359) (lf 9150287705672744402968) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 122606687223846) (lf 47834057990151) (lf 47834057990151)) (node (lf 138554573144292) (lf 882786896194338836) (lf 138554573144292) (lf 138554573144292)) (lf 3424585))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (node (lf 188431) (lf 100065759117336) (lf 188431) (lf 188431)) (node (lf 963883583311200390) (lf 1004403883382341674) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 7748524305053594992660) (lf 7449731119) (lf 7449731119))) (node (node (lf 684626317392527492) (lf 107212852977692) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 9150593952646429409308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 1004418179181199434) (lf 14698602707) (lf 14698602707)) (node (lf 139104664461493) (lf 8560181056392919564330) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 963870381587218476) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605853) (lf 7305676339897124077576) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498824769596) (lf 1044943972181082182) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12416393367) (lf 1008926174237950042) (lf 12416393367) (lf 12416393367)) (node (lf 138001394393267) (lf 765688908842614796) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564549) (lf 7231889365801174908940) (lf 7852564549) (lf 7852564549)) (lf 3457297))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 8043591147639215128600) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1044957721042681906) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323209296) (lf 6789203550022498926628) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476787339) (lf 1116999919636250640) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 123156980039726) (lf 11745452175) (lf 11745452175)) (node (lf 1810629) (lf 1044950569250971730) (lf 1810629) (lf 1810629)) (node (lf 9150697582724241866934) (lf 9002902918560800620594) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 113262784528428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 8265069188806141919290) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103322218653) (lf 828737103596027912) (lf 139103322218653) (lf 139103322218653)) (lf 974959)) (node (node (lf 10537361555) (lf 9297843639466133225488) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 1098955282677751820) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 8560172032700990390284) (lf 7047274567) (lf 7047274567)) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 303139) (lf 9150593950447406153752) (lf 303139) (lf 303139)) (node (lf 1810629) (lf 103360469008444) (lf 1810629) (lf 1810629)) (node (lf 16577896691) (lf 7305793448880598712356) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 1008913529116033048) (lf 10537246853) (lf 10537246853)) (node (lf 100617462112403) (lf 123157516910646) (lf 100617462112403) (lf 100617462112403)) (node (lf 16577650887) (lf 7748263089678137262088) (lf 16577650887) (lf 16577650887)) (node (lf 17249018101) (lf 945857082321141816) (lf 17249018101) (lf 17249018101))) (node (node (lf 12147957909) (lf 927840490224205876) (lf 12147957909) (lf 12147957909)) (node (lf 135801968418967) (lf 9150593986731289870426) (lf 135801968418967) (lf 135801968418967)) (node (lf 12986944728738600452128) (lf 9002893888271801679880) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 8658067577)) (node (node (lf 51129237020685) (lf 131951059927056) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022429913244) (lf 1004418175557320724) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 136905372803303) (lf 9002749779680795328532) (lf 136905372803303) (lf 136905372803303)) (lf 3326251))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 125355399856260) (lf 981870486713892892) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781650092016033906830) (lf 1044942872669577284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 6789203553321033809962) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892968591) (lf 1080971123422527516) (lf 13892968591) (lf 13892968591)) (node (lf 29140480991253) (lf 136353804124246) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278171) (lf 9002677715489687502856) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599003) (lf 1098981670956695612) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 963877535123947578) (lf 14429642887) (lf 14429642887)) (node (lf 101717107974297) (lf 882780300131205128) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876131) (lf 9002956938666584981512) (lf 1876131) (lf 1876131)) (lf 3219847)) (node (node (lf 103914386137229) (lf 8855364976076177129488) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 1004418176631062564) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 828743700665794580) (lf 16040943787) (lf 16040943787)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 1138821) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 119856968712216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436399685) (lf 1004411579963850794) (lf 5436399685) (lf 5436399685)) (node (lf 16175194287) (lf 990873288056635412) (lf 16175194287) (lf 16175194287))) (node (node (lf 83572548509830) (lf 878287698908119056) (lf 83572548509830) (lf 83572548509830)) (node (lf 1053944579064422562) (lf 12080021548) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698569875) (lf 1098989367538212938) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 9003056036550084984874) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 15033983072) (lf 5570207763) (lf 5570207763)) (node (lf 99517816152213) (lf 1135026961187029036) (lf 99517816152213) (lf 99517816152213)) (node (lf 1567320846287716380) (lf 8117333079141820743688) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249050869) (lf 990902974870585418) (lf 17249050869) (lf 17249050869))) (node (node (lf 101715094446217) (lf 1135026965952036954) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816351084699) (lf 882782499154460684) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 6789203536828359393292) (lf 16443580645) (lf 16443580645)) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3293533) (lf 1409359877) (lf 1409359877)) (node (lf 2214797329) (lf 9297969744653746339864) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 1004410481391730744) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194345) (lf 801730898994544676) (lf 16175194345) (lf 16175194345))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 100067638165556) (lf 131403384971407) (lf 131403384971407)) (node (lf 1613973) (lf 1044957723861254236) (lf 1613973) (lf 1613973)) (node (lf 70926621122617) (lf 9002956961756329164850) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 29139004497941) (lf 136350381572140) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 8265105228598277226574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353181) (lf 9002839845076273135624) (lf 16980353181) (lf 16980353181)) (lf 2105595)) (node (node (lf 12550627475) (lf 7600761199080276983824) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 1004400583371014164) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577798375) (lf 990868890010124300) (lf 16577798375) (lf 16577798375)) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 1351843) (lf 95667980976156) (lf 1351843) (lf 1351843)) (node (lf 44535523139655) (lf 1099000917242314812) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 891802891542118436) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 10940022812) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 113262180548666) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843415) (lf 6051198663690790535176) (lf 1843415) (lf 1843415)) (node (lf 16712114361) (lf 9003056044246666379320) (lf 16712114361) (lf 16712114361))) (node (node (lf 12147925125) (lf 1008905283517022260) (lf 12147925125) (lf 12147925125)) (node (lf 1107986675685179542) (lf 9298276029010826690656) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 17248821469) (lf 8560181037701221892104) (lf 17248821469) (lf 17248821469)) (lf 8658034785)) (node (node (lf 85837127537679366701088780) (lf 837748699420786704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548473) (lf 1098959680724262932) (lf 1548473) (lf 1548473)) (node (lf 131957033582820) (lf 765693305882492948) (lf 131957033582820) (lf 131957033582820)) (lf 3162419))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 8264952078723155656732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192783) (lf 1004413780866187334) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712114419) (lf 828755795293700138) (lf 16712114419) (lf 16712114419))) (node (node (lf 44531361882121) (lf 1597484) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286613) (lf 138553095848026) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 6936714436824497684488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 7748524331441874059332) (lf 16846250203) (lf 16846250203))) (node (node (lf 13745439023113) (lf 963883583041880142) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 74773166686216) (lf 12416622745) (lf 12416622745)) (node (lf 1892515) (lf 6051198665889813790732) (lf 1892515) (lf 1892515)) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 8855446040869469945872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 1099000915631702052) (lf 1728707) (lf 1728707)) (node (lf 16980517099) (lf 7305757411287486660628) (lf 16980517099) (lf 16980517099)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 1138823) (lf 1138823)) (node (lf 1826977) (lf 138548666662936) (lf 1826977) (lf 1826977)) (node (lf 5436399625) (lf 1044957720505810986) (lf 5436399625) (lf 5436399625)) (node (lf 16040911023) (lf 9003056024455457079316) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 107212047745040) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 14362001452) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728709) (lf 120952655151184) (lf 1728709) (lf 1728709)) (node (lf 16712130791) (lf 9002839868166017318962) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 8855364995867386429492) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853149) (lf 801715505831755784) (lf 14832853149) (lf 14832853149)) (node (lf 16980549821) (lf 1044956066809086032) (lf 16980549821) (lf 16980549821))) (node (node (lf 12416393353) (lf 1117024662070427760) (lf 12416393353) (lf 12416393353)) (node (lf 846779546229620890) (lf 1004413776973873164) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876165) (lf 8560117989505461846028) (lf 1876165) (lf 1876165)) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 10805813393) (lf 8043744270026546003992) (lf 10805813393) (lf 10805813393)) (node (lf 13893197963) (lf 122607895183416) (lf 13893197963) (lf 13893197963)) (node (lf 17248952553) (lf 828752496758816804) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887652990688889487364) (lf 810737553325326360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174669969) (lf 119858847760436) (lf 16174669969) (lf 16174669969)) (node (lf 1098999269451923604) (lf 1099005867393450088) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872496543863466164280) (lf 8560136028093227171896) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182836931262867980292) (lf 878301994572759086) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855638) (lf 9298140911126400680014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 7748479262460251439112) (lf 778327) (lf 778327)) (lf 2056439)) (node (node (lf 14698373275) (lf 9664036880) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 882786897200971796) (lf 12685107381) (lf 12685107381)) (node (lf 16040911015) (lf 6272631656766815633428) (lf 16040911015) (lf 16040911015)) (lf 3260709))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 113260167282716) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929432590) (lf 1004413780731969604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 945846087204864036) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 878300893853155356) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 136351925076026) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 6936642379230459625480) (lf 16711868569) (lf 16711868569)) (node (lf 16712016057) (lf 891816085681651772) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838921751) (lf 1135014320561684532) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 127558314950719) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 8117477194329896861704) (lf 876647) (lf 876647)) (lf 17249050849)) (node (node (lf 85837127663781805736230924) (lf 7600869285471334072336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 1004403882979688484) (lf 2105533) (lf 2105533)) (node (lf 1925227) (lf 7305712375291212873748) (lf 1925227) (lf 1925227)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 127005338427527) (lf 8265069172313467502620) (lf 127005338427527) (lf 127005338427527)) (node (lf 6510223377) (lf 1004423676470984774) (lf 6510223377) (lf 6510223377)) (node (lf 16443662517) (lf 846770193803214890) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389081661512712200) (lf 13087703092) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64325255864341) (lf 136355548954736) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 738665111048454152) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 945863679390908484) (lf 2072701) (lf 2072701))) (node (node (lf 10330320810210796666888) (lf 1080977173353726030) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1531963) (lf 1004423672310235144) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 7231862344203410636812) (lf 1990851) (lf 1990851)) (lf 3260681)) (node (node (lf 8117414155484147122316) (lf 7895909108658213191704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613957) (lf 1004410480183771174) (lf 1613957) (lf 1613957)) (node (lf 1974501) (lf 8117414150532183326740) (lf 1974501) (lf 1974501)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 1237135) (lf 1116976278525018136) (lf 1237135) (lf 1237135)) (node (lf 7046995977) (lf 1004410480989077554) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161132323209296) (lf 7231889378995314442276) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9597722763) (lf 963877532305375248) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 16643981356) (lf 1433647) (lf 1433647)) (node (lf 14832787605) (lf 134148203995216) (lf 14832787605) (lf 14832787605)) (node (lf 16577880247) (lf 882803388868755506) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 98966985670700) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 9298167918430513791028) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843421) (lf 6936804508817045258248) (lf 1843421) (lf 1843421)) (lf 1056879)) (node (node (lf 6107144219) (lf 83572547584016) (lf 6107144219) (lf 6107144219)) (node (lf 1126002723126591642) (lf 1004418175020449804) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369543845) (lf 8117414146134136815628) (lf 15369543845) (lf 15369543845)) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 1319065) (lf 8265123213309972791320) (lf 1319065) (lf 1319065)) (node (lf 1663173) (lf 1099000916973879352) (lf 1663173) (lf 1663173)) (node (lf 7986896979) (lf 846766895268331556) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940491) (lf 927848735823216664) (lf 9731940491) (lf 9731940491)) (node (lf 32439284441139) (lf 138550545711156) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248672278) (lf 6936606350433440595976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775554745) (lf 8560172056890246201400) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537312403) (lf 1008913530592428078) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669491) (lf 9298140915524447191126) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 882780299124572168) (lf 1827031) (lf 1827031)) (lf 2023647)) (node (node (lf 33537051025429) (lf 102264245534736) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021021) (lf 1004413777510744084) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266164902) (lf 7231862348601457147924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3309941) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927598900822020) (lf 131951865233436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071978770998051014) (lf 945863680263340100) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867061) (lf 9003056033251550101540) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 136353267253326) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711950489) (lf 666607517010395144) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 8560199080687033729084) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429659287) (lf 1008913531129298998) (lf 14429659287) (lf 14429659287)) (node (lf 1405189058262908980) (lf 1004393985495842824) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1892581) (lf 1044909887320621064) (lf 1892581) (lf 1892581)) (lf 17248952545)) (node (node (lf 121508719730843) (lf 9297969740255699828752) (lf 121508719730843) (lf 121508719730843)) (node (lf 1597507) (lf 1004411579561197604) (lf 1597507) (lf 1597507)) (node (lf 1958123) (lf 9002812830075578630164) (lf 1958123) (lf 1958123)) (lf 3211577))) (node (node (node (lf 1677860873) (lf 3383707) (lf 1677860873) (lf 1677860873)) (node (lf 1035927981061849222) (lf 8265123215508996046876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668972421186) (lf 1099000917913403462) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114405) (lf 7305793452179133595690) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940489) (lf 13087752250) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 927840484519739436) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956382669815962) (lf 9002749773083725561864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 8560280149878373056580) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84122774184073) (lf 1008923975214694486) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 1099000913752653832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 6272640659568023879692) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 270351) (lf 9297861658262689251352) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 1004418176765280294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 7748515297854340235284) (lf 1957999) (lf 1957999)) (lf 3490121))))) (node (node (node (node (node (lf 155659) (lf 3440975) (lf 155659) (lf 155659)) (node (lf 778263) (lf 102264782405656) (lf 778263) (lf 778263)) (node (lf 1035941177349128326) (lf 1004406082405629994) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 9002902902068126203924) (lf 16175194347) (lf 16175194347))) (node (node (lf 684626317392527492) (lf 107214463729699) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884532266470469812234) (lf 9298239962830412316700) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16309215443) (lf 990902975072010314) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 990885382684540970) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 14631067738) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 1008908577555300396) (lf 103915996995749) (lf 103915996995749)) (node (lf 68725987057693) (lf 7453250292487068925960) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599029) (lf 1098987168514834502) (lf 16980599029) (lf 16980599029))) (node (node (lf 88520954912905) (lf 1008926176385433690) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399583387) (lf 1004400582834143244) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564517) (lf 765688907835981836) (lf 7852564517) (lf 7852564517)) (lf 3522833))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 8264952076524132401176) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 1099000916571226162) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657395039200673872) (lf 6936777502612443775012) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 11476885643) (lf 1135014318145765392) (lf 11476885643) (lf 11476885643)) (node (lf 16040452267) (lf 131953073193006) (lf 16040452267) (lf 16040452267)) (node (lf 2007261) (lf 1044957723190165586) (lf 2007261) (lf 2007261)) (node (lf 2039929) (lf 9002920932959310135346) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 117660831105068) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 8265105217603160948794) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2072797) (lf 7748461248061741924360) (lf 2072797) (lf 2072797)) (lf 974943)) (node (node (lf 10537361547) (lf 85771570872336) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 1099000914021089292) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 891789697402585100) (lf 7047274535) (lf 7047274535)) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 9298167903037351002136) (lf 319523) (lf 319523)) (node (lf 1613965) (lf 1004418178241675324) (lf 1613965) (lf 1613965)) (node (lf 16846332147) (lf 882795692287361060) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 1080971123154092056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133602945179827) (lf 131953610063926) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430036119) (lf 8117197971152999383048) (lf 14430036119) (lf 14430036119)) (node (lf 141303956283577) (lf 990893079265935416) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99516339626117) (lf 927848737702264884) (lf 99516339626117) (lf 99516339626117)) (node (lf 828762948696850582) (lf 9298239996915272777818) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12987084341976450695200) (lf 891787498379329544) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067569)) (node (node (lf 51131384569877) (lf 136349106503696) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 1004423673115541524) (lf 516155) (lf 516155)) (node (lf 136905372803301) (lf 747678907372978196) (lf 136905372803301) (lf 136905372803301)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682161262724) (lf 1008892084880769052) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6510223439) (lf 1044957722250641476) (lf 6510223439) (lf 6510223439)) (node (lf 13724936101522781798452) (lf 6936777505910978658346) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7600842263877932630150) (lf 1116999920441557020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 123159932829786) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694859) (lf 6272631650169745866760) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 8117513251714218213436) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 981891933633462330) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297269) (lf 1004410478170505224) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 8560280116893024223240) (lf 1925351) (lf 1925351)) (lf 3227907)) (node (node (lf 121506572181645) (lf 8265105194513416765456) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 1004423674189283364) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 8560117993903508357140) (lf 16846250187) (lf 16846250187)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1204357) (lf 1204357)) (node (lf 1319067) (lf 123155503644696) (lf 1319067) (lf 1319067)) (node (lf 7047012421) (lf 93464864358442) (lf 7047012421) (lf 7047012421)) (node (lf 16040943823) (lf 1044916484390387732) (lf 16040943823) (lf 16040943823))) (node (node (lf 83572548509828) (lf 10939924496) (lf 83572548509828) (lf 83572548509828)) (node (lf 1053937981793255562) (lf 12214255660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605092909203) (lf 1099000918181838922) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 6936804531906789441586) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 16107462768) (lf 5570256915) (lf 5570256915)) (node (lf 134702322573477) (lf 1135030259721961516) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101305051) (lf 8560054936911655288840) (lf 15101305051) (lf 15101305051)) (node (lf 17249050845) (lf 1044946171204337738) (lf 17249050845) (lf 17249050845))) (node (node (lf 10268876937) (lf 1080987068958376032) (lf 10268876937) (lf 10268876937)) (node (lf 138001260109995) (lf 1004410478438940684) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 801717704855011340) (lf 15638241477) (lf 15638241477)) (lf 3293461))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 6509830169) (lf 7896134288639582126104) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 1004411580903374904) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952553) (lf 8560090981101837107236) (lf 17248952553) (lf 17248952553))) (node (node (lf 1155085) (lf 89620398571544) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 102266661453876) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2007189) (lf 1098999263142862940) (lf 2007189) (lf 2007189)) (node (lf 66528306077753) (lf 9003001997752602951730) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182728842672787832836) (lf 136352529055788) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857885867424645268) (lf 8855401038958056620110) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826911) (lf 7231970428395444469768) (lf 1826911) (lf 1826911)) (lf 2105591)) (node (node (lf 14698111123) (lf 8043483056850111528976) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 1004403881905946644) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257863) (lf 1044912086343876620) (lf 15638257863) (lf 15638257863)) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 98966515908636) (lf 1368227) (lf 1368227)) (node (lf 61028331806791) (lf 891820484734795844) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880243) (lf 8560181053094384680996) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 13087506460) (lf 5301723147) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 119859250413626) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2040023) (lf 6272559592575707807752) (lf 2040023) (lf 2040023)) (node (lf 17249018089) (lf 7305793462074738245692) (lf 17249018089) (lf 17249018089))) (node (node (lf 6641530511650192507012) (lf 1008913530995081268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107986125593821334) (lf 122606687084582) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1153045214564941984) (lf 9002902895471056437256) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8657969249)) (node (node (lf 85837127663781805736280084) (lf 927820693310373904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685090977) (lf 1099000914557960212) (lf 12685090977) (lf 12685090977)) (node (lf 136355080093924) (lf 6789203541226405904404) (lf 136355080093924) (lf 136355080093924)) (lf 3195187))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 8855247889082935050268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750412305) (lf 108858027147334) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641320629) (lf 8560118005998136262698) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035389073414974177288) (lf 11678277678) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524332597) (lf 131956428636256) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439131) (lf 7231862342004387381256) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 8560181070686570725444) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301653) (lf 981897981551394894) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622837) (lf 122604673957896) (lf 16711622837) (lf 16711622837)) (node (lf 1990891) (lf 6789068428839538032652) (lf 1990891) (lf 1990891)) (lf 3482023)) (node (node (lf 8117288054694580748428) (lf 9298167898639304491024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1004400584578973734) (lf 1613893) (lf 1613893)) (node (lf 1974507) (lf 7453331363877431509012) (lf 1974507) (lf 1974507)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 1269911) (lf 810731499300421656) (lf 1269911) (lf 1269911)) (node (lf 7047012361) (lf 1099000916034355242) (lf 7047012361) (lf 7047012361)) (node (lf 16040714415) (lf 747687703466000420) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885804043) (lf 878300893047848976) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 14630469676) (lf 24741897609229) (lf 24741897609229)) (node (lf 2007251) (lf 122610311200848) (lf 2007251) (lf 2007251)) (node (lf 16712130775) (lf 846774591849726002) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 9298086853637220974644) (lf 134702859493557) (lf 134702859493557)) (node (lf 16980353243) (lf 7748434226463977652232) (lf 16980353243) (lf 16980353243)) (node (lf 16980353213) (lf 1098999263142838352) (lf 16980353213) (lf 16980353213))) (node (node (lf 6789122479188201341064) (lf 1135039060579942512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126003273486450858) (lf 76972189941772) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876133) (lf 9002839847275296391180) (lf 1876133) (lf 1876133)) (lf 3473689))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 1319069) (lf 8265105198911463276568) (lf 1319069) (lf 1319069)) (node (lf 15772377291) (lf 1004418177973239864) (lf 15772377291) (lf 15772377291)) (node (lf 1990771) (lf 8560118002699601379364) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997286160605194) (lf 878300893584719896) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1974417) (lf 123157382692916) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 9002857885863061717048) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182836931263069331460) (lf 878304193596047406) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93696104730989123407757334) (lf 8855446074954330406990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 8560136001704948105224) (lf 778319) (lf 778319)) (lf 2056431)) (node (node (lf 8043618171440365453450) (lf 95667175669776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 1004410478975811604) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 6567779561946705330196) (lf 16577781959) (lf 16577781959)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3539313) (lf 1006706695) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 117658213859356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 131405532717255) (lf 107757508788287) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 990882084149657636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 878301993364799516) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 138550948364346) (lf 33538930286643) (lf 33538930286643)) (node (lf 2040033) (lf 7231790284410349322248) (lf 2040033) (lf 2040033)) (node (lf 9445854497302812360888) (lf 8560181066288524214332) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893331) (lf 927848737836482614) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 1004379691844468744) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 9002920909869565952008) (lf 942183) (lf 942183)) (lf 2105597)) (node (node (lf 86322065875085) (lf 8043591143241168617488) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515681) (lf 1004406082002976804) (lf 1515681) (lf 1515681)) (node (lf 7449960523) (lf 801722102901522452) (lf 7449960523) (lf 7449960523)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 819750800901554310) (lf 8043744272225569259548) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583965201) (lf 1044943972181205062) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028069) (lf 8117414162626811232298) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956877) (lf 12215148598) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 138554572243056) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191345281055680184474) (lf 7748371176069194350600) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558109) (lf 990899676335702084) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10330428900450345598996) (lf 1135020368882270286) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 1044909887320743944) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990819) (lf 738667310071709708) (lf 1990819) (lf 1990819)) (lf 3293449)) (node (node (lf 8117414157133615890572) (lf 8043483061248158040088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 1004411579695415334) (lf 1630279) (lf 1630279)) (node (lf 2072817) (lf 8560136008302017871892) (lf 2072817) (lf 2072817)) (lf 3342661)))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 1826967) (lf 1134990677302935576) (lf 1826967) (lf 1826967)) (node (lf 7047094281) (lf 1004411580500721714) (lf 7047094281) (lf 7047094281)) (node (lf 1657395039200723048) (lf 765702101975515172) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10403029131) (lf 981891930814890000) (lf 10403029131) (lf 10403029131)) (node (lf 61026049777679) (lf 16912449580) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443400389) (lf 134155384815696) (lf 16443400389) (lf 16443400389)) (node (lf 16577781975) (lf 8560172053591711318066) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 107214463729708) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 9298239976024551850036) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 7231952413996934955016) (lf 16980386013) (lf 16980386013)) (lf 1056863)) (node (node (lf 3959644171) (lf 7895891089861657165840) (lf 3959644171) (lf 3959644171)) (node (lf 1548349) (lf 1004423672578670604) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 8560136003903971360780) (lf 1892455) (lf 1892455)) (lf 3473693))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 1319057) (lf 9150566928849641881624) (lf 1319057) (lf 1319057)) (node (lf 13624713357) (lf 1004410481660166204) (lf 13624713357) (lf 13624713357)) (node (lf 8255332435) (lf 8117414159328276348964) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537246859) (lf 963859940656201752) (lf 10537246859) (lf 10537246859)) (node (lf 92487031301390908245950482) (lf 102266795671606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248573974) (lf 7231754255613330292744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 891813886658396216) (lf 16712130793) (lf 16712130793))) (node (node (lf 12147925139) (lf 1116999921649516590) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 8855446079352376918102) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 7748515291257270468616) (lf 1827023) (lf 1827023)) (lf 1958111)) (node (node (lf 51129237069845) (lf 113259361976336) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058205) (lf 81370236452884) (lf 12685058205) (lf 12685058205)) (node (lf 1908841) (lf 7305649324896429572116) (lf 1908841) (lf 1908841)) (lf 3309863))) (node (node (node (lf 4764852231) (lf 3342709) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 136349911810076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 999912930287337614) (lf 1004418178778546244) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 882796791798988838) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706443) (lf 981870486713819164) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834789) (lf 138552290541646) (lf 33538661834789) (lf 33538661834789)) (node (lf 136354475983000) (lf 7748299118475156291592) (lf 136354475983000) (lf 136354475983000)) (node (lf 8255135803) (lf 945859281344397372) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 12282159251) (lf 12282159251)) (node (lf 11511308765289750364184) (lf 1004400582565707784) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1925349) (lf 1098953083654373384) (lf 1925349) (lf 1925349)) (lf 2105585)) (node (node (lf 88521223348365) (lf 7896134284241535614992) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 1004413778584485924) (lf 565315) (lf 565315)) (node (lf 2056427) (lf 6936804515414115024916) (lf 2056427) (lf 2056427)) (lf 3277113))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 8855419025868775440412) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 111057050402890) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641205941) (lf 882798990822244394) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10805715085) (lf 13825761358) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447603) (lf 1008905279020367916) (lf 103916265447603) (lf 103916265447603)) (node (lf 1810525) (lf 7748380183268449107976) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619388) (lf 9003056050843736145988) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 101715094462613) (lf 1008923977362178134) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550600218) (lf 1004384090159480844) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 747674509326467084) (lf 7852597349) (lf 7852597349)) (lf 3326221)) (node (node (lf 778273) (lf 10200907800) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 1004423674323501094) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 8560172037099036901396) (lf 7584211023) (lf 7584211023)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p30070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dea3eec86f0fb9156e436855a8ec721b43b1480b90da202a395c87f0e55210e441872a90832204395483f90f61caa2adc83f0ab51eb6421855a8f5721042ad420d8f5608323d4c7a904191e9e3d6820c8f471e9c106476d8f460832004c76d00111dae3b580088ecf1d9c00447638ec600221bec3c706f90dfe1e3837e89d714cc27544bd8a6a12f225fc535097d115629b845488530f8c214442d87c610b2213c3e3084d120e1f284828a8f14c42a345438a62150a2a2c5310a89405612890149ea314ec7a84fdb849e3f6a7e4c36d1f91098612682609f3b08c47ce4fbd8bb63ef27d4c0e11f513e2632a8f889ec70f7c7b14f77878e3dda7a7c24d1e9d3cae28d8f2a9e77013479d4263849a098a232c53f08c90a2e128828a851f0944147428d84a20a3227ac53b09e910ee1f5843a9e43094c790445f8a7e117a22ec53f08b9118e29f846284fb093c13e4279849e09e2148c25105210b2e12982ca859f094c167449187da124213bc24f04ed10261f48408899714f426542d384a60b4a166c25305990b4612982d085270944149440b87d2102a203c3e9080d100e1f48402880b0fa420250218c163c9227ec53b09f913e629d84f889ef14ec27b44fb8a7613ea2a7c5390a9d40461f490109fcb165c7bc4fc384a23f0a2bcc5791fc93e3e2cd8f8e9f7709347dd41f784a607da80fc177203b20d43cac8670f2909ee2dd827a8f4b1e94106501b8ad21a223e6c7cd10da2164332481d8fb220ec40e47d790ce1f5a80bd0170cc940660d481ec84cf09dc13c800b0aba099a80bc7f510b9405615280a5051d404e3c7885ca02301d42dd840aa01f094c37386e105a5403607080dd004d402e2b5801b1efd40260ad834aa00f1b9428d8718a00b09340218fdb0aba0992801c24d0b623cdc005827ca00306cc06a82229fff162c2e74ffd845620f40e787a18fda1e827fdc23b032d3fe637383968a9714c42a54ff78b62173a303c6090c0e15ea7fac15b068d3fce3588ff1906a219643388649fdf34dc66481c319c53fb62d885ca9fd701a402080849fd30a8c1464faf8b3a3eba7f3c047011d3f962b5801b04f93f8e1078217032d1f163f587c49fc3085410f81969fbf004c00d80849fbb3f647edc06904f93f662dc85b50e810afe12582be9faf08cc0cb4fd58dce0e627b9c7531ee53f4e3ab83da9fa3165c1324777905e1dda7e7c041031e022a7e6c34d02b6058c0454fcb849e16c413c4fc9847a0f041ed4fc78dce0e6a7e2c1a903e53f0e2f580ab05213efe3a2865d0e0109a6126859b061e09a23bcc7791f7d3f0630a86110af53efe1248093050d1de63e087789f7b092404d82869f6f09347db47f5905e1fd27ddc59d00a2099a7dccf5702651e3e417878e84c301241304fb7809209a27dac5930e2a1a227d9c3df038a3d8c7b78fb18fee1e463f587909f5f01441324fad8ace15a43794f278b763c9a7d5c21d055d3ea639b8275055d3e9e3b0824307b53e963b0854e9f4718043b74fa18c020f2c06582a0909b21cc43a884c9f3f18043114f9d8a621d3c23c85489f1f09341918f8e9f371f043d74f999f261e227cbcf810ea21d02368c3e90a7e14f420546c18d821b443a04f9581360a127c9c86d0f993e4612683191f1f01341334f8d84763e2e06d81029f13048c248433587920cd27c3c3e900de0394205427b849e01d4155827a8f8f21f43e34f858a6215240e68f8390661e7643a879c9f031b8c370857a9eff093c13d4f27849e3c9a7bec58d0d96172a230c53f01ca118241cc83b10713dee2c88f79809209927bbc6df03460df27bac6ef1ee7181c3a04f718cf21c620fbc65502460b3a0fac1f5041e07da7b7c2e9021604d27b6c58304b93dae3d8877390de1dca7b4c6e70e810fc61ef83f09ecf05ac0994f6583c603ec063425b8d46059c1a54187806e092414b858904b505f60c3817d04453d8e2c2803b07e118be31786290e813d8608681349ebf161c17e825e9ebb08ac10685470f4621f44184f5b87ca18e408684829eb304d47abc7b50f1b21243c64f5582a61a340bd86b71ea71e6441d886a9ea31b9427c4f4f8b22098a047c0a1018d0236047800b01193d3635f86cf0e813d2e05082a3051d3d260a7801d022603fc0634113822a044c11144618c2e11827a3c53f0c2e119278fc25306223c7a7a2c15b06ca065a7a1c53f08c13d06395862510f621f44254f3f90b21ffe43687fe9e7b166c79a4845806200ac6d147c190da1f020aec15d044520463ed835e8ed31da440847658eca21123fcc7650ff13cee126831904c13ce64008861101d3cde2c882648f7b21bc3de47d1849a0982132c24d04c91eee43687ba8f871f4443087c29e6b09341344f3381ea3cc641b878590a61e120b2c16102ca009a797c16302be009a796c15902ae009a795c6e5035613e2794c0cb01e53c9e03a827c9e4b14ec21884608413082410186dd06fe1c0c791c7e310fa21c23b7c8370ede21443114f218606045c1674f1f822e192c1674f1d8422085c0f94f1b8e661cc41f483eb08c93a3e122825a85af0b5c7478f1d1c860b6474d42d79e360bbc16b82eb1c613c7616e82f31c4d3a3e7478f1b9e360b8c17c8e249e3738e416f8e949d1f38cc74782e71d6d35b678d8f1d005600bc6b64f1d9e36333401a8cb69e3700b401980391971) (ReplayFast.packedGroup 6 0x115438e91369ed73dac12e5145836a1bc427c47018e921c028a1c0d501ae009a8a0c1a7034a44fe0418081004d44f60cd913b8dba0df2437c24310dd44e63a485010a914336118846f219944de11884750a950cde3488155066d44d61d98281214d44ce28381d0a263054c34684bca25f0aec32c832ca1030eac84042c59e5e009c162834a9f3f125c2654f839f06151a586c22b0a0e3e7a534c35702a21a3c19b4a6594ca2c342818a6894cb14042838a64a25b170457c512b82ce132a4fec50113f944a636d8f9ea24f08bc0bd51258d1a1aca582c15102a62c1208ec121023a088a84bc22f212d2ca636e86db1651448e1b68196a24306a4111511f83520e6a862c07d218929265248501147d43f6294909521fa009a86cc28f0c1e436288ec61701ca118a835c1a701be41aa88dc0a10ba7178c14745d18ba215742e95119819a08a42379117a1523cc407851158e9e08c4865511382aa1a4410687d90669444609c8143004d1ea63d480f0a21f08c4823d04701e5443601f80c6a06740cc0e55101a20206bc165510b8b261a22884c05904dd441e03e817aa20307dc88082cca20b17a41485103825a089c0e751018ca613e287fc809106d43f60d2813d03dd43ee15e8f76a05b045c16547c990b61f22380c547205a1c0287cc49109693e7e3a48f9e9edf0fb41f584f682af14a410b815902ae41b484a8f6ea1ef10e40d984faa1eb005c0a750ef886243ba879c2290162215a84ed09d100d43c60d78222a1df1cb439890ed89f643ae10c8f42a1d31e840e850e78a22418a840c19b0dba42040e850e58f2a1e8a821c4792085438e02380c6a1c3086427d50df80d63f3a86ec0411fba009a86dcfdd010943662f58f42a0cb090c3b09064a0971d5482550d78b36098a86ac0c90ed9434e120886ea1a336b4770829b1cad433e12190649043208441942398472148c2a750cd819a03c2865c5ff019a215a864c8171062152a852c19b2149431e0d281a7004d42961d590a4a18b05440bd50c3835607ca3d4c7850f5143060d2813d03e1401e80384a303e142fe26c808ca17b1a6c3a050bb8c9e1d0285cc605054142de11b8fc4a16b013479a50b38eca1ec2858c763215f1ebc12f50ad8196180442b50ab819603c2854c5070e921522853c19b214b1b741bf454f8eba153a851c5e30519057629e815ca1430a041bf509f9082427640c84be8a4b1d54292509b80fa03ca837c1ab20dd4266118807d212f152c80e817aa12b03140a481eea12302c4848504d8eaa4132849c7b90fed412603e9048a123032c14080f11f421f1e3e38780a11f08740cb508d9e5e0d32845c0d308a9422637884fca0bb08ac23c80b11f3a417441b82030f0a03c2843c3f9210b1a440aa84bea1071e743d250818e061e863d088788f3f07443cf80f0a0ff056c1a6507d80d23dfa83dc75d209941e62d88f7ea0ef06540465075835613ea839c5bb081141c610c8102a0df10c427d505d84564172836c233028207ba835c435015941a62188460a08b411431150438e8e410c7ce50418dba21f4300828110961f1c3f190410541082636e8703041221c43e382a0a0cf0904832c51d0a9d418e2188fa5836a1bc427d48778db63e92313c8771072151a310c6270e3a1882830c22b0a91410e419883710b6214438187230c4514962929042a0bf010c79a505d9f3a3e0e7c181d0a0b71e140795059a08a189282bc58d0b9d41564288624a0a7066c0e850518bfe0fe422a504f8482153a826c2412097147c2a7502580864092824c0f5208f1e1441b854aa08b40e42a550438472153a7cfcf9f0a914106101837ea07f3f74044503d8dba1c0a81dc549207320e442a50378b623f6a81ac5af0b9d1e1e3c38624a06703d43cfc7850f3d40c63b487f2a05f1b6c275484d909a1c0a816c85b106540ae79880f2a053030c0f747c58db61c0a3d6c7c50f59409e02690258b223cd2811c59704c5400641f88309fd302940558f429fbb019403382229f671d247d2c5471f3f20cc42d87029f2b162c2e54f3388f23ccc7ce4f85841a210a42bc0f10c461e1e3c388569ee7182c2314f71802a02127b7c0bf004d3db606680f29ecb010c3e84f5f8e923d7628385469e97048c32a82d09e93011c7a448838a623d72440c24f1fb921fe1158f8490fb1d1c7cf487b8a76400243ac6e31ee521ce1278fe890df14e47d2486d80763eca433c5db1f29218601c8f5e90a709147b6483b807e3d92417c03b1edd1ff63a88f708fdb09447a54257848a095a150c3cb05410a1e1248286850b0924142442f87c610ba2a4c5310a910cde1e4833684df091c137426d848e09b2215c3e308550dee1e3837a84bb091412e4259848a096212fc24504bd0b0612582c089030f9424043fd87c20ff223ec3e508f911fe1f2847e89db14cc27647a78fda1e9a3f4c7ed0fd11e1e3f68786841b20ec10647eb90761ff23ccc83b0f3100263f580088f731fac3dc477f8fd61dfa3b5c82f0ed520b6417882c8efb20bc3be4813905e204a428c85310a1202642988089033219c40c47fb90ce1fea42dc87510e5208643a88208fcb21d43f2483f90fa20fa3b6c87d0ed9207e43e881e902f21f440b480590fa20123f1c87d0fc51f5643e87d49093212442d482b909220aa3efc8490fbd20a6430882890032184400477b90c2)) (q (ReplayFast.packedGroup 6 0x27d251bccad0a7214ec13489f9042a086c51b81ef147312bc50d4a37995a14e429d826913f2277c50d8317146e2fa42c98a2b03ca2f2c1728c250c961b343444a37842a086c8f3826103dd28d62cd8fb69437277c1e68a34943314e450c85011435286629d8a18946b32b41348a37145628d45e58cb513be312c17c8f3b17d128de51a8bcb195a14e429d8269029627e251accad0a7214ec13489f9042a086c09381f1077e085465685390a7609a44fc821b024e07bc65a8a2b05fa0ba45f48c251f6e28a42ce84b4945714e429d916c945314f429d91ec944b14f429d853f080610142b38015087509a64ef83cd04d1288e01e89e793ce0fc2510c4ad18cd09a613487390e6612bc38c42ff869e0dca134c2ff0e721ccc38c89f5189632b429e8215043614ec29f8bcb03e2071c17b82e113ee22a45f48c251f12329c2f884e304d2322c006843a85ff277c39c873305fe287e343871885ff0b5437a82ff0e2a0c541898c25196a2f2c5f4810b0c76161c01c813313e7404c33349df8e721ccc4ef8a1f0e320f044ef87390e66287c38c873d0dae32d461d8cad16aa14e45108a2b0d52289c3a689f294430bd459e8bca93e714bc29d853f144a288c28189f3077a17dc5108a290dbe17fc2368f40943f1ccc39e89df0dae32d465685390a76287c51a8a49142a140432e8a24946b291c513865d1489287e65685390a76287c4fc4a2d877e07c24efccad0a7214ec4ef89f5145a1a1c4fcc9f9146a28f42838a40946b140c2828a46945b277c4fa8a1f842a086c1df814b03e127d66568539042a086c29d8a27144a14042818a2d13e612bc38a81f093bf30ec65685390a760b544ef89f5146a2fa417582f105b2312c5e58c2503ca192c08b8ba305a20e0460a8297143628642808a1e946b32b44ef89f505aa30ec2cd8b4105aa3cf24fac2d50a7214ec4fc89f517d2166c7db8ba3038a42d45e549f5946a30ea4efcc3b195a277c4fa8be9146b0bc42578bca93eb0b542cd8fb717463cf45e581c513e1277e16a8c3b042a086c1e18c4b03e60bac1308be8933f1ccc29c853d042a14ec4cf89df146a28dc51c8cad0a0614044fa8a3b07860f6a5a0c21504362f2c0f78fb723ed28e64ef899f0e6614e429e873d094e28be36b84de93bf28bc2228c671472326c4ef8c9b044214f410a853f02060204202840d18f129ee06990b894731124517c5390a7a14ec6568a7b167628e453c8505145e2d028fbc2f117d128e610d8a3894f7086c53d8a39a0da030c51c4a7b995a29ec517c5f7145d47d68f684b4a3e7010c1344a7b967e14f429d8a7a967b0bcc8f38be894f72cf42818a7aa3e300f401d8be91e762f2a59fc53d0a7614042838a76965f3ec4097499f933e28e664d89df8a7214fc29e89de933f267c1108215193628e40ca8102947303f42238b790836319a312c74f08f23e7481c8624945f326c29c853d0a7e28bc5968469167d28be64d853d0a7e11cc2338b2e933f14e429e853f145e28dc4cf8a3908da326a4cfc53d0a7228dc29f8a2f193611bc15b899e8233046424851e3a3c62e8a8f7c53d0a760414086810b173a2e1c32a8490a3db0fb47c451eb8b2e0c4c13151e980863f425c8c2fd04b92e0e5c890111705479e2cb90b4a3cb165c18f90b4a3c714f429f841d081e2d5c5c891e180d610128efc5fb0bc2112a382c7490e0941ce37881b50735190632086dd058127f603a907293f327dc4fe89f89ed31d4c7b451dd821618ec17481331f320b02838c20f20e1476e1ba829099d3018c136442d812a10b2668ccd105ce0ba46664cd199a20bf467451d98ab2120a8e7c5e3239d475e2d78406a38f0a6c8e351d58e6e13d28e9d1b710261f4a8e8c2f90536097a8e7c3810521473617d81c31ec1472e37284f4a3930a8c2e951c785ee070c7ac825ea38b0ce413e51c38f2204ca8e0c6a3225546fe01e825ea37b40c41f851bb8b0e18ec12e82bf1f261eba8dcc0fd010d46de08886430905464e8c98842812f001c160405d848e025c02e8008a36b138c24151b3821600ec0998f99057d46c62ab82bea35f01640b9807ea35b1abc332442d89c610b28bec37722f946ae0868132a3531b242e451a789be18e43538664a34b0bcc12e47ad8bb61eb47de51a3822e0b4a8d0cf5302ed467e3578abaa33b15bc34450b3a166170a8cdc093016946662ed842aa32f043431c8480a32b161c173825ca32714dc069820ca2ef042c1729176a3231dac3db518f80720bc40b99176a31b02543db918b8efa02e28c4c4c1230f01ac20451858136176c2164fb99f72097a8c1c7b5109219828c0c1230caa0b4a8bfc2570f671ecc05a517d8002000c14387c3058145ee09990130cc945e604980b89e7b013479e47b38ef61eca8bbc1331eae214a8bac03922e704cc8b8cf5704b945be26085af081145b6513916b944a14045165169a2c609728b3c8490cc9459612f91638cca458642487b4a2bf0b34165856122bb003c79a515b8c76199240ec81d097d45667989136a2af010c79e5155878e1b7441f49e7a1263a3a247c569080e123a4efc9e708ea119c4ef49e793ce11ac596448f891e132a85dc6532175454e6f28ecb05fa38d28a8c03904ad453e3ae904ea29b19c43418fc0a2971a3435851498d1a054c25f5147818608d40f94809819a206c40b88091062) (ReplayFast.packedGroup 6 0x1742c18c4b18cf1df43db8e8e989700d405a8c3b8a7214fc23584751611309608b814e982b0c745ee4a778b4e01641364a25944a12a453b4be98bc60a425e8c33317e92f2e02e8b7917b62e8e0268fd096f31074207841918e20c745b74b558b4e16945a0cbd120222f7253bca2500ba29dc252840f176d2cf60ca84de94ef289453b8445176d29de53b805c965f1e744198546944b28945244a7797720c7420e8b5894e714f429f85a70b4a2eac8088bb8949301745e0841317720c7420f8b58948f11bc066910e948314f429f85a70b4a28ee5fa901118a128e6034808a946f14f429f8c03202231f208cc53d0a760462519c11705a128962568a1b815e112a4facb75063a31d24d6c53d0a7e169c2d2899f97fe404463a48df8bc617ea420c74f208920962c1803504bd208e27191b68fd3166c1908f348623192c08b831105a11dfe2c491be81a3178421d405d8efe319c02e80d102d614e429e84af1796137c3668c3b02e62de4411806b0fd1208e29e877f18ce14fc20287e998f2103464d46b18d622194420477f89560172075c63913e63d8202ec05d18ce111c02e8c6701d60c7463c8ba30a7a085410d853b0a7e129424a84ad195a329c5e581ef038a10f464584e314e60fe453b44538a7614fc22684e314e503ae02e8c6716f212946568ba3044214e410a821b0a7e12b45e581ef038a326c08180ed135a119c4d8405d80ba03ac8f88c3a81d703440b587330a7214f439e8351145d017665a858507e21fcc424805d0c7203ac2298a330cc91bde7f886b681d7114c07544eb80be1d8a229c6a701a211460b581bf8a7205e629e84de81d72f2c65a805d0c7203ac2c283f10fe621243fb877f0cbe05e429d853f09c6141464584bb0886178421d8c151746024422980b880bb03ac65a858507e21fcc42487ef1f261fdc0688b550a7a14bc29d8ca707da3e2461289f50c761e442c283df05d220bc08586670cca089c0ce864105820afc28284eb0756054441188250fae1fa43d38a6900ba429a075ccb50b0a0fc43f988490fee1e443f78f9307be03445aa853d0a7603ac65383ed1f123094125863b092632b424c8bcb05d220bc0858665044e06fc15f84510a0e199a228c5390a7a14bc29d853f16762cc40aa9131019e20643d140eb996a16141f887ef101618e4241810d179603ac2548cac82f332b42548bca821f054c1178749203e151a075c0d1196a16141f887f3109218e43f7880b08fa120c0868bcb021e0414003815310561fdc3dc877f02d62d5429788df00f201044cf82d508a2053c0bc81b90f26143428586f70df608bc84b8c4b0eda07945d180eb0165237e2c283f10fde202c31c8483021a2f2c3f988490fee1ee446f899f8cce1bec62591e504ba2fa246fcb790b0a0fc43f7880b0c72120c0868bcb020a034423e81530fe620ac22888df0dee0b545e580d102d614f429f899f0a1606e4208814f18f2002c202499f845e05dc3ca88350836152a46fc8490b0a05ac29c853d0cbe1b4635384de893b01ac368449b80b21d8a18ec53d0a7e4782068c49d01a212ac63340d1893a126c5d1831d1916125c25784a7194e2f2c656810d0076138c06883f10aa616242418be9102a09843c882d50265034624e8497194e0c7464584a7195a138c2578bcb0076043406884db0fde1fdc4058791090604cc097863705aa071c7da8c4a893b1274656849b08922e8a24ec4ff196a126c5d180d1088e319c2c2849d028a09845f4803d07e21fcc42488df08a2289246fc49b174603440a2814302820c7464585390a76237c6128a29194e18e4271866714d6141c58c48df8e72086c15d863b0cce1bd437d8c4b078a0e7405085d30562023a24ecc67196a14f429d8bcb096a00ec7b183ed1f121fdc612879102160ba4099449b8936127424b8ca6893b129c25584af195a0c7464584e301a202bc10d906d18ce00dc04a83e3133e14f429d853f1796071408688df14e604bc3c483f90ec631e402a84048937286c24d8cac88a30bcc1778450893712a465a853d0a762f2c0198a3707da3e2424d849d184a319c08589df1ec528de65a8bcb0066329c08684a518ce3d8c3fb8791026628ce16a82fd20462fa2510c10d05ea04ca50dca21143528960c88c3a944300cc01b8a211795286e65a8a1b095a289424c8ca6944b32d4633858507e21fbc40587ff063a322c04a80d1133e18e42718429090646dc0828c25028a064451283f918f1289610f853d0e7a14fc8088403069a15a41674a1b9796071450d8c671f5e2fa42c382fd22e204da50dc1c510da3d8c61287f714521e44653810d025d28661f89093237d27d624c8bca93bf470c3fb44bb8a7614fc05585eb087512e632582d088a70a6414b8451989647945f4431d887a326c633840d144a31e2134c4bb0972114c2288f8481a309a42548bcb094e32d42498ca7021a1294633803b1ec61fdc3c8813305fa2fa417a8c3b063a03441d891eb1895269600a80c6893b14f429d8f89093a30941748bca81a312a42528493094e2f2c6338ca7196a00ec7b1810d165d033e06780d10ec50c761348527193614e429f8a3308ce291a134c539042a086c29d853f195a09a44fc831d1466291c51c81ef018626942378c9a863b32b450c8a1b195a14e429d826913f2277c10a821b146e312c0f883af063a))) (q (q (ReplayFast.packedGroup 6 0x1fb45ee8069031a15a42b3821f0e7a3ed464d8c4b052e3034151887304ee0e041b5834a99370bc41e68bf0989714e429f8afd08ce2bfa61dc31d02322fdc0428c410fda2f74034818d0ace157410f873d062e0c2c1a582770546303414b8a41056a30ec4da47ed8642455a042c31d031a15740428b830fda12745ee47ed831a15a42df85831895021618e8bf700d204640c685690ace15742df803f1ef203f45ee80850b0605ac5fb8feb0fda00e45c882f7181a0a547dc4c4b98962e44636c039238d2e4629e853b020a04342488bfc94831c542fd4119831a15ac51b86ab063a0462355c53d0a7618e431d8bfd1f1226b208cc6ab17ba09145fb8a370afe06342b485670aa216fc5208b91144a29245c181191e662ff463683e50ab6176c3f68c0c97231aac5ee8a370afe00e417e8b9117e21abc8b44b9197ee01a451b86ab17ba29047c982fd240a09dc2bf818d0ace15441518c0d1722155c6284b91807209141ef855b0bb631b47998b83052e0fc48498860948315fc3d78a41169f00e45c84a4190b21ebc5fb857f031a15a42df8a491482097401e8c510aae46b45f84a4185ce0bcc4d68bf106723c82355c18d0aba12760218264831b16fc24e8bf700d206344d68a29213e2ff45f886ab17ba2f2c02191f3146e0bd43578a411f5e3142520c639021a160401d866510ba022c3c78f668d5706344d6909f17e212745fb85bf0d562d3c179916d14911aae0c689ad213e2fc42c1824514522ff41f2849d0aa21ccc39e85bf148230345aa8c5119362e0c21f8c6d0bb61aac52484b3146e1b5c35786391576156c18487af18820a5412c4c9b893a2d54628818d135a427c5f8858314522ff401a825d0f6a21242558c9b146d2d562c18b50948306344d68583093a2fdc034824f0b7e29045128a491706010408b80a1004e0f9c6288b51807a480412e4a41893a1aac5bc8c508d5706344d68a2917fa427c5f8849d0d5612ac31c8a368d570f9c2c1803904ba1ed442487af048a28a45fe83e517ee093c2a8855b0baa16542bd864b23ed063624e8bf700d2087c39e82bb031a0d2c13e45a59f26092c2ad82c10baa476a0c6c49d17ee3f6c83e818d16a22f722acc19501150a1601f80fd011106360c6803905ca160c14e8bf70b4a2e0c1518c0d052e024c12f87af0f823e4c14285592409169601f8bf700d2404a0c6cbf70b7e2894524818d170515462df859f0b4e16942a886ab237e12745208bcb14922d548db89ad05ce45b28dbc5bf0b3e169c2d286ab237e12745208a49213e470a8b6c4af146d427e24e91f89483169c2d286ab237e154416a859f17ee2d3c5aa905f22ae158451b82f505d22fc452089ac969f0b9417889ad23e22fc2539c017059d29065fb8339059e005c8e249ad8a7a14fc8db46ab8d56107452046ab8b4a169c3558bf1135a15442df82f305ea47ea355c5bf0b46167c8b685a50b4e1aac4d6c4ab146d1aae2a885a505f60bf49048b548aa316942d3859f0b7e29cc5bc8a4122da2fdc2ab91bf0aa2168e2568a488aaf06540228a388aa316942d391ff146e2de45208b4f0b4616842a885570a5e00b44d68b5504ba1ebc3db87b510161e3c42486ab092a2ff2355c10d090204cc24186650cce054c35586db213d26b62d285a716f2290424a8bfd0b4e16945398b791482167c8b6920923fe28dc2a89207094a26b2904cc4106263eea903c1c70df603aa902c3310672307c08582be96a32fdc0ca804314712d3e29e853f16a240445a751fda2c209728fdcbcb16a947e65fb91f180d247128f1c03902652fce620901117e546de60f901117dd29ce2d385a517e2478c5148a73237e46dc0168bfd021a47e25fec53d0a7e2ff48088c72a36f46dc2df8feaa36f169c2d28bf10e661cf42df8a370dae1abc55d91f1149205148db51f18e661cf42df86d714e614e429e81271fc2137a539c7330a7214f439e85bf23fa28bc8fe91e323f629cc25591f1148148063db87f507e147c651485a5063a31cc8f8810d0b4e169418e8bf700d2129c4d69201026a07145c19203807e022a900c5510f1a1fcc1f851fda3c628a42d2831d18e647ec53991f1021a169c5f8816b02661e3c42e91fd146e47fe2558b79148147f62a88557235947c68f8803916a947ee0c791b6a3e316fc5e5803b1f5e29028f1c5a70b4a167c10f873d0696478c53991f117ee47ec0168fdb16d147ee2d385a523e22fdc10f873d0696167c7ed91e314e616942d38bf123e2307c08591bf23f305cc2d285a70aa2155c20e813314821e3c255885d23ef46b451b51f18b3e45b28f1c5a70b4a470e2cf91b7031e46fc8b6841f18e146fe29e853f16d240445ae51b7895e16fc8b8c7330a7214f439e8a2ea2db14f429f840297e314f429f8c2f20222fc25c1c53d0a7e2e0a5aac53d0a7e2d5285cc0a1051d429e2f187eca12f478c5c74feb895e29220c6c18d01fa3faa809c0fd032a0212799c53b0a7e028c21d4b4784623cca543cb47150d2f2e5128ba31fca2dfa512c53b0a7e289462585e108760034656843d17953ede0c780849e7b0a640e480b8996b2f8c20c8bda995b3f445d44ca7869a40b264dc6392359322e31c866498f300740a74b47968e140c5a54c4b80ba289425d843d18960a5c5bc8c0a9897289421e805d16f2316c29d8a250a7e178421d8091006a) (ReplayFast.packedGroup 6 0x49863a7854aa4bf1d3c2a14dd5a37e370a6dfcdd51b7d41662e09058a4bb081422a525b883a105c7224f6b99ea391c20e8e5880ff3dac03f5259807a0fc292bc11302d1495634783570d6d41663a79058a1cb43940bb5253823e088a928c46908e62c22927c48509bd0ff62d483fc9ea705ec7a986b28fd7059c1a6442388461fac42a4ce98b5233a2926cebb1a4a104475f524b9cfe3a0c2088d08a46b047c91a52498a5241b2633c03518ce466a000c03518ce0002874c19d21d21f12668c6d50ba107e612a8cd119ca0b9468d41d5a47213ea0e9c1d303f20752923c201039d49163eb8334a4872c544ed846f163546ce199863b236539462e88371011938ae83284de9b7f39446df82e91c5548a604f9228a483019c265523f8e9a02ea91ec0751efd33f66688cfca44f33d49138e46a477353c6b5840f1a8948e60da81ab078948de03984c7081148d61c182d0a467003400a808aa4631a3c0a88f84a45f1d34916c22f0a95269600589a4a457396c16e8e2ca453076c063521d808e48727b8c00d1ee1489e2088e4c8c3b1d2c30e40cf819e2162912c3870521407e80f854aa4470fe425f5221822e0b3a90fca8f153a0d5c4ff50558226053a434d05510d1400636f9000a43b07940a7801d018d1bde08e849081771bdc2a540b78d1e1ada000c0bb000202da8ebc06b23ad3fc67f8854a8c3b1a3c30e86b7109f2194427521b846a07b290cc29d14ed485e0358406a42b18ec08582c0a42704d400380b893a7042c7cd49cd802a0a3a4d4c9a9139a0eac4e947ad87c61eb2889c535222541261169048a35b15fc8d64f3d81263cf28fcc03b07e146ee17391baa2531404894480988d620228bbc03922ed44562389114a26708ac89950c5845a43120abc21102ad41061d49040a13311d484c4f058b5647e2777c41b1ddd35367828d4c918308ac4604fdb8a063f6a908c0fd22192d0601c8b409483164c52051cd80664732907c03707e1448e11e9122a12b14a484a505188d24142133c24d04cd44ae351912aa27b0eac89e50a9845642a2837c51920dd219e1248866a41b010c79b520b824e2f2a7b9c0db1ee53f263ab8fc89e5714ec7954c01893a30024a2c94508ce2532904c4130832391250cc5891431481e2c09205807a0972900c58d0d923fda8ffc5ab0b5a1d0219ac68f066947ee8fd847508d62cc28fdc9e908ce2782784c2f105ea33f259bc56b0ac617224f6c9ed083e104c6a449ed9e1210546b149e580e61012247c217042207ba0b0c01702c2123a4f1c9e513c611ac23b8b3693c727944f1846913d947e62ee858b0af5279623a847308ce27928fbc5b3080d47ce0378222a3b708d406b82229a7734ec8f98f05082e476a8f9cd3b1a9a34f42098d429a7734ec78291f323b534ee6a68d3aa3e73c1420f8eeaa3e3396420a8e4ea3b73bbc77c4f0588363c128ecc40f083239328e3d1c7081e103478c51c79e16106478351c58b4e09b28e1d1c305ca0bf475551c39c220b9c6eb4dd59baa0b9c1728e069bab375417e8ea4a37f46fc75882fd1bb546fe17382e51c293c1620e84111e093bbe20f84151ddd35366a68d5d081e351a6a6c419081a35328dcd0bb05a146de29f80db044546d612783e90b763e02895c497225523062818546917f22fc460857aa2e7183c2bd516d8e8e188a8abc0cd08e217fc22a4a19807a2862878c0a1052121ee11d887b227e14ec8785131846a030c7c550c9846e0f6a312c5ff0c493f6e0ce8fdaa13f08ac0e74fdb845607427dcc74d224903ae01c82fd01d53e6e31d82be9f131d3411790c922613d9e17e82e917a53d6608691b49e670c141674c9b821a042c6104c718a7a14ec32484909897192c3444c3b80723d6412e4b83970612ac0428c0d8826316a5fec1e51fcd2fee5c081c517cd2fde2cd832104c52fce151838120fa159c1464bf18b26178c5204b918b360c6c1314b83881e02125a0c2f104b928ee2c98fb50e2a28de2b785fa935b1a0426f46ab807e1aaa430c55b0baa3cca40ec3cd16c51aae03491b88b3b0a8c145457989c64764216449d810a104c5fd4337803a003c063418d848a21847cd88668233166c24e4085810a15fc51b8581095615e2042c085237e16fc0c687ed179600b429e853f103a16740288a3b146e129424a8bfd066e05cc5f889ad20222ffc355811906263cd24d6cc7524121aae17d9206866f20740c687ed1f76207424a8bfd07ce28ec51b86ab0b7e06343f68bcb172202148df802d05aa04cc3c4878f1f26202c42e84810cca1abc5f88301135a0afc0aa8336947712ac40ec579010a10748df47ed8a7a14fc5a0418d831a16fc5128b83010a46fc20e84470af314f429f8a3a831b2e4404291bf005e160c29e853f031a09743d787b70f6a3e4c405878f1092463c8b981350fda2fc40b690110af226b419b8bfd083a125462843378c860afc24083370d2220722bcc53f0a7a404404291bf14520ce45fe8579083a31442558a370d56199c2418505094a31d25c8c10d02162e445fe865513591fb65fb83e9010a46fc017858304ba1ed442485390a7a463c8b98bf102d6137c35386cd146e1aac332418d85aa0bf417b82f105ca28dc5f889ad0c961b347da81198a7a14fc5f94085863a31c418e8bf700d202141428b82810b30ec2df8a25063a04645fb80851882)) (q (ReplayFast.packedGroup 6 0x4a9e37492a6a6e304f40a4900ca6df04ec0a3900ca6db1a54349857aa6d70fdc88e53698bc643c29b3c75b06de4d8a9b2c5ff08e2188a9b1c3bf2191441e11691068cf71d5c1b7867a946b1d3c11884790a951936326874086430c8451a5361828e03140fa535f8b6e1d029aed1ff0b914d6e2e08ab8a297093c157406f80de1012434c5c10c0221a48a5535982b6065a99bd3371c1d4d5e2b885630bf54d369a6845ca6ab180441f5353828207c29a8c55d0ace17ea9a7c08900ca01ac231534d881201bc7a1534b80d602229a4c229076602c487453478bbe17ea9a2c3bf06da43229a1c6790dad4d062e385c51f014cfe5c1805c826f16240869174826304dc0018130a67b18c4668533b8b5e1732360c58b0ace177c36085caa66f37ec2078e02a5f30fa499b4a8396862d2c2828a82a52f2bcc2828a5aa4cb4a5c97c8ebd081a3b02075c58701d546be01691aea1170d5c932469b8c0a422a0b0c69b02c14ce60178852a0eb1b9483a47eb8d461faa91ec5bb247909a629b8268a48301ac92053098c524c2299bc5b30af54cd63a68546a03b08bc80e517f806a45fa999cd931cda0a5c71a5331801e005c045532f8022006404551f780d647da996ce411b3e0a5c73c532b9f86112a994c6870e6e1cc41e085270e314c9e20684191dad4c96034930e8fe3142441487f0a64702a427881b6a4a30a5c73a4d85a4a22a6a6bacd75052a0a6c6c24007838a04d400380b29e030a5c0c649ed93da3c4c78084171ab1497e1208f8a8edf1d3c3b7925ea64316d413c503b8e9e40ec311531f8b22173298ec23b02054c6e234931988e62b62660ccc1081e332298bc41d08223c2a8ccc4cf0805387604d91989aeb387414c8d7499770a5465d5315847e0f047e94ce78532339a989cf2d1ff54c462c28e5ca61f16d47bf530d8b6a0aac7bf4a1f8782287a985c6390ccd4c262d593078b161732982d1c109bd4c0e2348ad8a6033aec692841d1d914bce6ff841b19c54a2e9458d031a1e1064684528ba516107c97952ffa5fe34dc69784191a654bfe97e841f083a3b4297eced308363b8a330c6390cc145fe049829722fd4bee0a28fe2a5f34a5c20c84131d7141163a7822f2089427e0ce8503213d4bde2c18c66a5eb497c81cd0390c41108e21186209b5310446d452f388363a02978c14b065d187e427861ea5571124081467b8cf61b5a633c29718cd3f567fc92ab1fa94bbe108821d02051e863d08702a5db286477c4ff18b26312a1bec74d1fe23ee2056c217043a02b47964335866a08041be52eb88ce2752974cf4b23814b9e031826ea5cb052c0fa52e382964a827aec7451eb94b8629a868d1f094b7e0938176a14b0d649234f239e46429296ec2f71c214b6e42d86fc81771d3434680baa5b3489c17992d79df63c1c2088d5ea5730b0c95c839887fb018c1fe52d5807e021a969c1f3095207b2968c40f1b7d189e2838626a4a71cfc08d9252a5530fa495452cf9d560b7c72d52cd9c7a3a5c1738ee4a597192c16752a987d64aa4964c0db08bd4b1e2d98402a55315ac95452c5813e027411152c38016003407349bf9386119c4df52c1823e0e0c16552bf80de101a92ec68d07f2497425f52bd8bca0a3a95dc0a704454ae610b834aa07b144427a4f239e4640f2800c531200223024e0c50113814ade281819d110544ce1f6914513192cbe2838b2f22654ad62f2828ca5671cdc39884490e3143fe23383f921fe152a934c5ab0b9943fe87f908a9f9b41f47e6509d81a6119c84e51c7a38e49a2958c23108de152a957c5690ade1862956c34b0692058c7bf52ab83620a3a923c749025a141c9235245a48a1e8a582cb0511051c863a2822b0e414aa62b88618a54f122c21884f4a54b011c0a752a38bba17ea950c52903e9499e127825306911c861d88720a48f089c2a3883510661e543ce924702ed1c86283865d0e42151a8b9c61322e5407680e81748a47148c82749278a3a434a38dc71b24cd24861f683e9124e4704490492f84a60fb432a857a915f22bc458857a925b24b4497857a90c7393c2088e488e371a3440b88630d6d1ae62e08a9a8d6b1ae438d86b4a53f039c11141fb8a2e13ea05bc68f016e0af405d886303f61f5419a4721906a20cc432885b0d661c847df529d814a0a3a94dc0d3213b055484e47a18f42073a94cd13503361f943d2437b8dba0dea313c627207942761fc869121394a5e7648ebf081e3aea94ac10d1875471e8e38eff08263bc283ac51b20e946868d086b2a5270e0414652918e9a152a947c01d002e039a946c2c304b54a2e744841d1cfd4a260b3834ea50f090c8255285825a0ec48548507106a20cc3ca879d02ea080484f4705844e1d1428386270e094a0e6ea8dbf082e07e225ec15509794a0638b886e9ffb3ff42a449cf88f2273a561c15102a62b0a93bc36b0dad273e23689cea38708bc11689c2a37f1d3457a4dd5a37e375493b8e5c99fb470c72d8dc105d238b20fcc1f919f949fe70a84191c0149f66d786af1b6118762e0861ca4f7330c6d7841d1b4549e6035845ea4ef0ba417e8e2ea4eb1034724505988e64162939c3b907820b4284ed09d08a949c638d9222a4df476472c526d8cba3b92935c127096949a68e38efaa3b34764723526782a6498a932c1510669414e11583a720a5498e1fc868d097d) (ReplayFast.packedGroup 6 0x328a324c639090518be5088a5d025a2ae219ac355057a1b743a2865d066a21c437f43358faa1f8c19a45998a0e08ac38045598cfa19b42bd44fb8c2a1d02219c22b1f0503ee29a85330a6e10cc07d8559165503ee07d850f10dd081e2d7840281f7166459385350a6214dc2198b2d01f6196439381ff040e1c7c2e384fb098a13442678a31167218bc40080791ea60d441ab87eb164118be29b85330a622cc44b989710a5e16bc374862f0b91166629884330a6e14d459684d10a6210cc29b8535165a03ec32c872703fe081c38f8a310b322ce4255912b170a302459045998a6210cc29b8535099e2cb227dc4ab01f5122e3748b3b09f5115e24284f68867115c21980fb094e43ba22bc4330ec22e4a219cc531776317407d85330a5e14c424589850c9210cc1ff845726e62cea219c5330a6231742458bbb01f6196439381ff040e1c7c8958b23086619d433684d116322d1451e835509562e147a9443398ba2eec24585330a6216643248985130e03ec8b98463043a10cc2bd869f1f3d166607d85990b1a2e6a324cc5d0a6214cc2458985130e2eec07d8b2714fa2c2c22e864922e529f662e848b0a6614c45dd80fb0cb21c9c0ff82070e3e2c4433a866d09a22c645a28a3d06b246847a9812d00f201f453e913113d12c4662e848b164e14c42998985130e45cc298848b18ba14cc5dd83ff130a261c07d8f4301b627a423b8b430b262c42245cbbb086212142454bbb977631764378c53894e03ea627c1b50de20e6261cc371047a0f6a5c2c41b082a313a400cb8510023192609c35107b52e1620c8b8498130d5c7a94bc98c260ffc2314b9b981210642098c4e96770fac2c98bc8964f164c07d4437886e40f2588c5ef0af52c2e22e845f0e760874265497d88ba117c39b90e0891713d427b873721d511660da908881f74194299853115ce419429b853115b22e6c07d84591e86117410c84c10a2213da22ccb9b01f61cdc242903c81f714d42989065173614dc5968461162214cc59d845901f6122c7a1845d01be038c20485670b5e14447d28b2705262c2c609448b8a6a14c44be8537165a14cc59d897f0e6e45cc245903c8dd31ba4376857a9857182c7a14bc38b0e1bec17c930a977714d42988ae097372e6c2188bc3177614d429b853110de2cb25e1cb9b099a14c4218853715b12e6e5dd8b9b1785302663b840d18c92fae2c2920e97b3036c2314bc38a6614d4298886f16752eee29985350a622eec5e1851d16752f0e29b85350a62143c2188b2c977714445cdc4cd172714cc2988ae696ef133c2e74b658b5e118a413c06b18f5156629b85330a621562400c41b16ed15662668b3088b3200441385330a6a14c422c84430832104c20f8c4f16ca0fa401f806b0ab23174260918923c215b42d98f4301b60274043802709b2123459d4559883e2d942098559189d2e3602480c688b3200422c844b104e10645c68c5308fa200c3b4817d0926317222cc419104e20045c68413189e11645c2c41f16c911662208c610a6614c422c8c5d02fa203c414850b038a323222cc06b0a6614bc29a8531098246248f085690862116459d8491023a13640078c689003111c222843d104e14cc29884ad092a2004407817d173632846418bc308fa0714401882b0a15200629b85330a6a14c44008bbb172610a440a8091170a174c5f484611f4a2cc42668b2a977720a440085330a6211f46438ba517752f262f0857a96170a045854bb58c561d02409c81310b9205629b85330136176c217455980d618e40be880b10b2205486f8bb5174215646154ba185ea46b240ac17d102a1ee40208043176a2e845ec40fb8b2a03ea5d0c03918112dee035808a944301149a5457d80823eda23ec5370a662dea07dc0fb104d109e14e82b881f715942b1857d0aba14cc29785350b16109c20d8419081a2ddc63b9217246e01ac8c384c1194a18e423e87690fe6288465480db07e23d8c014803717922e8407d8bea944314d431c853308fa20543c8816b031e06545e48c3900762882654c08700520fc2213c58b18ca104c627841f16ca109c2ae9187098231742688b8d00d631ec5ec80350c7214cc29a847d102a1ee46048c8da1be2ed263dc0430115302617e8852884f15748c384c118ba485c29a86390a6611f440788010abe14dc2218c5308c242e421385db181105f631c85330a6a11f207dc09f258a05f407d92d498d309040434beb804e03ec0894bcd813a028c7a14b7b812a10a2413d379179a209c634803b083610642068b7b196631ec2d7806b230e1304654847f0ed21fcc1f8857d0b122fac02185cf09aa022a413d379104e2f325d2c1c50a1511fe2998535021a11fa413c5370a6614c42238ba5088a10f46578c8d038a025428584290ffe209a9bcd37926fe4df45bd537f881a437c63d537d88364de62568c68a4b7190c15f52458e9e15227f4c60b1fd2174a882c47908e22c4a083c109020e042c9224e818d321d022e3c07526f117162e385c50af5374e34b86d69b7b36f417e82e71ba539f673e8e81082e340a431d10524b6218a9bdc9b900fa280a9bcc5bb080d441667d8cef081e33c2244c3ed09124032714c389220936f66de82e91c51459685d82cc8ca3161c8b2464d8ca219329bbc2fd18754dd61898f4ea6e7191c322874083a308a41d980b103a1)))) (q (q (q (ReplayFast.packedGroup 6 0x4aee3a492b6a53f032c06988972296251a94dcfa105714a4648283f9120120861618349068e1cd441052898b123a3a92dc5a925cd495e2088da6a3fb25848e08982913f13fc2838501113d249649280d31235474648c88f110fa24428ddc91911ea23e448a83550e4146761e483cb126945ee848802107ce14b406189e6a2970fa41f592c8a123144c84840f1846203c2877c529089542f6118847920753e861f483eb1e453e7682b90bd11d134e61ac89148edf0ac43b74be78a2a29ea3b7cfa11f3a14a43b74bc797ce2f1a3b7c2b30ede13fc7c888db11ca11c42ff851d11c608c481d4d119a7234441738cec9f3b43bc7d082b30a3e1dbc27f8f91121a23b405889111f3a20dc3c290cd120144f61f483ed02a2054c4ae9125a38225fa3b7c76f0a3a228244dc20f07b51dbe27f8f9111360acc45185ff08da1dba44fc88d14f6227a7d0c3e707d23e8487790eb227a0dc47ef9124a27b43bc87582b3166e44f40ca9126a27b0acc59b91319fbe449e1f383e91a75265689389910e9e2652893c74b0e9a263a892c6d51a7543be1599356a1d708dc1e18fd2a17b42f44c950e991ae470446e50e181624462641c3ab190542f6281898ca14b0fac1f3844a997732f465d8cb8a1230fac1f691caa11317fc4205057a0ae14142838986a0af238c28088e0a07b079425a5039906e1e148664fb7829612d27d1c2391f4300841f3801307d63e7e063844a9f23185c7c8480987f220248434f9187d20fac07284649f07085c10881f09ea70fa41f5860b08c93d1e14087c69e47182c22e4a7b83563dba3e3d0cd0f8e29ea74dc0e51e8d058e1b5869906960d2410f8163261a1d02717c19b04561d344608835106220cc43287e30f3a3ddc0e782db05d244920d2c1a5027607c2516c2371459374611991209b8707d40db4dbd9d96396c1758ee4996732cc17c8bc6996732cc6e282e31b6d32ce17082fb1c611c3e38787090e8132c626084b4995f16dc351918699530da47fa4ca58ea24d0a651c5b70d2e461a650c4671635267e6de899e992f17742ef8740991b05441ab912699134b1494f4c8787624292641c7490a0e3c8a63dc55f23390f4671483d10e8131de33586770af531d657a8359157131a634b86a306e531962db86970815318e0f292a4816b025405a4c619b860b847174c5d8c760b0204bc377012e0a1a629c22b0a061522624c231252130e64da807d13fd308e3519288933f267c7254c11847a4d6205bc5c1016d30262c88f908bd702ac2f5828e97ff1e3c0984be785ce0be417e8dd0978f2f1c17282f71d352f1e6fc82df1bb92eee28290e8973f1d6c61c4b9ba5d2096a5c9c5690ac2173a5c2c53d21792dd61b1827c899342ec169448d8c7204348bd41af835e123427b43838992102a0fec38305a503d62c391d081df03bc0fe80f4816f1d3c23980b696a70f240a887a69043085c1cc44ed8a9220842764b43a6a23e52591c28b051a007459149cd84f209dc2b389cc967302bc88a47c988f240e47ce46ff8dba0a0437f87c91f410cd61d28334965b06ac83a851b088607ca595c28b014a4aea593c74f146a11e47d14b2584524242591c5670ade0b449564b218a4221ba588c11124b52c262c1825894fb04448dd4a3d8e764c941a64a319da63b442098ece93eb495c11149e781a2112a4cfc2551b7a3a841728e0092e3160498848718ace157c2e547d98ada15942e547a584a2452a3b3c69906951c9e86381ec8cfb1b2482b46518c0a4a6a2d2c04d1e6d16768f4810280bf21c402f8c62893f0924049876280bf017c7d78be680bf169402f43fb88e22c2202fc76718c6017c21e8c8880bf1d9c631805f0b0e12ac658405f973e127c5ba876718c60c7463a83fb0956017c65843fb895a2f1a02fc7270b3a00d474787b510921edc3c787af10161f0404a83e1048a2d4c29c852f0a7e19f417e876b18da45d409a86670ca2018c030805f1892089c0dd876d0f4a083441887e50fb23d7453491bb184644f45148fbd19463044240838107f62c923b3cb9f006a16742c489e6893f127c6448971087a318a24fc49f1962161c3b38b9e900318c42e64767812a00d42ce8e8f0f6e1df44fa449f893e14f429f805900b6267a24fcb9f1002322425d8c11012625c4631849f19460f943b34801973e0f8c04a897118c61d9e3b3867d10011d9e01a859d048a1d9c3bd89f5816a03b464b459d8b3a21c463149718a7a14fc20e841100ba081c63a48718a7e325c5bc840d0836017463a91d716e920062598bc68b3b12ac2ce8c11052e2e7c2d2cc97100214f429f840d083631d48f08b748b3b32c425d8c8910e225c42ce8b9f012a178c17e80390cfa1c9c2c38245147a12ec64483e31f261d8c2d2887317fe018c02c89f48b4b0dd41c082c118451676658897105fa19f443884bb19120f8c3938587014229f46118b111f261694160859f14620dd42ce8bfe96230bf401c8587147929f605082fd007212ec64483e30e4e161c122838105220a2c2ea856705462ffc518855b147b1ebc12e4a318a7a14fc2d4840318e925c64388bc712e212ec256844a930b161c8fe930a92e302840f284472422325c631841b16e921c639c873318921c6414d8b9f0bc61f5402e8b791003111c63147d58b1618c42fd467d821a042c33e47278c7618e433ecc231452) (ReplayFast.packedGroup 6 0x5b41f383ed00ae06844544057922a08bc0b7874902da150429883e707d20fac1f680570f261e5440b8835245e151c27f84b50296227c82b84591ede13d44be88d9042e1cd446d91550996113c8a488dc80af05bc0b683e907da015c8e0854109bd015e02b835711f1015e117874907ce0fb403d84b509fe151c41a886500ae323429488d680f7049c0a5817702a2235a02bc22f0e9214c416a83dd07ce0fb43eb805700f606f40a8868f2116495453481770d66092c085857f0b4e0164093802d1ec212d43c484ff0f763e4c2ad8547238a0a7c418860322a906f61f383ed11ae06860a5819f8a5212d203dc63d0cb61aca02bc7d7045e0b541f383e907da015c0bb815111ae052c6fe84111c09015e11787490a620f741f383ed024e00b425a84ff0a8e20c441e8057021204d43c48f93033e06f40d181a1053e222403d8762853f1a3c8458c5d0d65067e1ee83eb07da116428a88d9110a235c0cf849b14d1015e40f84ff005a0fac1f6902f037a116428a88d9113e235c8aa86b721162d4c534829f0b42042c02b826d026a1e3c3df41bd87ce0fa41f6895b24aa105c20e8eec82df05bc9bf83eb07da06f40ce819b131a11644b541bd919608bc4cc874d02de13fc2a38831119609a41178531037a1dbc4a041bd87961db406580d3272105be465899902da0f9c1f684b5024e052c474816f10661e740de90a484d30fa41f6815302a247f20dec8e904d208bc05781bd039909a60cc819d1ede26320dec0af11d215042818f9d22663dbc4b5819912620e9c0e5416f8e9a08bc29883e907d60fb4460922f131a44cc7b784f512d625f40cc82170e6a1b641e3897709964ac42368983114e265c0a9868d056a1c144a0416d92321dbc1348317094e1bfc2a083eb07da1f1c27a8f9d07da0fac27a86ff0e9219642988641073e05b4397875f02de232446188a91166231c36d88c107560f2c3008831107e1a3434788e7117105be3af839f07da0fac27a87490a6215d42b185710ad608bc2a3883111ca0eac0de892d045e151c41a88650ebe1cbc0b78fb90d6a1acc34788e7124b17044af48e787d20fb48e08363257225920b7c72f06a20d5c0b788e7126e4ae449a48e78e5e0f2c44180c901a63c6c4b192b912ad239647388d311c2239444f83cb0db64d520b6c6ff11a21bfc32c864111620e7c3a483ab037a24940b64969841e0e6a0b6cfdf02da224447880cb0796220a492c0210ae208fc1ed828f12460c141cb416d85aa0f9c0b7816d1a52350418d8a1919f11f1e2a087c71ede3e7445886590db22ec41cf87370e5a15d42b185710ad623440de892d0e9219644b38925079623c24b3c68d0d1e2482494c3e907da24148e088f8924b08bc2a3883510ca0fa41f586b306a205bc1ed888304261194492489f87d20fb4346868f21d11f1e39b86d90e6a1d2429883e907d60fb40cc82170432132c23287c70a0e22a447388d311ba236c11783cb02a61a3438247c787d21cdc1f5821908ca1cd41f682170996083c0cc872d0db219645d8839f0e920f6c1b1919d0aea158c2b8856b11a222bc4928b048dff196437f87490a8214c41f483eb07da141c82b88a911ce11647b784f5045e23640cc821704321cd436c8737078e119426588db11ba054c34687050ede234a382c60523251bfe3a483eb07da19041d99393115211649ca464187d60fb45d886d90db613d44c588e10e0a230a18bc2690cb214a40938317125229ec28087490ede24ec1df8a2d03ea08640d480af0186259c44f83a905021bfc3e389891ea625ba18bc1270e920c5c2a38231045e0efc44580c303e90c5e53d87491066216c51681a9271509a632c84a704d229ec0a5831712d21902494ca7b0a0224a24b4ca7b004215c44b485010ede24ec1df8a2d0352259c140828f1b9525a61df8df4862f29ec3a4865912d20ea451681a912ce0c5c45d496994f61964320c7490aea158c2b8856b115e24a418bc22f0db6140496d42698cb2150416a83ed095e09a41cf830b062e25a47ce8e131bb204445d886db23a619025d8c5990e0208bc45449698e920fa41f583ed1ede13d410b87350db2132c1a5859911ba235c45488e702a61a341ab822f234109a63a4854107d20fac1f689691bde37b45d88df31bea141c82b88a91ede13d41178199042e086439a86d90e6e132c23288dd04d2236a4b4c7490cb215044b48f9d182622a49cac8e1045e1b6c96dc54725b620ca609c7490cb208ac1d985471066216c37e86db125125a63a483e907d60fb422c8f6f09ea083c10b87350e5a132c4b483ab1152239c60988dc92d31d244b488bb12ca304e3468153045e304c8d0539387660ea446c5391914e452c4bb538f87ce0fa407e8d3a8583190c160538d81b611929c5c6fd0dba1b6c4b3538987964e1e3b7893ca70b17fc300938392e63e4449e4c538e9e11b42ff8c528a43148446d4c53908620e46295381828a0db4192537f8a52149c4744287812a0a5c2ed8286a6fb15c43ea537987961dbc4995343856a02228dec21b0e81208e01e8589237a208a902c58924091f362c2863b0f9a2c42988c69906911f0e3dd925a858304441bb82c10f863ef2974c7ff0fde483a973c1a9072913ae2c4920e8133026427550b1848a00d404a90b09447162451152d5859e0cc4137529f819a4a7c4a38f911265)) (q (ReplayFast.packedGroup 6 0x14840098025029e23543468153044e16840b6894f1f121d34443937900ae1bd41ee914b128e01ec18b855b06fa02ec09581290a2618e42bf894b0cce033c95b416d80ae0f9c1f687550a3e12d432c816d209e225a0b6c16d128e3e447d08933074a254a2d0c0570b424a1c4a745a187d20fac32088972592251c236863c8a430a7c02b8521116e13a42d08525129e180c44b864188f218f62fb89528c070fa41f592c922f5168602b85210a56156c292894e8ab7054c1f383ed0e9a08bc1be901f0cb249aa290c52b07ce0fb43438fb689d30d44875429f853e22b224dc01b07ce004c1f4904d1f46021c59b8d3a88cb02c445742ff810e34ea14fc057053e14ac1e182ff03ea1dbc23242ff80ae0a7c3b782ff08cb17dc06182b885ff015c16a829f0a5612bc3b7875707861c643738575004a0b4439a90eb1e3a402c17f43a58e9621a214fc15306b20b543468057004a004c0a7829f062e0e94113906511c50e961ac815305aa004c012814f07ce0fb40bb87930f32205c43591490a4e12d432c86b50b7e0f9c1f48413266d0c5e1f383ed0e9a08bc8d081770cb21e5425a883509fe4cd214fc12d119d0826113822d111906861db92e680af015c48c419f87d2180430289531ee6251a087c5750ac615c42b583e907da1a3434788bf238222e203dcd3911e9015e087801307da015c1f385750ac61a2403d8025029e12d428e83e907da4c1414f410f804215c43b7828f00ae067c2b180131e6a15d4344802517ce08dc08781a107b63e9c3a1872d0ebe447c16882d7123e24cc4a58943129e254c14085010c020822087c351079a043a0d0c5750ac6015c34481a107ce0fb40f5903c821f015c47a81a10ac6015c0cf807b0aea1a2418b865d17ce262c46483e707da030c29488a5096a049c08790651321043e3b7893f019608b429983eb07da1d2428085471dce3b6c087883d09d22d4c49443178ae2158c2fd906501863e84772890d112211bc48041a187ce0fac877419f8aea00940108571073e1dbc14781a1123e0ea41d9894311aa06a488f8237072a1cb439c82cf21920cec89092d30036067a0d0c0210ae21dbc147839f0aea009400d83b1075e0e944688923046e06a488f92d3072a1cb439c82cf21920cec890819f81ee4a6c644407b80ae01ec0d083b1075e067c46841a1804215c43b7828f073e15d4012891f07520ecc4a188d50352447c1ca872d059e0da4864407b834215c42b18013003601ec2fd41a1833e1dbc02b85750ac61a2426c80131e6a113c18b846509520a7c1f583ed2016245483f873511ea243427a865d03410c5e227856300263cd42ba802507d20da40c8831688cb15d401283e918220c5e1678316833f15d42b180570d1205041f383ed033d113e2b1856b0b9d0c5e94188f4853f233c8dd890c8343242446786db0b31015e02b84d9034224620dec60521fd0686486805709a205142b1856b0e9206841198be7120a2454484868d0db614042e781bd07d20fac893829f1062150c23392c912010a7e482801b0026201440b914b12024a44233925d0d3617fc4789343122106f63a485310036004c1f483eb011222447a2913711f220c41e48809107e24042fe8465043a448a0d0c8cf03420ecc47641a180ae051448681a1053e06f4484429f87ce0fb428884b48343141c11583eb07da196425387010db21b6c27a890880f70adc044405780ae01ec0d088e3053e2f9c4c3429f80ae0684462899100f6238c14f898f0296264c1f383eb07da14a47d084b512e61964225831701862284462801b00260fac1f6808700fa11ac6a884e31ab10c5e36d85330e8a44f49c483e707d6112c06188a10dfa05bc11688790f4e0664516429f8c36015c0d0807b11c6052c4c79385132626443a2938907ce0fa41f685c10a5229ec25a84df130e19648e085330db61ac4347895c834301ec0d09356839f14d4299897a834306840e782391119073e3ae90668343068411c88a8834303a47d0801b0026021c0d085211f4506861f4807d08d606841fc8d468343133411c88dc82db11ac03e80cd045a054c931905b103501ee02b807b132614740b68fa326ad01ee02b807b118a26440e788a10ede24f48a5897301a618140d041cf82de06849c2898f1f4225cc302938683431d14113913d27120fa41f583ed0342261c2888f6f09ea066410b87350db2132c970897e83431d14113913d27120fa41f685330db60674106923110862574346912482df0334065938280f706e4010801300f6031c28e816da29e4d5a03dc3e707d61474225405780f605bc02b816d0342242428387490456151c419879d07ce0fa41f583ed08b2144425a8f6f09ea049c0cc820f042e1cd439681cf09960e7c1d5896507b60d4408741bd8a0e1d24115887683431b6c28387490456151c419885b03420ecc38141a18ede141c36d8749033a0c5c14f85070e9208ac2a388390a621dbc44a81a103790c5e2ba85630ae215ac496429f8456151c41e853112360f2c065888316a6054c49041bd856e24aa0d0c91b079618044b3884280f705bc02b85070e9208ac2a388330f3a05b40d088c30db6067403d81bd213d01ee03d81bd876622c203dc749045601ec59741a187ce0fac1f684590a2222ec25a83ab0336049c0e7407b8a0e1d2411585471066216c0e1870280af) (ReplayFast.packedGroup 6 0x126e30882ae88cb0d8c9b144598e6a1cbc1da889b073111561fc8805102e1154392922282ef1a3c0a887950fae21940bb908b0d66049c897444f898227f21f4c399072a0f9e2f490b8877b1aec362874086ff0ef40f84293808a0222067c0130dd61bbc2e240579b363b840e28df0804b094c12886f1073900860108d2f082e3b4a010c411081e34da009c05709b6004a00dc37121d5004e456801300ae135c012847308ee0a4c450401382d6006c00980cf0042015c1f383e900f234ec36a837f08223aea1f6c23108f242b21eec74f033d0e9620b8eb8862f267c9688dd4819f022c010805707ce0fa469d86d5019d00961ee801b004a004c48888f9062e224404483a508d63e8448043a580ae0fb4456837107490fb60108151220e08b43cb878501e63db40648f5312010c5e15a88f107d23dcc480805700360f9c00983ed011634ec36a831687db0fa47b989010c0a015c26a84dd120a427448643dd80ae136c1ee43eb8c0a42721eec3dd07da24441bf83e91ee60faa1f6c3dd00ae1b5401283e707d23bbc4888f73056a240447c88f10ca2133c48243eb80ae133c94843dd87ba22b2012c05706d600921eec07d11210e9601083e707d2033e68f80cf1a410dfe01083e707d23ae420d8ebe862f00841f483eb1a42348c2268d24825734842078d2a8253104420e8ec0819f1034692402580ae1d6c3b780cf0d320fa41f691c10aea00942b583eb20164ab40e7821107b60e7c9398911056e4df436b830b115a241448c82d111ea14d422c810f121204ac46740cf89b6015a010c05709b622b418b80cf06a2015c2ba80250ad6008416881290d321dbc956402186fe186c486822f08e6498441b885100420d443b7931523a10dfe01082b712210a4e1f483eb08d211cc96489728043008406785710ede0a4c00d801302d6021c1f383e911fa224447888ed00fa0a046828d03081a492a18bc4d700ad0bfe16e87cc84d31f743d841cd8e6e1c620b7c41d1d09033e1a880570ede1d6c0b783db047e07340678891019623c20e6c0570eb60f6c108900b039d033e1a8876f019e015c3ad810f02de0fb41f584591f4e233c8ce81cd02a224341f683eb08b2246495d8908839b07344ae41cf8d320d320e6c05712c2256c95d84cf02a625620b7c35100ae1d6c08788cf07da0fac22c83e90ede0d4406780570eb6043c1da81292382073c1cf822702de04b40e68909033a04ac13489411262229c1e580cb01621db43cd81ca8257089c02b819d0a0a440c3cd879d10660a7c09584d7227904ae02b84d702550a7e3a48546839b0adc48c89091222141436d819d0e8e1e820b7c22707da0fac22c83e92382073c02b8699076a033c3ad876f0ad625544a5893326f2247c4a48505033a054c0b78897056e402c956834d070a087c9548e8082df032c84181d0825323e41a988f4821f0edc86440cf80ae1d6c3b780210ae21b9c1dc83db041e0a3c1cd407b8e6a1c6202bc91500f6015c268890480af015c2fb83e907da04a48e080cf121a015c1f58b37161644c40b7874d2122043c91785431186140c8bd88a8821f1d34298909107ce0fa41f583ed106a20c43ca8d3b00f2073446188b9021e231c45e83c90b8217fc7898f0f09ce20fa0e6d09107d60fb4646895b124a3c4c78784e30a4e3c520cfc22f203d04a603d81291302033c48685710ad6158c2ba88bf045e067c4b681bd88da42220cfc3e907d63e449648939164e2272094c5f700ad033e02b851f019e41ec7d140cf80ae136459b904b00360f9c00983e904820bfa03dc0570bee015c03d84d90252263c9c28995019e22840cf93892122261c346853507d60fb459b85c11e1e3c4c2738f40833f015c26c85f708ee263a094c0cf00ae04a423a84730bee228a094c0cf00ae00841f3801307d6149c7cf805700f6067c11881290cb213a41be419f819e22420b7c46708e625d2067c0cf00f6136448640cf80f6015c7e480ce82530f9c1f681410a5612d2067c74d00f608ec346805721221dbc227816f02520734067894b11aa250c499819f2001033e094874d0d1a14d40de88e111a2236446981a30dbe0e84140837f0fca1cac2fe8605019e236a0e6c1410a560f0c9c781f4837b1d3411581cd053e24ec0de914b12dd0a7e1d185031c5d07361158937037a452c4b1416f8aea00942b883b91faa3f4c1b482ce819f0fa41f5938c80f7015c848829f0a4201ec45b88c311521a1c0ce8317118a1d3428180cf02de015c1f383eb07da149c25a8127143621fa0b7c3e907d64b2445e85f708da231a067d091118622a40b788330f3a08ac281819d0d0e0f9c1f6888b074a033c0e643a58aea158c2b8856b08c90c5e02b851f093508263aa904e82df1d34460407b80ae01ec848890882db202c42c930a819f049c067412b91c64e24450819d02de1db203dc12b00f6148425b8057062e1e4c0b682090d0e054c29a84b72122009400d802107ce0fb43b787570782243429c851f04863e9c25a871906c61b9c8ce81b711fa27d40d190d4862f04ac02b807b0d0e054c29083e707da0c5c10483c1121a147c7d384b506a24b7a18bc4b702db015c82684de8257150425b84de82530f1c1e58936819f149c25a407b82a6148414f8057212200940099379029e235403d894b112e16840b6894f0e9a4a7c95b407b853e))) (q (q (ReplayFast.packedGroup 6 0xb945f648d3838e311a468c05900b60212467c10b1839232e2bf858317d9232631c863b18be22f65148c1c8c0b1d2484c44bd8d2212f222cc36308b24ae41a5872d0c0922de3198bb4915717bc2fa857a911f17c42fc889c8cff0dbc98a466f8cfe19bc2bd481b8ebe193235ac11718c51ac617a81730919151e53685051631068e2428408804b02c488b401f8d6a245c0d1802511e6008c2a3802511e6206c47b88eb111e008c15a8253003e093c1288011037202c406383b506da23ec1408d811afa0ccc6c141a39156009447980230346151e1df88cc8347223c11681a311d60ad4065802511e60f2c011801f002206e405880c70e860ed494c88fa804b00941a88253049e151c1ac835312264c4447b4547804a0d4445585c506aa136c4894427881234ea012c8b7084e009401182b50ebe0f3408788eb0a8e1ac245bc01f0022031c012802304a6093444788eb119a02c41e68d731b2e0b9c6c6479f85fa373a2e2c253049e1712358c253049a09447328e1905ce39c22bbc19d0d610096213857700460e7c15a8253049a09443af888f01960f3447588bd050223ec01283b9021e241c48b88cd033a141411480b10f3d02de1aa80b68aef15dc44784d708ea242a2bbc2d5004615dc7da41d18f3a074228cc519035622da463c58b0bf5231603991f2918714149a448c18e9e418245fc757143d22f673488bb9c3e0b641e68e6c917322840f7437f83520dfa45bc235205122ce1198fe303d922c672182e91c4d146e11b8757078606ac795851b200d22be07180268a4314540d58520915b48f423085c69153067411584ec89070434241483f8db6140441f8831053d229e39d87310dad096617582588b6716cc9af48a5875e3efa009c01318ed156600985588917004c24546e980261ba2393c0130e4d228e00993709143004c863489f80264d0244ec01326d9226e009936e9133004c846489780264c4a056c01301592256009917290f7004c43d489380263c12448c01322992236009913e9117004c8a048898026450a162c0130589221e0099110910b004c87e488380263f020abc01302ad21fe00990dc8c0f004c303487980263e5a43bc0131f0121ae0098f2e90d3004c796416580260592013c013004d15ee009857a908710c4106483d8a1e434a40fd1f119f5206e129824f06ca3fd240bc3cd00451f9627c89e68c4f08ac31347dd873e32ca0b1c75b02c51f5e2c191a48f9b00f494443838b6e0e0a0fec11f03f907ee37281fa81eb00d407a47cb8b1225c23e3c36918211efe2c18b408f5b144495347a7814238a23d2c0fb177d1e8e07d8c588f4303ec5b6479b81f632623ccc0fb19291e4e07d8bf88f0f03ec619476f81f6303a3aac0fb17c11d0e07d8b968e5703ec63f471d81f63242382c0fb19391c0e07d8c6e8e03004c14e82b52019001e01980068dff08ac7fe46278e92189a377c22b25091b661d892468ae348248ec446584921eb2150c3c92225068623a904882ef089c7ae4023834217dc3778177056a094c128890f004623ac1408e67057a23cc2b887d91226170473c40238dde0ad4011828111d5008e01181a10eae23dc232825302ee09341288e671c3623cc36c82e7095e39ea0bbc1770046030c01181a111d6094c1288ff911f60e8497188f2841b036c7a141a384a6093c0a8815311ee308c4814177911e068401190eb06a2109c3a98237165a1bbc15a83cb049a032c475890705020e8429981a311e64d142328571115623dc489822d02a208343d187cb05421c740bb43ed8e9e0fb237ed22f06ae05dc41a46d984a609341288e670dfa386a011c0230db241340d04023804623aa213c4270569008e01182b505021bba011c8eb00461bbe129825103423fe447d4023919a0e9c36c81a1056e08fc7e980230dde242a011c251049a386c1298e670046004447b857506c623cc0a786fd85ca372a377c22b04a20e9c1298e67056a0af448788f30c0215c482c89128db3068435ac2b5053a17dc15c46b3a3224ce2358c5052205199e29a853312f1196e07d8c448c7b06ac28a906c8a4308cc9a941a18aca15cc29081a08c0b08441ed45a1846e430a2bac253049e32a22a3c28111f5068648b81a1111e151c48585770aca01f423a860511562e7c2ba89130d1249b447941a18a8e242c48b874900220064044824d003e094431e81a1018e32ec2d08475111d16862d08d328c7b0ad444980cb046211d482341a184a609440d080110032022431e8899056a08c423a8f291e6219063a4854a8c7b0ad412883a9050234022a3c9170c0a15cc3ea886f0a8e111497f460584a6094447583b3075223ec0d088cc8c0708f47e945c591563fd447b457584a609349c0457184a609341b785708a871d3c2ff878721990ad647785750b8a0ad4301846f111d0ad62a182b511fe11b448745c591de1714158888e8b8b15d447786050a8623fc15988eb0b8a243a302c57511de150c126825111fe033415988eb121e1d3c2ff85630c0a0f0c73a8e3d052e4452302c8eb21e62332301c54311fd171688a85a1849a094414c829b1c3d15d6832890a8ae31a04193456b816244522b1c5650ae617ea2adce2d1c6a0b6c6e0454780320044044454381ca185c3d2452ba4a2366a290c2b70bf5147e129824d036b05141954025836a009226ec43121d9) (ReplayFast.packedGroup 6 0xb9c92c82f918321fdc3f98c290f72212435a865f17121bd40c388dd18090afe20889028137024402a8903121a12bc02a8c3d093230dc31c85390a7a063c26f86a711c248345ea40919206015427f8905096a28a404d85a9122e0afc048840d18690afe16a902511a9024648b803b043e015439e8a29069640dc0488c2718060ccc15f83f10b1248345f642bf821614f429d87ef0fee3e4c3c882bf026618dc0b593310921024610f80550e7a28a41a5903707c214f429d85851ec61fcc424824b17de018c0488105092215a431b85610cca1a9c2e7409184962fbc1238f630fee1e443f7803b0ec604d404881b9038a48445c3424b9ec61fbc7c9810b0495245e10f80550e7a28a41a59037175e2f3c5d68bab0b0a0b74199891724b248345d449178c7614f429d87ef0fe63e4c4248f9b0cca04143538b93092116a604d84ff120a12d448180310b5210445ac45a980aa16a4486c41116c124262838b308b5328a42d482f505b6309a2d4ca290b52042c2088b5e8b5324242d487890fde04cc7b1817316f924265af8c2702e623b22d4cf9304de092e31d824b13a509be2088b7c849716147b188ed0fe60d5c8b3409b843e015439e84ff120a12d4514834b12060f8429d853f185a2edc6358c1d05ea092c085890d04de2d9c02d817323ba04cc1ba87890ec602440688c55012a026c5c79369181509be0858055185a0bd4481903717ea16a403183331f361f3c3de826e920b2414484890d976e00e40198bdb1ef62e3a484c037007600f45bf8f7b175100c6484803b00622d62484cbb7005a2d9a482c909121a24145ed490d92122edc24b8c5f021a015461686c912060f8429c853d048a0bc426f816b23c648043c4878d17ea1eec3da806319d245443b1829d050602442e98c0a9213240c482890911d2243248ad1e3020a326c18582ce921b1b2424b85390a7a2f945d4810d09be05ac099878d0fe610344864909920a2424364858d00aa0b5448b8bd517520b6c48a8bd2922f0b54364858d00aa245c17882e5122a306248bc2d50d92163402a8baf05b22eb448ac715189524464888915175e0bac5d9491585e20bdc614491197aa2ea41768bd691a7478c098810d11a524361f8858917c52426399821500aa0f6a482c0550e6608543f4c3db09fe14ec29f83210fd1240e2d1890317ba241425786c900aa14e429e84df241a3f82482c5a312062f746288055185e13fc63e8585120a12d45dc8a291ec60bd460f87ef0fe6042c31d8f93109223b44e983570cc924162c285910b461264639890512120fc43f9884923ca4c2c37d8c409213168c018920d16d1241616a90b49207168c6288055185e162401e83f10fee1ee45a08b5117720bcc2578c7c91d716241788b50919f158451b48cb919e313416f8c268fdb16c42e645579812482a042c56720f9015602a84ff0a7614fc042855700d20654919920313cd021602a826b0fda0174042841700aa09ac042841316dd1fb602a86d50b623ffa083c7ed16b610445ed40558a7214f408380550d9a2cf202ac05511d62d6c08384ab0d9a2f6c48088e68d972da44658c5b08222dba02ac10700aa017436589018c62174202ac1070956015247cc1c513ed01564808583020e23ac29c853d0a7e125c36684df02d606548bb805518be23e45b3810d060a192c20b917518a20bdc2018405187e157400b92730d1101562c18b830aa214f429f840f24b22d4420e87ef05aa2da45af87bb080a192c02a801725a924062df8feb020d23f62808a5891f32f6c8bb8c1c820f041c31884ff0e721ccc36a83cd1f2a1c649a848cf85ce0be460d48cb881a10545b3486d832a14e429e86d509bd168e29e853f040d119631c863b11f22f92083c5a310da049c02e8c0111d6041c465855109fe111c22184b51452235c5a88c6b18aa1194467486d91d601744658c01020e168c436805d088e2de4467c3cd187d21b6524805d0aa213fc39c87330a7214fc1cf8719088e110c43686fb05f22d4462d8c5508ca0c0c58e8467162d11961cf8739043630741cc863b26d2302c14a837708c921b602e8b7918d5168e4758c01020e111c5ed852f96f20172083c05d119613fc10a821b10da041c5c08a25038a049c0f7852f16b6107c5f1452f8a7a14fc2d18c14820f017427f853d042a086c29f8107174e28940e2812703de14bc5be831d18fa168e52a83f914ad14be20f8c9e820f0d4408385a305430bf401c91ef04ba45d43da816b1092125429c853d234e2e72083c05d0aa213fc29c853d042a086c2978a25038a00d409382fd03de30ec12e8005021604243d787b70f6a1eec3c7877d109247141378131000e0f2c065822d0542041c53c8b3f0cd121b602e88cb09fe21b447e8c6b171e28940e2812705fa12d461d8a29119d23f6436805d119613fc29e853b24b21fdc3dc920511fa2e9c512812723ea235247ec2fd144a425a436c4ff17da2f6c5c08a25024e21b425a88f994522f4a3f4c9e7001a1fa247bc9b3135e14044d848f58b36192c8ae82ce91e3170452f48ef8b0247e2476cf630076277a475c5390a7a408c1b7836d09bd23a6902858921264962473c41d00b923965fd8ba891c747b461b48e18b0a405c92c48dd8bc61f5246dc0150111067e0a9819e91b332ac17e8be491af23545e78ba905ce2eb246acf67184e)) (q (ReplayFast.packedGroup 6 0x1e243dd831d0a1a31441378c1c8da305b4255816d08ca166c24e8f79171d05b604884651796482c24e805d00aa13fc10f873d1f5e30b425a8c6b14520bd41a58c1d0c762e8442c8f9302d9197e2238ba68c6f30d404885cf88260172097c0550a7a14ec0e28033025e16a408688e3183105b64e9833302d9119624e809100ba01545ea8bdb09562fb42238465170228940e28ba105ea2ffc42e449d8136024402e849d00762f2c2e7449d8122017404d849d0b9f2d6c18e8547881e2f7224ec09100ba16041f887f70f220fbc04d805509fe087c39e920b1796151c24e933f096a16a45148b5f069640122a3c0911796482c02e858107e21fdc3c883ef00aa13fc39985390a7a1cf413585470dae12d426f8a291fc20c742d4840f183d16a602a810b02660b6c1748c3c8a8f015439e821f069a02445e5805d0b020fc43fb87910136114c0e281c70a1a151c0858133081e0b6c5b08579863a30ba2a3cc1b06422e1a286c0550e7a087c1a6830f11e9114e0978131020a042c08682d518e24b2c610426f8666496a0b6d0050939026e048809b1492017402a84ad02da1074616416d8122026c5248539016614f426f8145095a2f2c257805d02da09bc179830d883a2f6a137c0910136292425684af01d601720b6c09100ba2aec35780eb883a31aa059c09100aa1ccc39e84af0dad026e10a821f00f2015409381970122017427f853904361cf429d809b01663294340841d095627e45158c2d03de07c4178832117b502ce10a821f00f201540cb81be8137024402a91708123015427f8221043e14e410a821b0a7614fc04884ad0136065c0598447087a07bc08180eb02da114c4fc85f713c632045cc84e311f105b607584ff043602442568215088e07bc21e80b30136168c5b48b6b16ae05b45b740eb89fe086c04884ad042a111c0f7843d0166168c5dc8bbd04de2f04075830c88a713fc10d8091095a085422381ef087a02cc2d1805502e630bc6188b89186a05b60e28452816702442568495178a015461b809b16e205cc10a821f032e13fc110821b088e07bc5ce810319260714076899a8137024424a809b0a1a48345f2409b8122125425684ab0b4601540598c2f18fa2ee463982f50072026c4c240b382da00e412a8091092a12b425584ff0a72085410d853f088e10f428681ef11b232ac5ce8c851926161c0e28095089a097453a87b708ea1df4059416d81221254256816d1789143604d8091087a03ac28691e917bd143604d80eb0a1a024422382210a72085429d853f09c647ec186859d182914368f48be2861b138c27f821b012212b410a844703de088429c853b0a7e114c8fd859d11c905b604d80eb012212b41fa8cac81d7024421e8447095a12ac2d1805501d62ebc5dc8bcf16fe2f045de82f30b0e1134271809526163cfc21440eb89fe086c04884ad042a111c0f7843d0956168c0b681c501d631f46478453193d05b65d38b950c72161c17e816d1eb1026e04884470136024425683f50b4613fc10a821b03de0c342868fd117ba23942298be28a1b48345ef430d887a024204dc09b088e024204dc09b057f136c480426f812212b42d185390a7614fc5dc843d177a2f04271844d1212114a083c7ff101615e204dc09109fe086c256821503de095425583f500aa087c39e933114720d3404d8107030f0cac19783b505a5041e04884ad095614e429d82bf059e235a04dc09107e615a4400409180aa14e429e8091095e126404d8c2d18be31ac31c826f031e010426f86a7020e40945ed858705e6199442c8f93061a309428686fb187e07940c3450d812209bc0c78041020e015404d849918be30b42578c6b204a2f6c17986390a7214f426f86a70b0e199442c8f93061a30940dc885d105a14ec29f850d09c6315491980d0820f14e4048826f031e14f426f86a7095e026c635849918be18e4481805509fe1ce4399853b0a7e0b540838bdb0b0e199442c885f1f261ee418683090e3230fc37d80f5171e110c62d8c5509c6113459a430d985a087c39e834b183a40dc5e88b1084df0244257809b18d6126462f863900aa30b429c853b16ce09bc18682d50296041c5ed802f0b0e151c12e86f50df61ed44fc8c3f10920c243328c1d06ae29f2186c091095e026c6358055185a0c3417985a8861b026c5b38091095e31ac24c8c5f061a151c2d4d02717b5151e0178984861b09bc04d8b67012212bc635849918be18e429c853d0df630fc8f28bdb005e161c12e87b510921b44332426f81362d9c04884af18d6126462f8055185a14e429d8141028a09bc5ed802f05e6261415fc5470a0e1404535426f8122051481341078b4a024204dc26f0136240c2068be2813748341378091095e026c2d28bec813709bc048809b04d61694083409b9206026c2088b5c813709bc481809b08222d6a04dc2bf0136024424c89030b2216a437d90b50b0a0c342088b7116be4c2c19988591f262c422d4c091120616a418f841116c516a62c890b501210afe137809105aa0afc8138b5a84df026c04884af120601542c492590fee1ee45a887cd05aa0bcc16c82eb184e3134137821f0e7a063c35a8ba7052e305c1c08bf3194d061e04884ff0a7614fc0c7923313cd026e0488499095e015429c853d186e30f431c858501360b5415f8b61031e409426f8bd50d4e) (ReplayFast.packedGroup 6 0x85439e802f013612a42528493032e137c35386d70b4604bc2c39169119218e42088c72806300c45ad800900be12945ed830d01d5016e018800900be016c031803100b62d6c20e80eb80ba168c2088bdc80b703ac0bc805b037e02cc02a800900be14e429e841d0822137c02e849302d6168c6398137177106fe36a88e680b7016c04880b3176d016e0bc802f048a095402a800900be11040488b8f18aa0f8c04a84a7092631ac62f8587021a31b461f805b00ba2344359405b8012017c38b844118aa0f8c02a85a318a2016c858829711ba302a0bcc00900be05e42528b6682f309545ab80eb00aa13ac3fb87b90efe0a6c40e40eb843e08545b0826b024e065c004805f094e06fa018c09b01d600c40bc8b61037f002402f87330a7214f439e84df094a1b5c61685a3082230ba018c09b0e7a03ac39981bf0dae168c35382210012017c25484a50062124c0bc80550a7a14fc5058a09025e0fe45dc8c7318a2161424642218012017c25484a5044205cc5e58bb70b4610445dc4221813603ac399873d04421b5c0dfc179037d0886004805f094a086e2d186ca82f303ac004805f09523f82075c0eb179601742ab800900be47ac7f284a5212e05e42538493083a2d8c5be8b71239a3ec44774179842a086c0f68221212e30fc5b381c30206316c07689a681d73dec36a8f4f06261ce410d83010732164439f8221042a3f44318800d10e23fb414882af02060ae2048c009094a017a031c4a517b5015602a83cd00c5015604d809100aa2fb462682f701662f3a048c0550012017c0488bd705fa12a45d9409180aa0be417d80b31751015602a82d502f2017486b82d501223d945be409185aa3eec075405582f22f2c17d805517160b5413040558a7614f4031855700aa47b40bc8bcb05f6311c086863907ca01742bf855105aa00cc0488c070492024c13387ab0ed6234412342678012017c2ed8441188502460bc8bcb05f60b540488fbb187d02460bc8bcb05f612ec6218095006601742bf82d523f20244123cf6516c502460bc805d11a21fbc29d853d00c6155c02a91ed02f22f2c17d8c47021a0f9416a8763048e300419c82a304cd015602a8c1b05f62eb2031c063013630f40488bd505fa09ae0598bae812305e403182d504d602441318bd48123018c04d809118790a0e00e829084d7165c031809b187a2f54048c2fd144a09545c4405580c60b5402a82e305c20b7c0488bcf17da09ac90540919fd63d3c004809100bd015602a82e90506026c626428380aa0ba40318283013630f2141c055024e0aec004805f23d60a8202ac2bb00c6002402f805501662ebc14182a1894e235a141d375149109be00590f484d730f46048bec84ab0024224805e80ab018c6148bb300aa232c5eb8c091795015602a8bb2825f2df4635841118f9018e031812f02f30b547a7416d80163dfa097c06317960bd402e82d501363eec6358f65083a2df2031c00900be026c254806281670024254805e81370024253805e812312c45d4406380c62fb417a8ba880c70bc41798bce80ab0024258805e80130154059845100110156004816b0a72024439e80550e66018c36b817880c700240488a4900c605cc02e84ab025e0d4c04d816d063a09546068c5084ab024402e858116a2151a0b6c09100ba2d9c5aa8b5a825f12ac031809100ba4cfc0048a4902e6026c0978bdb16ce160c5a0831d0f5e1f0c628412f813604bc031809100ba4cfc0048a4902e616044778b510fde2d6c3dd831d24b62f72097c4ab00c6024402e8a4905e232d204dc733042a015425587e880c701540318c2d0122017420e8b61081e15e2031c00902d6024402a87330a7214f439e826e801304bc2558055054205b4048805d025e4cfc22991771832049c12a85830a7614f48f68c37021a45d4488873d043e09ac1a6864b05aa0b341c08c0507ca00e404d8b61048a30b492c831d0fde1fdc61787bb0f72018c6748e8f05060022229c2a100aa1cf410f8091025e4cfc135834d00ba05b42c182450aa2292451284b309463c7c5c48c2d186e30641ef92591046190c3f7886118610a86048812f1fd6015439e821f012204bc99f826b069a01740b6858316820bc48ba87b7020a1e3c6388c9b11a6192c48a412f812201740b6858309fe0a840978453024e0bc48bb84b516a222f2229c12f02da026c0488a49144a114c16a82f305d60b645be8ba7184e31340c786b488a7024402e816d025e0a8439e80550e661b5c2c185390a762d4463586af157605140a589fb147e140c522412f8542024402e816d0b06026c02a8c2d16c230f401e92590fee1ee40978b8908a6292424e919518311276048805d0b06015461692590fe6212461e853d0a7647b461b818f178630a4232c3090d69114e048805d02da160c02a82a1185a49643fb8791007a13fc09385a9096a28a460c412f812201740b6858300aa0a8461692590fee1e440978a2485430154229831d054218dc61742a1812212b4524805d02da160c17887bf0f6e1e3c09881c50cbe111c150445381221cf402a87330dae05b404d805d16c22df417986af157606fc0a28fe082db026c0488055043e1ccc29c853d042a1cf424e8465241605b45b3819704df12ac517416d812205b499f8055093a11945e586d1038a12ac616873d043e09ac1a6803308a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ea4c8c28f014e218491946b1805a1ac21f5cab3155a2a8455b83eb1561263e145890d08a521c629e887101650e4e1c991bc918b0a84110832c8d2f194c19341698d2e05a2243c48709691f0e46287c305e638424c6c5e11e85262e1ab89ba93131a741a549878d3a40224c1c5df0de52606053922492ff01f44e3497b825a2aea4bcc74d1fe644da48dc2a1123525de25a8009092125d6053829092e7162c4ae4897848e3df235bc74b0d6d1d163a68745169502f606080bd112d25c62c682a10d110ce62c58f9526a21c443858338910b0354442496f950e141c2808a7e92db04fc0134387870e114a4b5cebb0d5e3bea4b3c8611ee125966f28ec51b263b0c0838ec692c73d8c4b0d031232d257e38a859312bb13242fd49438bd2250a4add1810969256626486f28ae315c493792751c9d255e48b926492ab023c05083b70515254e2c98c7b0bf5253e2fc85f10d39252e150910a929326ec1a9899c921b00544864947898a137a4a1c389051910d621a8f42928302c453745478eb6151a49fc53d081124f60388276927729cc2034939846a07ba49bc69d01d524d639a8385069524ce71c8e2505d236e2492c925198210746d449318a7a1012496c365201124ae0dd827c925303ac0dd869d04f924966d08da5082e32fa092c125004d248e2ef86eb0af51a7e5c2869f0af524863a288c2923f37544cf841919f9246e18684b49233004c45346c78ace1b1a48bc539080d1a866928ec9082e3afa34ec6a10d3a15ea48ad01d24591b1e2b786a48d7b1af436380ea83f3267c0fc841d1ba924462f1857a921b00740b449098952112a482c2211e410e1e1c380b292071c2c38880ea8da71b0c36980ea920304bc14748f9a6524a8a477c8ef1b3523d651893271dc6103c76a413593e604d20b7ce7d11ea05bc68248f5881e104468748ef9dc23b646f881071dbd239e20f8eb291cb227436b48b18302062c0594021804222c476748e3a4fa364a470cf430b8e34ea46ec7190e6a16f443b48d981420fa4145409f813e031a46bc59711bd0d0e1108343099215ea46ac27d114221ac05948d3899e27f2468c219042607c2465c7350e5a1b5a464cf6b119233bc20f8e489193106420d8cfa918b1f0c6e048bd82d202ca45bc10d26ed22c676b841d1a61224e119815c91033adc17e8dde8e7f1cfc772487f913a04ca43cc869097521d638682a090e3131c202486da55e224a430c183032602ca416c2f51c85209608b8026904703fc07b80b2903b019493c47798ef2466a40dc235035207ba404c219043a0492400c6e909e91cce39991808fd300cc3c7877d24251f3627b8fac8f870bc417a8e5a8b93073c1a685ad0b911ece2c38b4e8f57178c94940b5806a02d23c8c63922c51e2697589d88e7f0bf46f845e784420b3a15fc445057e1cfc0808215095a179a3bfc77f08d232823bfcb1508e62c4a21dc4f30875179e2c786350bce16b440046358c5a49a22f3c58f0bce18d42e885cd0ea2159c3ea45e78e7e03f415f80eb0efe13243c487d48877179c21d4789802e005438586e71b851dfe07586e50dda1f523b5c39305211cfe318873e8e832acc5588aad156e20244dc473f8dee023239ec6e5036d033e06780ea820f04340e28033020e1e2409a47399e961cce7d291ec8e1f1c3c17882d91bad1c3e6f282e51d2110e621c84f6857f011415f808a8def136c2e846d1836206b401346cb937e11ac23a8ad88d83222408146b58426423a359c15b0165199611d80d90165197e5e388b11b7519365ec934e890b1214239846913862f6456c448595de27142338bd915b5116616183b508b110de24284368c87121428891448c6f162492c45cf8e020aba038c07100da02ca2d9c2e913a516a60eb80b28b47010427d45798dce0ee438c45578c163d0c230929c8aa3029c05945478d3249da29fc23703520edc0f640098012206a29ec009118914ee00490da8a7300242d9452f801222da1dec00907791436004916489f7002482a44eb80123222264c009192d12ee0048dd08967002438743d180120f42258c00913e912760048f4c88a700245954451801213221fcc00909f50e6600491b8867300249ae431d80124b12186c0090c990a86004937284d7002481f426780121b0212ac0091d01092600491da848f00248ff422380123da2110c0092175087e0049120823b002408e421b801221fa10ac0091fb906fe0048874837700247ec417980122202099c00910f104be0048f7482270024089410980123d22075c0090e8102ce00482228137002432686f681234d8c131405f88c2436202ec009118a101a02ac009049e1c1c38685f11fb215ea01dc109037604d2018c5af23110026059805f006200248f48ba88013002401d80910062015429e853b0a7e103420c91e100ba21b404d8c2f18fa16147b1824b0fee1fcc60f8791109247b4639810d0c7204cc33286a708a102460188091241a017c5f140918a5e002202fc0090b1201545a84009812200c418e8c510a7214fc62d800918aa113402f931915b5018e3d9882480bf00c418e8c5118b618c42e740098012110402f405b8ad215842e640318012017c253800900be1294004805f095200c402d8351043e1ccc29c853d042a1cf40cb84df04361b5a018c03100b60d4402a800900be087c39985390a7a) (ReplayFast.packedGroup 6 0x4a2c69d87eb080e15a411284b513ce2fdc32192ff05321b2c5f2422589fe144437983b507b608943658bc5177e262c402854501622f7a1d2cebd074a347a237c9b70c62137c3f58939243e0acc3af936308de18ac69d84c514a20f041da8bcf25162fbc56b8ad5140e0d5c55f4a5192720acc90f89f317c61a0e2f5844a88df1d7c159921f12720adc315911b089234ec4f983f708de2f4c34149b78c622662341c91b07fe22aa237c3c1177a0ed41e08bbf13162014058868308de189c566480594be0d5c528469b936e26f44e189a70502320a237c46f219a1e043c28805106e2f8434d86ed155529965328a9887070f4c159862b1fd240545e78383070d2b5e1408aa50c4e2aaa567cad5137a2b5c4908ace95bf2a3456f8abc97df29341408a5297db296c1d98af28d070f041da868297cb2f946cd498b9316271a29ec13d03ae14f40134be78932125c19781f697cb1a0c1d983a914a52d162828b4497c712a4253832e95bf0ecc52748fd8a0e23f2341caab15ae272456f8f4715e519c633886830af52f7e7988bde97c3295434d8a4c97bf03c486680cb15452f7669682fd19a52b2619391a3065d24e6564893888173c9c1398167081621aa5dbc017176d09a61b0826904b929260dd8a48943f036450f44038b8e100a5edcb5b059d2e5e5cb8e9097af2b145788355156d2f5611e875f07b51b1e1598b830ebe043c4a1828d256a1b1a5e9c60b056e2f348714bd1953a2a3c1aa8a8c979f0f544a180ea979730e454c89ff136a470c54e8a8b08ea48bc065902a978f091c2bd45b78d3a0d32201c7eb080627942db834c978b284c507899d13e2282462480b120712f0630b8bc097870acc2e94bc181ca0aba5dfcac506ae2bc253ac2a3139a11641468a7505152ef6507899d13e228548708a08939b0a8c4e64bb9a01e22fa352c0eb0a721a925dbc015036e01c25dad11d057125a62f1875b07b62d2c4b4845097672df415c4bb184320aba334cb5b05a5198e0db853c871b0e340db45538cd2154c3314baf8b223fb25d6c7471185137628884dc92db05344b64bab856648f25d4c2f91d65042607b8108974f455c402884b26c92b265648a1306aa2812564c35915912e760508b99854e4af25cbcecb05ce38d25cac895041927a628289e897270edc1588a07208228025c7c473171718044204b8981623f6a5c3c9ff06a62a3a5c2c11f0735157e2af88c6910322047194b838ebe43225c0cb5b05a12dfe3ad90c896fb08fc3ad83da96f7225422e4b799f861182278cea31d3a103c75444ef89de13c42254b718952413a5b3cb6708112dbe807871896db07143f44b6b9d2e0b946f847dd85f24b7239fc73f1c79197e3ee865e96d32a1c7204b679f5a14e24b7c70d0e0e24da0f1c21712dd076e0f181db01652d8e2ae901a92732aec5568357140514560d5851512712d866f38e3705ca3a4a5afc59309921c1c2fd4b5da5962d6e08f811b01652d669ad8aba95930d4c5644b578ea21b5a5aad33b22392d4e95782a096a33df43ab8707048d11e64dc8ab908f22ada4ead32517b111b6921910513aa11b44ec45598ab2229a171c2e305f238b25a7d1e1230e184c106492b84aa24aa5a5c69909912cfe3a888e4966f1d4438c4b359dc236b40e18e0c8abf159c2af85cc8caf1cec39b865711291b1e36380ea96631b6c5064b2f8c024112596cb2b149523c64788a5c96572a6454f8627152119d62538675164f2cec2254b1794ba2bdc577862715a52c56253844a960b253c9948902950f2a1c17b82df1bb52a1e74c82e51bed25be10881ec915315044b740cf8eb2033a048c75f012101562fc805484970ba412545438a0622a21f0c46d0a8502661f080988e4f008c39348f9856e23e2436c62910d900ee019803a85931bac1644a578ca6295a3a2c74b0e891bb61158f5e886f1bb421b44398c963cca0d9c1b3087115e63ab857891572a1c45549df8ca6277a1c1c07307052a1e15b801e94ff16e40754a7d8a66314a133c5dd04cd0b1693382c48c0f181c2de4a7b85ee0be46f4436586ca41fa53cc7c322a5262619581fd065d236e00688da868f2624127834694eb159c00a8f7e9133499c44c42c985920e5a539cac515e62adc578833515a105861658161059929ae6ad8ef7083a3c52534cd5b02e6383234fc69f01d5189e1d5862694b3494c1654a57870a0b32524c0711efd291626f8499238125660d58958947f030c971413b8276051c0134a398826353a4acd1bd0352256251bc2350186040a446c00b1fa106b60d6888c8c1318242ac46b38d6648d47fa4a31882a3912266c4cd1529018e01a8062945f06ec13c4a2d984648f48e04a2b8ace15bc352812e927f14e449f4a298c6234ea4c8d29d1321289620b8cf4943f09040814a1b81161b4443049fb852e34024fbcd79053238824fac29b052a3622205cbcd081527ce97f88c9052a4a2a4efc391023e0b4a4e9c5f30bda18cc318889d11ca1c1c29749bf9cee367414b8e3e936713448f04885a5de3fea124c0c3046a4bbc838810304922212496cda3052e39fa45ec21511790b0e161892c93633a1c14b8e56935f01145bd499fa0ce137a4cdcdb1052e3a2a03fc02f00fd26669808999083e106c75e49999a3e106469549978616312a0b6c2630fa215740b64995883e33c24c9c413082a)) (q (ReplayFast.packedGroup 6 0xb8471e41ad836206b2587c5050a0e2b9a583cc151495299e54b8a990a022a7a1d5ca67161e0eac583469b89921a6a610c1d9029d24b64968e46983f30541d78a60983b35d471d4c178a72305a529c3ad0742294a1fcc4c915ad004e009889d07f10496450812494ff09e49908fad14fd16f607585bd0dd12d1637d87c890130abc40485ce88e31d1c23846a58d4a489a544c0bf20d517961db90b6855b1794156443b815210ea412c25310492446128891092a3007c15b8950921f007c15b890e91ab093c46a483f8a6620fa542c5af23310d0e129834288e311c4865448b8b26122a540caeb0a062bc24fbc29922f127d6851857911bd27464248552939f39cc14b8d9892472d145428a890a022a0234ec923223d0b1e163869d069a220c7d543fb939e0fec4e849bf93ea27dc4df4805900a27c2091c1231615306e0e692a29833339c6764c178be215ea60ac3b1075a2a7a1d1c3a31521304e0e685790eae0e62608cb0314c6141c57f4c0f801a31e2606cb9901d504f60a4813d004d2d2619b92a4968b2d14283850316912e162f088c6966b0b3c5c282cc80af015c59a4c0b8bc64052604c57917d1301e5788ac506ae283a602c5e31faa428a056c0ad01d530065278a8d074e2aba53dc52b151920b616782cd023e3f1a295c82d110214aa156c2ad253927d64fa89be91030a6c14a8d86905b35dc70f82991c790bee17d8c01110220b46dd488185de0bb46e242fb910229ec71c82fb1b711cf6397873c97532ea46de82ef05e638f25d4cdbd175238d2601c9230735300617882eb05e637e24b5c96b1df12ffe5ad82ca97f73e1c80882ae97f3105c78146559e86117c3098408824719540918bf297eb0e0c477429380d20a4a071c461247a038a5f9c8af112a3d0a5b5cf131c1e3c546d781071e1d274e0e292948067274c01980391aed274e6e080351ae1015e5b58056831b3c3472b8e871e2e0634706421583c2076410a47cb93a61f2c725857f1c912f2e4578462937b36b472b917f1d0d10d601388af086926ee4748ed0926346dc49841e983d2008219ac9bb137a0cd44e44bbd977a2f2c20c841b1ad52fbe6fd8e0f083a33725f2c0ed18cd14f60ef853c8c3f180430f4be1894e12a41c14b6b838e07246b84b4d96d60bdc16f8dd6968b2d145a6454b8456152a5efcaf915e2141c52f46fd845e1bf21cac047254a309408a839481c7117c22e80e3261d213e260901083db086410981ec8d6f1704310884f0d6d2f3e19d833d072246f40594bcb9a8a107c77f42e185c237025e2c47508e627123aec75d0969283650a8a0d0a02283a56bcad701d522be06f88ae977f45842a94bbd9e323bec20e8d5e970f0e0c51982e2839b1cc40e64aa396b6114203dc72f00f51f763ee89a694b318042ff8aa283d307a417c886288b70e0c17c82f724fd0586286816108b629625b3c47307050b8e17192cc9657162c99d4ad783761862567c68f0c3f1d2c30f86b687cb3c9c13d893687bf0f7c1f28ef49463091c7ca49e590ee1c621c8c0b307222e02435c86b069d274e3e585870b063bfa4dbc4d3080925268968af691cb06ac27b412182424c8a3eec9c9075626f23b5c2cd255e1432160ce7f1d3a3bcc1608ef48ebb07dc32f473f806e35da171c2e3259d1cf639a873b0d3d1b1e88e8f2717811a6e29c857a87071cfc3ee8e5b05f63702141c1411fad07ae13c81bb0dce09e413b893d0376005400b873c83d348ec98b8ef1082e3bfa0eec0a70ed502b62f4838f05061142048c0ad09b602420aed2371a7502b61c18091028202b4048838304660adc00f8fe31fae1a5c0f740ad81220e0c11982b7003e2f543af934503d207ac0ee86b51fae1f1c0ae86c72046014c22080ac870717dc3188d3b13320adc00f80910bea17bc2a8875d17aa0acc1c1928b0d362394464829714962f441da84d9165523965ea823d0c662e8c7e890231fc61ad400583b502ba21c48108b668d374a2c4cc927b09b21a6a331cb67002a005c331469b8d3611d452d8a9917ae2b5c1da8ad08d3726d434d83b5138e26ec1aa89b88d371a6c4e44025846200923aec0910c6208f415b84430d023f8c35a819702ba30ac4f28d3a8aa31a7483f40a5814a1542352c6a5146233ba352c40d083633c234bc0c5017e21a2340c1810c130c7487143a5822e0e620afc6af0afe1ac2095c4c50d4904a61d28129025504be2068cd8812302443ae90ce81231a0447286970c6202443ac82b7003e4c440e7869902be1b5c25c8385025e182234bc8e5136e1a0431880910eb20adc00f82b30c56274c4a48abf14a22b3c81186bb077a2f3c52b84af2516232414b84750e1e280c34b8abc957f2b1455b8353141d23960488abf0d02408c4db86810c6202445678b87056e007c15987590bea17bc47284a7089617ac4f94b878566446c4f94acf970e2a32304c60904a92afe0e782110eb20f6a555c1510c091a0631880910eb21a04528c6d70d261a5445546818d020242067c759056e007c0678398929325244dc498b8db2269a34bc7490341190e2068d4e8c4f1a5c564446f9386269c4e486271379089654c84751369024615b82b31796137c31889b708de165c7bc8d3b098a14bc31984c920463f440068bc3251613040058ba301220acc15b801f0bee08941ff89230dd22fbc56b8ace844b) (ReplayFast.packedGroup 6 0xd3e15b8a9b0e9602044ff925f15261c6c266414d87b22dc400880810016003c023804f008201341e682b719a212bc1c6837309520ac411f84df029a1a8c0b3923d069e304c7c59351080d0e3626784e7080a0e32273c23f1f150046008800d001625b20a6c14d148a0dca1e2c2b716560f1226ace2918190f1604082bf01fa0adc1e285d124661afc26a9309093a12cc272c6e513cd135615b855e88f7099c46343c581f24c2423141fb83f63e941e24421811a2adc4dc847504622ab403c84211542032c079847b0f0a2acc41b8c4909aa2aea210c2b3156e26e423a823100f22ae43a79261148e2ac488e883510321fec0468ab7137211d4556807907ee10848428b5909aa2aca25ecf3101dd11ee0aa8531079208c407987830f021e1440c876d106e12f40cc85450c8211ec27f84e5157a3d4455a44bb806a3a3a241c25110d20a441478701097510be2ec84e709063ce421742e985d2485237ec2b31fa20034811831b0b2e2fa446f85270af11bae29681f48dbf11d44d446d3801e005c044434196de0cb2073c06501cd09e61a082788d6732ec60c829b13f5199e11790588ccb2a3c54e89ff0dfa2a62263c4c709bd042604081088c9f3c747e284528b8b047c68a8ea9083a3a722bac725247d0bde5ff8bdb03521bac17b839a8acb028486c455ba6a2237c0ae45158a2a107c51c45159e1610546b5445b9abe3c6420b8f06843f105c6d341e383c6114c0f1821e88471b4c4a343f185e623a21f3c2e314f50e8e29c840886cb2a0452f42ff86660bfa1adcb790d8d0bde85c88d90ade2f6a16fc0a117320ac41ec83e7237908ee4dd8e3c835b110c9598f4282df300452983a3149505760118c02827308ac0de40d98992035e388870b12060aac56b40d5804621dc59b40bb804205bc14c8924816f14ac02b838314c5020e39e84ca810302ec07e80b70282145405d80f9016e0204268816b09b2136c0c188610976222c15a8667120e242c2e283cb121e23ec489874f0d1e11cc30085c10dbe3d02040c0bb0106020405b8141047603f439340bb816e030c05b8141047603649778196816f035407e84db056e174405d815b016e15cc2b2825300460f341a340b7817608ec06b8139028622240ad80d5063a221c0a280b702ba01d469d415d86d23fd483f872f0c9e1acc1ed40d78f8e02ee06a80fd017502f62088e028177035c01180d50176051405e836d017702ec8f380d70176064426d80b704760adc2e8815c8177035413080d70046035405d80bc82bb232497f899905d63f4c56f40bb830a136c05b80d509b2134406b823b063a0d4415b85d101ee0ac4411815d16b22aec05d877f21b227cc580847315fd057697f88c908b60bdc16f8423023e375a06bc0d501fa035c0a283cd016e136426d84af23ca0adc2e888c9177a26641798bd716b22ae447484731df1047e08f8d190832344a08fc41f08363a7a06bc0d501fa0f3426d80d5016e0adc19c8ffb017a15b40ae40d590f6047c01181ad043a035406b888701f23fea0dacc0511bd06b615b931d0106047c011818f10f602dc7e881ad065e1a1c9a88674835b4c740418fd1023e008c0408a1b0306063c26d84d909a221ec11d82b7035a0f6c7e982b10e5e4d447e641ad856e17441ed8fd305621cc44a9935108a60bec8c38b5908c61dfc431418192b60ca2094c70f0ab5047e094811f01f22182094c87b110a0adc43d84db0ba2134408f80b7047605140a1813923ce060433288b11262035444485d30aea04a2090c2f5233d047e26c907123d241c443d8121042e051426882b71f924d448c382b120fa233c2b184db0ba20b540418081016e05ac1ea8675036a1f2c4c4811f066228f41b284350e6a0adc07484850066255c1ad87e10fbe1fd43da83f104ba391a090d071016e04840d648639d9239646d78e89052e2f420d6c2b70ac606b2090c3b90e2e1c542258121031e12d2094c12917a2218c0b78297124921ee0ca80d890372a1c6308b68835b06b41e247e5983e2b7a06cc19101b1147e4fe82af17824b1a06cc36d20460db406c44238432108a05dcab7149e2acc11580ba81b3036424b84a71f1a02dc11d82b70206086406a87e5091f1cd43968b5e88472d6c21c40d9830a1364268823b263a03641e6836907b22b621c6c863124a0a6c01040b7871a030c11d8ae1071a108c0418081028212ac0b584a509b2136c40d88b90a3e242c48785c5122623cc05b88fa8847050458784a5091d0e365a680fd169a0fcc1c6808304c902167fa8085068d0e3624a84ad169a060c26d84d1094a13641f982b70106020403c8ae109560fbc11d80f901662dac16a832f0a3e0cac50d887b16b6009c1c680a9169e23e45518b05056e03a424289bd162e25242114aa386560cbc4c48aa30e22233a5b5c0f9056e0afc0408c15087a19546138b590efe2daa613c0f9030608ec059808105f629e415b80e9090a1cec986907f258236fc2098dd4982b10f45a74b4d888e08ec57092ef161f12b40cb4727879a1c9a570c19115c10e36053838c95c30db47dd836d032a061426c84d1095608ec1b482b1079a0f642238ad9856e03a47c5810320e20fac06a89310706197c242876b0e6e4af41cd47218e422a7a552caa515c22b143288ad88d731ae454e494992922c3c47842e1856e4d420d8cb4d1c5a))) (q (q (ReplayFast.packedGroup 6 0x119470042c19c220b042c7851f086a0b04181841519c910d699d8e06858310d404082c119ca384470a8413135e381a21ac2c1086a3392160c2c11c29147e3188e150a3e0b04672451f856e11947008435886a3842232ce110836106467283031c2910d651083031c2a104c703430386060f142c5863116aa0ae2181c2bf1c0238448eb840d1c0d0b1e31883c51ca10b0620f8e1084770b643fd421f9986087c6d741b3853649ea0d6c99b1cb5056e7468db3052e39720a7ca7912c904f628e84de82671b6c2808fb281471e2423584751625027e10c821303dd02766c981c51bc9023e364897080df27f45e0806f0a3d011e09990e3011e2f4c023815b013a269404f84ad1ee228a420388710b760f5c048408f895221bc09990e302b612bc25684a9014608ec7b881b3003e12640d68047011e0cdc0a7813d05aa3f9416389e3060617441cf89f311922864160430386061c9c5dc423b803e1264257813321c6056c25684a9036606b40238337029e3f94437823a835b17e404e81ad08ca195a11dc2d513c60f0411d41b3895221bc09e8b43027a011c099833702b6053c16a849921c612a40d989a5011e027c2568fe51ee214f41cf843514d622a449188c913e617049764435873e007c4f184350e6e0e6c4f986df075514f609990e302b60b1c7b884ad0952028c09e8047066e053c16a84990366027404f84af1fca14f44f18b0b098e02cc1eb865508ca4bfa32ac3d3064d14f67f28a6b1152248c46485c111d23be2163c13d0266056c26f413d826612b487180a302b602744d284cf1ee2195420289bb0266056c0238337029e0dbc00f888f0bf232943f681330952056c0238337029e0dbc2fc85f1011e12bc7f283c1003e0c9c3fe900f058e0ae2099c4af095212647f2801f008e075c0f281df0296050486080bf0a7a04f403889b713a24acc03d85f10bee17e45e5808313c6137c3fe875102661b8437383a50d822e1c43583ea93a312b44e881df03ae007c05f813d00e212a40f290c1043602444db80470a7a050424c85ef0bea020c26f86d513d1020e0b2808293d312b469d46078bea181c45549d183be075c00f80bf008e14f425481e52182086c25689bb8abe34ea4dbc4a910dd22a64548a828fbb01f43ee49a98a0e27a232bc657179926262ae8f7e92e72854565835715f118a68648b830e62173c15c445f8e621cec3148972855b1174156845e92db1b3c35f8972870f085c1c34115822a30824abc7570da1251e3ab871890473acc77186af1dc9078618481e08da308fc1ed44b980460c145ad84b90da2208a49fc057149512c611084b0926302044d7843d2591249601a82972335243615b8a9a920f0c1c7b246d18da23f1a1c4c27d0ad219a20b1c69916460e241c0816291f74d9c55c48f38a521792476c22f037922e648680a484f31cd439781bb04f11b0605f93690e49078608b825301021b040f08c248513007400682890b9d22c67b182f513a21fca445cfaf012122262c691a8910f1bec2a9488585ea23b2434c587005e4692411c593268e4a8c35e89528ff73aac4348eb10ff6107c68d47fb90d23ac475587fb08323a8402284131d4a22040c78ddd104638c40ca8e9505e2111c2528d91092a10f47578ead020e3a9a440c06b010d1fee4348eb11d561fec44288811d4122164348eb108323aaa440c0811d5621a4758841f135e346a434c86910f718c459548699d4a21a47508ea51d560afc20a8d1a90d31034755418b80d20a120adc18b02b51a0616a865f021304245a4436783ca042490e415b81021a02042c15b0109022e1b3876681130224040808a90c7164499d4823a3d2208a41dc1c502611bf600686fc9047346c7d78ea108363aaa37ec6fd0ba5205e7ab81308ff7104c75247e1807e48a446d883b04d51a7e34f83a28f972bec5818aff13962aac50b47838fd648f45cd476d856e3fdc04680908ea7131449f472788064702392cfa9027912ee01a918d09751c6e2c382f323060972387c3d7016508a611480b120651c061da81b68bb30a5c73744fb8392292a008c081002213ea2a2c2311e51051e0a3805289632f3c5ed43dd8ea6163438385ed0c5221d45e3438d80864d2a1a7c1f7228a440218ac2a92585095630692a282d309540b442df8e920b7c30241358c76042c09a42df840a443a0f4c2b7029a02046c28664829b05343a791be829b2bbc3a58af0827f27c450383a713fd0066254886f069e0044093823f06a2020415b82b10032174426f84ad1a76131c262923d071a0c541b18319027e008c0f4888901660b7c4f9814c871b004411f808106e6308c1298117184a22242d486c080330d3c008823f01020dbc1b586d5095a133c69d838d0032005c13786c1002a14f21c6c23f0102101406d8f8b09f6075c258434f810248cc254886f1e760f3415880f901fa3f3c86f83c5024e0d4415b80e9095a12bc24c88f50ae2471c17c834f06c60dbc0a684df24821cec2e984850a550d3e437823f01020adc2d18a8d15722adc3278473110107a611f88170d81053604082b713fe2a6c5478a9902a20e32008c011079a010402382b1009a013c005812706a2020415b8cd1029a27fc54d8a8b151a18041a7836b0d9a2a3c0a8838d1532497c4db81e8871b11cc1ee434f856e2a6c04089ff153a1ae41a786671531) (ReplayFast.packedGroup 6 0xe1e82c85c108e615d20f4c04503d10cb639787350e760e6c1d24329865a00a419442ada23a17ac15642c7870e335416383951be201146fb841303d237b21fcc46b1c390e56163853d1be10e1e6f882c7083e37da18dc96f08c90b1e6f8831b1bd60b1c20d8cd48683255c15c433b855641e2163c6310b160f14163933b057244747d389e286370afc66a887b1bda10546f843198546250c1e983d5070e2922189ca5d01622a6a180c02920450ba6421843123a90b260b9883a84f3130410341e3855e2f048fb413fa47a275208fc0291ec902ee15b8081142101466d181c31da100a605d805106260c0418d8fd11fca47a437e8faf00520b2413c813f0c624bfc94581e301260a645de811f06ee0ba48c587d283c732fc20c8cc8827f0c6c180831300a202ec37e8faf23d20b2413c83190b2e3f947e8800b04ce0ae40f1836f06c61b1c4f192ff027e292c47889af199104fe0f68525027d0b267d783190626014405d8fe523d21bf4133836306760ae40f186c71fde0b24699906513c50cee18c831300a202ec7f291e91f5e18c47f792ff0593070c65f8419198509e668a8d3d1abe34cc6848377105e3e6417440bb9fca0c6418992a1017504fe9a885fb05722dd424d40bb86263ebc37e8279059202ec15b85f700f218c497f836d0fba04fa13cc0bb1f5e01e4455833b0c6234ec1ff836f06da0f5c13c854f09bd0cee05d85ef0bee1f5405d82b71f5e3f947e8800b06261bf403c928b25fe34ec20284d118720a6493d841f0836369213cc36f06da04f205dc0bb1fca01e413340bb86263f947d786fd1fa20034005807905720d8c1b683d903c61b1c61c80bb080e245c9a8870909c9014618c933d23d23f44028812e84cf0f5c7c58010825f2fbc9798bef083e195205ec12f083602f2097c12f19b9025e3e08f930c76025a0f4c06b0111078e2e8836f1e9d03060f681e2805b15b46e0802d19e900461e682b1047e0adc07481b5002207a49a88619067603041338279020614ac95f848481830f340da801106760adc060886f088a0cf45498a9b08d2187219ec70f0a550cee15b81e926a20304008823f1f5e47a42ce92bf1a7507a60608019010241342fc826703d23ebc8118b9106de23e469d84df084632c213cc2b71b0a1872133d1e903d30f648338467002206d41e6852b0c39030615b8cd080230f3401183d9056208fc15b80f71fca1124061904f03d200440608267118e21b45a884b10cbe1dfc13c40c187b2112482784471fca03f40da83cd056e0cec06180f7047e07a40088fe5018107a67f280f703d10cee4f98d8484f3006406081e987b211248278447003203f40da83cd047e0adc1b7836303d209e4247889713e509e60da82b7065a2d6c1a0847b13e5030635b83cd036a14ac40083d90562020415b844901860304827827907f2257c247884c81831adc1e681b50a5603f4400802307b20ac411f8081056e112406180c1209e257c42681b1072a2d4c247859309720cf419d869b00ed200635b83cd07b20ac411f8081056e20040da852b0892030c827895e9003008c1c181b10c9612c42c98894872b2d745ff82f7072a0e0a35bc80106de0d8c4868a9d06a22a3c34786b68c3b200415b82b106de0d8c54d8351153a296430e8a8e9003200454c8a8d10de129c426c3cd00320e0a400c2b10a822002420ca5910811d1e8b68747109926be14c8d0e90030adc074899115322a2c5978a9a88471c2421184b28ed7165421e849510011c9e393852a82370adc16592c10ed6046c8db499f9e9e2fdc5ab499ba2ea001403f49958102267a182c71506090e1e10c8386910301144404969878a02320dac2b7036916a60ef85a88ebb177c4b4440b849e102a33ac4ab0ce9094e16a875c8247094c09143e5849e0f924c9c2d5170d20fe3a4883e8723194c1c8496f8b2625ba4c8c9ff010226d20d7d06f08621cdc0d78f2504264254457428f814a0a3a435c86b06e5145619b89e688b7145422d481f903e26444c9899493232894726497192e23b0420a8d2a92e3104c20f8d208dfb1bf47e841b5856206d243ad369265506d60da85eb2236237c2ca88750895257e5508a4f14062ae455b8601044e210243ac95f047e21d24afc5e3132106d60da85270af2428a491c71712ad247e39e889d09bd21d62f1901525550c1643a864b054e30120dac2b10bc6247c5f8859311be19e43868707010209440da828f0c960c1400e8671059e14e4895899e923f2fc42c988df0e1a1b423fed2811f4d1e26252886e8e1f1c3c3c4472788ce036c1e28081246643643938789983a10643804727878a1c3e3878d75052a0a6c20c8d8a8e1f4cb420c89ce8e0335ec7118299265918662ee86188dbf0adc3ad8b7d12be1b5a2ecc5d91c6d1b061df870088cf0adc19fc33f08e6119c56d433fa6062bba053d01523922734053833f0e1d195e4d88dac8cab338c20c8cd68adb00bc01c8cdc8a7b37ac20c8df68a3f147c72c85811c8d147e2c185891df109ae309826b041a136c046426b8c2611741ff851f167a147c3098f43043a084c10c845d041a09aa078c47522b203c2135c5670aba16ec2b685b704d628842d7803f00821b4c2b4844b094e061c3698569059e247c210451f8c26083485f44fb8a522342232c5930bf510d61e0855e86070a6c27d42c18582)) (q (ReplayFast.packedGroup 6 0x15403485f10bf224a406b887680ab01c42f8805480e3035c15c405585720aac151824f0eae17e402a83e510fe15ec43b85cb044224a400a8017061a0f341eb87191ff21144038430d8eae0ae4155830d00aa43ac29385790e320f4c5db91cb087a34ea02ac2a100a9082e008895681af16d42dc82b1096621bc4f187570b6a16e42b380d7072606ec373827306520ac413a82a9054612cc43785b10ad2145c33d8fc915920f5c1c4814d0cca082c29545178b6a16e41c9875703761b9c2b380d70ad209cc194899305620a8c259886f15622a344dc8ab9156e2ce429543298652408a228c5170a5a06da1c9c7070c3102962649015014a2fa415383930165018e031917f1cf10ca65d18fd10652003c22843fd8cf20ff2282c50525ad04ee09d81ee8cab32e46628ccb007232da328cd5b17f23c52321ce0d1d8e3c446ad8f1502be3c5a07dc2d501f60bea20ac417082a383a184c309244118de247870d0542128211dc2f3047518b69a888cf164d188e3dd8f932362442221ac631086918465048a01141619445024413927a06ac53f440d9bca10346b784130c21103620684131bc2107c6f38faf1b7218c42c784151bc612942d78f9511122a14160858717ca372421e861d88c227d2206c40d19a5104e206841b19a51036209858b057e18c499d8de11bc610346f246198e1a03aa209cde51bce104c20c8de08827379415f8de7082607a46f1453d846e14f2308c4471bc1173695e83d08b7716ec2358bdc8b7733ac7848ccc8a0b141420d86428b5306d429543438b62162c1a1409b813601ea2cec89f0939163652e8a55134e296c2bac231037914de3088615053a0ad445389190b26095229aca4f151a26e455c8abd175a2ad223fc19b08fd0f8655b89b915620f8455c44bd897a3122299c6d711961a6451740f18e9a03c203fc58700fd14c64d284068a0b3bec77884151a8900e601c85048a4b23dc4d489eb0a0627ba282c7b30f6e1e3c3d7880b05fa26147ad85051ec111ae178846a89470284886447d846a024204ec09d1d8d0e562c682470b9908d60dd8f7e81070e5438687150e26020c0fa823500320f6a1cac707013614bc15c87070e1a026c075871500462242041c7070e1a026c075852f0b26030c24b80830c96142c15c40838e0e1c3404d80eb0a5e164c06280bf072a1c5401186790a4a128c339847d0a16020a251c7070e1a026c075852f018a02fc06183950e2a008c33c82b9046e0f6c155886a810703ac26486190a72020c26f43958e0e1c3404d80eb0a5e1c5401188910729026e04d87150e2612bc0fa409b895e1c5438988d1094617dc322873b0046164c38685f1129e015406180c50e7a026c11b837f0cd243c440482b8813708dc04d44a38e2a1c4c83a8f2b0946110c0fa450b853a0ad444143dd8e0e1c341ee8a30806f00dc7c24509806e4392241c0371e8111fe01b87a888fb19cc3428894881f08cc052848287fb232c59b41ff919624aa0bec63102fa1aec1fe81ff007e103c26d86aa881f0adc00f934b0c0d07fe0ff83fd1156111c04885bb1a750ff60be86bb0723191c29741ff8d9a05f62238759056e18ac224817d1156011c48d417d8ad20adc31587590c6229442f7801f0bea41dc44e852f06a217dc221844902fa3f942a383cd07ae2e7c1b782b310de446c0ff895925ce07c4379849911c907fe34081fe8417011c19441ff93e61f2a0bec7590c6229441b782b70c561d643188a5102fa0cdc1b585e682fb0adc00f85ef0bea227429786310eb218ac52882210bee11244ac836b120a295c11b81f081f712c432f403781f607fc01b85af0cf903ee10580fb083a1e6a07dc17d0f4203ec3818391007e01ac809417d8f0e1e6c20780370eaa05f43d287bf0f5e202c23f83fc881f00dc2cd8f79072107fe38180fb806e0ff40ff87a301f611fc23e40fb881e20343fc80fb006e1e4c900879a8943164c3868c1687230e4423ec17d0f490e4601b839107fb125c38e4391806e129c23f880f10521d0c2998531174a1e62105c03709561e8a0ffc4ab006d05f6257803680cf019c03285a881f714dc29a83fc806f05f401b80fb0e0a1d0c39587a30b0a07fa0bec03701f61c143a1872b02fa12943cc417d8a6614c40be847c806f03ec3828743006e10f43d1403789421e6c1c880370a6614c45f5820b0fee1fcc37d87b91056196c28581c50f4a47943aa87d7079a1e1a250c5e10faa1bd4105839188821e62105c5330a621fc45f5417d90061da4415817d0a161c740e284a10f4907fe974847c81f703ec38285330a62110c22484470ede1cac3d18799102a200c3ff882b0fde14247b186370df61e943aa91e50cb503ee88d81b5015e03ec39485370a6607fc105871f0aea110c230839113c2215c59945758566446a1c8d36908923e921a5c73507220d2a2b6c3f72109153e5f4852a8a7b06a41db81f0845b1abc85987d682f701f41168835106e1e543c2817b040a108a272cf37065d0b9e49b85e6826b161c09a42e592660b9c16082e50ff50b9e173879e8973238c25c84e50d5e473c99944e59cb60a5c8e78e8a8973396414b91cf1d11126e13591871e450f968da83e488f725c4350446b85e60b0222ac5ff20a21154403884b103249c43114423845a426a202cbc5138611dc577439581020ae2067c62d019d) (ReplayFast.packedGroup 6 0x1b9405290f70bf22aec1318157138e2c9455480b30bee2bd40148a5f0ad62a720abca9d15aa0ac4554828b0502128c73a8e1f1cda0bcc38a8e8a829300a452f8a9d074e066c2a085f7029a2bd4460905d0dfe20cc4e381270f3a02048298619015e0f0402b40b3a0d22b72052c6e50a2622fa014c0290137076423a89c680532a7404d8af5056e055c3af89c721d62e0c159810f26c608c457c839f15522b5455d8281005202bc062895504c242ac3c087e311760dea014c09b15ea055c8758b83073e1d7c0878ad526c608dc1598aa90a520adc4e3823115f200a40a481ee80531b7454e81990356428457580290fcd026e11c8af921d60f0c04d80c300321baa04dc23915f20f0c296809b21d61d5c3a7861b046e244c15c80b3034e06a405286eb02ca17e404187190e4a21da0b2c2a705221b8c07540a5857214b404d8913018a075c45080a5055609d407585f910ed02ce48981f303e2031405f88a3024e0d4448980b302fe0594509819f15c908e611b823915520ac44e3823105060fb49248a9d03520b7a1f6c231153a244c05780c5017e1a5c2388add01ca21e405982df95aa06ac1d4912915d50a0e11c8aa90562271c3a78a13050602bc0d0428384722aa415889c70c36150414187c920860e7c2114283938e08c411b84ff0a022bac0d581ef093206f4472843115b908e654e904110fa2b5442a81a9076e20e411c89c70102451c50984ff045e491211cc60107da42f405784ff0bc9076615b847315e9055e15b89c702ae0d4450982b712fe271c8328af108ea0b7c2fb8af882930adc4e3823915e2055c5098529046e2a748f3804702923c741598453011a25fc3594149895a0524509823915e20adc11b83c303b22be429d874905060acc048923d148a24f2141c2b7138e0d4407d415788ea244c0ab8233028214a454e875f268a14f41598abb15aa2aa422983a10a8a128c1414545846201e40ca854521d61e1457c8615906e1902211c14d15e244dc41b87850c2a01f40d08423015e081448a81272541185630a8a108c33284c4bd8a5e8c2b170450945cb942201f44e245c9876608ac283903b0e462c3210dd233043516de1458453001a005404492ee8b6b12ac19745a38a8e061a2b2c05703ea14ac52540b783ea02da20ac4151c05128e14083cd1ce902963ab83c3010601ec0e68f8311a20294157411385f60cbc5cf8aba80cf00fc2518bfd00ce044a28bce5f24b63baa009c677002508ee11d8b968313062401e80351b45062639f8e4682ff05fc0c480b281531d4444780ea804f22bc01380a91e8509ae13584088a131d6452844cd89ae0cfa24ecbd908cd0e1e318855e81af3e9c06b433d8d761b144ae40a9815202ca133c60d0c164a3a0bdc74902f6099c1588541078d099e07d89b482f705ec1338541078e26d2133c2b1136905ee3a4807d08ea44dc0d086ef106220dc0578a4b0fc61e142118203040a245409382db05da14fc89d8a9081f711d40bd9136805320e489c4011802200a47b2826104cd0046008849d01f621bc0408329047e036c95540fb81f60cf41a88081056e2a644ff8a9d153608bc1c340fb8022036c1b5836f093a0f641e6833d047e1b3400c8a8d056e03ec32f8bdb2566233a24ec49d09ae0cf424e836f151a0f3415b86cd15322a6c00c8b66893b0cf413382b70d721274259c2b1078d127603c8081056e0d445908a4b13fe2a7454d82270e963d5426643c781020adc54c89ff15162a6c1178b8e867b020419e82b1002217ac06d856500be48cc133433d81020f1c07e83cd12d20cf400843c7878e099c984801108a3110c10643c784ce0f341e343e1a47a4c8423143c7888e27ca1c4d32d0e020a5414d8d8a867b0e24022833c871303f404093312466008c013881d087a0cf2194c0fd01190c364e189c113910af603e8a0c854b082c47a424785f60cbc23c420b8416091c24a84ad0956111421e844723d2419419f8bf48417091c2228447095a1254255843d056e47a483b82fb065e082c83280a2848f12ac2228595048e182c60d4247887a083422e888109a2461c8f4826a84170b1c75988ef05e238f20efc9b31101044e0118fe70142075c0ef8825004e2364152811283d71e443d941398b5e48da08dc5912069010e0218069011103667e9821301b24c24595846281b33e9c4f1858b0fda3f4c10885c90b7e43ac3ab93070ba24c2412386c90dce0ca43138ba90b1a26e454680b107c1035e2fc80551fa60844038801f04260ae42f885b70a4e180c3ab89e3123e035c15780eb0726237437383f710ea3ebc4658ba90c4e05344dc8ab1174e2ae206bc6150ce2306a038c0810562004411f820b0ffa4c548758715204601c407c84670b4629e44af407180224c54105870b077243ac3fe823f056201543ab85f10bf2035c09c81eb255e4be403884471a7501c60da810325de0324038811b01b107ae2fc85f10102247c4814139946221b424e40d9810204e406c89f114b623b452a40d981b22adc5628a0f15a22afc1e48151025a089c0cd8508827302ec55c8aa715a62b1c54d8281057a0d4c73240d9845621040de877f14122b34560812d078e066c0a883530a11035e485890f119a04e447f407181021fac0e784de80ab1d5c12780550562004411f820b21d603644a781ea80ab093c3ab82b90556)))) (q (q (q (ReplayFast.packedGroup 6 0x1b441cf84cf152a054c2cc84332576196405780c90dae25a408141698102083c10b86091fc50596185895a81df1e140774163808e07940f381d7228d05460b282ae829f4b64926413f90ba1e3c16441158d5e396a009c7510025044e1d8857680e30adc03840a78bc6029a042c7350109043e38a899682030adc13340f986d6058a039c0730815039e3b685d081a705a4075409b8bba1d72042c72f0ea501a631f842e8053008c34e400982de00a40048969011a0adc15880690a8e38ac3f5813f20fa01549a840698012023415880f902020adc9989233265e25a48f4802900d22df436f875b1ba6229c3498695194622f45ec8071010a1114266876b10de12b453c86c107d502160fe808d056e4cc44b491e9005202140208fcf0952085408a886f076a119c58b8aa50c2208bc4204085830e0c5c5568ab914062acc5508ab102a211a4069845480d3002404682b7266247a4014809b00d217f4398808501ce233c4ca8527090d039e052818712720b3c1728aad15722d645674085856e24c42ca8071254501a604d8009011a0adc998832923d200a4034843d1262111424a81e900e221bc24e88cf029e061c49c4069813600240468101056202140da82b726620ca499791e9005201a43b083d50e4e0f1a034c0eb00d215bc2b08113123d026e004808d056204040da82b701d24cc4194932f23d2010486f821b1f9e12a410b886f09be1264265872f0e760f1c368864d090a085403893330cae20144b98507180d021604682b726620ca4997896923d200a4396873711961b4438588cf268e1654034804121be086c254864d0876112a034c0a5030e179c49c82e5155a2ae45508b590d1e187a01fc2dd05ea36da004c4d109b61364034862b0c620acc040803f0fc2236c36983d5031e47a4014809b0bde17dc2fa8085021e039c365886114f200240c18511228a48e459684b90655060e46d86d307aa007c0db86c1071624dc2104009801212542778490821f1b4c9a7849b07ea11042188976810b026c04086d3268a043c1cc8085084229cc53c8475066901a626c806882f3103471b82fd1d99044e94388ce80d300fc0ad819f0306064c0c7808102d600a4034811282b70ce4984855f0d7e240a089c2b90fc21b4c1ea818b0226151c29b88cb0bce05e45d8839c82270654089815a833f178c80a898110c106568f4840514f1062e15c88db23d22fa40c58195022629e419f911d01ca185c1ad8caf069603aa089d1e908f22aec5ac803311c639640898e89052e161c12f843d0f6e25ac3fa8bea832b0ae42a3835b13c629e4210418b8da6062c23c815b00663c647658e5b0d4e160c134418b94f205fc19f8617073105fe16087fb05b60b920adc47916b23c62034c081057200fc46d86d3031e47a40148fc9065610d41df83b5119e0b4c2a38be900d21b4c2ca8045052609542e7406982b61ae404088db05721f848f4802900d2110423089e3097202920adcb2d0102236c5f482b90fc2063c8f4802902b6044c21e844100d1044e14e846113c636bc72c8e0f1d123c04787406981021b4c46787e111b6063c8f4802909a212d424880b30972026a01fc18f010247a40148fa705f60cbc0898b9f17aa180c5a18b59048e0cbc17d88231e322ae44dc8abd168a2ada014c02909b200a401f84ab265e023419482b700cb129c316403f8e26082485f4029895605bc0348593005201942b184a711be18b407e803f050a1b4c3f0862913490196014816f0e1a1c1c1ca806482df0654068c0110119019638a80830e2600a403484ab00ca0d04919808d06521a1c0da80f917820abc0f189e7054a14dc927914502dd019638a860280530adc046862b09b60adc46d80650886007c2f781950b2601a42a88193031e05ac08c85f70c6212ac32c84d10c660a844a582d505664d8c5ea85d3076a00a4218866301362cb4237857111d224b423a8af314b624845734029856e236c319801f01a2478407385bd0e6a00a43658aa480cb12ac03282851629055e322839080cb0adc46d86d30306065403484ab001601942f782b7094e112c06381db081e18a20a4cbc1057101a60a4859300d2067c0ca8157010205fc26d910a8293067c040824f0956062c0bf8149094e18cc3164149833e020446d817f00d202240c58593032a055c900824f0956129c26886750c5a112c4fe85670b7206ec0de814913cd06f6218911d0de60b0c13b41a38a4a11dc4544157849e15a40ab827c833f067c25386ab0b2612ac22585e10bf60adc046419f8e0e01a43868235056205fe38a808d20ee180a0abc56f0c96261a014c01f0a8218cc29789370d1619a40ab802908de25e42b884f122ee4cda0abc5410d95052600f873509e6181c18a88608167007c4f1843112fa02cc2ae83f30896052439b906f09ea26940d1414988623c949a6821908ad02ce3d6889509ba4d4437440a580524194578409b805213645784029953a00a42a080a517be2be452f80b315ea0adc4e3809b004b0094854820303a220ca059c0a515f200a452f8a9d08e61722052ca9d014a15042fb8af50052297c11580b309fe0d9483181bd15b902ce2fb8af50052297c05989c720ba02c41d68b4715763f244bf8a12816702943ab83b900221b42052c5f715ea11cc293802914be2b5454e83a70bee2bd42a0814906ca) (ReplayFast.packedGroup 6 0x1a22077c0f301dd014e180814307ea014a0aac45314560a3a096c44d0851044e19986231021040e37b896881df293c55689b9156e2abc5598aa10456040a064c0c904860acc1b5875909a61b0c4c788b91201032636180c9037e03bc315822281df0acc14640c98d860dac1a882b7099e0234099811301f204b406480ef158605543028aca825b2adc52d89c3141e02c4096807d197a042416340ef81922b0c0aa847501dd05564e4898b137103be302807d218a29843cb80b101dd03264ce89f101922852099cadf0fca2c1a089c3cf1172173430683d0818300640be80c107860edc11b875902260acc318862b0266002404884130a661a6433684af094e25640f741338c6212ac2844113879a030600c8237056605f408980c10952193a089c01909ae05f431890230bee006415b808d01f2040629586b3083e0e2205dc0bb137d03e654c89ff151a05ec54f40f3937211d455b40f1846e14f40b18fc481770234533830d057a1aca00dc1010a1900668328aef0032271400d8af701762a6c064c475004902ee8328aef00362bdc3a48019138a02ec07880c906da03ca05dc351017603cc50840bb8032032452e835105724d8c398872f077e03e411b814b153602ec052801b15ee419457789c5121e0d5c5638459037a2b4c1d482c702e612f429489e326c206947c1802681f3032452e80af25c503ce00c89c520ca2bbc00d8af70e9244dc41887e3106a20640648a5d05724d8c39783bf153613442908ae315d203cc5639085210e0fdc88e8ada81e711648048ad305760ea47bb40c99536297405d80a520ca2bbc00d8af70e9200644e28ab9046e03241a8835906aa2844563814126b201e420284bd226e02bc419853f0c7a216c5948ae90a022292064c01b15ee419457787490032271406480f181f62842064c0bb014a006c57b8ab90cba00644e2906515de08c42688ae3080a0df2012c507004902ee54d801b15ee00644e2906515de08c405d80c915d203c4202912881e32bdc1d788fa819302ec00c89c520ca2bbc11880c915b6278c0788785219a3db4057863d0b9503c600d8af7003227148328aef04621852064c1ab0a52243c0d740bb95364194577801b15ee1d2400c89c5046229741898507118644648408ae915b6439c569401b8032419405d840502aa2ae433c85270af22b4c54d83a10192006c11b83c32182408c2e5808d18263442064c0bb0cf2149c2bc8ad314ba066c0aa8ab915360e8400c89c509b618bc2e58228817702ec5089065029a2bbc00c89c5226e20c43f185271f922ae4064814104660dfc56990eb0a360da454d8ae9158e0e8487d40c98176284400c9065080a02945778fc91572149c4e2814d226e20dc3c288330f3a17441188a5d047a03cc54d8313171203c425e90cd15d20324101807915b610c43d681cb20c617e48e581271702098c24a849703f103ce1d68a9a81774194577814d0032271407d81a109d20c4a00cc0f314ba006457b80bb15360ecc07c811315de1d240088b7d014a0ac46438177154e2ae441a88310f2a21943f1913515a611645638c8d24aa0d5c473411381f200447d340f9953603cc52e801915ee03e427f850710de2bba07cc0f301f2006457b8a5d0766044c3ce88330266249c5774133817603cc52e822700320a7c57b4113810203cc1da862f15720ac405d8a5d044e006457b823f2206044c0e9820103322ba4057883d0de22bbc1e683d5190e292405286ed0db220d41a98795158e05d434c834d00f24bba07cc2b1154e006457b80f314ba02ec1138ad3226a1f9c41c89271ebe2bba079c08101e600641ea83bf073e2bdc05d890f0a462bbc1178249008214640998ae881e7006457b823f017600445be8a9b05622a9c06188f315a616dc1d482811cd628fc63a4019803229741e180f28033074455c8a9b01760eb409680f912ae006416340f98176074455c812d0372020415880f90082075a07cca9b07722b4c5538281079a074455c80bb081a31d41a98679158e11ac34c80f9133e36d20ebc23f010204247c5807083a3004498a41bd8016005413888988377166c087418f8afa063c137419f801234ea080c2cb02022ffa065c0cb01e106762f481dc832b065423a8477148506564d184731341022654d83fb02a6272c57f862515f901060208089042a09ba0c9c75b1ba5062e56482cc830f008c4f2418397d201ba0bfc0811271055633f83c106de149c06c83fc82a72e5c11d922a807f0b940bf82f3007d040e1e580cb02aa11fa066c511019903ce0088956819b149c54b8a4b153e040c0c58a950db62a643a4819d045613fc23a854909da20d441b842510321e140a989ff019a03cc03c8187151e12a43e340cd840a032c0668a8b15263a6c1fb84bf0d1a136c052415384561d2423a85491066216c41a87950342054c03e817503861f12081c18b152a13fc4da818302062a3a0c5c4ff031612cc4da418b8db62a643a4818b019603345458a9308c2109423a854283172a640748749045611d42a4883720b6134461c418782aa0f24115829f257620d406580cd10322a2c549936b2109060e0aa869107921b6c54c822b056e2a6c53e829f107e4aec54988350bfa032440c856d08c5040e54c82b7153603a44c882b115160f2c3008667014a1d6c36d819d047e1d24040836b0d32)) (q (ReplayFast.packedGroup 6 0x38c04a800519c2337c66e8cd909c604b2002c09507c6161c12e87b70f1e1ebc3ff87bb048a003401d80051a522dcc6a58d5b1ac211340868f6103d601a421587630132070435486ad0bae018401b40058b0e07140838c3b0fd201dc6ac8d49000a0a6c14b844d1a6a342c3d5829d05460082071cd5519b600e46a940dfa35a338a067c4ad001a16ec0658445087a33cc6668cf9020e125467b40cb895a111c2228cc7092a1952050c0a11c1d0326197832b076a4602063d10b02ae254a009c5d100260acc2af800d16fa004c15980d880271d6c00683db042202240538013039e1d9c34c85b11efe002c00b80c709ca033a063c00d1765004e5cf800d12d22df40098fcb01220ae2044c5a50c62029c044836f064e045c04dcb7d01b2026c3ea40898192004c5cf875b0b7e031c0068fa716fe0f6c607820f042604242c5863101b2237c4ae845f170a156c196844b1e8613fc236854f0111032636a8b7c818f031c5cf875b001a2dfc1ed826f0422032481683a50676073a064c75b07b608441078b9f16fe303c13780c9039e0cec1a140c9822e48842f3865317320e6a063c00d05ad004e0068faf0b1e2e7c5be80a7057e18d4256801305f60cbc206937b088a029c6968d1d16fe2df40118d290df6071c538859d01b1030669e81731bf502ee2578dfa814f1b2431883870fb20f72050ce591e323c4c01c8f1480ef30ec45b810b1a2d01b63dd80579df2397c53b8d3c80ab4bfc0d988c88043025421584290aaa138c1368cfe803737046b88e0f25ee3732008c01500ee1354037400d801a1474437800d8012006c01083cd014e0c0499e89f30042003400882b905560aa41e683d707b20c0499e805506e20db40c886b9151a12c440d40558042003400882b905560aa41e683d707b2029c180933d01760d4461c8d5d0d720dbc1b580cb09621b1c17180550f95006e006801105720a741e68021014e0c0405d801f088e10f429580e300aa4d4422284ad0ed612ac950801a80430024010404b807236aa010c00d06024cf400c8011003e0f641eb83cd0096112422384430572067c23083f70042031c2f182a7202a0284878806d10e206a49a8853080970f3400680bb06024cf400c80110096111422082b9033e232493d92ff08c20fdc14d802080970f341eb800d009607d407885a103e6069c256801110ea05244f3404b801a0c0499e80bb0022012c53588c924f60c0c97f404b803210f425680570b1a269c52d846104622e2c5264021936a2a64549874f174d0036004802105aa02ec025800d06024cf4008801f0bde17d40608d5b1cae3c5499c87af0f76107477b8447123e30e4297865721a20c644a192191cc10306060800900420b5405d8301267a03246bb88c9087a12b424a8e531b82041c72a40c9888e2322060c5f70012008416a80bb00960034180933d00220d4415983cd11d203040648447223634f40638c3881934b8c0648057039212b493d40c994c227c44d38a5b0df203ea060ced1087a111c256849511dd023e0fa893e8043003405d804b0c5618cc180802102fa1b341e6808f070607d402b8a4e811f186c1b580c1120a03241f34021817618cc006808f099214bc025862b06020044052837309be0acc1eb83cd02ce0a3c06f8021008e12642958a2d01f2194c2bc8a3281bf0e4c4a54021816e0e0c0578020811f1b0c63484de809718ac25480ef001a186c99e801100960234047859506de0f34060813325fd023e05d8011001a0c04025817d0c36007c09585ef08822274297808f079a037c060c36f0181037e066852b202a06741eb8870811f02ec1808c2b01be0f340f680cd178614aa025c011001a023404780bb01de18cc1808351014a0f341598363129603e41c1802126f6012a047c1010bbe003400483cd07ae0acc180933d0256131c1478529011d04ae99e80f2820300343198301079a0dcc462933d01d604ac079c4a5033d03be0068011003e17b42f98709123e14ba05dc0110d96050c08080f301de10c422084430bee004418083cd05663fa405d4143801a03ba080c011044903ce008822501e60f34077933d0bde155c0b78301018d03ce00886ca81df004420240cb891e1af2063c9f3088e0402047c44513e60332036c5f90c6e0f9403d857902a1004e1a883870c62004c98393090d2a240c06c40138be2007c15c87510026223c36b40138e0e004a025cd25079a0c04699829b19e9006e532818c801b0644006875f06da0dc431580f2801b1344036804b047a0f341b6875f06d200343e8837109b22a3432f801b2032292c159818506a2055432f862b044220b40528721153101b60c2808120ee012c1b6800d0fa20f341b4837105661d7c11e806d09a20552036c6b30c620e2420f852a80a709dc03683e0809713641b6800d05660f341b48371047a02040c2831d018e13ec040831d018e02bc3e882f70cbe008455d400d810241dc1b483cd06da0dc411e80810286134402984d9030a012c7f280af001e0acc3af80a50042003421c85e704a6182c3658be0801b0acc05780a500421d7c0aa80c500963f94005800d01dd008655b89b901962a82006c00b0cbe003451583971faa1cdc5b1808f02661024010400d8432003c00681b720421b2c0d840ef9fca02bc159875f09d60fa430580ef0cbe03ce2c982a10bee) (ReplayFast.packedGroup 6 0x39fc12880a88087029c01a8e7f0bc61f54293857910e900d601a8ed1008618c40248fff006a3b4402186310092002402240498b5a16ac4819350808b34f40068ebb004e391c02180a71df621a43da8849005e1a9c17985870b1618c44b686cf0d7e1bd4264871b0cc218ec77a892f1d39010e0068ebb004e391c77c80430d4e011477d82f3009237ec3df87b50fbe0144026800d1d763be40138e47009237ec3df87b51092010c353851f008a3bec17981eb1dea07dc8ad8e9c809b01340068ebb1df2009c72380491bf61efc3da87df008a3bec17980430d4e0146198835f00120302026c045001a01240138ebb1c8e010c353851f1df60bcc6fd81eb01923bd2024c4991dea003402280491d76009c7238ef91df60bcc3eb87b5109218e48d64049804e391c01781891a7a03f40234045895e00d476887150b26010c0228e9d061601241988a570d761b14297895c8093003475d8ef9004e391c6fd87bf0f6a1f7c17880430d4e0d72022c00d1d763be40138e471bf61efc3da87df05e2010c353835d1bf6003475d8ef9004e391c3df87b10eca00d476887150b26010c353851f0666397c19e824f0c3618ac31985c30542067c2cf8b3b1159010e052800d1d76009c72380351da2010c2c9810f1d3a0b6477c84971dea04442578dfb0f7e1ebc3db8f930f1e2c441ab91e28087003401dc96b014900d60068ebb004e391c14a82eb008a3bec01a86f500763be44b58bbf161100ee01a8045001a3aec0138e4705d600ec31886f51df6003475d80271c8e040c69e8bbf10d100ee01a803b0a4e3bda01dc0271c8e0a540228efb0b0e003475d863104b21edc3be87af0f82315c54d803b1de6110c6d181891e7900ee7de886706f218040214035804e391c0228efb0b0e003475d82eb052a00d46d180490c621f549a885d5089200ec77b8e9d1ffe009c006839f1d76391c1758efb0df62c0c19781170c62026a024c0271c8e003475d82eb1df20a5458487b5109201144b580351b463bec22488871ded00d60138e47052a011477d80f50f5e1f040248fbd1de61edc3be8035009901261ba8049004e391c0228efb01ea1edc3be87af0ffe024c01a8295073e003454d80b91e7a466c0dc8ef71f4e11041d58ef3217a17fc70e4049804e391c0228efb01ea1ec43b28587001a186c3188ef912d6067c2e185a71756397a022c0271c8e0a540228da30092003475d82eb014e3be458487af0f820a1c77981890f6e1df4026c4411e7a3bda024c045004e0dd41bb8e9d06220e7c13f84a70ac901160138e47001a3aec17580a71df20a5458487af0ffe110c77984491dee461427184971de900ee31d917d007642ba021c6a90d5a1abc2414027808a01a40268e9d009202040748045001a3aec5fb8efb004e397c19985b30fa61f3c3bb87bd235e34f44138516804f003475d804d1d3a0b6c01381270092018402192ef018201440358baf0116400a035c049004e010c9778d3d008a2fdc026800d1df225ac052841701163c9c775405180920204501404d80920114183804d056205b2026c045060e3d3c77c80270092241c0268dfb00a234f442292ef01d2368c0068ebb1cbe01648d78771039e07dc8af83df1dea0e04086849f1cfd013602681e0809301140248069a3ca37ea028c045060e003475d812103763bea024c045009210d47a74049801a3aec0228bf71df60bd403082b9053a049c77c896b23d234f406080a5082e0d842a38eeb0fb63c9c0364027808a00347bd8321004e09841ea83bf07a62e344d28337063a25ac05288cb114e136c069402784c203dc07f80fd1a7a3dec77c800d1d7601141908efb010201446fd815f1dea04744b580c1082e3bac17a8049049a0c1c74e810b0226397c03a8f79131209ec0398027109d014618f8366808b01147f28da2808b01840098045174637ea022c00d1df201a44b58efb23d234f40578ebb1da20114093805102e601ac73f8299149622cc50b9367143901ae8f48d3d0b2e3aec03088df0dea149c77b813f0aa501a605791e91a7a165c0068ebb1da201140308f8f1bf603040288131091e02bc422878b0ef6105c775806901061c345258539053239fc182891080d3237c4fb8e7e80c300347f28da300c204645fb90d71f1e0244768830f1bf629d40e18e9d1cfe0ddc14c8a9125ce292a030c6310c5618cc7e891e912d6002c04881ff0149011617782ed1df63e3c6fd403b852a025a01bd11b0d0500160048004804300348bf92f708d605e2003c06b008a021c0ef84d104d50016222843d088e003406584ad0b7635b406780370b0e09743db80050042341c14b8006804335b42c3825d0f6e1df43d787ff004200ec14b8d0d020e1254685403b897602d40e28d5b07f23432010cce1199e176c216849519bd001e6aa8b6d19b500162f181b5088e12b46b6800d0b76033c0658005006e161c12e87b10eca1ed442487b70efa1e3c222843d0076171c24a80e300c2356466f8d271ac233fc01080071ac61abc2d384770b850186006863926161bd43ea8061020e037c20640619a5246b46b3403b8bc6111421e85950aae187201bc445087a00da002c4ad001a16ec0658445087a001401bcd690582355c08384951ac9008631887d5250e278a002c447095a35b400685bb019e161c12e87af0ffe032c222843d092a))) (q (q (ReplayFast.packedGroup 6 0x25a2039c075001635dc033804b0ba201dc86f8d7102de364c17880a5026e01cc47140778ba2012c1f7927a80eb1744035c04b07de067a005c00b00960fbc93d819f00d602044134073892e36aa035c00b00960fbc93d838d033d002e99e920d1986029c6d8806b1b56012c2c88265001645bc92b406d85ea46ca035cd930b4a35c402585850d621a9c039406780d601b479d806700da01ac7c785a511c501ce08d925680db35c40068d9302e6330c035816b12d201b408f8d9280db01ac033811924f901ae02580671aee00346c9835911d1019e0048066807b012c6d88585007a0bcc3eb87b70f6a1fd4424806909323d8c6b8406780960fbc6618067001a364c0b98d7124f635dc6c9804b0b12029c6d882f310d21ed4424849900d336c46458daa80cf00346618d9302e62e8c6b8404b9b4612ac6d1804b1f5e35da025cdb11b4612b46b88da3094a12540258dac80c300346c94053800e165c8ef4045803a1452003c2b7000e0114029844300cd014e034800d00120244035844b0ebe014c83282b70d96001a029c5ef0bee17d402282b7003e182c88e846300a610c4109821d00c101ae15b8007008a1104033cf2300cd01a60038045087a3c8c15b8067a0ca1b2a030c00d126e0d1c3298983126a0f6a003c009000d017e02882f5038a34ec09884950f1e27b442e8639020e2e8478740519a9a00bc20a8cdc800f011430d800d0c6618ac02885f7088e3ebc25284ad000e35b411088ab0c62167c328847b043e207c255845b0b0e08b40028e0f02e60bc40e288170f6501460228631033d0116319862b001a01442e38009012217bc2568445087a125420180450bee222c0038221115614e44ef84f70de60e142da404580c2408c028805f0b16011202fc00900a217dc15b800d00ce125422284ad0806001c832834f0d9629e402f864280cf171c048406180a217dc00684ab0b8e0244315863323c2133c4a5405180122eac30586330bee0adc00f800d0122222c2ca84a5095a10f400385ef1856088410c8213043a15ec028808507b60d341ff83850e661f3202bc02711d2395a028c0510af5013e0269287080901363c48faf0956165421e88cf004201349a885fb254600341fa89e3269a091c09184c507aa1322026c01f009e045c5f989e2804312b4003800d00c2248c10481b5010203a402b844709560cac01f8595087a17c40108abb114e2cfc10682b5128a25344a8891d116a006c5c5817126650086003800d0bee12ac195803f0d4e2d64003843d001a01844918209036a03a42fb8057088e12ac195803f0b2a0134010877f00ce01a454d4067836a0034033404d801a3654471804d0efd01a6003843d001a01844918209036a03a42fb805709560cac01f859500421dfc2398aff00cf01342ec40219cb200847444061800e17dc02b84470dea0034255832b007e165400f8061088a4a1c2f88479167e00cc55d88e300ce170472c8f151e323aa470781c50269019e4ed894115350186003800d21d5015e00380570bee056c00680d880af001c22383c509ce01c2003d06500ae18c402b85ef001a12ac195803f0c36254415b85950a12001c051800500f2019c4dc937b157a1d045468ab7004a3f8c35a806080cf096c4c384de80c3224c5274007887a0adc00684ab065600fc7918c2b000e003435a937b0009015e21e800d09560cac01f85950ac64d1c46788df088a111c02b8b9510de03a43bf80b7137a075402fcabd156e140455a4057888e11142ca88df268e10f400684ab065600fc4378479016e075402b823703de2a3432b806100be00247f1405f888e165446f84450cae21bc02f8ab680c327744ec850113ad017e8b5807d0009015e222843d0b2a4d1c00684ab0656111c46f803f10de11e405b81d50a6900fe255800d095a00fa028c53916f5013600692c908c2083491e873b11f2229c1a4817e808b16bc5bb82068087138494b88fd0a06298201dc5c1014900d66ae86af1a4900be25680278012010c006802f12d6164c01a8e7f0bc6009c8518fc310e611840488bf101ae237a013c03b001a3aec02180351cfe011401387af0f76013414e82a300ad01360da800d0ba60ae400a875f08f900be01780a4804f010c77c80271c8e003475d80351cfe06d428f8b4104ba4ce46fd818900ce34f2022c0351cfe009c72382eb05b23b441c08e9c807700bc021800d00761cdc3968735005e00d473f81b5001a009c1c982a12216123c16a8045214e4da43d38091071e019c19240458086009c723851f1b46125c25784a71dea37ec4e98ef6805f010c77c80271c8e003475d80351cfe147c3538045005e232c24786470b26186c488859f0b86211c3dc8b41017501160068b990c562e7445380ab0b26112c38992a2805f010c01a8e7f181600bc3ad85d30bd603ac00a8f4318ca067a017c02f077a3bea017c0351cfe0a8c14e800d1d76302c2f181b500863be40138e47005e4da45f4897503121f5c3d787bb12ce015a017c00d00863aec0138e4705e63be401a8e7f0546397c2d3829d0d4e147c1448045005e06243eb822d0f5e1ed40cf861b0f7621249a880571916462477a402f801a3aec0138e47006a39fc151829d00863be4605817d26a2110c02f802f0fae1ebc0cf87bb242e015a017c0270086391c0178d3d0093485c0cf4045806a) (ReplayFast.packedGroup 6 0x138c704404d9cb2045471a400180020132044c0010329011600080448027004c09240878002068a042c0130635020600080b280ff00040c74079802604ea03bc001176901d600080d880e700042924071800214d2036c01305cd01ae00984a080d3004c3b540478002011a033c0130d3d01960098b3e80c70004202406180020cda02dc01309150166009848880ab004c44d4053802621da027c0010571010e00089d8807700044dc402d8002276a00fc0011355004e00f8001801a004c000401b80862bb447e8ae680270adc0ad80128003249c000800909ce013a000c2b70032249c0008081003611cc507401b80a6249c02d8a99005a006c1cf895717d900b6493804f121600b200dc4cf124e016c0278001056e00640298055044e02bc00480a5029a00ec015805915ce018498a801b156e0d6423d401b8036249c02d8053010208fc15883d5262a0ee40848ab70f0605841ac8b6080c32eec57940598102016202dc001056e11cc00c4059a49e1444174402d8102137c016845080ab11cc52d405380a6249c06d804e80a7002451b404f88ce000201ac27d0d460b12016c60f0c261562011c00d000e00b415c8fa7009e178c60582a7006a0ab47a183f71f8610f44108405001a3e9c0038019004601544da8a99151e28d441a8837103221448428621152a2f2435c866f032500d6006802d009e001c7d3801913c6035c01a88df0b2a0152027c00d000e3e9c15c80191782278c2958035936a2a4c2ba8a98805b003415b80190002002411f8fa71f164c6a00dc01b005a3f947d78052805b0adc2cb801b254617ec2f0820d26a20024222844920e24c7c11f805d033d006e2cb802c80030034000400b91d2009a000c01b095e013c00480350016009c00082b711d20bcc5d4815b1779013e01a800b0012232401a80090016013c02c923d0d49016600d8499006a002470b800b004e029c72d801b00020adc72a86a500b6174409c86a70112073c17f83091c59013e01a80a71cb6006c005802700020adc02c8e1700c204e42e884990d4e1b3c35f81cf1caa013c17f82a7015a38b2030c0350012002c35240598546013e005803500120adc35280610ba1006e00480350016009c000801b025e370405387c311d1006e01a801b0016009c000800902e623ac67a40358016009c000804f00b21bd44ab801b0016009c000800923ca2fdc0978bbd02e600d4458405980b2002411f8fe51f1501660058001004e013c0cf82e1111a101a027c00901020adc05385a50b22039c98f933b0d4e02f428288b10dea4d4201fc5c5025e092c5de401b8036093400482490102249c4ff804f007e020402c8a150b9227c202cc081141d013e00d9315204500b6004823f00e23de47c5401b80120004040801b005a28544ab93151406075c38a87c2805b020400d89f113fe00fc2e48a0f005a1124437402d810227fc01f85c9141e09041d980091f16287c4378a5909fe143c5988746803702044ff8001007e13a450a80c3172616a2005c00b0036163c256800100120adc07480a70fda3ebc01687c300b2013c67a8e17235e1dd43c6849523563952027c0a7056e163c3f68faf0f860164004802d00c6357c252804f1ab5018e7d782b70b1e1fb405380e900c6398c8d787730f6206d422381ad04ad018e07485871335016600480e919ba37046e382c100b201fa005cfaf056e0004256801b0012018c6e080a70582111c0058cdd10d21edc3be80e9124a06d46e64063814e00240b98cf51abe1294534804f892a00e46ac401b9f5e006c22384ad001241c490d85a9011e3e9c066401b80123ebc256800101020adc223800b0036013c031817313fe207c14b81b51d12105c7414063856e002c0048d5d001233d407492f7036a3422027c00920e20adc11f83d51f160174042855d0a721c2c4ae401b81d206d400d400180ca013c03180011c69019615b85d102b61b3c36840018012349415b80e91d92266420e8583088e1294017800b013a0002027c1b51cda002415b80631c6a013c14a84471d66056c4cc406380120adc7d7899910c64932030c4cf00dd013e0da9332809712bc094403f856e0062015c0090056001c771804f25fd00f60b98884805700f401584471b3d00ae01e802b1f5e00f601e8e4125fa47a469b403da5fe3b4c2c480e901fa367c63381b51cf100ae006820b1c8234dc01580af1d6a001c21e8edd1dc6025402780ed036a39e41c480630bb61de417882f3007e0dd416383111dd100c60a5832f06560eec0b24011800e002e025800b1aee16241f7818900ce00c4008806124f617443538268802300446d8800b1aee0bcc17c8d93079a366a018c011007a02041e280d1006100f6008808d20ee1bdc018cd93001635dc6d788e300790046008804b0016288c6bb40118022002c02583ef0b2600c429588df0e2600da018c04b07de290438a857300c9004600680730d4e01ac0188cc30096002c6bb858900ce0fbc6c980751b620bcc43487b524f621243ef81390d7e1b3c034835f04f21304227916f09320cc40728d7f00222f9c6b8806d1b1d01d6353803100960fbc053927a8063002c6bb80670096437c6b8816f1b260bc40188497026e36aa018c00b1aee0bc4025858907de06240338db1007a12346d780311b5501ae6d38073009601ac2088cc309b6)) (q (ReplayFast.packedGroup 6 0x17844704015800e0fbc2238001005e0efc0fa4013800e237c2ca8874801f0014006800f0e624d8a007c003001a1fac00282af0432084c07080dd00aa01e427d8447018a015406e80e1043a01640b2801280170014343800d000a0f047e982130eae17e42938003030e2f2400e40058006002c003800f0be217e400283ff00a610043ab802500cd00160038077001d000e00180210015000e00180070042235c2cb92a326a217ec2f08005009e11845fd4005801a001c00191e90042235c2cb92a326a200141918015135900160018005077e165c5d18f79254100160018021000e4d4498f80f30009005611e86b5032e1f1c0ac827d055e013a002c007000a0cfc010800326a24c7c2cb85fb0bc247a4006801502d6194423d808b043e017c22d4015800e001419f8021000e000c9a8931f0b2e17ec2f091e905aa0064006847b1a76022c328821f00a212544fc89ed02e6041c6a840058006008400385970bf61784951845c8007006c0068003077e4bc2001c0210032001c0068003088a2f8c1da83d507a6157c331819e8007006c01980190006111c023806121f1000e004801b004200340018145095a137c3ad83871196067c4fe83a30046005404a83b50305000e004801b00660b540108019000e00341978017076a0f541e991ed0abe00b433184b509be10f400086a70b4602844b2881f000604148c78004803700242c9800700424a8c9a888df095612bc2538033001a013c01b801b077e08dc86492e5005613ec01483250e5e02fc15788d5037a19a200dc0210032006a01bc007009e008423285e10956129c16a800708c20cfc02b40338042026a016c23d001a005c35a87c70cd100ae062814680430074003802101ca013a010c01d000e0084012c617009d0086010870b0e221c5400e85f90be2149c003846300ce00540278c0900dd008600e8021012617e42f8800d0a4e00cc03280d5039a2d92010c00d0c06137a00ec00f000e003400e4019800e0034027801920d2003c00ec3c100ea035a00cc007009e0064834800e8033001c00c83b526a2013c2888069003a21d4037401d800e007200cc0070a22003400c9073189e451422c88d717cd0066288800726a200340048069260e233c00c84df25f6016c0a287c703010066288800d0eb60f6c107805b0a8e232c0348181093213e200bc00d0656002e0038017001a001c2af8019001e0024811809500162f0446f8595003f023c013400b801e002c04a88d32239002e003855f003e00ac00c80211576002c294802480170034005804c804b003c2cb826123ce0092015c00f0b2a111c22284ad004b027c0464021801a00940108a79175212b401781410082023a012c00d005a29e45d484ad028201045de401f800e157c00c800d003e0094015802d8b2e417c7dd8bbc805729e4256807f17790096006802114f212b403f80a305e62322010c00d0b2e479c82f8fbb13320bd4097401f95764194003855f0032002400f8a9b1822024457f401f800e007c58d802d163e0094537401f800e1d142e0862110aa20e401091370a96007a010cd5d001a29b40218b1d01622eb41d9807d002200ac58c8a270892110c0b481fa803341940038062802f164c19e80c6801f003c0039065067d003e00680212046003c01b80170e221c2c00c8a79095a00241e9814f0a72100c960805c8033003c00b871710de006200bc0170b2a162c2b0855d004200340cf84031275005e010800f006e408c003800d0bf6178400b803914f1005e00385fb0bc2005c01cc4ad008e242200bc007001e008446783d507a64a8c2fd800d007200ec00b8399059e2d2c04c8009032e04f200bc03b000e11149a8801700120e1c213403b800e003c9a38021119e48d42fd85e125460f544ae849309fa13148e0850d076e01c201cc007001e00841ea895d0bf6178401c84c30e7100e6010800f000e408c01b88cf07a648d49a8800d0012157c02e805108b6190c4f68039103d00de38a803e801f003c01b85950b16001c4679351004200ec1678017080e067a01dc0370b2a162c0068096806f001c01b902311be00ec25284ad088e02da01dc007119e00849a388df166a0034201801d8abe067a007d023001a00dc01080070a4e17e403d803b0dc2014c373818b05a2003c00e889904e6013a01dc947006f408c01085930c96129c25584af008a142c01b803b0ac9011601f85f101061c342538007091e164c042806d069e011201fc007091e164c95183bd1fe100ee05384470042067c003848f0c96164c006840300d6237c59a4021a04600ec26c80a5095202742ae858b0042009c025800d009200fa04ec03b004202942a6809d000e00343fe855f12ba04f4262819e814b21bc01d40a3800e1744006819f21be266204ec4d70075012e01d84d70076001c0068a3b1f4d00ee006803b2046012c00cc007003100ee004800d00763d3c7dd91e7004e00fe01f89988077001c006815300330064558803b0aea2ada04dc007119d026600388df26a2085c1a2815d07aa257204bc403033d0256003804e812700341098fd28123170497a408f933223241f88bbc806314a4018408d800e17ec951898c8117111c0cf4033800e19ac383806b00ed000e53c82c11c1a383c7058dc10afe322c42c885f10161ee44299207000600cc0138649087e) (q (ReplayFast.packedGroup 3 0xc2688007004e3bf404484a902e637fa008c41f083a009a007c003001234ec260800d133212dc00780111a8234fc25484a7025e2ef408686390902204c5d040118006002469d84c1001e12dc2c084191ab6356422484a9094e004466e8bbd12c2483a007c003001212dc6b38d431ac612a42538ce312c635aa002c00309a2133c00480050016001c04389f9129201cc03e8d5c800b002c0028003000e003400783bb03524a342ad85950b26165c018400f800e013c294800b0026003c15482ab0012001c9a880050006003400a80170b16165c015801908c6100454480348033171c0cf40178012002c00385fb0fda) (ReplayFast.packedGroup 2 0x8328001000e002c2af40018012002c00393510006003400084370a2217ec03480810b26165c00f40018012002c003800d000a003c0008445095a12542558642801f000c004800d133234ec260800f0022004c20d8a6b1e2612a42538e0f177a043401e4013801200344cc800f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30070 : (runProg 6 (evenMask 217) (s30070,get4 s30070 0) p30070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h20 h36 h84 h86 h88 h96 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30070 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R (R Z4922 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,Z6284,Z1809,Z1809⟩,⟨(R u63 Z2815 63),Z7136,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z172,Z3883,Z172,Z172⟩,⟨Z1025,Z5185,Z1025,Z1025⟩,⟨(R Z2107 u42 42),(R Z6604 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3007 106),Z7450,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4224 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1316,(R Z5337 u86 86),Z1316,Z1316⟩,⟨Z2351,Z6782,Z2351,Z2351⟩,⟨Z3200,(R Z7776 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u108 Z595 108),Z4684,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1478,Z6036,Z1478,Z1478⟩,⟨(R u49 Z2544 49),Z6933,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z755 79),Z4967,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6428,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R (R Z2882 u24 24) u54 54),Z7198,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R (R Z5208 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2171 106),Z6659,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3062 127),Z7596,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4264 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1332,Z5628,Z1332,Z1332⟩,⟨(R u106 Z2387 106),Z6820,(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z633 15),Z4747,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1505,Z6091,Z1505,Z1505⟩,⟨(R u49 Z2595 49),Z6992,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z793 79),Z5050,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6500,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u49 Z2930 49),Z7245,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4100,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1260,(R (R Z5239 u20 20) u84 84),Z1260,Z1260⟩,⟨(R u108 Z2217 108),Z6722,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,Z7657,Z3106,Z3106⟩⟩,⟨⟨(R u106 Z498 106),Z4368,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1376,Z5859,Z1376,Z1376⟩,⟨Z2454,Z6844,Z2454,Z2454⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z682,(R (R Z4779 u20 20) u84 84),Z682,Z682⟩,⟨(R u96 Z1539 96),(R Z6144 u104 104),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u36 Z2664 36),(R Z7046 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5072 u20 20) u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z2027 u104 104),Z6555,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2987,(R Z7379 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z343 79),Z4172,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1294,(R (R Z5299 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2295,Z6744,Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z7714 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4468,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1420 u20 20) u32 32),Z5984,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u113 Z2527 113),Z6870,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z709,Z4878,Z709,Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6207 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7108,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z738 15),(R (R Z4929 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1815 u100 100),Z6311,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),(R Z7145 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3922,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1063,Z5192,Z1063,Z1063⟩,⟨(R u106 Z2113 106),Z6616,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3013,(R Z7471 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4236 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1320,(R Z5393 u86 86),Z1320,Z1320⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6786 u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u118 Z3211 118),Z7784,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z603,Z4700,Z603,Z603⟩,⟨Z1482,Z6056,Z1482,Z1482⟩,⟨(R u49 Z2551 49),Z6942,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3412⟩⟩,⟨⟨⟨Z35,Z3745,Z35,Z35⟩,⟨(R u15 Z760 15),Z4976,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),Z6452,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u118 Z2886 118),Z7217,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4052,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R (R Z5220 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6671,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3075,(R Z7615 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z460,(R Z4296 u86 86),Z460,Z460⟩,⟨Z1337,Z5699,Z1337,Z1337⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6825,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z647 79),(R Z4752 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,Z6104,Z1509,Z1509⟩,⟨(R u49 Z2610 49),Z7006,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5056,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6520,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u113 Z2946 113),Z7254,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,⟨Z1268,(R (R Z5245 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2235,Z6728,Z2235,Z2235⟩,⟨(R u108 Z3111 108),(R Z7670 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u106 Z503 106),Z4400,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1389 u95 95),Z5868,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2478,Z6850,Z2478,Z2478⟩,(R u63 Z3267 63)⟩,⟨⟨Z691,(R (R Z4783 u20 20) u84 84),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6159,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2694 u100 100),Z7070,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z915 u86 86),(R Z5087 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u36 Z2036 36),Z6567,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2991 u42 42),(R Z7416 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z353,Z4188,Z353,Z353⟩,⟨Z1298,(R (R Z5304 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2313,Z6751,Z2313,Z2313⟩,⟨(R u127 Z3162 127),Z7731,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z562,Z4508,Z562,Z562⟩,⟨(R u96 Z1426 96),Z5996,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2531 113),Z6880,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3324⟩,⟨⟨Z716,Z4894,Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6224,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),Z7117,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z743 79),(R (R Z4934 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1822 36),Z6336,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2847 127),(R Z7157 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,(R (R Z3984 u20 20) u84 84),Z194,Z194⟩,⟨(R Z1074 u86 86),(R (R (R Z5196 u20 20) u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,(R Z6631 u104 104),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z7571 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4244 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1324,Z5495,Z1324,Z1324⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6807,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u118 Z3218 118),(R Z7819 u104 104),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u108 Z607 108),Z4716,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1492,Z6068,Z1492,Z1492⟩,⟨(R u113 Z2571 113),Z6970,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z767 15),Z5032,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),Z6464,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7226,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨Z261,(R Z4060 u86 86),Z261,Z261⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5227 u20 20) u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2181 106),Z6700,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3092 u44 44),Z7631,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4312 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1341,Z5828,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6830,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z658 79),Z4764,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,Z6125,Z1519,Z1519⟩,⟨(R u113 Z2624 113),(R Z7021 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5060 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,Z6536,Z1989,Z1989⟩,⟨(R u113 Z2955 113),Z7264,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4128 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1286,(R (R Z5254 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6735,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3115,(R Z7690 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z518 15),Z4410,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,Z5918,Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R Z6856 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z695,(R Z4795 u86 86),Z695,Z695⟩,⟨(R u96 Z1645 96),Z6172,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7096,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,Z5114,Z960,Z960⟩,⟨Z2040,(R Z6576 u104 104),Z2040,Z2040⟩,⟨(R u106 Z2997 106),Z7433,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4196 u20 20) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1302,(R (R Z5308 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2339,Z6755,Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z7740,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z577,Z4634,Z577,Z577⟩,⟨(R u96 Z1439 96),Z6008,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2535 113),(R Z6894 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3351⟩,⟨⟨Z720,(R (R Z4904 u20 20) u84 84),Z720,Z720⟩,⟨(R (R Z1737 u38 38) u42 42),Z6248,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z7121 u104 104),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z748 79),(R Z4947 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1830 36),Z6404,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2855,Z7190,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z207 1),Z4002,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1084,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1084,Z1084⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6643 u104 104),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3051 127),Z7585,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4252 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,Z5577,Z1328,Z1328⟩,⟨(R u102 Z2383 102),Z6815,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3226,(R Z7831 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨(R Z1496 u95 95),(R Z6076 u104 104),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2575 113),Z6982,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z788 79),Z5044,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1906 102),Z6483,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2920 49),Z7237,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z272 u38 38),Z4072,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5232 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2203,Z6714,Z2203,Z2203⟩,⟨(R Z3097 u44 44),Z7643,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z489 106),Z4348,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1369,Z5833,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6838,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3255 127)⟩,⟨⟨Z671,(R (R Z4770 u20 20) u84 84),Z671,Z671⟩,⟨(R u96 Z1530 96),Z6136,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2635 113),Z7041,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z886 u20 20),(R (R Z5068 u20 20) u84 84),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2016,(R Z6543 u104 104),Z2016,Z2016⟩,⟨Z2965,(R Z7275 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4144,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1290,(R (R Z5288 u20 20) u84 84),Z1290,Z1290⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6739,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3124,(R Z7705 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z543 79),Z4448,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1410,Z5960,Z1410,Z1410⟩,⟨(R u49 Z2518 49),(R Z6863 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z703,Z4822,Z703,Z703⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6195,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2717 49),Z7103,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3578⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R Z965 u84 84),Z5179,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2050,Z6592,Z2050,Z2050⟩,⟨(R u106 Z3003 106),Z7441,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4204 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1306,(R (R Z5312 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2344,Z6760,Z2344,Z2344⟩,⟨Z3193,(R Z7751 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R Z589 u44 44),Z4674,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1456,Z6020,Z1456,Z1456⟩,⟨(R u113 Z2539 113),Z6913,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3372⟩,⟨⟨(R u15 Z726 15),Z4917,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1770 36),(R Z6267 u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z7127,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R (R Z4923 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1812 u100 100),Z6292,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2821 63),(R Z7138 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z178,Z3885,Z178,Z178⟩,⟨Z1026,Z5187,Z1026,Z1026⟩,⟨(R Z2108 u42 42),Z6607,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3008 106),(R Z7454 u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4230 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1317,(R Z5339 u86 86),Z1317,Z1317⟩,⟨Z2352,Z6783,Z2352,Z2352⟩,⟨(R Z3201 u54 54),(R Z7778 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u108 Z600 108),Z4692,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1479,Z6040,Z1479,Z1479⟩,⟨(R u49 Z2545 49),Z6934,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4971,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6436,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R (R Z2883 u24 24) u54 54),Z7199,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z227 65),Z4040,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R (R Z5214 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2172 106),Z6660,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3063 127),(R Z7598 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4268 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1334,Z5643,Z1334,Z1334⟩,⟨(R u102 Z2389 102),Z6821,(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z634 15),Z4748,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z6092,Z1506,Z1506⟩,⟨(R u49 Z2596 49),(R Z6994 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z5051,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6504,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u49 Z2932 49),Z7247,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4104,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1262,(R (R Z5241 u20 20) u84 84),Z1262,Z1262⟩,⟨(R u108 Z2218 108),(R Z6724 u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3107 108),(R Z7660 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u106 Z500 106),Z4376,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1382,Z5863,Z1382,Z1382⟩,⟨(R Z2475 u44 44),Z6845,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3264⟩,⟨⟨Z688,(R (R Z4780 u20 20) u84 84),Z688,Z688⟩,⟨(R u96 Z1542 96),Z6147,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2669 u20 20),Z7050,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z5074 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z2028 u104 104),Z6556,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2988 u42 42),(R Z7382 u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z4176,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1295,(R (R Z5300 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2300,Z6745,Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z7715 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4484,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1421 96),Z5988,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2528 113),Z6871,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3317⟩,⟨⟨Z711,Z4879,Z711,Z711⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6208 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7109,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z739 15),(R (R Z4931 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1817,Z6312,Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z7152 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3976,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1070 u86 86),(R (R (R Z5193 u20 20) u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2115 106),Z6620,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3018,(R Z7473 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4238 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,(R Z5404 u86 86),Z1321,Z1321⟩,⟨(R (R Z2370 u38 38) u42 42),Z6787,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u118 Z3212 118),Z7795,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u108 Z604 108),Z4704,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1483,Z6060,Z1483,Z1483⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6943,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z762 15),Z4977,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),Z6455,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7218,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4054 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),(R (R Z5221 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6672,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3082,(R Z7617 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z470,(R Z4304 u86 86),Z470,Z470⟩,⟨Z1338,Z5823,Z1338,Z1338⟩,⟨(R u106 Z2393 106),Z6826,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z648 79),Z4754,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,Z6108,Z1510,Z1510⟩,⟨(R u113 Z2621 113),(R Z7016 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5057 u20 20) u84 84) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6524,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2947 113),Z7256,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4120,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1282,(R (R Z5246 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2241,Z6730,Z2241,Z2241⟩,⟨Z3112,(R Z7672 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u106 Z504 106),Z4404,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1390 u95 95),Z5870,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2479 u44 44),Z6852,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u63 Z3269 63)⟩,⟨⟨Z692,(R Z4785 u86 86),Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6160,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2695 u84 84),Z7071,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z917,Z5110,Z917,Z917⟩,⟨(R u36 Z2037 36),Z6568,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2992,Z7423,Z2992,Z2992⟩⟩,⟨⟨Z357,(R (R (R Z4190 u20 20) u84 84) u86 86),Z357,Z357⟩,⟨Z1299,(R (R Z5305 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2318,Z6752,Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z7734 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z565,Z4512,Z565,Z565⟩,⟨(R u96 Z1427 96),Z6000,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2532 113),Z6882,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3325⟩,⟨⟨Z717,Z4897,Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6231,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z7118,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),(R (R Z4935 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1824 36),Z6339,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2849 127),Z7159,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3986 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1075,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6632 u104 104),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3045 127),Z7575,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4246 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1325,Z5562,Z1325,Z1325⟩,⟨(R u106 Z2380 106),Z6808,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u118 Z3220 118),(R Z7820 u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u108 Z609 108),Z4720,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1493,Z6071,Z1493,Z1493⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6975 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),Z5035,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1900 102),(R Z6467 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7227,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R Z269 u38 38),Z4064,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5229 u20 20) u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2182 106),Z6707,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3094 u44 44),(R Z7636 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z483 u42 42),Z4316,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1343,Z5829,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6832 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z659 79),Z4767,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1520,Z6128,Z1520,Z1520⟩,⟨(R u113 Z2632 113),Z7035,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3491⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5061 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1990,Z6539,Z1990,Z1990⟩,⟨(R u113 Z2956 113),(R Z7265 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4132,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5255 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u108 Z2274 108),Z6736,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3116 108),Z7694,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4412,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1397,Z5938,Z1397,Z1397⟩,⟨(R u49 Z2511 49),Z6857,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z696,(R Z4798 u86 86),Z696,Z696⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6184,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7097,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,Z5167,Z961,Z961⟩,⟨(R u36 Z2047 36),Z6580,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2998,Z7434,Z2998,Z2998⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4198 u20 20) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1303,(R (R Z5309 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2341,Z6756,Z2341,Z2341⟩,⟨Z3175,(R Z7741 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z579,Z4636,Z579,Z579⟩,⟨(R Z1444 u84 84),Z6013,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2536 113),Z6905,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3352⟩,⟨⟨Z721,Z4907,Z721,Z721⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6252,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u118 Z2790 118),Z7122,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z750 79),(R Z4948 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1831 36),Z6408,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2859,Z7191,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),Z4020,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1093,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1093,Z1093⟩,⟨(R u106 Z2167 106),(R Z6644 u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3056 127),Z7587,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4256 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,Z5581,Z1329,Z1329⟩,⟨Z2384,Z6817,Z2384,Z2384⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z621 15),Z4733,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1497 u95 95),Z6079,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2576 113),(R Z6985 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),Z5046,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1923,Z6484,Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z7238,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z273 u38 38),Z4076,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1235,(R (R Z5233 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2204,Z6716,Z2204,Z2204⟩,⟨(R u108 Z3100 108),(R Z7645 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z491,Z4352,Z491,Z491⟩,⟨Z1370,Z5853,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6839,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨Z676,(R (R Z4771 u20 20) u84 84),Z676,Z676⟩,⟨Z1532,Z6139,Z1532,Z1532⟩,⟨(R u113 Z2636 113),Z7042,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z887 u20 20),(R (R Z5069 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2022,(R Z6544 u104 104),Z2022,Z2022⟩,⟨Z2966,(R Z7277 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),Z4160,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,(R (R Z5289 u20 20) u84 84),Z1291,Z1291⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6740,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3127 63),Z7708,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4452,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1415 u20 20) u32 32),Z5964,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u49 Z2524 49),(R Z6865 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z705,Z4823,Z705,Z705⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6196,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2719 49),Z7104,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3880,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z966 u84 84),Z5182,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z6599,Z2083,Z2083⟩,⟨Z3004,Z7443,Z3004,Z3004⟩⟩,⟨⟨Z390,(R (R Z4206 u20 20) u84 84),Z390,Z390⟩,⟨Z1307,(R Z5327 u86 86),Z1307,Z1307⟩,⟨Z2345,Z6761,Z2345,Z2345⟩,⟨Z3196,(R Z7753 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z590 u44 44),Z4676,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1469,Z6027,Z1469,Z1469⟩,⟨(R u113 Z2540 113),Z6914,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3375⟩,⟨⟨(R u15 Z727 15),Z4919,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R Z6268 u104 104),Z1783,Z1783⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z7130 u104 104),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z735 15),(R (R Z4924 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1813 u100 100),Z6304,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),Z7139,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z188 u84 84),Z3902,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1046,Z5188,Z1046,Z1046⟩,⟨(R u106 Z2110 106),Z6608,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3009,Z7458,Z3009,Z3009⟩⟩,⟨⟨Z406,(R (R Z4232 u20 20) u84 84),Z406,Z406⟩,⟨Z1318,(R Z5346 u86 86),Z1318,Z1318⟩,⟨Z2358,Z6784,Z2358,Z2358⟩,⟨(R Z3203 u54 54),(R Z7779 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u108 Z601 108),Z4694,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1480,Z6043,Z1480,Z1480⟩,⟨(R u49 Z2549 49),Z6936,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,Z4974,Z758,Z758⟩,⟨Z1871,Z6440,Z1871,Z1871⟩,⟨(R Z2884 u24 24),Z7215,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R (R Z5218 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6663,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3068,Z7604,Z3068,Z3068⟩⟩,⟨⟨Z455,(R Z4284 u86 86),Z455,Z455⟩,⟨Z1335,Z5683,Z1335,Z1335⟩,⟨Z2390,(R Z6822 u104 104),Z2390,Z2390⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z645 79),Z4750,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,Z6099,Z1507,Z1507⟩,⟨(R u49 Z2597 49),Z6998,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5052,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z6507 u104 104),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2940 113),Z7248,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4108,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1264,(R (R Z5243 u20 20) u84 84),Z1264,Z1264⟩,⟨(R u108 Z2223 108),Z6725,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3109 108),(R Z7667 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u106 Z501 106),Z4390,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1383,Z5864,Z1383,Z1383⟩,⟨(R Z2476 u44 44),Z6847,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 Z3265 63)⟩,⟨⟨Z689,(R (R Z4781 u20 20) u84 84),Z689,Z689⟩,⟨(R Z1551 u86 86),Z6148,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2678,Z7052,Z2678,Z2678⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5083 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2029,Z6559,Z2029,Z2029⟩,⟨(R Z2989 u42 42),Z7411,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z4180,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1296,(R (R Z5301 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2302,Z6747,Z2302,Z2302⟩,⟨(R u127 Z3153 127),(R Z7717 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4492,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1423,Z5991,Z1423,Z1423⟩,⟨(R u113 Z2529 113),Z6873,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3320⟩,⟨⟨Z714,Z4880,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6212,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7111 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z741 15),(R (R Z4932 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1819 36),Z6316,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2841 127),(R Z7154 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3980,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1071 u86 86),(R (R (R Z5194 u20 20) u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2116 106),Z6627,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3024 63),Z7487,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4240 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1322,(R Z5411 u86 86),Z1322,Z1322⟩,⟨(R (R Z2373 u38 38) u42 42),Z6789,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u118 Z3214 118),(R Z7799 u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z605,Z4708,Z605,Z605⟩,⟨Z1490,Z6063,Z1490,Z1490⟩,⟨(R u113 Z2569 113),Z6959,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3747,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),Z4978,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z6456,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2892 88),(R Z7220 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z244,(R (R Z4056 u20 20) u84 84),Z244,Z244⟩,⟨Z1171,(R (R Z5222 u20 20) u84 84),Z1171,Z1171⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6692,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3084,Z7622,Z3084,Z3084⟩⟩,⟨⟨Z471,(R Z4306 u86 86),Z471,Z471⟩,⟨Z1339,Z5824,Z1339,Z1339⟩,⟨(R u102 Z2394 102),Z6828,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z656 79),Z4760,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1517,Z6120,Z1517,Z1517⟩,⟨(R u113 Z2622 113),(R Z7018 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5058 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1978,Z6532,Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R Z7258 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4122 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1283,(R (R Z5250 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6731,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3113 108),Z7686,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u106 Z505 106),Z4406,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1392 u95 95),Z5871,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 Z2492 108),Z6853,(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u63 Z3270 63)⟩,⟨⟨Z693,(R Z4787 u86 86),Z693,Z693⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6167,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7075 u104 104),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z940 u20 20),Z5111,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2038,Z6572,Z2038,Z2038⟩,⟨(R u106 Z2994 106),(R Z7427 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z366,(R (R (R Z4192 u20 20) u84 84) u86 86),Z366,Z366⟩,⟨Z1300,(R (R Z5306 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2319,Z6753,Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z7735,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z567,Z4628,Z567,Z567⟩,⟨(R u96 Z1432 96),(R Z6003 u104 104),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u113 Z2533 113),Z6884,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3327⟩,⟨⟨Z718,Z4898,Z718,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6232,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2781 118),Z7119,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z746 79),(R (R Z4936 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1825 36),Z6340,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2850 127),Z7171,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3988 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1081,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1081,Z1081⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6639 u104 104),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3049 127),Z7577,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4248 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1326,Z5563,Z1326,Z1326⟩,⟨(R u106 Z2381 106),(R Z6811 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u118 Z3221 118),(R Z7827 u104 104),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u108 Z611 108),Z4724,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1494 u95 95),Z6072,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6979,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z786 79),Z5042,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1901 102),(R Z6468 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u88 Z2903 88),(R Z7231 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z270 u38 38),Z4066,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1218 88),(R (R Z5230 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2187 106),Z6708,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3095 u44 44),Z7640,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z484 u42 42),Z4320,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1364,Z5831,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6833,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 Z1527 96),Z6131,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2633 113),Z7038,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3493⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨Z864,(R (R Z5065 u20 20) u84 84),Z864,Z864⟩,⟨Z2002,Z6540,Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z7272 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4136,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,(R (R Z5256 u20 20) u84 84),Z1288,Z1288⟩,⟨(R u108 Z2278 108),Z6737,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3117 108),(R Z7698 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4420,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1398,Z5942,Z1398,Z1398⟩,⟨(R u49 Z2514 49),Z6859,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z697,Z4818,Z697,Z697⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6188,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2700,Z7098,Z2700,Z2700⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z962,Z5168,Z962,Z962⟩,⟨(R u36 Z2048 36),Z6588,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u106 Z3001 106),(R Z7437 u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4200 u20 20) u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1304,(R (R Z5310 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2342,(R Z6757 u104 104),Z2342,Z2342⟩,⟨Z3177,(R Z7748 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z587 u44 44),Z4640,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1447,Z6016,Z1447,Z1447⟩,⟨(R u113 Z2537 113),Z6907,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3355⟩,⟨⟨Z722,Z4915,Z722,Z722⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6256,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z7124,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R Z4950 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1834 36),Z6412,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2880 u54 54),Z7192,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z221 65),Z4028,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1129,Z1129⟩,⟨(R u106 Z2169 106),(R Z6651 u104 104),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3057 127),(R Z7590 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4258 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,Z5583,Z1330,Z1330⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6818,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z4734 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1499 u95 95),Z6080,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2577 113),Z6988,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z5047,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6492,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u49 Z2926 49),(R Z7241 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4092,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1236,(R (R Z5234 u20 20) u84 84),Z1236,Z1236⟩,⟨(R Z2212 u44 44),Z6720,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3101,Z7649,Z3101,Z3101⟩⟩,⟨⟨(R u106 Z492 106),Z4356,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1371,Z5856,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6841 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨Z677,(R (R Z4772 u20 20) u84 84),Z677,Z677⟩,⟨Z1536,Z6140,Z1536,Z1536⟩,⟨Z2645,Z7043,Z2645,Z2645⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z888 u20 20),(R (R Z5070 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2024 u104 104),Z6547,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2978,Z7291,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z340 79),Z4168,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,(R (R Z5290 u20 20) u84 84),Z1292,Z1292⟩,⟨(R u108 Z2287 108),(R Z6741 u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3128 63),Z7709,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4456,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1416 u20 20) u32 32),Z5968,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u113 Z2525 113),(R Z6866 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z707,Z4825,Z707,Z707⟩,⟨Z1659,Z6200,Z1659,Z1659⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7106,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3582⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3881,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z967 u84 84),Z5183,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2104 u42 42),Z6600,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3005 106),Z7444,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4208 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1308,(R Z5332 u86 86),Z1308,Z1308⟩,⟨Z2347,Z6763,Z2347,Z2347⟩,⟨(R Z3198 u54 54),Z7763,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z593,Z4678,Z593,Z593⟩,⟨Z1470,Z6028,Z1470,Z1470⟩,⟨Z2541,Z6917,Z2541,Z2541⟩,Z3378⟩,⟨⟨(R u15 Z728 15),Z4920,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,Z6272,Z1791,Z1791⟩,⟨Z2806,Z7131,Z2806,Z2806⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z737 15),(R (R Z4925 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1814 u100 100),Z6308,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),Z7144,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z189 u100 100),Z3918,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1048,Z5191,Z1048,Z1048⟩,⟨(R u106 Z2112 106),Z6615,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3010 106),(R Z7470 u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4234 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1319,(R Z5359 u86 86),Z1319,Z1319⟩,⟨Z2364,Z6785,Z2364,Z2364⟩,⟨(R u118 Z3208 118),(R Z7781 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z602,Z4696,Z602,Z602⟩,⟨Z1481,Z6052,Z1481,Z1481⟩,⟨(R u49 Z2550 49),(R Z6939 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z759 15),Z4975,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),Z6448,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2885 u24 24) u54 54),Z7216,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z237 65),Z4048,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R (R Z5219 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6664,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3071,Z7611,Z3071,Z3071⟩⟩,⟨⟨Z459,(R Z4292 u86 86),Z459,Z459⟩,⟨Z1336,Z5694,Z1336,Z1336⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6823,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z4751 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,Z6100,Z1508,Z1508⟩,⟨(R u49 Z2598 49),(R Z7002 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5053,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6512,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u113 Z2943 113),(R Z7250 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4112,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1265,(R (R Z5244 u20 20) u84 84),Z1265,Z1265⟩,⟨(R u108 Z2224 108),Z6727,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3110,(R Z7669 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z502,Z4392,Z502,Z502⟩,⟨(R Z1388 u95 95),Z5867,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2477 u44 44),(R Z6849 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3266 63)⟩,⟨⟨Z690,(R (R Z4782 u20 20) u84 84),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6156,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2684,(R Z7061 u104 104),Z2684,Z2684⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z914 u84 84),(R Z5084 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u36 Z2035 36),Z6560,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2990 u42 42),Z7412,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z349,Z4184,Z349,Z349⟩,⟨Z1297,(R (R Z5303 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2312,Z6749,Z2312,Z2312⟩,⟨(R u127 Z3154 127),Z7719,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4496,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1424,Z5992,Z1424,Z1424⟩,⟨(R u113 Z2530 113),Z6878,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3321⟩,⟨⟨Z715,Z4890,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6220,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z7115,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R (R Z4933 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1821 36),(R Z6323 u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2846 127),(R Z7155 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z3982 u20 20) u84 84),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1072 u86 86),(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2125,Z6628,Z2125,Z2125⟩,⟨(R u63 Z3025 63),Z7567,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4242 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1323,(R Z5414 u86 86),Z1323,Z1323⟩,⟨(R u102 Z2376 102),Z6790,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u118 Z3217 118),(R Z7800 u104 104),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u108 Z606 108),Z4712,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1491,Z6064,Z1491,Z1491⟩,⟨(R u113 Z2570 113),(R Z6964 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),Z5030,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1897,Z6460,Z1897,Z1897⟩,⟨(R u118 Z2896 118),Z7224,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z247,(R Z4058 u86 86),Z247,Z247⟩,⟨(R Z1181 u95 95),(R (R Z5223 u20 20) u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6699,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3086,Z7629,Z3086,Z3086⟩⟩,⟨⟨(R Z481 u42 42),(R Z4308 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1340,Z5825,Z1340,Z1340⟩,⟨Z2401,Z6829,Z2401,Z2401⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z657 79),Z4763,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1518,Z6124,Z1518,Z1518⟩,⟨(R u113 Z2623 113),(R Z7019 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5059 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1983,Z6535,Z1983,Z1983⟩,⟨(R u113 Z2953 113),Z7262,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4124 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1285,(R (R Z5253 u20 20) u84 84),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6733,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3114 108),Z7688,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z506,Z4408,Z506,Z506⟩,⟨(R Z1393 u95 95),Z5890,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2504 u104 104),Z6855,(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u63 Z3272 63)⟩,⟨⟨Z694,(R Z4791 u86 86),Z694,Z694⟩,⟨(R u96 Z1644 96),Z6168,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7095,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z941 u20 20),Z5112,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2039,(R Z6575 u104 104),Z2039,Z2039⟩,⟨Z2995,Z7431,Z2995,Z2995⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4194 u20 20) u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1301,(R (R Z5307 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2328,Z6754,Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z7738,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z568,Z4632,Z568,Z568⟩,⟨(R u96 Z1433 96),(R Z6004 u104 104),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2534 113),Z6889,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3335⟩,⟨⟨Z719,Z4900,Z719,Z719⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨(R u118 (R u102 Z2782 102) 118),Z7120,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),(R Z4938 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1828 36),Z6348,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2852 127),(R Z7181 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3996,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1082,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1082,Z1082⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6640 u104 104),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3050 127),(R Z7581 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4250 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5565,Z1327,Z1327⟩,⟨(R u102 Z2382 102),Z6812,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u118 Z3223 118),(R Z7829 u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z612,Z4728,Z612,Z612⟩,⟨(R Z1495 u95 95),(R Z6075 u104 104),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6981,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z5043,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1905 102),Z6472,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,Z7235,Z2912,Z2912⟩⟩,⟨⟨(R Z271 u38 38),Z4068,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5231 u20 20) u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨(R Z3096 u44 44),Z7642,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z485 u42 42),Z4324,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1366,Z5832,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6836,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨Z669,(R (R Z4769 u20 20) u84 84),Z669,Z669⟩,⟨(R u96 Z1529 96),Z6132,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2634 113),Z7040,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z885 u20 20),(R (R Z5067 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2015,(R Z6541 u104 104),Z2015,Z2015⟩,⟨Z2961,(R Z7274 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4140,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,(R (R Z5257 u20 20) u84 84),Z1289,Z1289⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6738,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3119,Z7702,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z539 79),Z4440,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1404,Z5956,Z1404,Z1404⟩,⟨(R u49 Z2515 49),Z6862,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z702,Z4821,Z702,Z702⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6192,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2712 49),(R Z7100 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3878,Z139,Z139⟩,⟨(R Z964 u84 84),Z5178,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z2049 36),Z6591,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3002,Z7440,Z3002,Z3002⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4202 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1305,(R (R Z5311 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2343,Z6758,Z2343,Z2343⟩,⟨Z3189,(R Z7750 u104 104),Z3189,Z3189⟩⟩,⟨⟨(R Z588 u44 44),Z4648,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1452,Z6019,Z1452,Z1452⟩,⟨(R u113 Z2538 113),(R Z6910 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3357⟩,⟨⟨Z723,Z4916,Z723,Z723⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨(R u118 (R u102 Z2793 102) 118),Z7125,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z753 79),(R Z4951 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1837 36),Z6416,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7195 u104 104),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z225 65),Z4032,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1148,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1148,Z1148⟩,⟨(R u106 Z2170 106),(R Z6652 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3061 127),Z7594,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4260 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1331,Z5585,Z1331,Z1331⟩,⟨(R u106 Z2386 106),Z6819,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z632 15),Z4745,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1500,Z6088,Z1500,Z1500⟩,⟨Z2594,Z6989,Z2594,Z2594⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z5049,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u102 Z1957 102),Z6496,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2929 49),Z7244,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4098,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1259,(R (R Z5235 u20 20) u84 84),Z1259,Z1259⟩,⟨(R Z2214 u44 44),Z6721,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),(R Z7653 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u106 Z495 106),Z4364,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1375,Z5857,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6842,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3260 127)⟩,⟨⟨Z678,(R (R Z4776 u20 20) u84 84),Z678,Z678⟩,⟨(R u96 Z1538 96),(R Z6143 u104 104),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2647,Z7044,Z2647,Z2647⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3849,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z889,(R (R Z5071 u20 20) u84 84),Z889,Z889⟩,⟨(R Z2025 u104 104),Z6548,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u42 42),(R Z7355 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z4169,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1293,(R (R Z5291 u20 20) u84 84),Z1293,Z1293⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6742,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3140 63),(R Z7712 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4460,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1418 u20 20),Z5980,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2526 113),(R Z6868 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z708,Z4877,Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6204,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7107,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3585⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3882,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,Z5184,Z1023,Z1023⟩,⟨(R Z2105 u42 42),(R Z6603 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3006,(R Z7446 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4222 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1315,(R Z5336 u86 86),Z1315,Z1315⟩,⟨Z2348,Z6773,Z2348,Z2348⟩,⟨(R Z3199 u54 54),Z7767,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z594,Z4680,Z594,Z594⟩,⟨Z1471,Z6032,Z1471,Z1471⟩,⟨(R u49 Z2543 49),(R Z6925 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3380⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4921 u20 20) u84 84) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,Z6280,Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z7134,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30070 ok30070)
