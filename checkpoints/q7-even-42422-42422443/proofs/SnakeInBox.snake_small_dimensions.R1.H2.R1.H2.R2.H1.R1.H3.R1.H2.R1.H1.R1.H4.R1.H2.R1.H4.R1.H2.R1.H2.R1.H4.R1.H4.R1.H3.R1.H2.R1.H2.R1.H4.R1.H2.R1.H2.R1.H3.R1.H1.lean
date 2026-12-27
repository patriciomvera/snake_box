import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s38374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1056891) (lf 1062926485121695756) (lf 57349)) (node (lf 85837127663781805736280076) (lf 123158389915688) (lf 1098987168514752580) (lf 85837127663781805736280076)) (node (lf 138001394393267) (lf 7822257249148155150376) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 972868785353195558) (lf 16980386013) (lf 16980386013))) (node (node (lf 9740061028098481635332) (lf 3408153) (lf 990873288056635412) (lf 9740061028098481635332)) (node (lf 10773348921001831055364) (lf 123159933378650) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1777863) (lf 7822347324439237607470) (lf 1777863) (lf 1777863)) (node (lf 1892551) (lf 115455096930372) (lf 1892551) (lf 1892551))) (node (node (lf 13892968591) (lf 3244363) (lf 909817290051633188) (lf 13892968591)) (node (lf 24741897609229) (lf 8855274904083629555728) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953375891) (lf 1135030266030424154) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 6936606350433440595976) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893319) (lf 3441021) (lf 9002839868166017318962) (lf 10268893319)) (node (lf 16443138197) (lf 1117015863091724312) (lf 16443138197) (lf 16443138197)) (node (lf 9076798002144061472918) (lf 1099000914021089292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710259515448) (lf 1098953083654275080) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1335431) (lf 1958111) (lf 738671707312914452) (lf 1335431)) (node (lf 8117414157133615939724) (lf 837765199141748782) (lf 1098997064119550020) (lf 8117414157133615939724)) (node (lf 16980091067) (lf 9150666016837537234984) (lf 16980091067) (lf 16980091067)) (node (lf 141302345474265) (lf 1062972119015325738) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11342651529) (lf 3227941) (lf 8117315080136474017828) (lf 11342651529)) (node (lf 127005875314855) (lf 6715299469142098378768) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 9150666020136072118318) (lf 14698504331) (lf 14698504331)) (node (lf 1876137) (lf 1004421477447696454) (lf 1876137) (lf 1876137))) (node (node (lf 87970662170760) (lf 3424597) (lf 6936741474914936373286) (lf 87970662170760)) (node (lf 3154468903) (lf 9150666003643397701648) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158341) (lf 1004403881100640264) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 6272631650169745866760) (lf 16846332147) (lf 16846332147))) (node (node (lf 31338296188937) (lf 783715955024183312) (lf 8707709980683172020280) (lf 31338296188937)) (node (lf 1098981675520786580) (lf 927827290380140572) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 16711885015) (lf 1004413777510744084) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 9002677717688710758412) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 7969759133148945661972) (lf 2483200005)) (node (lf 1237135) (lf 981891933365026870) (lf 9002983996548232970314) (lf 1237135)) (node (lf 140750106329248) (lf 1080963973643681836) (lf 140750106329248) (lf 140750106329248)) (node (lf 1990885) (lf 101161445654584) (lf 1990885) (lf 1990885))) (node (node (lf 13624369291) (lf 3244337) (lf 9002812838871671652388) (lf 13624369291)) (node (lf 3825541157) (lf 6420223621556246741008) (lf 3825541157) (lf 3825541157)) (node (lf 44535523139655) (lf 1117015865373425722) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 1099000918181838922) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161240211) (lf 3244381) (lf 972868784883367974) (lf 14161240211)) (node (lf 3020234769) (lf 819738698689380376) (lf 3020234769) (lf 3020234769)) (node (lf 134704738771155) (lf 1004423672310235144) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028083) (lf 7969741112153366380552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101715631349897) (lf 954870333587488792) (lf 7969939296925250109496) (lf 101715631349897)) (node (lf 1107986675685179542) (lf 8855256896282189807644) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 104576584825608357357895706) (lf 1004400584444756004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 747674509326467084) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 10134560903) (lf 3440907) (lf 9002857866071852417044) (lf 10134560903)) (node (lf 15100813457) (lf 123159128334414) (lf 9003002018643323879512) (lf 15100813457)) (node (lf 1630279) (lf 123159530078252) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1004413780195098684) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537246853) (lf 3522875) (lf 7969840206738331500580) (lf 10537246853)) (node (lf 32438613270539) (lf 1080943082922672144) (lf 32438613270539) (lf 32438613270539)) (node (lf 184723389923344) (lf 8043744303011894837332) (lf 184723389923344) (lf 184723389923344)) (node (lf 139104396091621) (lf 1062972121699680338) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525670547) (lf 3178869) (lf 846770193803214890) (lf 117108525670547)) (node (lf 16308953267) (lf 8043600154838469885976) (lf 16308953267) (lf 16308953267)) (node (lf 48934106587159) (lf 122604942295052) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 7453313342881852227592) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 927848736091652124) (lf 9002920938456868274236) (lf 14698127515)) (node (lf 101717107875993) (lf 963862685005742120) (lf 101717107875993) (lf 101717107875993)) (node (lf 68725718605853) (lf 990882084351082532) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 828739301813977100) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 548869) (lf 974943) (lf 1062926485121794060) (lf 548869)) (node (lf 121506572230805) (lf 107214061027372) (lf 990902974870536260) (lf 121506572230805)) (node (lf 846779546229620890) (lf 9297996775047603634216) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832803997) (lf 1098969576328912934) (lf 14832803997) (lf 14832803997))) (node (node (lf 9731907719) (lf 3375389) (lf 8117513229723985657876) (lf 9731907719)) (node (lf 1026913085091496068) (lf 131956429316208) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14497136776) (lf 8855392014166615818286) (lf 14497136776) (lf 14497136776)) (node (lf 16577781927) (lf 120952655151172) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973577) (lf 3457359) (lf 945846087204864036) (lf 1140973577)) (node (lf 4094009381) (lf 1008919575892967440) (lf 4094009381) (lf 4094009381)) (node (lf 8043744303020015894674) (lf 122604673818632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657969261) (lf 8707493781512778776584) (lf 8657969261) (lf 8657969261))) (node (node (lf 14429642899) (lf 3383707) (lf 972875381953036338) (lf 14429642899)) (node (lf 12416491669) (lf 6420223628153316507676) (lf 12416491669) (lf 12416491669)) (node (lf 48934106603545) (lf 1004393986301149204) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872528070710125068344) (lf 9002956938666584981512) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 1597579) (lf 8658067569) (lf 7748371182666264117268) (lf 1597579)) (node (lf 778273) (lf 963877534318641198) (lf 1098987168514834502) (lf 778273)) (node (lf 1548445) (lf 837765192095219756) (lf 1548445) (lf 1548445)) (node (lf 9445746397716005191840) (lf 122607492431922) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 2885787659) (lf 3162407) (lf 765702101170208804) (lf 2885787659)) (node (lf 6715398561535624495238) (lf 1008889889078575120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206509461643) (lf 8043744286519220420662) (lf 129206509461643) (lf 129206509461643)) (node (lf 2039977) (lf 1062972120894373958) (lf 2039977) (lf 2039977))) (node (node (lf 1812111379) (lf 3490135) (lf 6936804525309719674918) (lf 1812111379)) (node (lf 131403384938639) (lf 6420169582758764707864) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672078421) (lf 122604673859592) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880243) (lf 738665110243147784) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107210772) (lf 123156242235408) (lf 990893079265837112) (lf 84628054252200188107210772)) (node (lf 65424633258023) (lf 1080949679992438812) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622493337) (lf 1004418175557320724) (lf 123709622493337) (lf 123709622493337)) (node (lf 8255135803) (lf 6789140486433576091660) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 10000343173) (lf 3227907) (lf 9002812830075578630164) (lf 10000343173)) (node (lf 1318945) (lf 1135014320695902262) (lf 1062964968028782672) (lf 1318945)) (node (lf 565315) (lf 981886979388424236) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1004413779926663224) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3277107) (lf 7453313358275015016484) (lf 24740957921293)) (node (lf 92919941079177) (lf 7822176171160722800656) (lf 92919941079177) (lf 92919941079177)) (node (lf 43435743043599) (lf 1008922878588649550) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 122610042732624) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509587) (lf 3162467) (lf 9002812842170206535722) (lf 46731190509587)) (node (lf 1369119578441187344) (lf 123155503218712) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 134704470319253) (lf 1099000913752653832) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662549) (lf 6789167505832317108232) (lf 16443662549) (lf 16443662549))) (node (node (lf 7969714099905612644488) (lf 123155503144984) (lf 8707836081472738623544) (lf 7969714099905612644488)) (node (lf 66524279136297) (lf 8855392004271011168284) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139083) (lf 90166329376804) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 765688907030675468) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 945837291111743508) (lf 13355835527)) (node (lf 352291) (lf 981901280086278228) (lf 352291) (lf 352291)) (node (lf 12027664488512300269574) (lf 123159664312364) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6778560549) (lf 1004418178241675324) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301739535) (lf 3195205) (lf 891802890871013412) (lf 5301739535)) (node (lf 90068884532266470469812234) (lf 7600842263873569800208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 1117015867118256212) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135039063399416036) (lf 1004423677678944344) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 117108525703317) (lf 3252619) (lf 93463857627178) (lf 117108525703317)) (node (lf 133602945163411) (lf 9150422813661565763608) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215151126) (lf 1004413776973873164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 8117396129536604045320) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 123156242333724) (lf 1098981670956695612) (lf 14698111115)) (node (lf 12416524441) (lf 1116985074618040360) (lf 12416524441) (lf 12416524441)) (node (lf 12839492372788973043740) (lf 1098968476817285156) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653533) (lf 9002839847275296391180) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105591) (lf 8707836057283482812428) (lf 77978150488493595035746308)) (node (lf 103914654638221) (lf 15033720876) (lf 120952453726276) (lf 103914654638221)) (node (lf 1126002723126591642) (lf 1008922876038512680) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 122606955561002) (lf 1826911) (lf 1826911))) (node (node (lf 92918464454789) (lf 3522845) (lf 9002983966861419020308) (lf 92918464454789)) (node (lf 56628540153895) (lf 138553499082876) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500754599946) (lf 9150548926545760272430) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175128745) (lf 134148203995204) (lf 16175128745) (lf 16175128745))) (node (node (lf 2214731785) (lf 3244369) (lf 1098968476817162276) (lf 2214731785)) (node (lf 7315365933) (lf 1008922874427899920) (lf 7315365933) (lf 7315365933)) (node (lf 1744981) (lf 1004379691844468744) (lf 1744981) (lf 1744981)) (node (lf 17248952557) (lf 6789068426640514777096) (lf 17248952557) (lf 17248952557))) (node (node (lf 7896026202252887867526) (lf 3506559) (lf 9002920932959310135346) (lf 7896026202252887867526)) (node (lf 16443220133) (lf 7822176177757792567324) (lf 16443220133) (lf 16443220133)) (node (lf 1549287205854937112) (lf 828743701672427540) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 17249018101) (lf 6051198665889813790732) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1089541) (lf 17249050849) (lf 9002749779680795328532) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 1116988376039227438) (lf 9002983994349209714758) (lf 86441664369572614215221262)) (node (lf 516155) (lf 981880382318559276) (lf 516155) (lf 516155)) (node (lf 876645) (lf 97862910869554) (lf 876645) (lf 876645))) (node (node (lf 80396297311661228071944203) (lf 3309863) (lf 7748398213060121411620) (lf 80396297311661228071944203)) (node (lf 8486322024707295297670) (lf 6198808649475800924176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722061) (lf 1080987068085960758) (lf 14832722061) (lf 14832722061)) (node (lf 7315742795) (lf 111057050402890) (lf 7315742795) (lf 7315742795))) (node (node (lf 82814444134824463330082835) (lf 3277145) (lf 9002839861568947552294) (lf 82814444134824463330082835)) (node (lf 130853629116558) (lf 6420223625954293252120) (lf 130853629116558) (lf 130853629116558)) (node (lf 64327403610133) (lf 1004413776705437704) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 7748371176069194350600) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280507029) (lf 1134996725959720976) (lf 7969885253729721565240) (lf 119307280507029)) (node (lf 135802102669491) (lf 7822203199355556839452) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272217) (lf 1004423673115541524) (lf 15101272217) (lf 15101272217)) (node (lf 16980598971) (lf 7453223273088327909388) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074183301) (lf 3326211) (lf 7453313349478921994260) (lf 11074183301)) (node (lf 10805813401) (lf 981891933633462330) (lf 1062970465587003472) (lf 10805813401)) (node (lf 1630403) (lf 1135009369000722476) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1004423675531460664) (lf 1925315) (lf 1925315))) (node (node (lf 9887652997285959254020) (lf 3424567) (lf 8117396144929766834212) (lf 9887652997285959254020)) (node (lf 11342766217) (lf 9297915697060171284496) (lf 11342766217) (lf 11342766217)) (node (lf 131405532684431) (lf 9150548944137946316878) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 129757338239056) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981046451145187346) (lf 3539303) (lf 828755795293700138) (lf 10182981046451145187346)) (node (lf 1466419) (lf 6715398552731947221016) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 1004392886252634124) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 8117333079141820743688) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822190145161560200) (lf 1116999920173121560) (lf 9003074058645175894072) (lf 7969822190145161560200)) (node (lf 1405189058262908968) (lf 1080987066341130268) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 9224371956933029675210) (lf 909817291058266148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 8707628891700623392780) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7305658333200028598407) (lf 3490067) (lf 1098959680724041748) (lf 7305658333200028598407)) (node (lf 1400995) (lf 1117009268907638868) (lf 1400995) (lf 1400995)) (node (lf 14430101703) (lf 138553498501164) (lf 14430101703) (lf 14430101703)) (node (lf 16443613413) (lf 1099000917242314812) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956875) (lf 3342661) (lf 972867685371641892) (lf 9731956875)) (node (lf 1053944579064422562) (lf 8855220860888101011472) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020455122562727954) (lf 9150566962934502342742) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449731119) (lf 1062972122370768988) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312389) (lf 3449251) (lf 972870983906623530) (lf 10537312389)) (node (lf 12416606373) (lf 8855392002071987912728) (lf 12416606373) (lf 12416606373)) (node (lf 119311441748119) (lf 1004418175020449804) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 846751502105542664) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 9002956967253887303740) (lf 15944730714125)) (node (lf 16711622825) (lf 1008901985317273640) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 1004403883113906214) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 846753701128798220) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1335429) (lf 2056431) (lf 6272631656766815633428) (lf 1335429)) (node (lf 121508719730829) (lf 136352529055788) (lf 990907372917112900) (lf 121508719730829)) (node (lf 68723570860061) (lf 1008926174573445160) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 1004418177033715754) (lf 1843423) (lf 1843423))) (node (node (lf 11342520453) (lf 3490079) (lf 6789149506826970382372) (lf 11342520453)) (node (lf 100617059377319) (lf 1135043458626453624) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698537163) (lf 9298140893534214635566) (lf 14698537163) (lf 14698537163)) (node (lf 16712081637) (lf 108858027147334) (lf 16712081637) (lf 16712081637))) (node (node (lf 720655664502898824) (lf 3227987) (lf 9002983975657512042532) (lf 720655664502898824)) (node (lf 59926403915789) (lf 1008926172962832400) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972369429) (lf 1004392885984198664) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679219) (lf 7969660047360073564168) (lf 7852679219) (lf 7852679219))) (node (node (lf 18143619751945) (lf 756694357259911184) (lf 9002983983354093436978) (lf 18143619751945)) (node (lf 1098981675520901284) (lf 9297915703657241051164) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14564384981) (lf 122605479165972) (lf 14564384981) (lf 14564384981)) (node (lf 136905641107641) (lf 666609715228344332) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4630585349) (lf 2105593) (lf 7969741118750436147220) (lf 4630585349)) (node (lf 1826977) (lf 878304194132918326) (lf 1098989367538090058) (lf 1826977)) (node (lf 17248526521) (lf 1135002771930857516) (lf 17248526521) (lf 17248526521)) (node (lf 942187) (lf 1004423675128807474) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3244331) (lf 9002776810074652622884) (lf 13624254603)) (node (lf 22542605918217) (lf 7822122127965194256400) (lf 22542605918217) (lf 22542605918217)) (node (lf 14765605004) (lf 9150548933142830039098) (lf 14765605004) (lf 14765605004)) (node (lf 16846266603) (lf 1004421477716131914) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161191059) (lf 3440987) (lf 972868784883269670) (lf 14161191059)) (node (lf 7583686701) (lf 8855193843688383250456) (lf 7583686701) (lf 7583686701)) (node (lf 64327135043605) (lf 1004418174752014344) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300565) (lf 9002749773083725561864) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 119307817394325) (lf 783715955561054232) (lf 972878680488017976) (lf 119307817394325)) (node (lf 135801968418983) (lf 8855220867485170778140) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 1099000914557960212) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 8707601870102859120652) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764803079) (lf 3227913) (lf 8117396136133673811988) (lf 4764803079)) (node (lf 10805780625) (lf 954876383787122766) (lf 9002984000946279481426) (lf 10805780625)) (node (lf 1459212463387459588) (lf 1080977167783411756) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1597603) (lf 103360468910140) (lf 1597603) (lf 1597603))) (node (node (lf 10537246859) (lf 3359035) (lf 7305757420083579682852) (lf 10537246859)) (node (lf 12416524425) (lf 927820693310373904) (lf 12416524425) (lf 12416524425)) (node (lf 1071978770998018190) (lf 9298140911126400680014) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13429788193594314358828) (lf 1004421478253002834) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 86321931657363) (lf 3309933) (lf 9002839863767970807850) (lf 86321931657363)) (node (lf 11289920813158002606098) (lf 1008901984243531800) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653364884) (lf 828739303625916428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 9002812823478508863496) (lf 16443547861) (lf 16443547861))) (node (node (lf 6107389979) (lf 783715955829489692) (lf 972880879511175228) (lf 6107389979)) (node (lf 16711622839) (lf 819747494782402600) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 945846088077295652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 7969795157547918180364) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 22541666230281) (lf 3277077) (lf 7969903248337021779988) (lf 22541666230281)) (node (lf 55528357437477) (lf 123159665205334) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430036103) (lf 1008906383766503470) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 122609103093828) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 3293511) (lf 891802891542118436) (lf 11745222795)) (node (lf 4094009387) (lf 1008906381753237520) (lf 4094009387) (lf 4094009387)) (node (lf 133605361361107) (lf 1135030265761988694) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194287) (lf 5460866824533992112136) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691192343) (lf 3219847) (lf 8117540263416377835562) (lf 3691192343)) (node (lf 12685041813) (lf 1008923974476415000) (lf 12685041813) (lf 12685041813)) (node (lf 135804116164759) (lf 1062926485121654796) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 945830694041976840) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 878297596123529256) (lf 108857020432452) (lf 51131384569877)) (node (lf 67623924949019) (lf 1008906383363850280) (lf 67623924949019) (lf 67623924949019)) (node (lf 139103053766813) (lf 1004413778718703654) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 9002857861673805905932) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 90117) (lf 1056887) (lf 1098955282677530636) (lf 90117)) (node (lf 85837127663780156267462668) (lf 1080956280485314600) (lf 111056043720772) (lf 85837127663780156267462668)) (node (lf 103916399583387) (lf 1008908582387138600) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 1004421475300212774) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740061028098951421958) (lf 3424537) (lf 1062930883168305172) (lf 9740061028098951421958)) (node (lf 10773348923200854310916) (lf 123159933640794) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564253833) (lf 1008919577906233390) (lf 14564253833) (lf 14564253833)) (node (lf 1892519) (lf 122609640030276) (lf 1892519) (lf 1892519))) (node (node (lf 7600842263877932630150) (lf 3260747) (lf 7969903257133114802212) (lf 7600842263877932630150)) (node (lf 59926403964965) (lf 7822347307946563190800) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092909203) (lf 1117024664016584816) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 630578719186059272) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282175639) (lf 3506557) (lf 8707709977384637136946) (lf 12282175639)) (node (lf 12685090981) (lf 1135030261601239064) (lf 12685090981) (lf 12685090981)) (node (lf 9076798001593970114710) (lf 738671709124853780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 972852292208951304) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1597575) (lf 1153058960071049438) (lf 7305649324896429572116) (lf 1597575)) (node (lf 8117414155484147122316) (lf 878304193596047406) (lf 1098999263142838340) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 9298239969427482083368) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961569) (lf 1099000916034355242) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 6198790635083801870468) (lf 3260709) (lf 8707610890496253411364) (lf 6198790635083801870468)) (node (lf 100617059360903) (lf 7600743184681767469072) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 9298239972726016966702) (lf 15772246155) (lf 15772246155)) (node (lf 2040049) (lf 990900776048754758) (lf 2040049) (lf 2040049))) (node (node (lf 87970662154376) (lf 3359063) (lf 7969759143044550311974) (lf 87970662154376)) (node (lf 96218744414351) (lf 9298239956233342550032) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 846751503112175624) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 6567779555349635563528) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846089) (lf 878297594512916496) (lf 101160439021624) (lf 48932092846089)) (node (lf 1499191) (lf 954848888547016732) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 81370236452884) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 6125057699778824273932) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 8707628896098669903892) (lf 4630683653)) (node (lf 1826967) (lf 123158390030390) (lf 9003002010946742485066) (lf 1826967)) (node (lf 17181409440) (lf 1116992771199516716) (lf 17181409440) (lf 17181409440)) (node (lf 1876163) (lf 122607895085112) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3326257) (lf 6936804524210208047140) (lf 13624500363)) (node (lf 2751766537) (lf 6715371526736136437776) (lf 2751766537) (lf 2751766537)) (node (lf 61028331806795) (lf 1135030263882940474) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846250187) (lf 115455096930384) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161436819) (lf 3277149) (lf 9002956955159259398182) (lf 14161436819)) (node (lf 7583670313) (lf 837753097467297816) (lf 7583670313) (lf 7583670313)) (node (lf 119311307530389) (lf 1062924286098661384) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641320661) (lf 8117315064743311228936) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 119309428072601) (lf 963859940656201752) (lf 8117513249515194957880) (lf 119309428072601)) (node (lf 1107986125593821334) (lf 8043708243428550230044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733439179) (lf 1004403882979688484) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019261) (lf 8707610877302113878028) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11208302727) (lf 3522827) (lf 891794094777991188) (lf 11208302727)) (node (lf 1843361) (lf 1117005970372755534) (lf 9003074076237361938520) (lf 1843361)) (node (lf 56630687948871) (lf 1080980466318344236) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 103360469008444) (lf 7315693605) (lf 7315693605))) (node (node (lf 702640716170477700) (lf 3350935) (lf 8117414159328276348964) (lf 702640716170477700)) (node (lf 58827831877675) (lf 1116971880478507024) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513271052884099088) (lf 1008923978502946900) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175177957) (lf 1098993765584617535) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295408787) (lf 3277173) (lf 7969840210036866383914) (lf 14295408787)) (node (lf 12550824083) (lf 1008906382290108440) (lf 12550824083) (lf 12550824083)) (node (lf 65426915254343) (lf 891789698409218060) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 828737103596027912) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 954870333855924252) (lf 972880879511273532) (lf 12550627475)) (node (lf 1515689) (lf 981877083783659560) (lf 1515689) (lf 1515689)) (node (lf 68725718556701) (lf 1004423674189283364) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 828739302619283468) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 90119) (lf 909407) (lf 1098955282677628940) (lf 90119)) (node (lf 103914386186381) (lf 113262784528428) (lf 1098989367538040900) (lf 103914386186381)) (node (lf 1126003273486450858) (lf 1008919577503580200) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053717661) (lf 1099000915765919782) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 92919001325703) (lf 3391773) (lf 9002956945263654748180) (lf 92919001325703)) (node (lf 1368103) (lf 136354475565176) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9150539919346505515054) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 122610311200836) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140957193) (lf 3539279) (lf 972867685371740196) (lf 1140957193)) (node (lf 3020201997) (lf 8855364976076177129488) (lf 3020201997) (lf 3020201997)) (node (lf 8929188018558074372242) (lf 122606552866852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194641) (lf 6051198663690790535176) (lf 7584194641) (lf 7584194641))) (node (node (lf 12282159239) (lf 3408255) (lf 1062947375842623538) (lf 12282159239)) (node (lf 16443187365) (lf 6715371533333206204444) (lf 16443187365) (lf 16443187365)) (node (lf 66526426882073) (lf 1004396185324437524) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130805) (lf 8707836055084459556872) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1335443) (lf 8658034801) (lf 7969732111551181389844) (lf 1335443)) (node (lf 778267) (lf 123156980588590) (lf 7969939304621831503942) (lf 778267)) (node (lf 2072765) (lf 927837185984806956) (lf 2072765) (lf 2072765)) (node (lf 1153045214564941984) (lf 891810589130145842) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5033271307) (lf 3211559) (lf 7305676355290286866468) (lf 5033271307)) (node (lf 8486322024707362447522) (lf 8855121781696298680336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314768011) (lf 1008923976489680950) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117024664420122792) (lf 1098987168514752575) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 3422724115) (lf 3539287) (lf 828753596270444582) (lf 3422724115)) (node (lf 96218677297294) (lf 7822122132363240767512) (lf 96218677297294) (lf 96218677297294)) (node (lf 51133264076821) (lf 891787499385962504) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315731) (lf 7305649318299359805448) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210760) (lf 123158389719056) (lf 1062950674377506872) (lf 84628054252200188107210760)) (node (lf 93696104730989123407855638) (lf 1116978477548273692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 972858889748545556) (lf 16711885013) (lf 16711885013)) (node (lf 16980599027) (lf 6936714439023520940044) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 6936804515414115024916) (lf 11074084997)) (node (lf 2214830105) (lf 927848738104918074) (lf 1098993765584617552) (lf 2214830105)) (node (lf 581699) (lf 123157785034796) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 101161445752888) (lf 1892547) (lf 1892547))) (node (node (lf 9887580933094851559428) (lf 3309875) (lf 828752496758816804) (lf 9887580933094851559428)) (node (lf 11342766245) (lf 1008898685171728400) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929432590) (lf 8043744299713359953998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 120952655151184) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 3309923) (lf 6936804527508742930474) (lf 46731190542357)) (node (lf 11216124825265393434640) (lf 1080947480969183256) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134705007239381) (lf 666609717040283660) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104933028069) (lf 6936741458422261956616) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7969822190145161576596) (lf 123155503407128) (lf 9002983986652628320312) (lf 7969822190145161576596)) (node (lf 66524279136281) (lf 8043744272225569259548) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 122606552907812) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 7305676342096147333132) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208417415) (lf 3293453) (lf 972858889278619668) (lf 11208417415)) (node (lf 417827) (lf 123159530725460) (lf 417827) (lf 417827)) (node (lf 12027736546106338197510) (lf 123159932780588) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941733) (lf 1004421476776607804) (lf 1941733) (lf 1941733))) (node (node (lf 5301723147) (lf 3227973) (lf 909817289648930852) (lf 5301723147)) (node (lf 102816082649227) (lf 7822203192758487072784) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 1135030265627770964) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1957999) (lf 1062972122102333528) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 3375481) (lf 972870983906525226) (lf 10268876933)) (node (lf 133603213598867) (lf 1008919576429838360) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215052822) (lf 76972189941772) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 8707691939896383438856) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 123158389817372) (lf 7969939299124273365052) (lf 14698373275)) (node (lf 16711622825) (lf 1134999473395957800) (lf 16711622825) (lf 16711622825)) (node (lf 15101305051) (lf 1099000915631702052) (lf 15101305051) (lf 15101305051)) (node (lf 141304224653501) (lf 846753700323491852) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1106053) (lf 2105583) (lf 9002983962463372509196) (lf 1106053)) (node (lf 103914386137229) (lf 15033983020) (lf 129749620490308) (lf 103914386137229)) (node (lf 1548349) (lf 8855392010868080934952) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 891806191083634730) (lf 778331) (lf 778331))) (node (node (lf 9731907717) (lf 3359007) (lf 9003001981259928535060) (lf 9731907717)) (node (lf 56628540137479) (lf 1117024662070427760) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328513094792527882) (lf 1008926174976098350) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2040039) (lf 134155384815684) (lf 2040039) (lf 2040039))) (node (node (lf 5435957257) (lf 3293521) (lf 7969939285930133831716) (lf 5435957257)) (node (lf 7315234829) (lf 8855391997673941401616) (lf 7315234829) (lf 7315234829)) (node (lf 51133264076883) (lf 666607518017028104) (lf 51133264076883) (lf 51133264076883)) (node (lf 140753663541484) (lf 666607516205088776) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1253401) (lf 3539327) (lf 972875381953134642) (lf 1253401)) (node (lf 16443220117) (lf 1008898685977034780) (lf 16443220117) (lf 16443220117)) (node (lf 12691900403601495457816) (lf 1004403881905946644) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 141303956283609) (lf 6272559594774731063308) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 872488965) (lf 2105597) (lf 6789149498030877360148) (lf 872488965)) (node (lf 1319067) (lf 1116999921649516590) (lf 9003002008747719229510) (lf 1319067)) (node (lf 516151) (lf 123156979630124) (lf 516151) (lf 516151)) (node (lf 942181) (lf 122607492530226) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3326247) (lf 7969759141945038684196) (lf 9597722763)) (node (lf 1384489) (lf 702640709660016656) (lf 1384489) (lf 1384489)) (node (lf 15906463885) (lf 1008919578711539770) (lf 15906463885) (lf 15906463885)) (node (lf 7315742763) (lf 122609103142986) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 3293529) (lf 8707709970787567370278) (lf 10134659219)) (node (lf 1071952929991475342) (lf 6862945483724127797272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672045637) (lf 74773166686216) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 7969732104954111623176) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462601) (lf 1135014318145765392) (lf 8117459206319666413624) (lf 101715094462601)) (node (lf 101717107859607) (lf 7895990175650529263644) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930329) (lf 1062930883168428052) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846315739) (lf 738667310071709708) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 738671712145571973) (lf 3350935) (lf 828743700665794580) (lf 738671712145571973)) (node (lf 10805813393) (lf 123157785894970) (lf 1098999263142838352) (lf 10805813393)) (node (lf 1663171) (lf 954876376337989676) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1062972119954849848) (lf 1925283) (lf 1925283))) (node (node (lf 9887652997286160605188) (lf 3522871) (lf 8707691955289546227748) (lf 9887652997286160605188)) (node (lf 101716168319113) (lf 783705503087034384) (lf 101716168319113) (lf 101716168319113)) (node (lf 1071978770998051014) (lf 9298122896727891165262) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13429734148749317144620) (lf 134148203995216) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10182981044251920580612) (lf 3178861) (lf 7969822195638356869162) (lf 10182981044251920580612)) (node (lf 32439284424723) (lf 6862972505321892069400) (lf 32439284424723) (lf 32439284424723)) (node (lf 1098999269854716114) (lf 1004393985764278284) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16712114389) (lf 8707628889501600137224) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 891816085010546748) (lf 1269787)) (node (lf 1515703) (lf 1117015863360159772) (lf 1515703) (lf 1515703)) (node (lf 8191345281055680184474) (lf 1004413778584485924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 9002776796880513089548) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1122313) (lf 3178773) (lf 7748524305053594992660) (lf 1122313)) (node (lf 1466531) (lf 1135023667417153620) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 1117024657037197356) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 108858027065412) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956871) (lf 3162439) (lf 990882084149559332) (lf 9731956871)) (node (lf 1053937981793255562) (lf 9150368766067990708240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410953392339) (lf 9298140915524447191126) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194347) (lf 1099000919389798492) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295474325) (lf 3506553) (lf 990885382684540970) (lf 14295474325)) (node (lf 12416606357) (lf 9150539907251877609496) (lf 12416606357) (lf 12416606357)) (node (lf 119311441649815) (lf 972854491702034444) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 7969840191345168711688) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 92369915838504) (lf 8117540273311982485564) (lf 18143888187405)) (node (lf 16711622809) (lf 8855220874082240544808) (lf 16711622809) (lf 16711622809)) (node (lf 121510733455517) (lf 1004406082137194534) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 7748479264659274694668) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1597573) (lf 2056415) (lf 6567779561946705330196) (lf 1597573)) (node (lf 6936696433977169445004) (lf 138549404860460) (lf 1098993765584617540) (lf 6936696433977169445004)) (node (lf 68723570745373) (lf 1080987067146436648) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 1004421475568648234) (lf 1827035) (lf 1827035))) (node (node (lf 92919001391241) (lf 3522847) (lf 6936723459416915230756) (lf 92919001391241)) (node (lf 96218610196615) (lf 6198790635077291409424) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772278987) (lf 1080987067549089838) (lf 15772278987) (lf 15772278987)) (node (lf 1974501) (lf 122608834707526) (lf 1974501) (lf 1974501))) (node (node (lf 720655664502898824) (lf 3277139) (lf 8707854084876131860516) (lf 720655664502898824)) (node (lf 59927477723149) (lf 1080987065535823888) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995625029) (lf 1004400582565707784) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 8707529810309797806088) (lf 8255332403) (lf 8255332403))) (node (node (lf 31337759285257) (lf 878294295977984016) (lf 9003001997752602951730) (lf 31337759285257)) (node (lf 1098981675520901268) (lf 783712100156801052) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 15101272279) (lf 891794096455729172) (lf 15101272279) (lf 15101272279)) (node (lf 17249018073) (lf 666609716033650700) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 1409392645) (lf 17248952545) (lf 9002758786880050085908) (lf 1409392645)) (node (lf 1269911) (lf 927848737836482614) (lf 7969939306820854759498) (lf 1269911)) (node (lf 17248526497) (lf 954863182198259756) (lf 17248526497) (lf 17248526497)) (node (lf 106994141370981130044981282) (lf 1062972119552196658) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3309867) (lf 6936777502612443775012) (lf 11476787339)) (node (lf 3825541159) (lf 1008892088101863440) (lf 3825541159) (lf 3825541159)) (node (lf 15839346828) (lf 1008926175781404730) (lf 15839346828) (lf 15839346828)) (node (lf 15906726091) (lf 1004423676739420234) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 3490139) (lf 1062940778772856870) (lf 12013723795)) (node (lf 3154452497) (lf 9150341748868272947224) (lf 3154452497) (lf 3154452497)) (node (lf 102762974726248130400632852) (lf 972852292678778888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724918087124272316500) (lf 6789149491433807593480) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 101715094446217) (lf 878301993096364056) (lf 990893079265935416) (lf 101715094446217)) (node (lf 828762948696850582) (lf 9150368772665060474908) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398278171) (lf 1004393987374891044) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846119099) (lf 9002749775282748817420) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617368583) (lf 3260681) (lf 8707691946493453205524) (lf 2617368583)) (node (lf 1319065) (lf 963883583041880142) (lf 9003002015344788996178) (lf 1319065)) (node (lf 1459221259480481796) (lf 1117005965339246636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8929278100447367282850) (lf 122608163520572) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720901) (lf 3391803) (lf 7453331372673524531236) (lf 86321394720901)) (node (lf 828755251310133384) (lf 954842291477250064) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8781650092016033906830) (lf 1080987069696573518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 990907373118521426) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268876947) (lf 3342701) (lf 846770192997908522) (lf 10268876947)) (node (lf 11289920815357025861650) (lf 8855220865286147522584) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098999269854716052) (lf 1004403881369075724) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9298276040563618513108) (lf 6936804508817045258248) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537361555) (lf 878297595318222876) (lf 1062952873400762428) (lf 10537361555)) (node (lf 12416639145) (lf 837761893560320040) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1004418176631062564) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 8707664920497642422284) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 79790579942186610048679940) (lf 3293461) (lf 9002920916466635718676) (lf 79790579942186610048679940)) (node (lf 10773096719422698307588) (lf 1080981571400237142) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127008023109831) (lf 7822257252446690033710) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012120989734) (lf 5369266239) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 13892706443) (lf 3342663) (lf 7969885242734605287460) (lf 13892706443)) (node (lf 3020251149) (lf 8855256889685120040976) (lf 3020251149) (lf 3020251149)) (node (lf 120410819158163) (lf 9298276023513268551766) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040943823) (lf 6051162634893771505672) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838675991) (lf 3375485) (lf 8707836073776157229098) (lf 5838675991)) (node (lf 16443220147) (lf 9150548914451132366872) (lf 16443220147) (lf 16443220147)) (node (lf 9076798002144061571270) (lf 1062926485121916940) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621122649) (lf 972852292208853000) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 51131384569869) (lf 878301994170105896) (lf 972886377069330500) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 8855256902879259574312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305045) (lf 91265841102886) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 891789696731480076) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 155653) (lf 1056863) (lf 891789697402585100) (lf 155653)) (node (lf 85837127663781805736230924) (lf 1080971124227833896) (lf 945866977925742660) (lf 85837127663781805736230924)) (node (lf 138001394393259) (lf 8855274917277769089064) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 1004423674323501094) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 9740061028098951421956) (lf 3490073) (lf 1098959680724140052) (lf 9740061028098951421956)) (node (lf 11342749829) (lf 1117012567442522202) (lf 11342749829) (lf 11342749829)) (node (lf 1630345) (lf 7896161322331974303790) (lf 1630345) (lf 1630345)) (node (lf 16040911015) (lf 118753631862852) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3293515) (lf 8707773020082839044132) (lf 1187857)) (node (lf 59927477723179) (lf 7896134284241535614992) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361344659) (lf 1135039062526099568) (lf 133605361344659) (lf 133605361344659)) (node (lf 8855513644349823500462) (lf 630578719991365640) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429659287) (lf 3539325) (lf 9002857882564526833714) (lf 14429659287)) (node (lf 12685090965) (lf 9298275989428408090648) (lf 12685090965) (lf 12685090965)) (node (lf 1777753) (lf 1004392886789505044) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 1062924286098538504) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1204363) (lf 2105473) (lf 7453223277486374420500) (lf 1204363)) (node (lf 8117414157133615890572) (lf 954858789453594670) (lf 1099008059235991620) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 9298275998224501112872) (lf 16980091067) (lf 16980091067)) (node (lf 1153045214564942040) (lf 1004403883919212594) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1138699) (lf 3309861) (lf 6789167521225479897124) (lf 1138699)) (node (lf 127005875364007) (lf 7822104113566684741648) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 9298276001523035996206) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081577) (lf 1004423676470984774) (lf 16712081577) (lf 16712081577))) (node (node (lf 1204243) (lf 3408215) (lf 8707628905994274553894) (lf 1204243)) (node (lf 131403384971431) (lf 6198808653873847435288) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 1004406080123928584) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 6789140484234552836104) (lf 16443662515) (lf 16443662515))) (node (node (lf 84626873552489231146975240) (lf 927820693310300176) (lf 945857082321043512) (lf 84626873552489231146975240)) (node (lf 31339772796967) (lf 963856087935975452) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272277) (lf 122605479264276) (lf 15101272277) (lf 15101272277)) (node (lf 8389615707) (lf 6272631652368769122316) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 9002776801278559600660) (lf 4630814725)) (node (lf 1826959) (lf 1080971125167358006) (lf 972892974139195472) (lf 1826959)) (node (lf 17181376672) (lf 1135007169977434156) (lf 17181376672) (lf 17181376672)) (node (lf 1876131) (lf 1004411580903374904) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 828752495953510436) (lf 7453250302387237781643)) (node (lf 31338833158153) (lf 6862945479326081286160) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806791) (lf 7896161339924160348238) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250155) (lf 122609640030288) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 8117540261217354580006) (lf 7748434236364146507923)) (node (lf 7583670289) (lf 927825091356885016) (lf 7583670289) (lf 7583670289)) (node (lf 134705007206611) (lf 1062972116733624328) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114419) (lf 8707610875103090622472) (lf 16712114419) (lf 16712114419))) (node (node (lf 119309428007049) (lf 963877532842246168) (lf 9002956965054864048184) (lf 119309428007049)) (node (lf 1515577) (lf 1008919576698273820) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 846766896274964516) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 6789167508031340363788) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 909808493555908628) (lf 13355786375)) (node (lf 303139) (lf 1135020368882270286) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 1117009263874179116) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 122608163618876) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3547567) (lf 8707709969688055742500) (lf 1171471)) (node (lf 32438747488267) (lf 1134986279256424464) (lf 32438747488267) (lf 32438747488267)) (node (lf 184725470322704) (lf 1008926177526235220) (lf 184725470322704) (lf 184725470322704)) (node (lf 16980517101) (lf 1099000918718709842) (lf 16980517101) (lf 16980517101))) (node (node (lf 86321931657349) (lf 3309941) (lf 8707709972986590625834) (lf 86321931657349)) (node (lf 16308986035) (lf 7822257240352062128152) (lf 16308986035) (lf 16308986035)) (node (lf 65426781003847) (lf 1004411577950584844) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 7748461248061741924360) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 963877533110681628) (lf 990895278289190972) (lf 14698111123)) (node (lf 1515673) (lf 123156576960552) (lf 1515673) (lf 1515673)) (node (lf 1567320846287716436) (lf 1062939679261450276) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224719085) (lf 7969822179145682452492) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 155655) (lf 115457138689183988937637950) (lf 7969939272735994298380) (lf 155655)) (node (lf 88521223348365) (lf 116561319460908) (lf 115454224498756) (lf 88521223348365)) (node (lf 1126003273486450842) (lf 8855364989270316662824) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980353181) (lf 1004400584847409194) (lf 16980353181) (lf 16980353181))) (node (node (lf 10268778631) (lf 3440925) (lf 8117540251321749930004) (lf 10268778631)) (node (lf 30239724216359) (lf 136354475827320) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081278475) (lf 9298113871936450363438) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712081639) (lf 129749620613188) (lf 16712081639) (lf 16712081639))) (node (node (lf 44531361882121) (lf 3178833) (lf 990882084149657636) (lf 44531361882121)) (node (lf 7315234853) (lf 9298086833846011674640) (lf 7315234853) (lf 7315234853)) (node (lf 8929206032956583854226) (lf 122608834625599) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8657969233) (lf 6124985639985762959368) (lf 8657969233) (lf 8657969233))) (node (node (lf 14429642887) (lf 3441023) (lf 1098976173398458418) (lf 14429642887)) (node (lf 16443187349) (lf 6862945485923151052828) (lf 16443187349) (lf 16443187349)) (node (lf 66526426865689) (lf 801722103908155412) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130777) (lf 9002983960264349253640) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1597587) (lf 17249050873) (lf 8117306064141126238228) (lf 1597587)) (node (lf 778263) (lf 123158389964846) (lf 8117513257211776352326) (lf 778263)) (node (lf 16980091037) (lf 954858784151683116) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564909216) (lf 1004411580500721714) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 2885804043) (lf 3227943) (lf 7453250307880231714852) (lf 2885804043)) (node (lf 8486285992611741450374) (lf 9150269686876188377104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 8855401025763917086774) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 1098987168514957382) (lf 1925227) (lf 1925227))) (node (node (lf 5570207763) (lf 3178841) (lf 7969822193439333613606) (lf 5570207763)) (node (lf 130853629149350) (lf 1008892088638734360) (lf 130853629149350) (lf 130853629149350)) (node (lf 64327403610181) (lf 1004411577682149384) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315699) (lf 7453223270889304653832) (lf 16846315699) (lf 16846315699))) (node (node (lf 84122774184073) (lf 1080971122617221136) (lf 1098979471933341752) (lf 84122774184073)) (node (lf 93696104730989123407757334) (lf 1134992876326191132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 1004421474092253204) (lf 14564368537) (lf 14564368537)) (node (lf 16980599019) (lf 738667309266403340) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 828743699860488212) (lf 10000375941)) (node (lf 2214830097) (lf 954870335869190202) (lf 990910671452045392) (lf 2214830097)) (node (lf 614467) (lf 1080966172666970156) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1004418177973239864) (lf 1892515) (lf 1892515))) (node (node (lf 9887652990688889487364) (lf 3326259) (lf 7748461263454904713252) (lf 9887652990688889487364)) (node (lf 101716168335497) (lf 8855193839290336739344) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 1008923978100293710) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930667) (lf 122610311200848) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182728842672787832836) (lf 3424615) (lf 828755794488393770) (lf 10182728842672787832836)) (node (lf 1369155862459154448) (lf 1116976278525018136) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 121510599237781) (lf 1004384090159480844) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980582645) (lf 765686708007419912) (lf 16980582645) (lf 16980582645))) (node (node (lf 7969822186296669536392) (lf 123158389784600) (lf 8707854095871248138296) (lf 7969822186296669536392)) (node (lf 66524279021593) (lf 1008923974744850460) (lf 66524279021593) (lf 66524279021593)) (node (lf 120410684874907) (lf 891802892548751396) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 765688907835981836) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13355901063) (lf 3326221) (lf 990873288056537108) (lf 13355901063)) (node (lf 1351843) (lf 123159530987604) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 131956428636204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007269) (lf 1004423675799896124) (lf 2007269) (lf 2007269))) (node (node (lf 5301723143) (lf 3260741) (lf 90165322743844) (lf 5301723143)) (node (lf 129205167055019) (lf 8043564121643404345360) (lf 129205167055019) (lf 129205167055019)) (node (lf 102157552558725185994768402) (lf 9150666041026793046100) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584211023) (lf 1098997064119607384) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108257235077) (lf 3408249) (lf 990885382684442666) (lf 117108257235077)) (node (lf 8929061901273685835922) (lf 7896161310237346398232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 122604942393356) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 9002839845076273135624) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 1080971123422527516) (lf 8117513251714218213436) (lf 8043618171440365453450)) (node (lf 16711622809) (lf 7822203205952626606120) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218715) (lf 1004396186532397094) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 7305757406889440149516) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1138821) (lf 2105567) (lf 9003074034455920082956) (lf 1138821)) (node (lf 121506572181645) (lf 131952334995500) (lf 134148203872324) (lf 121506572181645)) (node (lf 33539064438813) (lf 9298113868637915480104) (lf 33539064438813) (lf 33539064438813)) (node (lf 778327) (lf 909820589593149482) (lf 778327) (lf 778327))) (node (node (lf 92919001325701) (lf 3408159) (lf 9003074038853966594068) (lf 92919001325701)) (node (lf 88859811084653856798556166) (lf 1135039058432458864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 8855419035764380090414) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16711999657) (lf 909835982755938374) (lf 16711999657) (lf 16711999657))) (node (node (lf 79724190736521) (lf 3342673) (lf 8117540260117842952228) (lf 79724190736521)) (node (lf 33538124849165) (lf 9298113855443775946768) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972369477) (lf 1004384089891045384) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990771) (lf 666607517010395144) (lf 1990771) (lf 1990771))) (node (node (lf 48929945346069) (lf 95668450910254) (lf 990889780731052082) (lf 48929945346069)) (node (lf 16443023509) (lf 8855193845887406506012) (lf 16443023509) (lf 16443023509)) (node (lf 12691900403601495457816) (lf 1004406080929234964) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16712114393) (lf 6789068428839538032652) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1409359877) (lf 17249018097) (lf 747678906567671828) (lf 1409359877)) (node (lf 1319063) (lf 1135002774548742190) (lf 972888576092667978) (lf 1319063)) (node (lf 516143) (lf 1080959575597105196) (lf 516143) (lf 516143)) (node (lf 876647) (lf 1004418177570586674) (lf 876647) (lf 876647))) (node (node (lf 10403029131) (lf 3162411) (lf 8117333094534983532580) (lf 10403029131)) (node (lf 2751782949) (lf 6420169578360718196752) (lf 2751782949) (lf 2751782949)) (node (lf 15906611341) (lf 1008922877246472250) (lf 15906611341) (lf 15906611341)) (node (lf 7181262891) (lf 1004418179181199434) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403094675) (lf 3359067) (lf 91264834371622) (lf 10403094675)) (node (lf 3154485289) (lf 7822176175558769311768) (lf 3154485289) (lf 3154485289)) (node (lf 51132995510293) (lf 122604673957896) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 8117306057544056471560) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119309428007063) (lf 878287699444989976) (lf 7969903268128231079992) (lf 119309428007063)) (node (lf 135802102669479) (lf 8043564128240474112028) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711884953) (lf 1062972117538930708) (lf 16711884953) (lf 16711884953)) (node (lf 16846315707) (lf 7748371178268217606156) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1105927) (lf 3178761) (lf 7748461254658811691028) (lf 1105927)) (node (lf 1319069) (lf 123158390063162) (lf 1099008059235991632) (lf 1319069)) (node (lf 1728707) (lf 981897974504865836) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1098979471933562936) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720907) (lf 3178809) (lf 9002839860469435924516) (lf 86321394720907)) (node (lf 12416524453) (lf 819734300642869264) (lf 12416524453) (lf 12416524453)) (node (lf 999912930287337614) (lf 1008926177123582030) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13429788193594314407980) (lf 134155384815696) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10182981046450943836164) (lf 3195245) (lf 8117396148228301717546) (lf 10182981046450943836164)) (node (lf 63225878470707) (lf 7600842268271616311320) (lf 63225878470707) (lf 63225878470707)) (node (lf 990910679573217428) (lf 1004396184787566604) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16980549861) (lf 6789203534629336137736) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959660571) (lf 878294296783290396) (lf 103359462277180) (lf 3959660571)) (node (lf 12416639145) (lf 1135030261869674524) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 90166329475108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 6936777489418304241676) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13745036271623) (lf 3195157) (lf 9002902902068126203924) (lf 13745036271623)) (node (lf 1351717) (lf 981902379597906006) (lf 1351717) (lf 1351717)) (node (lf 13893165191) (lf 1135039055815114796) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 122608834625604) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745239183) (lf 3211591) (lf 1062939679261229092) (lf 11745239183)) (node (lf 1053944578863022218) (lf 9297942718657935556624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605092925651) (lf 1080987070233444438) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194343) (lf 1099008059235991647) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 3539321) (lf 1062942977796210730) (lf 14295408773)) (node (lf 16443187379) (lf 9298113859841822457880) (lf 16443187379) (lf 16443187379)) (node (lf 135804116164807) (lf 1004421473555382284) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 8707709954294892953608) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 107213658357800) (lf 8707836083671761879100) (lf 33537050976269)) (node (lf 1531963) (lf 9150368779262130241576) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 122606687125542) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 7969840193544191967244) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138823) (lf 2023663) (lf 6789140490831622602772) (lf 1138823)) (node (lf 8117288054694580748428) (lf 819750800632234030) (lf 990910671452045380) (lf 8117288054694580748428)) (node (lf 1548475) (lf 1117015864165466152) (lf 1548475) (lf 1548475)) (node (lf 1827031) (lf 1004423674591936554) (lf 1827031) (lf 1827031))) (node (node (lf 10268844169) (lf 3178789) (lf 747687703466000420) (lf 10268844169)) (node (lf 127005338443943) (lf 684626311150501904) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197963) (lf 1117015864568119342) (lf 13893197963) (lf 13893197963)) (node (lf 2040037) (lf 945864779774967878) (lf 2040037) (lf 2040037))) (node (node (lf 79724123619464) (lf 3293523) (lf 9003001990056021557284) (lf 79724123619464)) (node (lf 90673421238057828838834188) (lf 1117015862554853392) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327672045651) (lf 828737102455177224) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 9002677715489687502856) (lf 7718199347) (lf 7718199347))) (node (node (lf 48929945329673) (lf 89619861700624) (lf 9003074055346641010738) (lf 48929945329673)) (node (lf 1098979476094877844) (lf 819740897712635932) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 136904298930391) (lf 1004411578487455764) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018041) (lf 7969660049559096819724) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2483134469) (lf 2105585) (lf 6789167512429386874900) (lf 2483134469)) (node (lf 1269903) (lf 954870335600754742) (lf 8117513259410799607882) (lf 1269903)) (node (lf 12617973920) (lf 963870381587218476) (lf 12617973920) (lf 12617973920)) (node (lf 1892581) (lf 1099000916571226162) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3391789) (lf 801730898994544676) (lf 13624270987)) (node (lf 2751782921) (lf 8855139796094808195088) (lf 2751782921) (lf 2751782921)) (node (lf 15839494284) (lf 8855419042361449857082) (lf 15839494284) (lf 15839494284)) (node (lf 15906726059) (lf 1062960569982378058) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161207443) (lf 3539291) (lf 1098969576328691750) (lf 14161207443)) (node (lf 7583686697) (lf 9297915701458217795608) (lf 7583686697) (lf 7583686697)) (node (lf 102762974726248130400518164) (lf 1004421473286946824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13724936101522781798484) (lf 747672309497905160) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 119307280490633) (lf 878304192119652376) (lf 1062950674377605176) (lf 119307280490633)) (node (lf 1107986675685277862) (lf 9297942725255005323292) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 67626072694859) (lf 765702102982148132) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 6272640659568023879692) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 9002839851673342902292) (lf 4765048839)) (node (lf 15100813465) (lf 981897981551394894) (lf 9003074072938827055186) (lf 15100813465)) (node (lf 11953940565910645915652) (lf 1135020364117164076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 891816086688284732) (lf 1876069) (lf 1876069))) (node (node (lf 9731940485) (lf 3440955) (lf 846766895268331556) (lf 9731940485)) (node (lf 1400875) (lf 963849490866208784) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 1117015866715603022) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 1004423677276291154) (lf 16175177963) (lf 16175177963))) (node (node (lf 117108257235091) (lf 3285391) (lf 7305757423382114566186) (lf 117108257235091)) (node (lf 12550856883) (lf 9150368770466037219352) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 76970377863180) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 828737102790721544) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 878301993364799516) (lf 8707755018878469062716) (lf 10537361547)) (node (lf 12416639129) (lf 927833887449907240) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605909) (lf 972867685841567780) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 9002812825677532119052) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 9739988966106397196292) (lf 3326229) (lf 945837291111841812) (lf 9739988966106397196292)) (node (lf 10773348923201055662114) (lf 1117010368419266646) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 118211393151111) (lf 1008908582789791790) (lf 118211393151111) (lf 118211393151111)) (node (lf 1958119) (lf 6375997508) (lf 1958119) (lf 1958119))) (node (node (lf 11745222791) (lf 3162443) (lf 8707755005684329529380) (lf 11745222791)) (node (lf 7315234859) (lf 9297978747454954586128) (lf 7315234859) (lf 7315234859)) (node (lf 133604958691475) (lf 1080987070501879898) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040943791) (lf 6272523563778688778248) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838921751) (lf 3391869) (lf 9002983978956046925866) (lf 5838921751)) (node (lf 12013838485) (lf 1008926173499703320) (lf 12013838485) (lf 12013838485)) (node (lf 8191327264458147414166) (lf 1062972117002059788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 990866690986770440) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85835946946058649289785356) (lf 878304193193394216) (lf 990900775847247940) (lf 85835946946058649289785356)) (node (lf 94905178124558541550600218) (lf 9150404808059149271080) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218709) (lf 122606687223846) (lf 139103322218709) (lf 139103322218709)) (node (lf 9335178535360133824700) (lf 76971183210508) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 286725) (lf 1007711) (lf 972854491232206860) (lf 286725)) (node (lf 86322065875085) (lf 95668450738220) (lf 972888576092618820) (lf 86322065875085)) (node (lf 138001260109995) (lf 9150422822457658785832) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 1062972118746890278) (lf 16980353237) (lf 16980353237))) (node (node (lf 92918464454791) (lf 3522841) (lf 7969939277134040809492) (lf 92918464454791)) (node (lf 15369314469) (lf 1135026965952036954) (lf 15369314469) (lf 15369314469)) (node (lf 1777801) (lf 1008922876441165870) (lf 1777801) (lf 1777801)) (node (lf 16577781959) (lf 122610042732612) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973581) (lf 3440975) (lf 9002920925262728740900) (lf 1140973581)) (node (lf 59926403964941) (lf 8043708236831480463376) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056162730178) (lf 1135043460572610680) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974385) (lf 7969624018563054534664) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 3359103) (lf 97861904138290) (lf 12282159251)) (node (lf 16443220153) (lf 756690502258327580) (lf 16443220153) (lf 16443220153)) (node (lf 66526426882133) (lf 747678908379611156) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259286072) (lf 8117513223126915891208) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 1335435) (lf 8658067577) (lf 738671708118220820) (lf 1335435)) (node (lf 270363) (lf 954870335063883822) (lf 9002920943954426413126) (lf 270363)) (node (lf 139100906021021) (lf 819750793317302316) (lf 139100906021021) (lf 139100906021021)) (node (lf 1013431976714764448) (lf 1004406082942500914) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1006739467) (lf 3326245) (lf 6936741473815424745508) (lf 1006739467)) (node (lf 127005338427527) (lf 8043465042451602014224) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416439435) (lf 1008919578443104310) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974441) (lf 1062958370959122502) (lf 1974441) (lf 1974441))) (node (node (lf 1543675923) (lf 3424599) (lf 9002812839971183280166) (lf 1543675923)) (node (lf 131403384971407) (lf 702645107706527768) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076869) (lf 74773166587912) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880275) (lf 6936714436824497684488) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054144109948558278664) (lf 954870333050617872) (lf 972878680487919672) (lf 84628054144109948558278664)) (node (lf 30239992635415) (lf 123155771654172) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930389) (lf 945837291984273428) (lf 136904298930389) (lf 136904298930389)) (node (lf 8389615675) (lf 6567779557548658819084) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 6789203541226405904404) (lf 9463472261)) (node (lf 999887088542466190) (lf 1116999922186387510) (lf 990907372917112912) (lf 999887088542466190)) (node (lf 1597507) (lf 954865381221548076) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 909828286174543928) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3227955) (lf 7305739405685070168100) (lf 1155085)) (node (lf 3825541129) (lf 7600815242275805528080) (lf 3825541129) (lf 3825541129)) (node (lf 61028197556295) (lf 8043735292514105196622) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 118753631862864) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 3514795) (lf 9002983976757023670310) (lf 1220629)) (node (lf 7583637521) (lf 954846689523761176) (lf 7583637521) (lf 7583637521)) (node (lf 121510330785941) (lf 1098953083654496264) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549875) (lf 9002758780282980319240) (lf 16980549875) (lf 16980549875))) (node (node (lf 6789122479188201341064) (lf 981891931351760920) (lf 8117540271112959230008) (lf 6789122479188201341064)) (node (lf 31339772715033) (lf 1008922875233206300) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439131) (lf 1004406082002976804) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558109) (lf 6936741460621285212172) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 11208351879) (lf 3195149) (lf 81369229721620) (lf 11208351879)) (node (lf 319523) (lf 963886881576763476) (lf 319523) (lf 319523)) (node (lf 12027736550504854511682) (lf 1135023662652096556) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852564517) (lf 945859282216828988) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154255887) (lf 3178821) (lf 9002857874867945439268) (lf 3154255887)) (node (lf 90068884478223274941366282) (lf 6715398548333900709904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1080987070099226708) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 990910671653404760) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537345173) (lf 3342709) (lf 9002857878166480322602) (lf 10537345173)) (node (lf 133603213631667) (lf 1008908581313396760) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834326425623) (lf 909804096918732812) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 7969822176946659196936) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 981891931620196380) (lf 1062952873400860732) (lf 12550627467)) (node (lf 2039993) (lf 1080956277062205480) (lf 2039993) (lf 2039993)) (node (lf 1567303803656110108) (lf 1062972118612672548) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 141304224719069) (lf 8707691942095406694412) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 155659) (lf 2105595) (lf 9002956940865608237068) (lf 155659)) (node (lf 121506840682645) (lf 117660831105068) (lf 118753162035268) (lf 121506840682645)) (node (lf 1126003273486385306) (lf 9150512894450206359592) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9298167940976811344028) (lf 1004406082405629994) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 11342520455) (lf 3490077) (lf 8707836061681529323540) (lf 11342520455)) (node (lf 30239321546759) (lf 138553498820732) (lf 30239321546759) (lf 30239321546759)) (node (lf 12175328519692063694914) (lf 1008923975952810030) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974503) (lf 129757338239044) (lf 1974503) (lf 1974503))) (node (node (lf 5435957261) (lf 3211601) (lf 1062939679261327396) (lf 5435957261)) (node (lf 4094009357) (lf 8043735258429244735504) (lf 4094009357) (lf 4094009357)) (node (lf 8929206034056095482002) (lf 630578720997998600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194349) (lf 6272559592575707807752) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429905047) (lf 3473791) (lf 9002902918560800620594) (lf 14429905047)) (node (lf 12684927125) (lf 7600815248872875294748) (lf 12684927125) (lf 12684927125)) (node (lf 1549304248486510676) (lf 1004400583371014164) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16712130745) (lf 9003001974662858768392) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 7158066364012550996100) (lf 17249050865) (lf 8707601874500905631764) (lf 7158066364012550996100)) (node (lf 778255) (lf 1080959579020197934) (lf 9002956972751445442630) (lf 778255)) (node (lf 16980091037) (lf 963865983540641836) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 1004413779524010034) (lf 843877) (lf 843877))) (node (node (lf 5033517067) (lf 3260711) (lf 765702101975515172) (lf 5033517067)) (node (lf 8486322021408760414342) (lf 9297843639466133225488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906611403) (lf 1008926175512969270) (lf 15906611403) (lf 15906611403)) (node (lf 7449976939) (lf 1099000917913403462) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570453523) (lf 3211609) (lf 8117396146029278461990) (lf 5570453523)) (node (lf 130853629149326) (lf 756688303235072024) (lf 130853629149326) (lf 130853629149326)) (node (lf 48933972254741) (lf 909801897895477256) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 738665111048454152) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462613) (lf 1116999919636250640) (lf 891813886658396216) (lf 101715094462613)) (node (lf 101717107957927) (lf 6715398554930970476572) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 990873288258060308) (lf 16711950553) (lf 16711950553)) (node (lf 16980599003) (lf 7305649320498383061004) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 7305739396888977145876) (lf 11074117765)) (node (lf 2214797329) (lf 963877535123947578) (lf 1098997064119550032) (lf 2214797329)) (node (lf 680003) (lf 1116994970222805036) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1004421476508172344) (lf 1990891) (lf 1990891))) (node (node (lf 9887652997286160605194) (lf 3359031) (lf 7969822192339821985828) (lf 9887652997286160605194)) (node (lf 12416524455) (lf 9150341744470226436112) (lf 12416524455) (lf 12416524455)) (node (lf 113813078204559) (lf 8855401038958056620110) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722712109) (lf 129749620613200) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 83418980732527781374738436) (lf 3506535) (lf 7453313361573549899818) (lf 83418980732527781374738436)) (node (lf 1369155862324903952) (lf 1134990677302935576) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 134704738771093) (lf 738667311078342668) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641205973) (lf 7969759126551875895304) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7969822190145161576584) (lf 1080971123154092056) (lf 9003002001051137835064) (lf 7969822190145161576584)) (node (lf 1405154423445192728) (lf 1008926173768138780) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 138003407855771) (lf 1004411579561197604) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 7969759128750899150860) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13356032135) (lf 3424531) (lf 1062930883168206868) (lf 13356032135)) (node (lf 1368227) (lf 1080980471888609364) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 136354475212844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876133) (lf 1062972120223285308) (lf 1876133) (lf 1876133))) (node (node (lf 5301985295) (lf 3293509) (lf 945846087204765732) (lf 5301985295)) (node (lf 837765199679471754) (lf 1008901983706660880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438002440724053245970) (lf 1008926177660452950) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584210991) (lf 1099000919121363032) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295441557) (lf 3424633) (lf 1062942977796112426) (lf 14295441557)) (node (lf 12685090995) (lf 1008922874964770840) (lf 12685090995) (lf 12685090995)) (node (lf 135804250415315) (lf 945832893937762316) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 846751501300236296) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 8707809062073997606972) (lf 1286173)) (node (lf 12416524441) (lf 8043564134837543878696) (lf 12416524441) (lf 12416524441)) (node (lf 14832853205) (lf 1004400584578973734) (lf 14832853205) (lf 14832853205)) (node (lf 139104664527037) (lf 7453331359479384997900) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204357) (lf 2056439) (lf 6125057704176870785044) (lf 1204357)) (node (lf 121508719730837) (lf 131954482479148) (lf 972892974139195460) (lf 121508719730837)) (node (lf 68723570860077) (lf 1008923975550156840) (lf 68723570860077) (lf 68723570860077)) (node (lf 778319) (lf 93464864358442) (lf 778319) (lf 778319))) (node (node (lf 10268778629) (lf 3440927) (lf 6272640672762163413028) (lf 10268778629)) (node (lf 88859811120682653817520134) (lf 1135039060579942512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 9150566940944269787182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892521) (lf 1004413780866187334) (lf 1892521) (lf 1892521))) (node (node (lf 88520417976457) (lf 3162451) (lf 8707836070477622345764) (lf 88520417976457)) (node (lf 59927477723173) (lf 1008923973939544080) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327403610195) (lf 738665112055087112) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679251) (lf 7748299118475156291592) (lf 7852679251) (lf 7852679251))) (node (node (lf 31337759301641) (lf 878287698908119056) (lf 1098976173398556722) (lf 31337759301641)) (node (lf 846777896962130068) (lf 9150341751067296202780) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 123709622509781) (lf 81370236354580) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712114361) (lf 6936642381429482881036) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2483101701) (lf 17249018081) (lf 7748380189865518874644) (lf 2483101701)) (node (lf 1319055) (lf 1135014320159031342) (lf 990902974870585418) (lf 1319055)) (node (lf 12685090977) (lf 1116988373152940076) (lf 12685090977) (lf 12685090977)) (node (lf 942183) (lf 1004421476105519154) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3195179) (lf 8707628904894762926116) (lf 11476770955)) (node (lf 31338833174565) (lf 7600761199080276983824) (lf 31338833174565) (lf 31338833174565)) (node (lf 15839494346) (lf 1008923976758116410) (lf 15839494346) (lf 15839494346)) (node (lf 16040960235) (lf 972888576562495562) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3391835) (lf 945847186716393510) (lf 12013707411)) (node (lf 3154485265) (lf 1008898685708599320) (lf 3154485265) (lf 3154485265)) (node (lf 64327672045589) (lf 945830694914506760) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306045013) (lf 8707601867903835865096) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88520954912905) (lf 878294296514854936) (lf 945857082321141816) (lf 88520954912905)) (node (lf 100617327796375) (lf 1008901984511967260) (lf 100617327796375) (lf 100617327796375)) (node (lf 9150593986187843240088) (lf 1098959680724262932) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16846250203) (lf 7969732107153134878732) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 7969822183543728963604) (lf 2617319431)) (node (lf 15100813469) (lf 1135014320964337722) (lf 8117540285406610391122) (lf 15100813469)) (node (lf 1459221260487139394) (lf 123159127375916) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1990819) (lf 1099000916973879352) (lf 1990819) (lf 1990819))) (node (node (lf 9731940491) (lf 3277113) (lf 846766894463025188) (lf 9731940491)) (node (lf 11342749833) (lf 837748699420786704) (lf 11342749833) (lf 11342749833)) (node (lf 1071978770998050958) (lf 9150566958536455831630) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13429788191944845590572) (lf 972892974609006674) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981046451145187332) (lf 3244397) (lf 8707691958588081111082) (lf 10182981046451145187332)) (node (lf 11289920815357227327522) (lf 7822203197156533583896) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098997070630109332) (lf 1004400582834143244) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980549845) (lf 801715505026449416) (lf 16980549845) (lf 16980549845))) (node (node (lf 6107144219) (lf 107212853051420) (lf 945859281344299068) (lf 6107144219)) (node (lf 12416639129) (lf 783718697226567720) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 122606553006116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 801717704855011340) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 22541129293831) (lf 3227925) (lf 7748542319452104507412) (lf 22541129293831)) (node (lf 24741763391493) (lf 123159664943190) (lf 24741763391493) (lf 24741763391493)) (node (lf 15503909063) (lf 7822239238048180518958) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 111057050353732) (lf 1892455) (lf 1892455))) (node (node (lf 13892722831) (lf 3227975) (lf 1098968476817063972) (lf 13892722831)) (node (lf 3020251173) (lf 6863008529720864587792) (lf 3020251173) (lf 3020251173)) (node (lf 118211795902611) (lf 1117015867252473942) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194319) (lf 1099008066416705644) (lf 16175194319) (lf 16175194319))) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7969939289228668715050) (lf 7822122132367603810436)) (node (lf 12685041829) (lf 8043744270026546003992) (lf 12685041829) (lf 12685041829)) (node (lf 118211661586583) (lf 1004423672578670604) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 74772159954952) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237020685) (lf 783718705078321192) (lf 9003002003250161090620) (lf 51129237020685)) (node (lf 33539064487979) (lf 9297942731852075089960) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 1004411579695415334) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131196) (lf 8707709956493916209164) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1204359) (lf 2023647) (lf 6936714443421567451156) (lf 1204359)) (node (lf 8117414157133615939732) (lf 878301994572759086) (lf 1062968266563715140) (lf 8117414157133615939732)) (node (lf 12685107357) (lf 1135030262674980904) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 1062942977796333610) (lf 1827023) (lf 1827023))) (node (node (lf 11342585993) (lf 3195173) (lf 7969741127546529169444) (lf 11342585993)) (node (lf 100616656707719) (lf 6420151563962208682000) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772377291) (lf 1135030263077634094) (lf 15772377291) (lf 15772377291)) (node (lf 16711983273) (lf 1004418178912763974) (lf 16711983273) (lf 16711983273))) (node (node (lf 87970662170764) (lf 3342675) (lf 9003074047650059616292) (lf 87970662170764)) (node (lf 1433647) (lf 1135030261064368144) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 828737104602660872) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 6125057697579801018376) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846101) (lf 107212047745040) (lf 7969840217733447778360) (lf 48932092846101)) (node (lf 1098981675118133396) (lf 837755296490553372) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 123709622509721) (lf 909808494965243924) (lf 123709622509721) (lf 123709622509721)) (node (lf 16711884985) (lf 8707529812508821061644) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 4630618117) (lf 2105569) (lf 765693305077186580) (lf 4630618117)) (node (lf 1826971) (lf 963877534855512118) (lf 9002956974950468698186) (lf 1826971)) (node (lf 17181409464) (lf 123157516566572) (lf 17181409464) (lf 17181409464)) (node (lf 1925349) (lf 1004406083345154104) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3211569) (lf 8707664933691781955620) (lf 11476885643)) (node (lf 31338833174537) (lf 756683905188560912) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 1080987068354396218) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1098989367538040895) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 3178845) (lf 891803991053746214) (lf 12013756563)) (node (lf 7583686673) (lf 783709901133545496) (lf 7583686673) (lf 7583686673)) (node (lf 121510599237843) (lf 990866691188293640) (lf 121510599237843) (lf 121510599237843)) (node (lf 13724936103172250566740) (lf 747672310303211528) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 119309428007061) (lf 927848735823216664) (lf 1098979471933440056) (lf 119309428007061)) (node (lf 1107986675685277846) (lf 1008906382558543900) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825608357357961242) (lf 1004396186398179364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 6936723446222775697420) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 8707709960891962720276) (lf 9597689991)) (node (lf 1319057) (lf 123159128072270) (lf 8707854113463434182744) (lf 1319057)) (node (lf 11953940565910645915652) (lf 963886874261880876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 1004411581171810364) (lf 7852630117) (lf 7852630117))) (node (node (lf 10537279629) (lf 3506491) (lf 7748479277853414228004) (lf 10537279629)) (node (lf 32438747504683) (lf 123154966347792) (lf 32438747504683) (lf 32438747504683)) (node (lf 184725470322766) (lf 1135030265225117774) (lf 184725470322766) (lf 184725470322766)) (node (lf 16980484331) (lf 1062964968028889170) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537312403) (lf 3482023) (lf 7453331375972059414570) (lf 10537312403)) (node (lf 12282388627) (lf 9297942723055982067736) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 76972189843468) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 7305739390291907379208) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 878304192388087836) (lf 7969903270327254335548) (lf 12550643867)) (node (lf 16711622839) (lf 954855485616783400) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 1004421475165995044) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 6936804511016068513804) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9740061023700435124228) (lf 3375385) (lf 972858889278717972) (lf 9740061023700435124228)) (node (lf 88255274378863047984037892) (lf 1135024766928781398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 9297996778346138517550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023655) (lf 14965932100) (lf 2023655) (lf 2023655))) (node (node (lf 13892706439) (lf 3195211) (lf 9002902910864219226148) (lf 13892706439)) (node (lf 33538124898341) (lf 1008908580776525840) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361377491) (lf 1117015867520909402) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 6789032397843495747592) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893331) (lf 3416479) (lf 6936804531906789441586) (lf 10268893331)) (node (lf 16443138213) (lf 1080987066072694808) (lf 16443138213) (lf 16443138213)) (node (lf 9076798002144061571222) (lf 1098955282677751820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259515480) (lf 1062924286098440200) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 85837127663781805736280084) (lf 123156577935400) (lf 1062958370958917700) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 9297978760649094119464) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890928797) (lf 1004418176765280294) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872510601273245884) (lf 972854491232108556) (lf 9445872510601273245884) (lf 9445872510601273245884)))))))
set_option maxRecDepth 524288 in
private def p38374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40d29e2c0f5254d4f0e0c29142a78309b402593890c7a0a229dfc26d0d064c8400982aea77b07540ff53bb8a4a4862448c8e511214ee60ec87a909d216fa9dbc259038d4ed63d8840aa767161c60b53b18b1a161c5bc53af8dea1bcc32d53ad83060eea4b7c97112dd4eae34186aaa753018c02480a2a74f41c4910851924354e9684992230a46496a9d1c4490086054c7c3845c8a171cbc28551438c3a1dc423b8580a27b40ec8a1852322794e866dc8ee50a463a4a285c1430a154e7e22986c70cb54e763258023055d4e6e30c85b104ba20c43145399846608ec0e353978096018c0515395827214329c9c01b0046028a9c8d38527114e3e0248177271b007c05150efa1de146c28990f0a1df444c29390eea717187430c85b6a713018c15753878c36187428353858d121a14411435984d60d629c1c251038d4e0622a81390a154dfe3d8840ca6fb20cc220537b88aa142a42ec94510b94806900920b098248529bcc26f0d060aaa9bbc25b26eb10ac220537184a6109c3069370a6e71ec4207537183be08829b7c6c701860bd29b6c25508793f467e88fc705fa3fda7e8c31105f23f4293ec30f24f94dae19693698e021bf432d4459889211629b3c26901520ba2316c83b0c593e767ce81a3033a3e527cecfe503363e729b2c83f08894d8e08781131dfd4d867a4903d033a454a9afc8290fa922de22686b5116e4d629aec03f08bd4d6e119823b03914d6613480af05d1117e330845e91df25144775357846608ec0e75355825a010429292bb26a74adc0a9487b928a21ea7c7c3cd0e753e1e478887d91c621f27becf871f1e14847be53518c8e19243de534f8c7e19043de528b8d164a2a9a6c66b0d061eb2153c819054e0cca9a5c83f04c611029a4c83f0c554d1e41f826308854d1607a811ea68710b49a0c83308854cfe12f8442a67b1124330845aa67702a497452958cbe4a5299cc70b1eed4cde3d6882d10454cd6228861f0c3a11fa999c26126154cae41f932aa663068c0ce904ca65f1e3c3ce8822a65b06742988152918b02bc173412392ee231208ec123046e0472995c61904c618b20e8c1d10cce198c91241d1a1ea197c87b41cd839a08d40e853298286143a1d5c43307554c9e01c845b264b01f4991c85711d14c863378288a63f00e422d531d88a201a4080847ea6370ebc9454369805e4a441b483bea63319bc98bc04f05114c5627b8501198d4c4e01781db048d222e4bf888aa623096c987c185039d1eb63d687ab0cb54c3612f930b81ea0482144c26d05110ab613782aca51709bc945530990720f7c22253078cda1e5c355530588a2097c090806901ee11fa26bc61f0202135a981c7b309f21752980c25f02414bfe0268135005d4bf60c1825b07ba073a97dc7b90de6208a112c2630889088e111823304494b9631d92e50dad4be629c812b02a94bde33c805d08d94bd693992f380fe4bc644f885792f2215a965c6f90e25213e32e866f219e469c1328045109e0a0c33790cf0cd64b2a975c3170505213e452884f11de469c3378449219e011497552ef82160332976c95711414bae32e845aa5d300cc08680cca5cf210c47352e592a625dc4a452e38f9214dc39e52c984ca00f496452e183de055296fc6b3060e1b4a96ec7cb0da94b6e12881caa5b34b3c1098135022a038a96bc0e3040e083412352d580c2017c00992cf0806091a969c45b0dae4b46475895792d2255a967c211022e038a966c32122a54b2e18691c89097212c4b1873ca5930c6414152c78eea063c1df48fd91fa25dc47352c591fa25dc44e427f807e09a4180866904fd4b0e0db81ad048d4b0633280430a72117a95fc7110e1e208a95ec525025a055295dc66705054ae63ba818f0afd4ade451887992ba21e295ac78b0f22208a959c17b0ebe4ac60d592af8f0e4ab6442894712e54aae37b8712a55308dc11a8331103a0f02953c6f906614a9621981790ec20eb43c388cf131225aa784d2a5061a0c2c78452a59df60c4c79b52a3816e038a950c6190c594a7e3c6879b10451b6634182cf076601ac15746d58db218c436a529d8d621b5a94dd29b20c20e2c825529b87220e0c82e490587220ddc8244007800e001494d4135826a04cc12344d78e06135a3ffc61f0e06136a3fec7fd101e1ffa004c0090006241294dc71906b122ce30f84d690a7214c45948f9928a23e2479c97711f9210e42188f2916b25dc45a5299908e23fa94bc00700061acc17352958f961b5a48dc185048d23d6425891a9193212c4644847908e23d2482c6b1092522ee4808969123122de24988b71175231e36b88fd12ee254a45bc84f120922ae4558979116d22a64bb88a89173231c4b488b8a52706240c6802ea523062c0c3802ea51f06040bf802ea51b19ac389528b80de0aba944c61b0932135a943c41f250b0954221409191b226244bd4087810e02440175283861a0c2c17b8fd0a503445c1898fb6a4ff447c1898fbaa4fb0c4c17d9164a4f749ec2898527234949ee8d3851b238149e611a823b044149de13780230c960ac293ac237047a0882939c26504fd0d9e137864906ce0ac2938c80f24df077c206526d80ce01ac123526b8a2a149c8445269889214bc22c5267a4ce49a401980371f2149a69338f0b007a3be2933c0350076010477d52658cae19540478099005d) (ReplayFast.packedGroup 6 0x210444e8282a7ab20cc9ea545f83aa51763d383fca8b71af4178545986163f3248dc61d1235059641d93b882b305940ac802ea8af0b7c1fe460590621812a2ac83f287d514e301825712f151460f09418a89f20c430093fca89b0cac19886fd05e9505630088312829512e3349449808a115c1409447914e23c2a22c241038d510e12e8628a8831eec2ec543f84b60fbc222543d813e4c32a1dc14b035150e6176832ca86b1ed4a1a543781e60482a1ac1e306d61042a19c88d110606a2a18c891130950be04f811ca85b03dc090542b813a4f72a14c0630559509e37b80f72556047c25988b2a84b121409054238d060ab2302c2570c0a18aaa10c6010c55507e0f085d6a83b08f408d45c18f4a1702a0dc8e31305506624c85d6a82f198c18c92c925db4bb436b541584c618aaa09c49909ad4ee612b93b8a8231264a07c1eb0f76175aa06c47109a9502e0a581fea81311c426c881d0b01501e07a832ea80b03d49fb5403803a0bd239fd3d70e7d50064478200a7ff210447353fd84c218aa9fdc88b11014fe60eb87a509d216fa9fbc6f9065d4fd6381832ea7e71a0c9c453f191ea23b29f7c7a50b7d4fb64ae894ca7cf09040e753e58b62097495053db8b4a4a829dcc6030c554e9e12a844480c3017c0308246909b213444953918cd61aaa9aac25b08894d36118894aa6931bdc26c533b808e4cb60719327803a028a98fc66527b54be633593aaa5c711c42c052d9a546038c07c832aa5af1be419652d5910606aa969c0c702394b3e02692d6a577007496a52b388924b4a952c04d25b149a613793e6932709bc9f2499184de4e424c7c449264d26362c592b2931744dc9d34989806a4cb24c3c3cb254925fe32f92e292fb184c9dc48b7815e22da4bcc619269125de137934c92e309949aa445f8892117a4b4c449263d231635a88c492c70c1c99d495f907a1c4a112c83b0449251e02092ba928b011c967493b80864be2482c38f120909ee132827a85d309a417442e784d20b9a24bc44d092d119e225846688db112c23643ad88660eb214bc267052d0a56133829489271134249428184ca0a0213ec26504f90a0e132828286b709ac1ad435784d60d5a22dc44908b52396021926888af112422b44ef889e13ba234c44b08d111ae225846a88df112c23744eb889e13aa276c44f09d9170630985c090e3239443840b191ca02c2470c8e511c1234e47288d2910f23944434231928e08c2098c9470261223e4a3888e91c7251c49d4885928e2212008c8e30021230e47188c2914f238c453486d91c621b242fc8e310bd233647188cc909b25144264933928a24ca489c945122521ae4a2886a923b251448e490992be242244cc971113121864b88860924325c4490492792e2249a4aec97f12f924de4bf893691b725fc46d48bd92fe22f244dc9891135218e4c48862926b262449a49239312248a46cc98911b1233e4c488ce92a325744b1494392ba250a498c95d1261235e4ae88d6928325a44a0491192d22442480c969120123064b488c090d325a4434492f92f224ba487c979121d22fe4bc88be8c7725dc31d484192ee210248bc977122d20364c7880c929f264c406494d931620324a5c991101925264c6880c9137261c406467b92a219ea44cc94d0cf5225e4a7867a8c77252431d4893929618ea118c899046121c644d823090df225c1184863912608c2098c8710261218643781308163218c058485190c202c2008c851002121364268010909321240084845908a0042420c84100214bae132865f25d50fee21883fa87fb10c41fe45bf8c2616fa2b4c6150ad115ae30a856a8997185c2654491889a124224ac44d0929123e226848e89e3113c278526b8a5e49aa9e0c2c927814efe16593be8c5b1864316539785924e5a9f5c26326c94e261379388a73f09c49cf537181be4dc29cac45527294dde1f29376a6371a2c98d53598d6a4d629a2c25f26890a9e07e82a6a6531cbc99452c188924b02964c66325914bde22592f6a607186c98144db8c3e136a177c27105dd0bce13882f285e309c417845d18c361742256c4530959135630f84d489a7187c26944d98c3e1362283c4550a0d0abe13782ae855709bc15542b184de0ac217ac27105e9143e22a850e8a13115428442a984de0aa22c1c61d0b05160630e85808aff18742bf436d84e60db223fc45108fd143622a850c8af718742bd457d8c3a15f2314c6190c514fa637b92888bb3186c2ec45d58c3617522e9c61b0ba5175e30d85d68c4f186431346258c321892315c6190c554f3e22893cea787168c9e1539d8ce64c5a9c3c455270d4dbe138936e8cb319649ce534384aa4d0a95cc61d25711b6613786d8910725c444153e785520abc342832ea7cb1a0c15753e3865603f407a80a2912b225411853e182aa4f7e7c3845c9253251c49448d192e223429eec25902414f6e39d93d988ba4f5e4778964a27b04ac9d15037a06e44f29eac25b08854f4e43d8964a7a31b6c370865a8653208c1948246a79f01bc345847ea79b03f407c802e88bb112422e53cb8036190c14453c98c96008c15653c783060efa89bd1370a2e14c42969068a26f44dc292852120d544de8438539242d40e63d785f90ff1142e22a850aa06b40d489c8539207140d6298852d206940de9e390370a7244da9e3c5250a42)) (q (ReplayFast.packedGroup 6 0x2612afdc319128d55fe05586b12afd57e648b8872923b247446555f78b5e18b2afac7af0ba157ce0538230abe3043406941c3815603320dac1c3036a091aaf7c1e10bb157b605586b1092557ae1d782aeabd321f40a95353a6a64b22a7bc77529ed231e05586b1118e124aaf3c03d006e3c0aaebc12f06b6575c14155e5852a0d2c46088acabc74fc422e55e1856a49caaefc5c327295776022950eabb7106439e55d9861a0a0aaebc12311395756133828f05222132976d2ed05012236100878712de2232ae7c12f2b9d574e334804505055746334947b808a51eaae7c71d09e15736ac1894aab97067404055c9801e0d6aae3c669008a116aae2c6b30dad4f66319845c815b4f6439e405b84ce02b402d8010ab8718fcae0c64f0eb556fe336875aab7b214c478557986b255e446555bbab6a256436b55b98d661b4aadbc45d25a21b4aa98c057057254c2ab1c0452ac556d647792c0ab67152c3ad407b80ae066c03d55b18d661b5c20c9358ab5f148439d55ad863249ca495c87112565452ad5c19f02a555be1fb956eab534a6424955a78e464deaad2c12d02a5568e01c845d264601faab0d56124e5568642f8080ab3f07e40aa559d826e0db2acdc17b29ea566695681a8ab2f19c43f6875aab2b170c283513d8a7244f2ac9c05901015646020819b058a54c2ac7c05903360202ac6c0a90199562e494894aaaab55544bf55898d6a124a978d2f10101561e2c58b16ab0b4bc493955838c2e03bc11855818d1601bc158557f913a229445088f310d6255c24980cd09ba1b4aabec669008a55daabdc1a3010151eea3d8282892b02bc35a8494aaf323bc22e5577aac20a0aabac7230eb555ce4138986aae3050c397836caacf09ecab380ccaadf000c00282e911720d6aab6c19b153955ae16a9318a7a71c6409593d306b2232c091887b12c23e3e7c78152a7a70f1c1e4815327a61ceaab4c0a901a14d9e1fb86b326cd559e43488a0aacb22cc23f55638502558645288ef08b5557e05b82eea56f01040a992b7050155762b69380aab702840e755598e3a04bc277555785061cecaaac9511145554e38c873aaaa31c8c9ca554f80c60aa2a8ac58b2a29553621887a71135552e0228457288e49caaa4c045008240faaa3c27104de0cb2396c83d287d1ca63968728aa8b1e9c3eb5543808209eaaa0c83b27f954fe12e81850c5220442c0553d84c218b2a9dc237116554e60c281c8aa6f037c1298220aa6b096c21e5533806e0b143339531810254be9788280aa5b015c01c80812a574c8c22c52afa55e06a2a94c1eb0f761752a93c8370f41549607880f3005d548e41b951ea84320c4a1043fb83aa1e9c1fd552184c625e2a8fc2570c51547613092a0aa371d8c0be83acaa33097ca84c3f12a11545e198944d10264a1aa82c41b05be517aa77c25f01ea5414a77930caa2b05ec3af8568aa2743941618f74aa23236c4a6550f8cd21172a86c3e72a1320e422254ab83aa1064a55945eaa0b097c07a9345016e542419282712a0a0f4c1518445087a204420e82f50ca20374a85d291005e0d7c1df55098662204c221841d28995416a1e9345016e09c407a825f2a0a110c407881306621964986804700c64e24017864705ea078c1b1840caa0f15042c15505a87a4d1405b80f5083a513417a864727124c3297fc0b704e24bfaa81c76107961e02a80c5e10bbe33aaa7fc3cb02f21d841d654fd86260c347d454fb9fce0c2c86954f98b1616346715281a5020c341859010a9ef063c2c154f58ebe1e0a61ec17902f630f2a79c141027a091aa78c4f30af532f63d387a5197953be197832b10261c0422283e307a64e22a76c42b268108961ed8224a9d7077c123548181fe1bdca4054e983be103aa73c1e1093e175aa72c80f0f6a1ee4946865aa9c7340c58e84dd19b95386381810109b1537e07081710445537605b94d8a9b7027c09054d98d7a0bcaa6bc2f3017602dc08f5373884e4dcaa6ac1df26fd52aea558200854703f4151833082bb05740b6802ea9a7011c071488389e615fa083c1d508620934a6981fd020e042c43788830349534e44688891106218c08481a4a97f1c0ca5f54d18d8a0bd2a67c7a50fad50cea198204a99b52ac0ff54cb831e1602a64c1850b01531e1a3834517d15316469894ea9874f3419854c188aa114c2e954bf82020cc2a5ec4d726de4fd2a5dc5b1265552e625081e90bad52d624c94b4a5ab4b5444654b783ca091aa5ac80f102652ce2eb94b1847a22caa57c3db088a20444099498a95b50c410054ab911e237a9edc83f27b552a6441886ea94f013495154a5a8621f52a51c04d01c552860c292e2a93f075c2df549d847a175aa4dc5ad0399526614c833104820f029fac10127e9525e066886d11e15256478845aa92711c426c549180920184017548f88e2134aa46c1bb0092522e03080a2a91308f409054198f5e50622b0c8e303ae1e9411885610b7d521e4458200a90b060c0e5548381ca218aa40c47509b151fe1819160a8fb4dbc25b547ba88e1172a3cc237088551de41e933ea8bb0754a2e41dd83b60774017547583c6091aa2ec41928b94d0612f9340a8e70784110537383be4dcaa38c86d12b551be3b68822a8db1ed420687298e52208aa35c25528d320f4221546790260cc2a32c03f01a1518e3dc840ea8c3) (q (ReplayFast.packedGroup 6 0x206440987f72e6a5c5c350973aae6700e4b99573b85fa429c31f80b705e60c9484d88132e76110c942825f29a63c9c15e8acd2e7b044c86e573b868a1b441a1933f15a15ce69738968ae6f4cfcb975735ae5a1c2c86e573380fe5cc69918968a807500c195572f97d60d1c57257158cda1a84b8a572b81ea0caab92c25f25455c5640c88130fee5c9431f972b05f219bcb8b90b7016e5c3c17990a32e5e0be485b9717016e4a14a7794d31e6e0af4b8a572f90260d0c9429712ae575cacb96d34718d95cae40993470886097cb94cbe52e4f0d1c56f55b587ea0d6cada88caae4b19bc8725723864a1c12129c25304355c8602185390e324c7ab8fd36f09755c2e40c88132e155c761198442ae371c64095835aae3356f422d5717ae2e0c441878fb8ae2f3eac18990e4ae1f18fc31e970eae2b308c20d8b94ae270d14221825f15a2106c558571182565af2b87c325055a0074179570d864a0bc2b85c4432d4308cc20655d78e3a575a9a9c03d26a55816b509604ab37162cacd54e5903253921b4c65506d14a9601292a480f70afc03d56f9807e116aaf8c0332be1552e334954aadef5be4b7b57098a5a4aeab67d3b12d9d56b601e95acae0f010414055fb84ca57eab82c03f08b95c0e330929cab0710d4ac15367860a4d9a9fcc5df27f15bce18396f2ae0320f4222429f83160a7a28cc5110a310f860c183e0abcf0114af3553f8b3e54fa1fdc41907f555762a1955ca9cf17dca7356ff84c64f6aa0cc5f5283151462fb9450a6bb11249ae497984be25e2462c2691189251e1328946adcb012cb7255518a9255429bbc83326ed5bf6119823d023d458618482f722c15bee08781131df55be619d833713e55bde4cc833513395bd600c801b275d51ee334853528f55bce05486b305cd4aee332845c80bf02dc02f806325765bc6a2682eeaddf127407d84d4a9971dd4a6556ed8cfa19fc41156e78be65b9a1d5c76107555bae33782daadd302dc059832eadcf13ccb7156e585ae4c82b71c1e10ba95b8640e88190e624ebab6fc4ad096d5b760348246853f0a7c1e056dbadb6044c0878f06adb73e0c0859006adb30f641f582aaadaf0dcc1b7821eadab187c07b8246938b09bc228868b0f59270e4e189c50cb55b4e4a08918ada3185467b56cf9702162467b56cd8df6196ab65c5eb093252d43158233046e175c40c88b2899703a426e86ed09955b261318626ad8f1c943ad56c5816e0bd2a5bc61b296d582641c9608ad87098408f56c184aa1102b5fcc610e6a31ba28cc5190a6214bc74996191d05388e760963b1c455af638c8358999f157c66756bb8d5a1ac4b428eb8ad73245c27756b78abe5562b5ac213294d5ace096812b1c695ac6391850ead5f0cbc15656ad86063552b55c92312d55aa631d86ad2d095a9e6f181f91b8d5a96000845c8f33186430e8799038a16dab51c21b0c1d563e01a958e8e37187430d871aacbb187430f965cacab187430f9654ad431504b0c569f8426528ab4ec04b051156ae09685192b55580e091826b0c760d6c3569602ad370cbc158569985ea0cbab4bc1132b455a560208152ad270e342aa569196ea2d1c20b8b64ad1f18645f2568d859a4e22b45c8a910a95a2605b82f2ad0f1e640df854f27155a1630d861f2d0702e425656819b524ca46c7567f848a08e4090567d90864bdab3dc1bd2c8959e677b8ef30f9e39c2b3bc2fb2ceb043cac656738a8a5862b38c4e91991388618c83011c4159be097835aacdb130449e566b872a3bdab34c1ef2ccf1efc3075637842e186430d85512c6d599635e82f4acc70e946fa56618a8e5872b2fc6b50c7559766dd93cf1b9d596e0df9644acb321fc0d55657910e253ab2acdf5279e39d2b29c61d0c3e380c9e78ea0aca3187430f8e0b279e3abab0fc61d0c36587ab27ce05279e3a92b26c3951bc5525601f80d110da5252b0ac6bd0dd1573e2dc95cea8bf1164b0a88f0a70f25bc4a44bc397864cd630c8ce89787186430e94f8927b017433c846a91c3186c30f84c10b722f0a38dc509270e007c324933480b71c6443e8665089224ec095873d0e76092c0eb871b06b60d642f085bf083205e449c893d11a2238443894ff00b6517ab25c5432c39592630c861d0c36162c67756478e321cf2b22c54d2715590e1e6898c8daf215442c884312ae11ac31786d6ac83212c4765635ac6a054ab1fc0c7097158f630c8ceaa5671984959563b8c36187cb1cc0c30d8e12b2b1bc7f10c1d58d643c963391da11622b3c387039515962b385650992131c9a640ed803a038a075c0eb01da2102b18c96f0f0d02b629080acac5f187430d9328ac5b0ae4a9642a18542196ab15cb2d16fa17845c155e98cca4e8a7c3c8e52bd223c20a7cf87029d58a62c8892f925e23a2b13c07d019621a442c56258c32187430d8ceeab0b5614042562386420a52b10c5110a2a58746b8561f8272143ab0ec61d0c36585ab0dc5110a72148c6c08d712c331c8c9c3561782721422b0ac87d02a9584e6b88d572653115499456118796054ab07c6bb097158363dd81eb081d001e332896112ca048c477800708b9582e35895b78cc256da38dc71b0f4e0d6ab04c25b07e61112b03c42526fd0f861f083c0ac0b53cc2a0937aa83b08cca0e5587ab0e2c72b01c3f505e9580602e8294abff1a0caf555fd910e) (ReplayFast.packedGroup 6 0xc34b9bc5392ba15c569a38c1aae275c5424097371032204c3fb8281114a217447795c72e265d7e83391351eee483c02b95caae2b5c54b9bc2b505863d143858f3eae2b206440987f70502227445288a911de571cb8697138e16476cb898be4ae1b47e489a8f772dd7016433c8294a807500c1a19736a8072ac41a28b86a72f2b04bb38be715c20cec61a4af18c7e18f457884292f32038c00e80f92ebd2bc64098443250a08dc95180e3065600749344acd8002116a02fc6a100bd1c2617e90a480bf2b3402f87092e2a18fc40996eb088a5d2c11b825b15824e5c67697892e1e2bc415d866d090e1a7493f92810efa5e3a9cbc04b272e028c20e9402add72b3402f9715102642fe02384452e96096c9938944959b017c38497150c7e18f4409881d217e111411a8acd2dd619bc67683252e1a0bcc1ff801d077e0ac2bbdcca1066e2c82566c8132e964fac3378f092f120b1cbce977b15995e761639797868a2b2abc7cacf068a3082bc6c3cd15555e26a7e90d2a17f017c38497150d4242fabc3d1bd05fa4542952c34506862b2285fc81d0c7a204c222974b04aa2b0495282370c7e5e24409974b27d618fcb8797872f1e5e3485f82c715955e261959753883a5b12952c235009e038cba98377003a0efc15750bf8cba434c8628f2505fa4294b879099057a55ca57dc06b055d018616382bb1e3d017e384971515f610dc02f979b07060b64676970f086e18fc4108ac1064e5d0c12381b300c2005420e82f499db5e2485f4061886e2084bcb80a32e86018202fd715086e2bec16c866d07061c24321863f0c7a2084409881d008e121c242869d2542017c08a809d011253bc382968909aa5bec05c802f254a53cc2bd85572d9e33b419c834317d9017e57d97150e120b6456083e500bd5e6e31f863d2e9b4d14ba6811e841702d41055799ad8a107c9515783af3243d2676d78319d95e661898fac95e3428c1898fa280bf011cbcb805e95832bc41a2833906862b02bcbc8191042204c4c8806307ba028abcad10f06263eca57dcafb0c7e18f49868705260303dc9805791af06340a426c12b10995da603782acae6b4c8c042565780d65da257dd7150e125cd4bc8965715f64cac58d57939e660af484f57918d42595c57d932b0682306abc7c1132f1e0c94bc6565795f6595ab7dd11705fa42cab2bc343068a1a849958acaaae7015cb9950bfa16e0bec7dc4afb8b0a18fc37590bf0f3e1a845788703078a0f4c20e842b08520f94bc896fb16162b345908afb16022c8c55e8aab0c2e55cc219876102f21e9c413824b057a595c0d556fbadf6044cb62978caf23443cbc283132d8a3ecaab9c3d308560f9457d8b232ae62aaabaac0f92ea92c4e609834116255e3eb7d81132d125e3679b978b85fa3c82bc4c31305fa3e92bc3d10f2f0a0c4c19296891f655e1688782fd215d42fe32e866d0d420d0c1a2838506de10ac1f28ad115361b4485f4cad82f605e4656578396fe1634673576189ce1562ba1c23d2ec20caa578d743159a0cd45785743866e0d045f953e38bde13cc2a947098e125d44ba18709090e4cac636405f9042011c051805f27c55e0620e842b08520f4c6268c751752310421881d50f4e209cbbfc76102f24d32bbec6d9048d5d0e384866f2e2a1a84ba1577badf63eccbbcc10b1e5d5d0e5f38437083a10ac21483e707a60f946268c75175231cc6208b4b0862209c3d3824b03aa1d840bc97792e862b82bbcc6eb00f20cec68b8c35129e1c0c43880e918b103b600980ecaeef0d1c5f257758b1631a2bb9cbdf2ee30d1c56d420b8416038abb3d767067a0d1c569576f967e0cf4597576daa9a25aa455c8ab05295dae45888f925ed5da61d982aeaecf2afc19f8bd6ae4300e495947098cde204c38493eb088a5d2c12d86a12e415d9654e833f167d5c86bad97210cda121c34e94c72ece1c2cbb290caaecf434c88f877d222d5c86bad97210e16432cbb2869d298d5d961e68be4ae43434c79b82c717c955e62cf94c88e1319bcb8a8387070a0dbc1f1842b085210dc1f383d307ca1c24597833d068e2cfca778a9c8e13206441088130dd61c244c88485090e4cacb909579067a0d1c61994ef15bd5c8632e90f5223e40bc85190fd2e42445c021853908ba19e402e858b11ce210c23647098cba18f485f870b2af20cf41a397651e5e0cf41a397670ec210cc38482bd29fe261c469819d2062360c80b894f05561f04a77972eaecf309ca778ad4aecb30dca778ae2aaf31c2c5c3902702962f7c9ed8be4a17f43d488f902f217e3cdcabc80430a721c640ce931f1056261c15e80572d2e443aba0c2610c7e18f49999740aec700d47945579a1ea447c81790bf008614e438c812b2af15c8687a911f205e5c8485f5761880602fca26575f855e0caabaec40305e95d6e54e8347165d5d661e583cd17b15d5e2fd96c8aeab02dc1955753846e0844951832aa98f531c5715751a7d631b2ba7c24102315d3607b8704ae97097c222574980b25ccaba3cae32e8b0cfc61b57438c7e18f49869741a85a1c12b9fc02501c55cd61c19714a867092ca195715ae6a5c52b9dc18f05320f02b9ac66d2e695cde1a38ab2ae6b206440987f70cde5cd43509736ac631d843c340d38ec258c2067c0d30006033ab9bc3112e5a0c44409870b2e6e1f2c88857358cde)))) (q (q (ReplayFast.packedGroup 6 0x15a427383870e6153d6a6393eb078a4d1cbf58be72f56185ca7a8be12e5f166c99554f597ce20acbb994f508565cbaa7ac75f0b1a1cd4a7a896b2a9a10745ed57fb87ce1e82bfcc6f92e515fde11a950cafeb1be437e870100be5fd4bfb8347142a285c9b457f7933e267432d57f593e627d49b457f3868e2b743af8786afe3166427a857aafd75d6c5a55729ae5231b2a63d4c718e55e1621587570ff15dcebb98c6298070974bf54bf598065e12081c103048d2bce2fa85d6959f2b3c1a0833515e52b3e5fa8337159d5fbe04e811cafdb5f2c5f257eb8b6218b2be3d7c7170d5fa656d833b17bd5f16be28beaaeeb1604bba857aafc302ec17956fb8bb208ec2c14c03861a300a8bdd17b2df51f66bf087d8afcf1e940eb97e58faa50c6a1881feafc30c34bf057e3adfe322a601d17505ee443a3ecc8270fb21e225fcc8db11292e4e59b833516b1262621a8c0b183a185c41397cf07a610745c98bf91312300abb6c7612eda58c2bf0d27f05fa5a2485c517b85ee0c348bd57df84962632a62c28d0f4e5312beec3d317b1034e0698948931303bc1258988afb70754bbf52838b32155a7a9c2f71ea533b69418cecafb313a492557d7ae2e5a2485b45f98bf2507ab8ad7150f051f66b8a87d8a7f74fec0d25599ab321e0abeac025003e040abe9c59b0c595c4e0a587352e255f46146898680bf1a6c02f486f81a6075443757cf885251aabe6cbf7066e2b42be5cadf067630cabe4ca9d06762cfabe3cab306762e6abe2cae5067630e2be1d7ad18352d6e5ad833516715f061f29354aedf5dbc1a1833916615d6ebad8343068a2a6abdfc17d0ad15ef6baa944caf770f8c9cb57afaf5e2e52bdccc2306822c8abdbcc6f079630fabdad77b18e55ecebd28c6caf6342e417d8fbaaf5f2ea41a08abcaf5b2c6c1a08c6caf572b1c1a28bdcaf1f531c1a1978ea08340ac17b9040964330841a08b20af5310741b6839caf4f5e9c7d482f71f895e9e18582fb21495e9658d833719355e8e55e833717715e8617d8facaf3f0ce41a28af2af3b5e741a2833f18655e76577833915bd546ebb59124a70f1e949c354c588661d8ca62951aaf3713a42b4579786120c3c7db57898bf61892bbac1890a195d9e1ae9606aebf05e41d5484590ae2112ba0c5d70ba207949bd456b8ebe15aab8ac95d12d95c4e82282f720615c3e2f685d6ae1b051c1a8839e80bf19ac02f56eb808a1172b00c1350321561606e9290aa931d841e5878680bf191402f552f806e5612a88c1d5295352a40d452d5827e091a237c67908dd4ab60d592ad0f054a5e0c783c0a3170114140513b808a558202fc6a100bd256e35986d312a6256c45a88a7252e49ca892c6792c013d1611a8580875308d4950427d82ce528a02fc27d00be097cbcd4227aeea31ba02fc27d00be089c18682f707520ad41618f4529de18fc31e9689285244921d4c27d0c7e18f41d4827d00be089c17b830d2276041431f863d29de1c14b4484bf22ea138c8b7890f11d2571a89dc227067209f4a778bf0a17f075ca5694ce9e8b3d4cb878f449f8700dc02b8f47aa5e01fa113c27d0c7e18f411383a9875253bc38243a99026097c07b97410c564cac258848309a9089e6368227067a30cca77827c844f09f440983a92e9508161ff839c8407080c1138204875309f406380df170e204c12f844308260f141f283d3083a2cbc5ec8bdb049605e40ea8be52e8201cc315932b0bb6161496a820084fb017c13e83a9056a3d1c186928306165c3c7e14f479e8e5d447a38ae1272e1c0c62c80e90c2e1bac6bc8ba9049a0f941f38b4b18e65e04b964f4787524e5c3818343068e3d1c7edd3eb15bd3d1e1a1834715b2185c15a86eb07ca0f9c1e9975b298e2b5441584330ec253fc56f88d1268e252420e842b15ae1e9cb974d799026235e214928487530ea49f58c1b079f5e5c5f243a9879e235c1d44af18a8e15fa1d4d3970e061bac1f283e707a61074215836f07522f9c6068b95184630845fd8c0505ee185c413945d08661d847a343a9a72e1c0c375940315e20c3417b928306160d14bc78d7b1af25c3c7ed8ad1158a2b0c4158fc3075251747a3c7a72a212bc655f8bdd2e5e2f6c5978be917b2093430b80e9105210c44c4c1d50f4e5dfa46bc429079f4d1c5f28309061a0c2c7fb427d80be4e5c31f8813103a262421f8445083a08d411b96c515e20efc1bd8813131210fc2228235103a4e5c11b863f083a5b1457883bf06f242fc9f5827d18360b041618f6b1eda3c44bb38f5c84fb204c4c4843f088a08d440e9397046e18fc20e96c515e20efc1bc83a3217e197413e82c106860b0c7b68f112e6e3d7213ec27d114a228c47788d72b8e0f3c3858f46879f46ac7bf83cf20dd3d1e45288a311de235cae391a31eee419c1e7c19b079d2bc61958af1002649a213ec28104fa0bdcaa44989a72e18f440c881307a62bc40098015055e26241c38375088608cc11b840d2899262631e83d3272e2bc400982af009a011c018831f0c7e1974b89841d06de5b147a38281114a23bcae3898917ce0c3417b916e931319747a38281114a23bcae3885d10f62274454913b09025d7c3858f7f243e462c83792250256262289dd70d0e163dfc89d96eb23fd5c4e9cb831f10264d1c94297132e2a3d1e15a82c31e8a3d1c7868f3d2ecf) (q (ReplayFast.packedGroup 6 0x204c4839415300a5f0a483c3cf0df20eac483826327d60f4c9ed8cac997b209ca014cada7d60f149a38413265654842c2859b0bb617ac65683e3083a5ebc6298b13197a092c413814b0e6a1f54afe81a8920f1be438188130dd65f0c5e88cdb1a0a2c6c406824b0c2e209c07483e3196210fc219876102f210744838cbe9f3f0c341858f9ea807092c2c6814b0e6a610a1e7d4ef07560d141e7951128065afc4d45511879e203441583ab068a1c0c40986eb07c64fac222843f16122be41198255082610ac20e86170ec22aec58f8aff2a9a1b443d3897b0fa61f5c39a85db0bc22c449818b18a877092ca1d53ed8f4a4fb2a01c3cf07560d1402f93692d7e26aa562c81327710f3e41583ab068a0d0c37c87030dd65eac1e78617268e104ca888ac3085610a420e876118a6500c562954d0da225ecaa285db0bc65b242d28b12aa230f4c9f554fd809e4a8aa7dd4fb06220be48ab54fba2960bf48d0527d85fa429a7e8d27d1fa1526ea7e94faa54b206440987f7096a1fe2821c30d05ee410a937c42306ca49ba7a0c5b70911319e11b84ca98bb266c1a28a0498b7500cbd74b21af1e2c82629d7b906860d145684b13a54a2c4a37ac2632bed0eae1d586a30de9314679f8c4f858642721d5c3ab30661bd21d5c6f507561aa49cb4b9f8142526a5a7c16f03912d160ad81c6968709bc13682da968313fc3984a1385863d0237ad77314261bd45a09813175a2d2a5a0c6f530262d2c509816514264d1c9f586f5168e604c5a586f7168a185c5a683ab00be1bac5938b9f2a82176c1e9842b307a2d045a78b43188b1d84413873530492e7e37a8a1327d60eac1f1983a8deb284c37a8b9f302631cc5d6c26310dd2e860eb8862973f1bd4c098c732f9e284cc0986f518e6098cc2393eb078a31941d58c370dee316c0778617086a017c5d5824b02960f4cc1e8c4318a6313a37aca1328a61bd25cec6170f4e1d849f687d48e0b192432787048deb1bd450993eb04c60eac40983e310de5fd49cb486f8b4a18b237aca13282a284c131982f308e1bd437b934708264fac1e283ab00be1bac1f183d3307a0e1c1c2838305565f14aa085db10de2e845d68ba3173a2e7c30b88270e6a1d843d3954d304521be1e2824b10de30e462e8c67188a314421a861701de052c629c1792a2121be12583c5104e21bc39a814b078a610cc2297dc90df092c6168c531876311c21a861710dd5f16be397e92f8a092c0a588270e6a6114c218bd8b08f1614316584382f21d84acc582f942660bc9f557ed846a15faa62d3170512012c08e418b877e0ef40c582ac83cf079c1794a13969231bcbf698130756017c636984329da30fc37b8c570c2e284c50893af1866204c12f84432e960f143758c71104e611c1f1983d06de52bc4c48c4b298a31a2c23c827187e1d84375978118c2603c4b5954d083a312ac22d031056a40ea437c17901de21bac21c81330325fb2c20c241023d5fb663798130756017c40986eb103a31b456f8c331422284c5a497ed0dee093c21a93af18ae185c1f18445087e08d412a8ba7307a10ac6258c7103aa209c3d397ff187e05e43b095ccb07f13d42bf583d90261074b8e86f310321034207827306ca0bcc01493aeafcb178cbf2578198de5e0463057e9afd230b2c1dd7c9165d526e1f4816f293560e61208120b06f16bca8e5833902660dac09d8331026604cc1bc3e72e9560d627c84990ba160ce409981330635d2c383982f80be0f8c33e582d8d6e1ba2c15c609044560a613782730779609e3609688b04b55343d38419304725ec3ea58218c2a4fe43d2981f926e253233ec67d0d5560762f194cd87f610640ea94ccb037204cc0cc3d32e955b3623897f08dff1bfcb66581782162b5ac0ac33f1565604e1d58707272e5afc1d5979c8f130cfc56b43ab8f120eaac08c3650819603e41387350f050eae1d586f918d9603630193fcb017208409a8176b0130fac3a29526a6274a3c98958078bf625e2c01c09f26655cee2c2932a87570eac3c4c7892d7f0f8c9f554af9032207427a87490e614aa6026817692171154228857a921312d408e43f984e61154397865a87571e2435483ab0e061e244068813287e2d2462b8c3f18de30f41fc882b0ec210cc30b8813287e2d2437580e9049e0f8c21f8429085610745d38c711896241e3d381d5269920361ed94af05324aa21d5c7890d520eac63744cb87c611121d5c7790f122074b9d8813287e1c0cb5f8b4918ae30fcbdb83ab07f350f456f43ab8ec205e421986171056206437580e9049e132c483890b12122344438880d0756074c1fc83511896107420656bf9056017c3c49803103a5cec2ae8813287e0acc18f84612a362d2461f97b72fe21d84a7f8c61119e5e044b587832d7e31c4c02c3e3085610fac01c6fd0e0260065088a130cb55cee1ed973aafff0d841df57fd8bd61742bfcc813103a1d141ec87a0afeb1694a8e572b84e209bcb954789a9de1e22bf9d2930b015fae1a88730af0316345a447898f125dce40997c08f135fe413193db2ff21e24a7ac5af26551e2637c97f9268e4facbf587030dd6531ca7a8ae118b2093c30b80e92f011e163c488030f0953d637587030df253d4bb997eb298e4d1c9f597f506de4cac41583470b1a4fac1e29347103220742cd97f315ba25cc3af817b1252) (ReplayFast.packedGroup 6 0x2b0e1ae8ac30819301e7a292a0980319a489d446f80ba11ba5ffc2330c5511f623e807097fb17bc2878556977b2074b6686fe976f162c6474bb58272154a5adcf8316b646e25cec7192cdd2e6640c881d2df52e5e410813b25a92e4e09c81769723340c5bf858b19e92e3e07b84d4916f0fdc45b4b8d806e4bd25c5c03725e609ea5afc6612e910a7e14f950a96bb45e4190914496b7066c83f4b55846a5d3a5a9c90b2fe52d4611a9838968b0114b054b3d8cc654ba59dc76119552cce33097328fb3206441088130fb12cc605a80b3048d034ebb980d295932edc19b8ac8964b3d4c79b4b1d8d820bca57fc0bf048d26262d194c88fb34e1415843cfa51e2d1401742258b464c3a069c3ab079e034c1128b312ede2d6a112c22515fe54f42c283ab01a60f3c353947710265d2caa083870bb6262420983c50de61bdc37597cf083a53b41e983832fea1f645aa8b5f16522d5c5a98b510c2e31123ecc335163a2cd459e86cb0e6a1f6258ec335164a2ccc59e88272a212bfe1d583cf01a61a9c5c9498996ba0cd459d4907883642fa069c225079e0eac409890701a60cd44c48b311842097cba58443295e1074a768aff07060e141c38b1d18465c4cbfa8c12966308944098cac958708ec1df4989af9e262437b83ab01a6089440986a7066a2e5c607974b28ee53b420e824b07a630946038bfd2a0a07540bc958311bd2abe0128176955b458486e82f9215d262660f8988954708cca44498993120894c038afe931326241d580d3066a10d411288132e962bfc0b28aa307c62e62551c8132e9651dcaa085db0dee1bac4138413083a0f8c1e98b91171a2e3c5c5873517392626112881313125fd411289892a7a1614aa085db04c20f3c37994d70756034c409974b28ee0e145518413078a0cd420e83e307a60e0c60a8c0917fe052c16f817920320c2ca194aa3aa82204cba59477070e104c2ed824b07560cd44138aa3083a0f8c1c1971318012a9e1e58cbc954754140ea951111be0c4ca0043db8bde1742069c22501a60f3c4838aa317723284409980d07b52a8e0698907079e2a8c6518225289e2a9a551caa701a6241c11283cf10262a8cbfa8c88954f241c1e780d307b63282551c3ab0836241c1e780d31942209c12582251026178c0a587352fce2bfc64a85eb27f9034e06994ed0449034e0698225079e3294a01947708262a8cbf18c9c9547092c2f1814b193a5504a9e85eb192e075c0ff8889126a4fe42cd8c9081a72bfca0a822515fe54f42c295410bb651dc20988132e960f141e7980702ca17ac0698bbd17622ed441387350f4a1f544c0896f301e1d841e98bae81a7089457f954128ee204cba59807070a17aca9e8585070e176c12f83cf0de6535c20983ab00be60f41c1836f01a62a8c5538a27144a4eba553c3ab00be2a9cb8984e7146e28d4b7040d388260f1437b83ab00be2064375881d307a0f4c1c1836f15461cc421884e7154e32346408c77104e1e9c30b876101a52a9e0ea824b02965c4c0ff8c9911121ea449a85be954731fcb898c7a954308d4c2042258756204c5618b31066e0cd454d980516622b0c1d5833706722aac37b8aa30c2e0cd454d8aad086a1bac557882715524fac11283c515421d845d68aa5265654842c285eb301e4e1c5534b31879e2b0c1d58a9f06822cc4b5f8b5897432e8443f4ac39af20f3c56189072f6a0eac3538aceaa23106ca8280912a89500ebe78bba9af30f3c1d58813183e60145674c1fa82a2bfa561caff27d60f3c1d58c1f066a0cdcbdd93eb07a6098c409886f07c60f14be68ac31592235c65e8ab0983f2bfc9f583cf2f76059457f93eb07c60f3c57f93eb2f760eac131934700be35e4c1e8387070a0e0c58e94032e2621bc5db4aff931253b44c483ab07b60cdc19a8813300a2b2a57cc3e3087d26261d583db066a0f3c40986eb2a221bdc57c974b28ee0f8c4c48c1e95f31bdc1d58337066a10d402f88130dd6207458f89ab13522c245658827275e185c46b83e3307a2aec2228aff046a54143d397ff11b62be43b0894caa230eac1ed8335120e0f3c40997b3195a306aa57c8d72f4632b45ca4c7d88aa54a454343db879e0eac40983db29da10ac21f83e32de92ede575834117d9249e80c82fd205d0f6e48383cf07b6249c5db881304be110c2148bb8924f204c1ed825f08865d2c1e28907079e017c3758c9b0dee606cc1e838706de28ac5168c9f190631e463e93af2dc2209c30b84330ec232f43d384e7190e2524a5789272a2a323a1edc907079e0f6c1e283cb1026111411a805f193631e440e98292ffe28b49d743db920e0f3c40983db2a222edebe78bb6aa23235c5dc43db87b6017c375824b19361bdcc1e8aef193e320c63c8c7d104e1e9c30b80e908665f6a1edc8132bee54441ed56f595de57f61a08bf0aa235f3ca8855f783de326ca88c3ab00be204c40e983d07a62c74222843f305208d41df97ff06ee5bd49d7802901c65e9aa01cbf706822bd26bccab506822e221edcbb9272e09541ed8444995b0f8cba54b1d8d820bc2483c813079e60c438393972d7e5e721e7d4ef079e1be41d5890716fe2aac9f5834107c62ce2483c3cf07560d14bad96bf15510f3e37c83cf120e340c9f583ab29de0f8c5904907a9de0eac1a283cf0df22c74b5f978e879f35e4a7783cf0df2))) (q (ReplayFast.packedGroup 6 0x1c5c28e8ef52da613aa77ac6130f9214742f24eed817200ba72ac6130c2a148438b8e5508bd3a4602286410cba3a446b183192ba65744abf85110a6614e474a8ea32bbe366a748c6131d22117c47388ed11e6250c6db8e9509623a8c756c7c90bc93a4629985391d46366c0de95109cab4fc42754e09858e020a6f4c0b3017222ca6dbc6170c261ac42474d7f80fe217c48a4d479d2238246db86170c2a624c6bf8eed0a5e239447388ed11d2210c498890f0b2213840c9819d1a8e620c0828e5505b2028c023988c9aff624c72a8e091b6e010c30b86153112571c99e845b1bd23bd43178481090e0b547568d47273a119c6bf88f7021a61eac44c6170c2a239c4218481090e6222c49ce091b6e6254c498eecb12b185429788e5033e58a2c49ce091b6e010c30b86150902121c7568d4700b2066c23488fb11ee217c488958f00fa0d1c26f589181561242c47c1f70bcd13b63098615025a13b2c46c10f1afd38267048e90b11704e40174ccb8b36332ac44cd471d5a621e02c8468b10b185cc4058838c2e185402a806508d23ab2c40d5c7227761742704e099c1237a433486172b8e618c474890f09c20d141a3913ab0fb244445058638c2e618a704c05126425b941598d4700a200e4089987d00fe015c704987f85964c82c3ec61710b261ee48884e0b0f31c741ac5877906610faa64c5c70a1a14243b694c8abc319a4af05875806601fac39c76b1045590e12780792c8561c612e8626b0df1a64346865aaf635ec418582f71fa549b693682b0b0d71dc42c054d1880a5342c32c6f9254e619419655578cce555ac22c6f9107a1c4c36e93472a421be441e87130fe64fac30c83e3083a61ac2f59844b0db093c03c898caefb5df4953586ba68e4fac37c83d3083a1cac17a9869865a0cbc07e82ae8e57007407c82af254d1c9e39587271045619e3b688230e56160ac32c0f905e9618eae3985d09bd618615a91248123209c3d3945d01221f52c2fc4e530bb2444475585b8e421c7c4115859849a106c0648200b06b1eccc1a491d8e3204bcb5e891d09dd615e3d285dd0fa161560af81712799393e72782468ecf1d9c3b2865ab0a720e41f393a6a6cb0f949b258518ebe162c3c3536584c24d92c27c769309b11c4971824109b115ae0bd858b0ad5612e41c974a810b1da42c04083810a000404145e9af7617a2c24c42329d1611e35d84acb08b4d44b765841aa8e00bc9e6806306615ac62ad96b10aa960fe2ee84e924b560f60c181c6ab8319c4ae086e8b077114c32886430dd212dac1cc7230a0d60de377889ab067180c12b85b10c4d60c631e86470dd160be126841b019242fac15c6b90dd11eb61f3843e8b671a3c34d87ac82af09742d98837254105463348523025a4ada002c157000a0542c12c66b0c8e1ae499786aab047037c967581b84760904062407b806a01eac09c6612df15c8e3609722aa230854a8853b58d964ed2c06c76d307d5c3e3d7970eb00b20ccc0257ff8ede5ffabafc3cb2ebd5fc63b697f0ae1300e4b8455ad8cc656b2bb4c837306d49be3da926e8bf31ebc2fc52978eea4a5a345c68b2ed1539e3db94e6a9ab109ca6a45658c2e15922b0c6130ac156c618295b0844f089c5a45447a88e4b22befc82b2fbd602e968845692ab243c4aa579580965eca9c1d795270530ee61d828d18595fd621587f6af2b5e5418d8305062e3e92bcad7951f560c0c7e3579586325e52bf9c1b3048d5fa660e8c170b162cdabf1c47129955f762c58cdcafb7262c89b852f0a2a422abe3d36f09715f16024980aaf871794bddc94111d559f6b3e88e6aac719a4ab157b98a4214e481457b580860114813473f8cca010c29c873eaf6719cc14457af885651dabd5c90f12aa1b52bd1c68505555c8e3429722a29f1ac4359914e8cfb19bc33e5795860e0c6c8535589815e5622bc7d4472ba55dce12f975b88564df2898c2c5057244c239fc73f08b55d3e35180d2ae6b4a3c9db5713825a199429093a297170b0c5c55055a09a41742909054adf704b429193a2adeb0e8496a8398adc3148498f56cd803e0abaafbc039263d56162a18b92aacf15dc2ec4f799ef214e429191c49ef346b429291a49e2f3de47898f170a423c727bccf790a72148c7c44f799f0214947bc4fc385723f0aa88c04d0a8e2e4aa7cc7170e794276274814b20f93cfe1c681c8856f3cfc15b8f2e9e7f0afc162909c856f0adc79f54d7864a2c72a57d02b0336433a7a3c0371e8d5286835819b234d45be87a916f05fe476aa44d28f039d50ce4b480392e692e5e1398b96a863010c29c931e98271994b99472f8e5e304aa05c0a90602559aa01c0411e2550063318280a76b19840e8513f80b2015c89f53b1af2a0c34804830b2f294ebe40e890b0af613fc9b4538784da0a1401753839fee459418090e4a5eb4224290906ca5e71d5c2a94b3b8ebe2cea96ac13702ed45863a687a0a28b53e49d88b6e9f07035cac242a187aa60a40c792972ffe0a820f3d3b503ce4dfa7a9c45109111f5e3d381d528621f5a7a2c1390e6135e611d8241018a4a3a65ec0a105b532967f1810b1ec5328602e8296993305ccc154c978bc6502a648c6150ebe4d3263fc147035131162cd8624972f2e5c0174c258b324ae260fc5a329413056190903c9827050c2864c0f82ce4e0a604c60f096d) (q (ReplayFast.packedGroup 6 0x120436786e5105e16cc3fa46cf8c26185c66a94e1192633f419c8c6a8c4703dc26c45c9834e16842cec6150c26548467741a79a8e184c30a81a70b3a33bc2fd860119c233cc39a85af19e1167630b86150bd612646664573998a334439a8cd283ff19949f841a7834e185c30a84b11abe12042438e731a4e043402c84e10d9e11a20d3c59b0b4617242b981ff0962351c33286170c2618545be81a700e625a4a0e88e716320ff4421807508d22aba0d3c6130b922df42b981ff047616146a38229045a20142ce853f028233942868539034e22144b985a119fe222caa483c52ffe32ba2cec5c90b3a15cc0ff80c1095a08f411d8b548ae7172430b8613046a08dc3118cd50ae62d5626683fd09b1222e4048229045a201495844cd903a13342c145738b92185c309862319aa08dc2b684d91a8e14fc25785a11032204c309862319ca33fc39a97f51a0107fe2e485730a7e1cbc2ed85851a8e184c114822d0b36339429c85a30b422df467f87351a0218345e781ff03520f14440c3cb258e32ba0ffc809045608a44028881110a222c4b981ff0f0e104c1e2937c955f358c243810d1a5515ce66385c90b3a114c0008d470c2e184c30884b1155e14846b7859b15023354486849d0ae6160c949804916aa34dc0868b188ae715cc2678246955f15343098aae998f351c33284b1198e1484c4188f511da4b0422e803f1a95331e2e48d470c26369c29c8599155f166c67245978c2e184c66a8597198d17262ce80011a8e2abc2e485c308a6185c30884af0bd617d424c85ef14be332466f85390a421cd476f8da719ba24343e5879b1cce5bb41bc87310cb52abe2e485c30b3a114c0008d470c2e184425785eb0bea12642f78e811d1a297c6648cdf0a4a1f2c48687351b2e396466e83790f361cc4b76865a928f00640158176922b0054557490d8cfe1db432d459d893e351c30b8613093633542cb859d0c02331c66b873519b102f63098615017a3382469c04f01c5000e30b8613000522667428d730cf63ada44bc9430bcd223641b862490c334ec2988d1290a336bc2988ee6901714a429b8daa8e7f1aec32d46cf922223da33dc03f00ee23f422d44978c2e184c05786b5092d0ff630b86130c2a33bc2388cd4845f243c47f4131803e05da000c66b0262000430b8e8d045e0ff44868e1e89bf0c5c94a43fd91e636dc2588e76845f00047468d5f0cde3724087861709c2245445392c8826300046a3866b1d1a19bc6e48e890f92185c385830d2f56137a05ec5a519dd000e47b88431202239c248800308b501de30b8613312100066a38641000219ac3378dd911ce23c405e88f3114e01dc6a18d171b6e011472a8d2f1a6e170c2588ddd1a1e57ec689407791d2243c47388f30c2e35ec6db84e109be043403b8d4f0962374203bc13100ee558a098c03911e2229c97585db11da24c443e865d101208ac11488050c2a04c429c89472b22558c36880790e7e3a442c8888c8263185447388430c2e11a408288f31b6e197401c93f111e2217c3208861113254cc04082b3057204c438c827f1b0e359c74e80b9016e3852098c8dd0c2a210c30b8469114e4bac1328123089219744058809100e08ac11681312ba60c0c36783fd0c760d5c33d88d3075904c630a88430c2e11a445388f31b6e19749f884492ba609944058809045608b411783030d9e214431d88410262225a430c10510c2226603c956290c31854421861708d209944798db70cba00e49f888a710be1124320880b101208ac116953301020acc15c88992ba61b3c31d871910c200440528d871d3a359e6b798631acd361e6cd8d911b1a4c6c6c34e9d842a528a13fc8f1114e09fa748c53900090d5e38c83569bb319744b48d431a2e011499e40bd91da250c05e8d431a7e14cc6d940bd91ce210c320865d0c2e185401c93f1017a14b429985391dce3b6c6d7955d310e3a8a05ec65d017935eeb698113310902f6089957e8003351c05e86410cba185c30a800100aa01946ec845711ce23b442188f3122e250c2348db7310636cc74e8e951d46618c6bd4ddd8a8e4e526ecc00100ca015433780bd0c82185c30a852d0a6614e42908dd911ce210c4798d7b08d236dcaef987b1d223a726ecd5c7267a37746f08d831bb200fc0de95111a9d000633780bd00021974c4488e72b8e4cf422b92c1006214b46c18ebd037a3772c44c91731121484c415889817a23cc6db80010c8219746bd80491d7a064c0de95df08ae622447655df8a2214b42998ee71dae577c75b5889928624c430a85911b663b9c76b8eb730c7151caef4ebd8d42028a6bdc0bd0cde185c6bd8d8325823ab6474890f1c3f1c2c26f4db38c263ab26bdc0bd0e16618a13fc3032ba502f6000865d2da601149f898852b8e618c47388f111e6229c421866b1dbe623405e98891b6502f632286430c2e184c3088049027200bc05284911d7a02e406080c3017a35ec70f92c304fe0acc051588d8c2e185402a806508d23a9ac44c345128d4fc629093f0b0f719bc6e64001820a190430b8615311214b429c852130f66214270890d121e210c474933d000211a43378dcd1b063764aae8ddcb0f7041432e861730f644ec22d5889820a1974abf53f188ba4fc4c41c6130c2a1c5c275587b808a5b4e335866f1bc955fe30b84e130ba115a77ac6130c2a) (ReplayFast.packedGroup 6 0x1c8c27cc471177912ae40e851108e25dd2253c4530ce21cfa23dd289103211ec11d84992ace135223dc81d25c50ff640988113099069e324864d08f61b3a000c1a726560ff40d380011a8e185425584a71016135c27c845509fe11c4647850511661bdc67a85b319ee1cd467c94ed067e1ce22d9c4710c2a1bdc67a880b09ae323c354833d182d141628284ab01f6185427f847114ee13e422a8475027200bc2688611094e14449c0872702d62de42d988392da116ce28284ab01f6185427f847114ee13e422a8475027200bc0268d47034e0ff4253880b0e6e163444c45058002069c1fe84ab09f2115407b8739094e13fc6a384850226218227fc4f908aa12ac6a381a707fa129c40584d70002184430a8489198e134c26a85c7103a08dc12080fb25c6335c53b8c8f19f21bfc39a85052da24994a4897f9182e4fcc2f68caa89f3351c0d383fd094e202c2558cd91a8e069c1fe84a7101612ac5ff85db19a6051c000861508a211c42398a770b3a133caf78bcd09fe3342253c4ab07fa069c30a84a709f211c42d98ce289ff185453b8229198a22cc65b881d0dfe5faca6644f9894e12ac0d38615177a338c1fe81a70b65129e25583fd034e0004308861508aa344c24484ff14ee338c27d84f90dfe134c26c84a70b9a170c11b94910ab5344e22a84ab07fa000430a847108e629dc671859d09f21bfc32d84a5116608f42f785d689ff13fc2798a6b0d9d26a640984d28e7318544d48b1708e213fc36741e583ca00ba255c61707fa069c6a38739199212ac405c80b0a5a14a428b8e890b863a02405ce850a4214cc76b85c31dcd12ae30b8d47034e0ff425584890c2a333439c8cc9101615d46898cdf0e6a33741f38d2b90721e82693c41b18ad344e30a8617199a0ff44058a5f14c2069c25584890d02000427f8d170cb5214660586a919b9202e30b8d470002069c1fe84ab09121a0430a8ccd0e72332452f8a610b3a17442ec823b0afe1da466e87351a56337a39cc6170c2a4f8c66644ab8c2e185466683fd034e4f8c25545b38bde154a255cd470002069c1fe861714c2297c30a8ccd0c2233242428d130b6615f42bd8cd3047608d40c4890d0bb212aca4845b38c2a185c66683fd1992351c00081a714be1844a658ca71a2616cc04b80990092011c5b58c0b27e6202c81a83c710a20a342e18c831a564ebc66f87350e7233749978e471c8219ec6ac45b39a8e00041fe86171992069c6898615199a532c65384ff14c2297c693823b030a4a4c5b58d2f0b66175c255865b0d26337469dc3cb0b91344e30b8a6114be1ebc2ce8cdf0d26344a697c6150c2e33346648d27030a351c0d383fd299614042e18d2b19be1cd439c8cdd0d261aa457d85f70c2e2dac66481a71a8e18545e28177029640d46cb8d9f1b36000c97b4d2b8bea0ff2693cd470002069c1fe86150c2e33345308a5f0b0202144868cdd0e6a337c68bc49f0bea1b7c25b4d138e6a33723ecc4f32fe253c42be88170ee208ec949865b095617621edc49f07b51b3e37f84d309b21294120986b0cb5133e11e84cf0bb10ff60d386170c26185436787d919de33541fe8bbd8afa15ec120881d09b120c69e887128b9316342e447d9834e4caa367c1a726561b3a3b6c8310c021892367c6131502185c66a861519de11540d3800107fa1b3c6728bbd09b209042b946cf834e00046a385110c26185c66a83fd29c2324c30a8cef299632bc54084552dde15cc120813d2526063426c850d0fb212249328049183217b614690348ae761ac971881d0eda134c24d865a834f351c30b86130c2a069c2b985ed0d9e33bc66a8d130ada134c26a8813046e168467f87351a0210ac2214d13834e15cc30b86130d9e335430a8cef07fa343a669ccd31d0214e46d34cd38a42334a687c4d309aa2074545c2410b051b3e0d386cf1516120466cc4d309aa2064547c23d0bb12a2e36781a70902134c0d386cf0902331c2fa86cf0bda15cc0d380011a8e2a2c24086f70c2a33d426b8c8f171e0cfc58b4a8b88aa13fc2d086ff15161cd45474cd78bea331a669c5251b2d33462fa8cf8998f134c26a881929392ffe2e885d3103252c2367c5ed0ae6351c30b8615199a2ffc66f87350d9d33160f5944097ff15cc2f681a70bea185c2fc8bc50f5e185466685d70466168c30a8617199a16145b5814b0b4233742e483c52eb52d562fa85d08bdb15cc0d3800116aa17b25ccc5ef14d52d5630b86130b3233245358ce514da11c45578b9909fe1bfa2f6c573034e000430b86130c2a29e46778ccd14ee338c2f688190dfe13e424085d9047a13522f6c6150ae6185c66681a70902134a2b9c5af0b3616146a386130c2a16c42b98cf1017a2ddc39a8cf30c0a20c45e5814b0b920f1413193748ae716942cd81a71a8e17b4b6586170c2a15ca2f6c8310bda2ffcb874aaf89a622cc2b6847b047a16742ec47b39732134a2cec7b30f6e196a150c6670a3a1f34a7c41a78b3a126430a82a10c2e069ca908ccc85430a842ce84990c2e166c367c5a119b90a862ce8499093e069c22985850002351c30b859b14be24342cc85a319922dac2d985c9079a0f2c60582a1194d16ce29c85371d1116760d3859d0b3616ca2e4c809045208b440292ae8b67184c0d3859d0b66166467245b38c26172467f8a81034e114c6a387351a02))))) (q (q (q (ReplayFast.packedGroup 6 0x11c77641a5817a185c0d38bc50c2a33340008733101208a41168805034a1c8c38f97f129ee26242bd8cc9194e2dac2d082a719ba08760a5858d2b31069605e8617034e2f142688615199a00043998809045208b440281a50b0a16642d085a319921d6c66e8b6b029656641e698051815069605e8617034e2f142688a6114be1854666861319aa0004244821d034a06144c4809701420214408881d0fb21aac418875a834b134405e86170c2633545308a5f034e2f1410e859d091201cc30a8ccd2996329c0008733045208b44028b6b054e11ec3b48cdd2a06222c4b9858d110a33240d284f3028e17bc2aa447b8c2e2dac5e28615199a184c66a86110b0253c411a82411992052c2e48cdd0f2e4ad4be28d90854f0f2c1e38850843b185c30a8ccd2996329c3098cd50ee24f0c34994f116d63374664814b1a75069e05e86170c2633542fb81a70c2e02f4000861319aa078410e839304aa088210ec2550439069e00080bd0c2e315c0d386cb096e0c3430a8617199a297c3098cd514c2539c06c80e12526078430882a70f7654a4b738501199211ec27c839106fe103227ccde11b9214d46c1447b81c20364c118213279a5f84a7442a78c2e315c0f7861326de0a9c6f08dc91b7a0c146e282131b0614d402185e72f76117a153c6170c2633540f0847a834f185c05e8a5f0002184c66a873709a229840f094e70cb6069c153847b872a0e4412a821e854f185c62b80e101b2184c66a94e703c2298452f8615199a3794259941f0ba6503c2808cb305ea00bc6de82a705be320a0d3c001017a185c3098cd50e6e07842688a6114be185466694e70cb6069c25985f90ba613ccc29875a834f02f474686770c2a185c66695c708ee239c753884308cd02f60d3847b017a000426894b50fce17bc41c875a834f02f441f81a6899f097c21e41a7817a133c27c86130c2a33bc1e28813102211c41fe8599183e069c5be872f110113e626780bd1026204400087331012184c114822d100a185427c8cef08e20ff460f84d90b0a2df407b92ad02262c6227cc83f0179133e05e84cf0c261854677883719e1133e26780bd102600043098cff0f26613a267c0bd0b360ff2252c2610c4d11ee05e883f08f6000439180bd10262044309861519de11c40d3447b80021c8c05e8813101e1264239c4d3099e22ca0d3ca8b09b102f60008473034e1c8c05e84711a1d02f600081a7017a11ec30984990e9233920d3c5cd08e602f423d800109f212940d3854b14d6134437f8499155d069e000866d08e613e425285cd017a11ec3088b99034d129622a845308a21eca0d3c6ff034e1b3c2ce865b094a22cc2d9882289f3173423980bd08f6000430984f919c9173623984710c2611ec05e85ed19ca11ccbf880bd08e617b4309847b19ca13442e68a811506000437f84d90482126c32d87712a0e61aa2e6c0bd0c2617b45408a8308e600042e686251a1e134c39186fe8c4b11c423945cd8b9a00022f6c473093211c466345cd8ce212da2e3c499296511ce2e3847b017a18546718a7714f2184c677800108e660d424c84b70ce21bfca5885cc88e7184c30a8cef0932184c30a8cef08e6331a2e6c59d0cb612942eb45c7817a185423d8ce30c2617bc67740bd817a17ec2e3847b0c261854b658ce08b8f166c9508235046e502227cc5450a9613e205ecc450c4a11ecb6580bc88f7171c23d952089a319b4000447b88f618042e3447b8b8e4ee42e3847b0b9a171cb65800109a2171c23d8733100e184c1158229100a185467993e516ee2a9c27f8ca908260f4c9a545cd8c261854b658bca8b8f13443bc847b0a220004309861519de171c2e685ed179a1cdc3ad8671093212da39bc7210e465b8a2f6c61519f2144430885e30bda1bdcc2d95be8bdb18543098cef100e08ac1148cf519f21ccc24c9411196e1064b1f85ec8b9b000433685cc8bdb52b49af45cd8bb613443bc85110002171c23d861519f2184c67787330eb61c8c24c94130bee33146478bcd196e106404882df18d1171e309861508f633bc00085f50c26185467787af0a221264ba0872317fd15ce0f587bb08190fce1f985ec89a3134430a847b0b8e2f342b98b792da200043a683ed19f2178c2e685ed84b611022e6c61500021d3467c8733100e08ac40284130faa260c4bd888f11b210746348cb730b2541458b94ef191d171e268847b0c2a5b4453b8a790c2633bc2e380008ae711ec26896d1000218542b98bcd14ee29e43098cef0b8f1d443a286ff14ee29e424c945109a611cc2ce45738c2a1ccc403822b045220143a68cf909fe106c63444d188f64cac30986150b5e5b2c678447b88f608dc12084d10ae6171c3098cff0ed21684971457389a211ec12080010c2617345418a8108e219b42f685850ae517b6309800108f613442e684710202324c07b8b19046e08f430885ed0b464f0c5de94cb24da32bcaa88e012a720a340508c188bdb144400087331012184c114822d100a2df42f68caf0796044c95645ed8e6653dc39792c7078a0f5495680791831173623d82370b8f166c95045b3902e15d426744d189a21264a4744d188f6090440e84d10b02168440e847b048213442c180010e4608f428894192b7d141632286570eb513fe2f194a5192d11ee23d85a108e212ae06984d888f7000423d94930956) (ReplayFast.packedGroup 6 0x4a9c668c05f3059332e01f9674983f1af460f4caf8cca44f2654c2370661329eb638396992f10a49b64c8fa59a44b2641c71906b52ff65fe855a988b2044bf64c25808604ac297819f1f0d049e0ca81272d290ba61fb95c905d1307eb3282f101760cc260cc4b5043d12a625488b2982f558cae383432f1d2ffeb74984097970b04a254bbd8582558a432c10f05cf00fc05480cd10ca21b445a88f105ce18c422d4ba181ea0cc25ccd3cf09112dde3418b7096eb213c3554b738d7a5b125b8c18315f52dbe9ef800496cb104c184971696af170c3974b3584b660f23ecd1d10fb23fa2595c1a32b252c5e02b8b168cef19dc9e74b17857e55ea545c54515152bfe33a8288955f0c7cb794aa5855e4de4033832e95171c8c2e1850c95030fbca9a4a778bc242fa1f9c83907e5256e1818663056a0c84385895a94d70fdc1908c2894bf14ccb824989862a574249ed367116a227496442938246099c38c812b0c76210414996bc926f1874a374925883a2be2455c0f52d8620ecaa084b50e252266024988a900710cc0bc88708f5b20e43d642df85be2a945a38803068a2dc2401c2df154a2d1c1a08802910320f421f48018f6a604216fcb4729de2d5c16f947706722dc216fc80116ae0b7c20e8b6490a360c49c8483184be5432403c25f284d200612f880726122d1c440841310a22dd4418880710022cac5b9882707a610745b2945d11b225ecaa286d116e2222e41e974a9103201c12f886187a610f2428c80704be10ac1e9937c900f2d1c4038b71067253bc5ab4831906220fc5b748318bb64ff45b7480b883a20261f1843c900f2d1c40380f5017a1be407a833127e64c32403cb57066a200e3538b34900310a412a843d085251ac1f18b35168e0d0c5b847d9860e45623d9c2ef01762bfa3c9c8191042204cb7693068ee33de482a4751825e61e234fc6950d3e196a3a7d601048d1d1625c984709791d0e18d8fa88e7f1454296900e8e73469c8e0852320ad1cde323863f0d5515a62b491fa8d9f192c32186aa8c9b193432286aa8cef4ae49454625a9961a2c94b45f990761be441145cd86be0eea2e4c5b10b4302840e643578bf23ba41ab84871a810d5e76686251aee043c745803f06ae378c2d085c911e2217c43698750b9a0b1c1878e51070639b22e4ce8b0c4a35dc01f85c908b1189674585f91dd23b341ab8de3090e35042d0803902261894778939d05661724a95807e8c4b3b341ab8de31d1617e477484871a82044c2d0866f16660acc98b45f986ae378c2fc96e51a8117e67458ecd0b4217e46d881130c4917e674585f90cca3bcc1ab964c8c4b00e4472819d264917e674585a10bf23bc476683571bc625a4478885f0c4a35dc0869875131e0acc0ce8db10c4f014499046258b423a2c76683571bc64e7415985c92d2d17e674583571bc63b3433085f91aee013c99096e5056635042e485a12d2d17e636580c7097917b613480a9108117261ab8de30a22172477983952c3236c42918edc86af3a2c334804506ae55da2e6c0cd2b1a02ac70e963b1d75172629685390a423ba46d8964b1db916cea4b89688b43187430f805700b2593a1abc5a10b9a16cc1ab8d411d1619a441082450c3a187ca6e833105864f3c75280592e66044c766435786ae121475243579d160d5c121881f061635dc766830d1de212cc75d84c12b8e239c42188f3127a381416893f32b12387435e96c5061239b41ff8387077d0d5e1ab85b385ee38721abc3570b430c2c6bb4357816e172474583571c720ffcb3285cc86af0d5c77985a10b661734ada966486af17247798821048a08e46d885cd0d7a0c2c6bb80b704265374b6294a306620fd41ff8e391d16048416893f32b8e0e8c473812306ad17361868ef08b930c2473645a1825a04ac2d045b38e321c5c2d0ce392c5e3b722b4d2310a4248aa2b3c8ab05cd13fe2ee897c89f3177ca4f44d1846a111223bc803100213a42b485bf054f24dc492422d974206a2115c74f0e86196a10ec701104505761c98566817b097ca6d40018c2e087405e861302ba000430a8cca84530f8c9a5421d8002069e2f59520834b0dec963415da656000605e80010c2e184c30a8cd5199a297c53084d1034e2f140d2847908ee1214240815d043a2dac11481e502d64d6a114c617017a000426881a70c2a33340d2847709022f1423c848502ba08745b58185045215fc52f8a61121a184c66a859d054d08a630a8617017a333400084d1034e069423b8481178a11e4242815d14c2297c3098cd50e46196c1148d170eb508a630a8617017a333400084d1034e069423b8481178a11e4242815d043a2dac3cb9310843b185c6648bc50e66201c1158229100a0874116874d19bd057630b861319aa298452f859d0c2a33340ae8b6b0e9213e20aec4f314c2297c0c2815d0baa154412d81c882bb07a40ae935a89f3185c52f8a610cb61854666861319aa13cc6128ca70b3a1ccc403880509f23374a81896b12da233c4ae975f06a213fc0f581e519661d5c0ba8cdf0aaa10642ed87d489ff298452f859d0bb217549cf85db0be2104466f8cb308321f5227cc4f30c221da4441823b256a1afc2ec42a7893e1762116cd2709fd087630b8cc919ba18546668733101208a41168805029608742c683c5054e36ac6538381258d07960f481e488f7)) (q (ReplayFast.packedGroup 6 0x227433c82f72c06454a5bac4512362114c8da864b16ea46e44fd84c114c549ee92b8043008243c293bc38724ee36ae92b90e1133e36ac18884b5222d49de4cf91c78612267c186830b23ea12d47fa508788a611548d391c1236a471c93d9122a0f3114c22a906b0aaa41e4843908d0b72146c5055271a3e6448eaf195ce87a3495c1e8912322ef0b0415d909ea2470f44159927091ab19a48c543d1a4ae267c014865108aa448c19483d105e62354091875122260bdc8bb512387460e941949257133e00a4328927705e6427c17b9122a513495c16090f0a4e30ca49e452658cca1c643a888cd12ce56ba931c76b0779495eb728f52a4770ca451348b9825e0fdc1ad88b926b148ae26096f911fa57b28e1c16f0aad46260ef8408933f46249e5899ea34b0ca44fc5189933e0b5c7a95161882654d250bc265007a02aca30429780ba19e414b83a507024622505c45308aa29a474494c11bc617445398233101e18a47394a0990724cfa4acc12f08b2239c47989171082124c23295588013198435886d312a6256447988ef0012116a4cfd16108a2114cabe910321f6442c2608a0b020237944fd8a09133e0cfc50b51618756114c903845123f6483c26984c1141544f619482f2a17f0c2c600507f907210fa41bc837288541b6330896894275e4c15a8a12a0af1bbc3768a63020228ca82ac45308aa481c290923aa06b5cc4040500d902e203c3d04ef3905a4582778c5b90929328633c8ca09dbf4494ade95c69d9b115489b92211d17424429192589cef2924a7b8a7e943f10cc21a8a1e9ca31c0c014860d01be1d126f2c45108a62e3a430c6e508a621826bbc5852fb529163018de0938f06144e349fb88a2114c6f24329a9de0ca24ebc6cb1ca122ae37c88aa936f39dc54848618c0e12da194c861065226dc4fd49cf81c633b24dbc9b7308a5f3c4f549b79dbe26dc4eb8edf0852614c0c983a30046192c2288455268e4db49428ed7078a0f8c40882af1aee160c76649b79dbe275c2148e8b139e4db41f18347136d275e4f6834513ad27ee19488611dbe27ec40683d3148a3bc44f6842926962a22778c347192e2752522c3d30052194437c88812e02107411b969893f7277412a842926da0f8c4fd834728d22912745c42907ca4db232cc3b5055d0ca643083290cb1317622884550c2a185c53089bf14b6167c73649c788a211542cf857c8cb3195432186510c9619644e396bf3001271e76f8659138d2a3e12d83e52e01271e4fa86550c8619443258347142e6114c0046599dbe1964c2289c7068228024e3c6a70cb126f64e38cc5137919660f780290036038c32186510dd219623f1c41d268d196622984ba8653218476f81ef065238e4c0288330046192c21583d308860abc11b8c5d06610ca6014865106525c04440823708420bd49fb4329b00a20cc014865108a6115432c844308421f8c17a8329151e4fda32cc6f9046e08e474592a710460ed432c4eed88a211540bc817b1dd3290c773d4f714f13b7e4d598451dbe180c4cb4edfa68e3b7c21589b29dbf00a400d81ef01c6267c9a386430ca21efc374841d00521944b5f82f5279633b276ec6d12a893b6e11984409c7310acc3b486190c238e276bca8d10562a22766ca01151a2734c368a789d7b11540b98554885b0954216937c90c33adc12a80230c963af4157842910c13af612a80290ca23af4222843d1026107c75d4ebd8052545c11e82550ca2235c21496d7102649c475dc2f50659317662e83aa9d6f09541f1842908793a9e22a87530aa53a964ee94f713c93a4640784429d1b20acb214c5d86823172745c0290ca220643d89698865300b401180290ca2192cc3282f503da0abc9fb8237048a090422283b506513a2622984552be93a1641984212e3a4dfa740ca8314aa1064bf34e7793d617845414e7393d6178c5364e6d830a15f2733c769121539660b985589ca3031c25d4e4781c612ea720c1651c7300a400d845301c612e22d1c45108aa06142d1857c96ab1064aa2470388a611543d78b5482031c0c22884530202136a70fc4552352470c29091ce9c3b08ec11a821e9c2b1154702d257243a14849304e0188aa495c90e85232119379637b84d29bc70784a604dd193c63744a3580df134e29bc1a28a0c9bc30594c1d4ddd88a211540bc817b1b911ffe08087fe9bb31b2c25b4dd188a612e26e4ca3d29ee299a6e2c3df087d36f61ef876b077e08d49844db183b6057c10f4daf84aa10a410f4dabaf2e43826d3d28b297d081610283a09b3f0944a7547e984b620f41ee84448fbf1fa43ef88229b3719c46b74d97b0ba138a6c8c7270a1936361ee93ac9b0f483c927853920fd030606084ac9a97352c25e4d838ce21ba26bdc6b70d72208a081cb31020532a665484429aef08d41209467088535ce19194752cc92c8659094c69adf4da432d86bd065d359e40787309ac72e441a197e89abf170c3074d598d6e1af4a034d4fa1c20c2c7fa4d4b8b8612b26a3d4d10872208a6a1c23710260cba6a0c5fb0aa934ee391850c895303ec254474b8e821d2c32d4d2fadd2534a693c4f70aad344e407840e99eb469428b91ac99e741c4294906c99e333c4847852d212933c6297853924c51cfe39f900d0a42404a66cd35d007e525a66bc31125b90b9e19082e699970bec6654cd38662) (q (ReplayFast.packedGroup 6 0x15840ab858530e215844838fcf228e29b2483c1570b0a1154446c16f0aa905a62b081570b0a2234a918a7902ce16140ab95231bc611540b4926b150613a4834852b243105a60b4858502ae548c536488d8ac205a44468167120e055c32a864308aa161c6bb8a8d27361d6a483d83314d905a60ab858508aa05a42aa488d8ac260cc53c456182ae16142b096c914f115860ab85850ac23a9c446913c8ac3291c0ab85852d91136e228902a82af055c2b0858508a2122405096090d9d055eb9d856115125cec4e684db1f9e44f40ab80c70bb6195432186510c96456412586070bde2a44541980110521b444834561ae76136c7e785610d46291e4e6858b151915863518585148e46c4194973b09b63f3c30a85db236a2a3451685870ebe039c4fd8a6d14c2181c30485ef0de22a444f58a83104e1e941268561129546c6b9d89aa8e7f300c39f4cf588a2122404f86ce89b733d40f7858507a2399c30184da99eb055c014801b01c61614485881d1022399c0ab84b5195a1c4c3674a678f2e1102497ccf50a5a14548e248b98e3a22e21d4c92f08b1055e53381570752176c2c286550c861944325845108a612ec24486a30d961b945468a913002161c2c5882714da273430485ef013a27ac541982f1355299e53391b0a36b10d48c551b182ae2a228cfca8316eb331452a4a6782ae0ca45168a3d067a047404f8a00947b0cfc4d54a0b8dda1bbc4ddca61020228b20abc3a90b0a055c50589bb0b0a2dd2505c5870b1617ec4e0473f88a21cfa4ddc9d10b1217ec538473faa7a122435393928753161439f8e6707a20ea426d8a3d210d136e54689cd0b1a456453643a988a21614485881d08a611542be82410476205c2ec89bb07a2399c50583a9139a299c76b8a8d0496114422984db08662a0c5308a891522184c0eb86ed0f4a5dfc077918b865228b2533c3d108a211542be84890d4e2a849c94a0b8c0216141e889cd0c0e282c536473f94f21cfc53385850caa190c328864b2316270c2c68a7d16eb5da45ba518b94f216140abcc030c96114422984bb02ae12240509390948f1144523517d88260fca8acc60913d5451e2c38a8ca27b29b42c489cca1df0f940e550878c0627ba83cc4550ea6470a815c48901421b3a7e7d73b14f128a61948a289c034f940bb4dd188a211548eb855f23a536ae4fd8a96935326a42204b7588a212243549392948f02742444a3d8b0a242c40883d1148e17ec51e4a478c0626d251ec58d2772278a1d4c585121620442288455075215f24ddc58508a211541e88e6729ee26ec523858d147a17ec5214a0b8b0a399c2c686011519247e86a915906023fa239fc5fb14f11ce618595d087a3114422a8e6c852f067c9d14011852e00443bc86550c861ce41e8875b0fe236aa1e8d2570e7243c439f91170cc21154889812f07a2433c14b80110a221544815927b08ba239c478812310fa58443a8473fa4ae114439c90fb08a6440c0088779052e195432186510fda565c37485fb221627ec2608a608e7300443bc829707a2267c32a86430052194439c875b0e7e12d489e88cd85ee0c2c7e7473f8a22267c18691c91796487a39cc297133e1fc48e34495847e208a1e8d277052f495c2298455052e451c1e884952206444c88a85b92d26282a24ac297071a0a5c8a384550aaa41e44f18387092a07e484391d8892b267c18491f287a3451c22a81ef071a15541c38dd0852f0f4492b899f092a43c414b8e0107260c248ec429788a6481c90e8455242e16e4944845123f6008c32595cf1416247c2aa8853119a0a5c3a8913907460ca41584495a4ae00a4328845308aa1ce48819113222a04bc38e85b921de13c448f8919119a24041ad849507ea0bd485947398e7238041c98b750e7e47ca39cc0110ef20d4492b899f0e720e4c1849086a24701143349122a10f0114334845308aa47ac93891de8e731954321845308aa15541cb875b0fde12da1e8d257210d004692b83d100221ce48be9087a19e469c3348045210d45f622a9147071a15543cb8a70a28f0e34700c45520f2380428f8535242d1ce60089257133e11542a9918b0e723b3470a90ef070a0c2439fc45523d6146c8ec473987ce29c2008c26b24ae3d4c01484470c96114422984550e72462c8be801121e2440c88990fb223204bc33292650a421cec1d189612d1a427c33c863b2c061ad48594011933e0c2c22a873922fa462c1358f5300521944223864b08a2114c39f801123f6481c90b9221025e199c39d896102461d441ad83a307ea5a3417a913922d619e4b2f40118cd20114008473f9ea600b400d84550a223b340dd8177042a1cfc7ff401188aa45f48c5826b1ea600a432884470c961144229914723f6481c90b9221025e1cec4b0896702461d441ad83a307ea5a3417a9139002245aa8a3c45522fa117447388f10246451a8bec71d0e3249628a3d18b04d63d4c0148651088e192c228845308aa4c7c9209259246204bc3a8835b07460fd4b4682f5228e45f4008c05d015e00428c5c3d124ae115486791a72382472c022871d2dc11ce61e892770e72462c1c9919ea317495c8678b758612267a39cc3d108aa49dc92b90cf234e1ce45ba87532896267c19a923a96eb0f4422a91c10e3a04bc92b90cf234e19a422891b1133e3d4c014844716ea0acc168918b225a) (ReplayFast.packedGroup 6 0x391a180c6550c8619443258a2d2a0a6002101c0110caa190c27c875b03aa1e9c0b2882708321cd404887d512f623641fd8983111e26044b7892102ae051cbf2853d0a76080c126812f07ca0c041c795348603055c22381bd133e0c0488c4447807e02a40c98269088e1144367940b1e7243fc02c884500f91b3e0b2815705661b3c3bf883d27ca20da438c7d51306223c0f78157005a006c22a8e1523ee496c91193a50a4605dc0df81bd2fca080c1c78e1f1efa093401f911d058a502a27cc70309f11d3ec0f897c8c170594008845108aa182a27cc4f90357114c30081ab097113e627c84530dca12dc30684bb0052006cbd780e289f32a245418ed708620594008845108aa184c3d4883714da282c4a588e30e9e21fc52194f714f213a427c887090ff184c76b8a0b02ca20dc4a58929113621fc0088a6d02ae218453c88710b4627341e58179287521c64f586550c8619443258e5113560d14c00486189d25efa3a7c1011bca28f4516460b8ebe1d846e4416582ca2a322ffc4c10c1517ce842852120cd059600886550c8617cc39f86010bd61d6c54281650bfe29f239fd5411c8105962f98165002229c40ab802d0036271c0bb859b1d99182e22890750a42418a2ffc5f302ca27bc0088a7113f6298c41d84e90bfe18140a593e513a11816228845308aa41dc83e84c120e517fe2f9816510760044016801b1c0117f64e381768be717cc30090871532286420d8329146610d42f98601153217ac54287a50c26344c84385db1526415c0088a710c861944228845314321ba436884bb299e031c4c1897b14ee238c44d824b27f21d744e8957914f917ce22984b9307606ae014801b0c0a513c071401180220ca4519860b135e0cdc50c4011835600442cc860708aa4bcc00841ab835617cc53d8a0f067228a22f9c861002107b606984d2835706ac2d6801108aa181c44641ab835627340f68010835700442ff81ab150607b63ab84550bfa16942a941ab802217cc39f860b0b7605ec0ab842b03da21fc0d583c530ed07b62158833065216ec3ab817b0c2a15742ff802d004600a422a88cf03da27ac8da89ab03ae26ec431473f8be60044438887f0c1616ec467875702f618542ae85ff005a008c0148455065220cc215873f03db18642fe8263269615643fc83d30f62287c0f689fd0e9e0764a41487180221d5c0bd85f302ae115430585bb065210ac39f85fd269615641e28c7e8e7f10ac4d58a2d00f228041f18881067e2a22305d4ed002117fe2f88e888be7004430584550eae39622ddc24b049e265a2b1c45108aa1d7c2b145a9883e46220e9c45308aa226caa687a5233d004622a81d302de00442d48d408023074c0b7815708aa2a442dd89eb0be63d4c4cf8557083602740ab8011133e27ac014801b1356038c0648ff506f63f622f9c5ad03a516ee0e986090b5a3af20e9ca390bfe27ac0e98a830be6378a0e9c5ff139a2a3451c89eb0e7e2a243e88613106e05cc54888271dda46d40ab845308aa182475e85590e6612e40e980df135626ec127859914f21e0c4b98929046216eca8a47d1878a20f49d341d38f4a184c4138eed236a114c25c84b701be1b2c4d587d11376093c4c2887103a636ba39fc5ff147227ac38386090e7d20de22884550ebe1d84774473f8bfe28e44f581731512282c5488a8d104e46d40ab84551d7a378c2ac859915061ccc53c8a750f4a1d7c4a4896f106e1e0a2ffc5ff0bf6296a2ffca3919ea1cfc28881570c8619442d28f53133e4e4c15986e91ba21b444f685ff1d7937460ab9257222e512c90f4d139052209c5494a758c2a184c53a4cf5947227c42ff85a51d7928e651c8cf515211cfe2d2873e99eb17ec52d8e413075296eaa0983a947328e44e68a8d19ea26ac1948a2d1bca298407786f114b533d64dd8a5b14162a244fd8a6119231bc48c54a5b904e092c77691b508a2114c22a8a5b150617bca6085d103a608ec40b87a30b06324453c4a5b904e092c77691b508a2115430987a503ae08c4bbf894b14861d7c77349bb81d2039c4dd4a3983de055c32180290ca2006c2d2899f24ae1cfc3748cf501c64a024dec45308aa26f2511c83b0e2527f61948a2307a60f8c51c89fd051a53fa523c41d07a60d741cd4a41883a00a432883c5087a10fc17982331a2528ee20c93bc936f114422a8a3b29ee296a485c329146d241e228845502f605e473b4837878a325a2b1c7611ced15864f789db13ce27b41f684350f4a60da1f6c45108aa1d7c3b08ea487a31bc4ae6416982ae114422a959b308629d4a7b8a4082af1614228845502d215f411a81571216204431483d11cce2734546858d14da154c1f6875715210fb60ab84550b0a05a41e884510afa08d448588110c5227347338a8d0b1a29b42a985550702051c3998453102e174411d87bf104e3af44db89eb0726092c2068e8082d316142b0890720f216140ab8561120e20dc0b48a6d148e2a447398dd11512282c1f688290466158ca608a829ba31a8c4834a478b0a055c2b08907106e29b40b489eb1f9e11547448a8309d2177c90c852d0e9a496a1f6c58502ae15844838837141629b40b48fcf08a61154739917d10520fb42b18a832982174411d900d02ba374428a91ec8ac716140ab8561120e20dc8da816913d63f3c228845509d260842b1922c920f)))) (q (q (ReplayFast.packedGroup 6 0x1d6c22a84ff245e3b8c0ab925903de17dc301847708a6422c10a900f097602ac01f86cb098a064c0de8f89021a0164b1344ff8bee180c27c84770caa190c008875b02ca148c27f85fd09d217fa27fc60308a2114c2608eab20ea085425d86cb1506130e26185bd15220004413985712f620dc44d44f989f217042fb85c109f20594315873509fd18ae32a864300221d6c22a921b09f217042298451240217f427486030bff2984228845308aa343c53c45fd8c062a0a2e0c4f908ee195432180110eb6114422984551bc6158c9119201243616e452e89fb3075158e0b287350ac3378454844f988ee195432180110eb60594228845308aa13e42b085630b821cd44f88c7d0bbe48648fe84e9098229fc6878a648b831154911921b0b72279c2f18c7c8ac7195432180110eb6008c0b28a5714a21cd42ee92228ac3195432180110eb6008c0b2845108a611546628cc714ae292c39a920089f3195432180110eb6008c0b28157005a006c229845509f2486c90b873514ae27c4662860f0b6205dc4e9814b20d113e6008802308a6115427c853d96ea183a27cc1570caa190c008875b09f2488422984512402008c0b2802d003617ac292856109d2279c2d881770a7a26f22b0c1572442195401686430ca2192c00d89e50b6205dc4e1853d829641c2292c45108a611542ae8d0f138e26dc53289e1154e26fa27cc4770caa190c008875b00460594016801b08a2114c22a87350a4a295c6628a870c1e13a453f8d0f138e29940bb85fe88ef195432180110eb6008c0b2802d0036114c22a84f9240a482c39a851d0a4a295c23b9065198a2a1c2748a7f09fe17f430744f98caa190c008875b08a6115427c853d247e146c23b85f70caa190c008875b08aa114c29e923f0a3611dc27c86030caa190c008875b08a614f427c8455247e146c23b852320f6085c8f0821508a2489c75f8157248212ec36584c5037e4582262c00102ca0044228845308aa16dc6878a91104e20dc5418a61098a4fb4c2b453d89f2195432180110eb6059439a853308ee13fe3018a9089f3195432180110eb6055c016801b08a6115427c853d0a664154290853908ee13fc83b453d89f2195432180110eb6055c016801b08a6115491f92410a36148c23b907b09ff0a3430744f98caa190c008875b004605942298455198a295c4ef87350bc6490c2f58a5488ef114c22a9209247a1484921428d8b6205da101c2f326e5024640b87f8804713e423b8a4508ee0044016801b107e3804048801113c6195432184f90eb6055c76685b101220ca44ed801113c6195432184f90eb60594011864b08aa26d410189dd05620f2c81b8771051a0f8c4ea4203812200444f1832904c6080c0b28735104e1e9c228845529ee0f4c4f2934b0c2a104ca9085db0bd65c043ea856112f511de23b809113d511de101801109fe378c5368a830bba11da27fc01114da176c2fb84778406059439a84ff08ee1e9c32a8643002213e43ad843108a220dc5418a430c26076429e85c10ac62a244fd8a610c56131c26192288c57209c3d3843102ae25244b787d1301d158e41b882702ae282c4a4896f0b46603c1e589cc8a7b20dc39a88270f4e10c40ab8939126a238c4b7897b1296603c3ea8a0b078a104c4408a8889ff11dc101816502ae14ec53c88371506290c153c861054e13fa29dc01114d911de0088a6d08a21154a7b8a7502ca080c41387a70caa190c00884f90eb610c4229873514f220dc54184ff09d2238c91f922f1296131c5058a6113f62a22101c09109f227c40beca451521024627c809102fa2a42100cdab14c905f60b2843109f202440088a73040207540ab845108aa14ec101880510562a5c19489fb0e7e28dc53285eb01de2a1c0be8a7f29ee271c52489d30796241c125814b295105f60ab847702fa241c52487e913a514ee22984550f461ea4bfe8a868407059421884f90122004453982010ac6114422984550406299408089fb2d9628dc54b8d0f14ea2a1c377874f14fd080e0b284f90122004453982010ac6080c54b873f0bd62a1c485861703aa10c422884550de203bc4a7894b11c625f453f94f7138e29244e9824b1005080e30b8165086213e4048801114e608042b1815708a21154376894f1296221c47182031366296c2f58a8712fa29fca7b89c71492274c1e589072875080e30b816509f202442b184310dda1c1c0ea824d01d24d3448389d30b62136a100c45308aa176c2ef8a8704022a42048c1ef0022114c22a80910bb639cc2f085e314d20806a6085d10466203c31540918122004410189c1040209345369365134d0806101853b18ba02440088a590c160594413923b08321e9c0ea843108a61bc44a7894d1122257410089d716a914ee0488011020237944fd8a27134e0cfc537444788a2114c22a8a6d2d96343c2698a750dd64d32180c61707a1080e0488011141a48ec6ee824b03aa541446f888f2b06616452c8de5134d024620c8165104e1e9c0ea81ef0caa190c00884f90eb60fd40ab802d0ca2006c22a873501221f544c0897b12de2364438820302ee4e8419483010bd620fc3de93eb078a1e0c3ae80d31045080e00886550c8613e43ad816504060f9420c8735104e1e9c3ea897b11b20fec1a8839d03de190c01486510036114c19493cb0e5a1ba4180883f195a) (q (ReplayFast.packedGroup 6 0xe94b8c8ca0849f1a0c1689388800f1c64003873a845b010c33293d28407103420486c52d110806c2896ab0ad507f69d98c10829f010c0a7845c83db44dc4c58d771d1506ae17f88b682af00443da87b930dd04063599720805b14b428b9218805314a429385132435006e2ef85e31a0100460ab8101133e00442d58a0d02ae04044cf80110b5616d4014802d003611541f3985302ee1e543b8410180220404a8c81aa8203040419c8343234906ae0808339068a0ca44d14101820200440f681ab135a5da454441ed83da04140fe939302ae00442da8341133d07f60d58f53002216bc54441ed83da00420d5c6a3002100a60d583c5005107b63518a048357004435481aa83a720e421f83771b7906ae0d5899b13ea0ca419b89f883570044159832902d31a8c9cb416590321fe2080c6a90021032e431888903f900a6c2580108047107cb60401183560404065802302ca00440ab8a6d14aa46d477687031506074c4d5824f137620cc210802902d20f141e58441148608ccbb340298652008c0808a55019600a4328820313d505a6309816883a7040406587031506008c52a937113d6075c0d5801114da052c1258de514c2184c77691b502ae0ca451688330842097c0778441078a52a20d5c10101964ddc4e6417d807240d20b4c14b045904060d580cb83a6032c1008a908197074c0be89f1152204040b480cb0caa190c008875b005a006c4e389d302ee052c2f9860482fb05f40e9c1d302d2059439a80cb0caa190c008875b02ae111a0e9c1ed02d2059439a88270202185c06586550c8600443ad802308a2114c22a8a55236a20dc6628a8330ae48a44bd81d3098e48e20f6c45303da176c6ec41ed82d2059439a80cb0caa190c008875b02ae07b414684478402166c927428d82d2059439a88270202185c011845308aa29548da8837198a2a0c3d287d512f632440e941ed82d2059439a88270202185c06586550c8600443ad815708a2114c3e1828d088e07b48da8837148611dc4e683cb301e25ac91c9229098e074a23bc45508a6008c52a8cc51506059441b91b5104e040430b816902ae0ca451686f1129624a443085a314f107b632a864300221d6c0b481650e6a0a342cd81ec888f114422a94f7088e07b62d881ec888f114422a94f702d2059439a80cb0caa190c008875b0046114c52a8a79198a5f64541428d82ae267c92b83172231040614681690196195432180110eb6055c22a8101242a492c927851b0a46494c2f98a6100221144229845509aa134c687823d048220642db85d9037a06fc1f6cc0f0c1d04060b481650e6a29940808de513f628dc4d9833f152d0a360b4816504022914292420189b607b60b480cb00460594008802d0036114c22a81ed0e6a295c53f89d3198a29145438177213a27c20f6c1690196195432180110eb600b400d8455242a492c291851b0be6494c301817682d30044539845508a6008c5268cc514d2184c0b4853a819700440658a6d0022032c539800102d329144f1801108aa114c0118a4d198a29a40eb87a502ca209c30584db13823774125816914b248ec21a83d082d3092c6ee845108a6040426a8a2701ca10d422340cb8caa190c008875b02ca11dc27c80cb03da13141f68523098617ac14684c10a4a136c0b4882b104e08020b4c02302ca114422984ff14ba29444de8101171e16ec520816889ff00b4008801b02ee1954321875b00460594328864b09d229fc52789e513862a9c5238a3e89b716c460184da851b148c0088157005a006c22884550ad20a3483a44c383da032c008802308a6115429e43ed83da032c008802308a6115429e8165098613e422884c50caa190c008875b08aa48bc23b84c102ae496406581ed0a4a16c422a802d0022006c0bb908b008605944138451245e130477185db004617ac27f87a507da16fc49a897b30ae3ab499e44ff93ce052c4de43ed904e0004228845303ae1e944f089b507da279426995150dd6562a261c451098a195432180110eb611549178477098207b4065802302ca114c52b89f1198a183c54381d70985131606581650e6a27c422a84530046295c6628a8703ae00440f6860f09f214e429084770caa190c3ad8157005a006c22884c3098218141468568898727c4000845108a614945328a7f02022e3c26a84d3146e26cc0728813086a09349f289d3120e24aa0f6c4f9019611dc32a864300221d6c26184c1098a2984228845303d9131632a864300221d6c0ab802d0036115426284ff0a36385414693a489ff055c016801b08aa496c92c8535051a422a262c6550c8600443ad8157005a006c22a85330a4214e470a828d2111130e2288455098614cc290922c8987114422a84c48197032c6f084c2898b48bc28d92328987032c2b084c51bc611dc32a864300221d6c0b2845108a611548da8a83096e1774c1f86cb24b629e426185c0898b158c065c1650c06032c39a8a908197180c27c84770caa190c008875b02ae1144229845509fe496491784c1098a032c2db85c19a1e2982065c04308a2115491784c102ae49640f786430ca2114c0c985c11f1207142fb900f097602ac08780cb10ce243c374870709c517de22a821922c247c22e0c45108aa48bc02c85c1201e12d492e86610226263a2e0c0ab0b7b0434b1344c589f2114432a86430022) (ReplayFast.packedGroup 6 0x1b9c3b349ad802a007405f80a303825fca4d5c4dd19cd269e023948a93472cdc60e858d1821268641e8726933f181c4c5499d999a2dac35197dc84230844951472d80861162277c12d0a4613ba056c669008a02b223bc6650a661f24b20845e85c7009c1718477085626c2322c89d280111de17180c9066e1cb401342e388ee0324171833f066e1a9c50a42e3804e10a43df86450ca60b8c35386e885c70b8c4ce499b8e6a052c78e49998486091403849978cd61ba24cacc6116921624634498ba28a5b3c674498580da5b724c1c69d0d26196a4c0c5e1305d1eee0f587bb2a52142c206497d90665e124bbc41d28ed25be06186c705e5257607f802e87af0f5ca42494f89ba2b2a4a5c30d18012526a9484b1198924e6bb58ca0926b1a0c137866d0f224ad4c2d892b8d8a196a490c0352b9500460088d6e923f00446cd474b80221d2a489c0112985226600888988d3f004434f422b802208aa23dc01108f51676008859c921b004448641e580220792485c0113081077600881dc8ecf00443b3490780226152471c011291122de0089734913700445cb489180223e0a447c0111af122360089386853f004414f43cf80220f3a37fc0110dfd22260089524910f0044a8541598022056243fc01125fd21c6008936890c30044a72483780225242404c01126d5201e0088976900b004499b480380224a423f4c011251d1f5e0089292810f0044043402f802200ba32dc0110cb51f4ebcf977a8f871f0c17b94588f8742bc17d8fb28e9f1d3c93f47a980225ba498994d28f471c2cb0547839dd63b247438eb9061a1c2c5a247718022024c5ff811e8ecb254443c8f8e8ebb0c2c18690008e9f0c2c18690148e7f17ac4bc472d8856286a381c4492df200fc9ff46f18de2232a37dc661131d1bc648984e28ddf243c27145298baa1d12016c52900591bae28d91228d9f19849154657807e116232ac83d100d194602295e086d3195c1b4464b90723712321c7af15e518ae3328a5e8c1720f496545f987ba2cd22e6c6190bf1061e0c385cc8c0b17bcc1a4603816e5342254c6fb095117fe0008da28bfb000473e45f7800234ca2f9c0011d9517060008dfa8b7f000471845bb8002392a2d4c0011c2d169e0008dd48b4700046b5456b80023b3a2b4c0011d61158e0008ec28ac30004769453d80023a6229dc0011d8d1496008831f01924f3202dc61300b51416219977e89ff10643eb44f98e4658121b4c76f06d1136e3b29808804f009c0649341300a5bda262c5112895114e0008e6287e71c74ab795d6804f009c229947707e61932229c02704be2022013c4db04da09cc1cc839707e614140b9934b1102131432280270ca609c400c86e901c62844229938289b70f8c23b44c588ee26c41f18881098a2a52268c2350881131619f80c889870954a394477adee032222ac23328d1114e13982710836105c52985a913d1114612d937c87e7614c139826d07ce0fcc1cb83990ea6251a223c81328f10d561958353902608dc22242e384da009c1388019139d032617180c906aa09bc138972b2a8e0cac1a9899886ab041417180c904de09c4aa392d70656204c11b8355088609b432280270ca609c400c88d70856038c4f986e919d90d56064826f04e2551c19583539026319a171c0c904de09c496b80c904e209bc19582370566543432642a78ec60a9a13cc6450ca61ba213bcfab05f6429a083c2f706163f1a064ca07019227dc1f193eb1455032613c89b905c628740bc84550192111c5108995005609b41378271078e041c1a982770856614c51a89d906aa114c26d891f2262051c95484ff08a1114e1718a1d04f226e41e3835530a627642158a3502f2111c510826f07261d4c512814b0bc640cc15c845086ab614c4ec82791372032413690d507261d4c80e814b14490d4e1f38107856609e44dc8455004209b400c835306aa1934a3b810713410d561a9845504de09c417b82b5224109de139826d04de09c4861917f229609dc894435394620b8c50e8279137210ac2148a3513b22a9c22942e387a609cc13782e1877a0eec40884d084f309cc13782791b1a287213cd60907ca0b844ec844714424ddc51a87a71462096cb808a2f10561154064826d0c8a194c1378a070dd21b443e9897b11b20fec13c90a3074a434a13cc4551462096c1f29701145e20ac064844714424ddc51a87a7140e1b443e9897b11b209e4170c27304da059c214839684f3281c2238a2113b20bdca2e427785c60b841aa835304f209dcaea40c9819211562238a21140e105c20a8a3526862762083c0a300f23c9a064c0c913b21ccc139826d30a610a4518839f02e6289439a934314690326399827304da032451a8455137210ac1cc839f078a0f8c1e98147143a05e49a089f71372111c51080210032268405180791a46041a22ac0c926ee28d2064c1ef088e28841398021004e09bc00c8455098626e412584c5144a13e40a383e724c6287450384ff1476223c4c18477145e1a9444589f71342038c05183c7019201e477f44ff8bb628ac2d396c889f31ccc1f384db84e609b41ce44c58e6609cc1368511128e0f9c1ce44c3ac12115223bc8291db91156518873508a72894b7f8a2a88a3092c9fd8a3a888f09cc138841d081208cc748840a8653205c408841d1db61032146c6650072))) (q (ReplayFast.packedGroup 6 0x591a449c7ab1096008c28885db08c2224c4e9866713b2194c6cc85592dd658bc4ea87191b1d194e01185db090e266425e84b7009a02e4b42865313b7058c01749d98896008c2ed89b90e2a276433c8e071bea011423b49d98cce0994011851113aa5bac747873d12c218ec35886b313af39e4b1d8e1093ab199cb2049d389d21eac2258265004614442ed8e0b1dee3a4c33c93b52dd6239c4ea89b90e2a274a4eace931dee176c2438d49096e0ae42458c010606388a449c84b0f56008c28889d50cd2275c7058db900ba224c2438d491daa0ae4b4b49d78f56212c4ea866900461444022845d11ce112c13285db0f92381c6da86791126150c7708717097a5aa425b49d59d261f24747489389d21eac2258265004614442ed89b90e2a224c9da87c91c163a4c33c96eb11ce274e31d86b10d66388a449cef70f9a0e1473747ab909613a46dd8d85138e37ac6f387c90f56197c2ed80232c7636fc4498dcf13a3120425e89b9139f193cb42489392fe099c225867905fa4b92425c4e9028e212c6f58dbb1bce197c133897f139a273c6e7844b0cf2224c47792c11b95273e01185db0902156a4e6c7170e321e663cc8dda92ff1ac43598dd32c7636fa425c84b0cc6199c77b484b90963bdc18680230a225744749484b828e008c2ed97610082212c6ff8e072c5e37bc38c897f12ce229caec484b8082051c01185db0ab2156c425962f090e0ae46a28d291a361c6423b49b78c3a186c71793291d6926ae30e861b1c764ca4770484b804614442ed85592c5e51241408e931d1e38a445187c90e32212a3fdc73d0c724a523d5c7150e2e587c6ed4799ac5e3702375c12b1c7913a640a82390706110a011c8150472008c22240818d2e196a011c023135602043cb82d5059e0dd404087ab0bb6208440d88150c32187411f8387071a0fa4b0387fb0b6e262c60f89b71d0e36b4a3d8dde804702043d582b3004613a437286eb0f2e4c1c34093770c3218747a046eb902a08e43d5808113a213a63d585db1036205421587fa8047273c04084e92c321eac01185db1036205430c861d13a61e641c5879706ea0e1c1c687fb26ee262c6d686eb1cd607e425989cc93a7274c15980810f56176c25e84b72d0a1d3439b49d381021eac40a823913a31fbc22049cf8f56205437288210e2527060ce819f1a4126ae274861918211fd64d58cc88a2738bc71984c11c5913a6289851b0a3e206c3d588150bb613a43fd808107263662289c81b0f5620542ed84e90ff60204b0c8e830a6a0e4c6d444e9810258642898e830f5602043f796190a26205411c85350a4e36a42748ed88a27147c28d85130f5602043f788150472366474384e9ad0e1102040c7ab0bb6206c40a861d0c36187c3fa84e9308e009428489c10102274477240818a3a02024e6c24504722f245d18345023e2ae23d5c023139a1eacb1e49cd8c32186c00d89cd0bba2f524e6c61b0c321c6e00d8bce89d3008c4e089cd09d21c6c4e745df8bba177c5ea86e517a1273e4e785df13a513a6760851d09d1274e30c861b0c3e335238dc4c10e3614744e8c51b1d2513a675a961d09d11c6e38d853309d25874741471b9dca1c6c75749cf8c32187c5e249cd939a3b14b0e8ed509d314dc27449cd8a3a3b524e0c81b102a176c3d5963d08561fe23d5c0230c322f1c30c861b0bc233922f4c24304721e549c58487038d13a66dc85331b31008e2148022810314cc74140238f56270404080231cc9020630c861d0c3631a463584e918c1008e04089c10bd2176c11c823f043e206c30c8417139a16e42ee8023196a58ecc2449cd9036205430c823f0c3632ec9d38373081927063d585db047208fc10f961d1d891eae04085db047208fc10f961d0442205430c87ab1cd2273c4e089cd19d5273e40a86190c3634044e6c7cd1dca0e349d349c18c32187c2ee8cdf18e2273475a84c11d3e3a0c293848113812736b1d84b31c320c1477047ab8c32187430d861f0f563354b388ccc8f57020411f85db2a6e17a411c822101b2186430d89cd19ca2c442dc89ab004612cc3d587c90f9a39ba011c619047e176c11c8c61043e205473087cd082e3b0465a838d004527362f486190c361774289851d0a362c6426e8cfd0f5639e42608e87090239d24e3c5db096d1eae2ed861b0c3e12cc25686a32b8659e22f4c6190c3a186c67c8d0109d233aa040c23f0bb608e4110881b102a1fec259821f2c3a186430d80811d6639fc76285b90a363392040c1ef047e176ca9b8239043e58743df8221103620543fd84b30dca1fe41ca85e90102271c743851b0f55271e2ed8239047e087c40d88150ff2186430e879502ce16da040d61d0c3218747418ed91bb619a4022845b2d0e12043ca848711e2393474f85b71a72217c02c8193058a02022f4c5db0b0a17a43d585130a4e3a0a3d5c8150c32187c67387ab09ba33222f4ceb31cfe3b146eb8669008a149c2dc85e908b9270e21880ef17f2515a4e0ceb90b723b624dfc1731b5d26f612182390f2a1e5c0e546eb9bbe3a1c71b8ed90dd63ae24ddc815047211124dcc55b2c3e154a4dbce1b05ee377a4dac7170e3226ce741962f1c511eae588951f15711d8e07b942509b1143628687230f561fe20d2c387034913463b197be86530f4c1948ac3077e203c26849b18dba1b8c32d49af8dbe) (q (ReplayFast.packedGroup 6 0x5b644c1801f081e0db250cc61d0c3658bc28796cd1bdd283e30e861b2d01283601183572cc20dcc71a4989941a13a43cb89891bd52836506838d11a9283628c87971b71281e3bc8a069417008c1ab8ddb2cc23612503c73309d22354afb8dcb006e199c39d8967114e27061618280937739a4b178e269313274474948d580460d5c28c88d51d2636e428a96611dc9235628c802306ae14b428b8d992cc23a0a44fc89f1a4213a46e188d5138208fc12282430472393c72181470bd2395c29c89d091ab390c01183570cd25bec72696732c5e395c6578e24913f13a46e18d21006e008c1ab82450486186430e8239047e364c4c48e4f0a9a26ec2db81931c861204722889f0586564a44fc857113e0b0c46a4a05806e54c24ddc02306ae364cb308e4d006e1de43ca8e571c861c5cb70498980460d5cb308e4d09d2370c12188150c32187411c881f0b0a073c4dd898b0f4258dc71f8e430a2a008c1ab95d113120c5c6ad84b51ca526ee2c284e91b86348430e861f0a22390ca2582b9173237c2274c4e913750fce27483f29403008c1ab8619047208fc30d860f262e086a2dec02306ae12bc73c80ab0b7a39fa4fec239102a110a4fdc6dd0e2527e6694931f1a9127deb178e0c93eb11242258e7493e7187430d8d1b265234e24f8c557131527be71489e51be927b67498d492c5a59424f5c319180127a601183570a963a1a4f3c06313cb0b3caff49e380ae01f40868dd693c358bc71e45e9804617a41ab49df804612d41ab41fd8c3218740fe8c1c8bd3152c2f4440f85da103a4eecddb0abe59724ecce430486207c1df8e29049e598c3a843f3902a08e41f949d580a261fa4e8c2c32895008e01189ba939f273c02180391a29273e6cc80351a5126e618195c49333376cad28d8491c30e943a8484b83460afca9647718cca0e9400347458c3a187c25146ef833e010c7c34653857a5a5a251c68108fd0fce1c7844085cb4ca474f427fadd200ba011c3f304fe1874172826f0046176c40a861b0946156cb5886830eb21d2400f82cf275626c496582ac8947008c13f82e50bb60e340b1816f1372192430e861f279e20841228239059e12249d4877128510fce13f861d0c3e0b949e783d9049e122213fc0230dde0e2c13f85410ca60e1c4e8427f8e8a008c2d582e50dde0b3c33693ab0a821a0c13785110bb601043a48375070e26c432d96b3096e1ab4251963b07e611644e381f91cde09fc70743f3903608fc2068e831c52396c7478e11139e198c1fb83f28e8b1bbc1c586531b0a194c24389d48ddf194c01185db090e16ac1728821048a186c30f82cf0d061bbc25c87452c760074b5746ef8d060a2c2ed88e1096e4e449ce87071332212c37789d59b32274c68a484b9a92274c74946ef8c3a187c9e780230a2227546948d2d1a6a212c69892c12ba2130447483410ddd2756333861d0c3e4f3c4e98e751cfe1eae02c82c30f55274e1619562933337acb2e8d191b96375c6e98d85258213040898d9691c3208440a861b0c3e02e425684b30e261cda329c0230b560b942ed8821102a186c30f854f0a86194c1678713096e12f439b96828ca709bc40d881f059e1a0c9c88653136113460218b6e85cb2664243848109a2008c2a0854f09d214442ed8239047e0dd41c3821f13a209944e98d991bea3a0c72d8e291cea34a473f80412d66113c0fc871d00ba238415c81551cf221ccb1d88a902462104708912505ca0d6a4e9c0230a22571c022944b11e221f44e989d52d66567a4eacdf3057234924e9cd89057234524e8c0230a22176c6c28dcb1bb65a9c09689c78086517a4ccc02309a213a428885db0c3a186c4cc96b1024a271c6c28dcb1bbe010c47288f110fa0e1cb538154938f266430e80230bb6186cb588025024a1554b1784d10a22206c11f8757070e10344e38d991bea396c02081f902aa21e445189cf056a550a4e7c31705fe3a3cb328e10938f008c28895c7008a5744478887d138e05546ca831705fe36d4b328d8a938f008c2888669289257444e382b51be5271e30c84150836330a4ccc38d09a125f62af92f6912736ec6f38dcf1b9635446ed8ddf26ba157cb3e484b8046144468c8d291a92199ca2444d189a2205411c87c7870a110a3c2c341066a2bd2329c3730e61134632985db0046156c24384e91042091440a823909a20cc4090884b0f0a1b9435388d70f8d212e15993970dca5f3c15986190c360f94b1580230a221f1c425889300f23464ae88d2891272b942f08ab290970d0419a8af50bc22ad23e3d68f0f8e2b442f08ab08f8f18643c3c33717e11e162ed80230ab61e7c1f180230bb6206c44944d1903e090c01185db0ab258bc1e184e70ab61e7c2c28653078a186430e861b1096121c2d6897d0dca1e142688cee8f0b186430d8cfe89a3186430d875f09a2248c4b587850f0e1f1c680497d878a091430c82390c36187cb12812129c61d7c268892312d61e1c4158cfc89a31344a8a8b60912719ac39b897d0dd1212e27480230a223b5473f8dd71bfa199c15a94488f57044c7a346538046176c44986530f563aba329c8930ca6008c2ed87ab1ce9194e44980230bb6194c3e48ea90f5727444e346538f56199c01185112dd623b44a8884b0bb626644e785590aa6120432949cf8bb658bc6c789c72c3e273c25e49998cce) (ReplayFast.packedGroup 6 0x373c02c807d029a19843328de71bd60e1c068c7ed2d4501f627480751a3202b444f80b11aa212046e78059091a361422480331a16008c1ab82450472187c288854b0a7e37ac6ed8665139a4aec09696fb2862239c47888ed0bda066448b887d12a236fc27784f1257a53e4b1d81d70f4a209c6e98dd7023602ac2b2810d134a210203ac0ad113e0fac03a807d0f3e1234334848101a201640a685110e7105369c58193029211846d24149821a263a068c02306ae27446ce85390a463abcb398e9e80fb02c444f80ad07d601d403e8d4d2c36274203ec02306ae5984b4381bf2c8a35c46c087790a421c5cafb4075815a227c03a879f091a366203ac3eb016202b444f802306ae01d46b0807d0a9614fc7498e830cce04b40118357095e39e422684811cea01641858a1680fb02c4056889f07d601d46b0861f00460d5c2578e790156113401b8265048a08e473f811b021a12043cf8e75271601642608193160616f403e8149108901d66b08e8f006e008c1ab86190c3a4b2418c88a510f621ac03a81ef0c120344007814d03261e7c2db4075a5922294435887b0cc60c6401b802306ae186430d84c50f7e183c288853f1d06113c09686eb1cf2285c0e1807502a51baeb1d8e1112c639fa262d2c91142255c33189b9282e3844358963b1cf10fae69483eb0162344426287388a2f23c4453830b2ba50fae056889f00460d5c68a81bf0f3e5912058c0b107d634d2262c02306ae14e42918d492ce634e21f5c0ad0162227c27483ea87ef32bc6e043eb9bae39fc334879f091a0fdc1f58da508c2064c03c84c527151236011965b06ad118601183572df63b14b39962f1daa32bc71943f78902016474d43eb8cd20ae61618f46816302c41008d3109d2374c10089d31cf1080601184b106ad02c605684e9090202c46948dcb1cea01640898b8b061a277c74740b1815a120427480b11a3234b433480450982116cab181d991e223a4453890f2ba6055660b834109c502c627480ad2cfe044c24086190c3e274c6e784c1161102b60568e871a7a13a46ef848908c2594c15c9562815b227c05880ad1a9205543cb82430c32187411c8f3f131502b60aa84e91a32090c30c861d047202b468a81c90a6201044c591450d46339c0ec87190e2e27ca0ecc4e91a32199caab873b12ce229c1a18280815b1ccc0aa802306ae598469c87170a2e02b42748d191a5201144fc40ad80460d5cb308d390e2e13a468c86190c3a186c8a281670c1e1efc0568d2882ab13a468c802306ae14440aa86671a520114a8795d111ce23b4091895103b2598469c871729f20e141b98d251a36105cb3741d989d2346428887331a520114a8788ed12a2239c09188f11a1234542ab84e713e61c6465789f900b659220aac51100460d5c6a485511a2a34a44e784e91a32008c1ab8d492ce634e4096950f2ba2239c478812310fa055401183572ce634e41c383751a4a346c075c4150e3a0d6a058c89f07d608040758511016103ae274802306ae206c12188150c32187411c861b131607241f48167070a0e340fe860f1bd60ae43fb86e50dce4eac70540b1913e080427480b101d60e141c68e711bd63a4c18495d081d70fac4f884e91036187411f80eb16f606746c28db90eae0e1c1ba8cfb1b2a10346cc8a0f197103ae1f589f109d218640758d85033a2e02075c81b0c3208fc075819d1b7236643ab838706ea57446838d95081a105c66040eb80460d5c40d86190c3a08fc37596730eae0e1c1ba8b85141a10341f1877b16d102c644f820107d627f42c589ed0c3227c44e4861b16fa187c5b589cb0ebe13a40118357103608fc4e78a191bd63614b398757070e0dd4b5989dd13322e0c6e3840d1b82015c4398875104e2d9c1fb884101d6215c0ec8781091a278c05889749433008c1ab881b0c32187411f86eb2ce61d5c1c383751706283420683e316ce1deebf48417057257443bd49ed89d2008c1ab9661071a3b946f5855f13d927f64f884e91036186430e823f16f2067450c838506e60e340b98e71081a37ac7498bcd13fa32da50cc81b0c32187411f8d851b721d5c1c3837519f236542068d99196e283e20b95d0941b396c7348d950cd25bea375ce931b72155c33493a32c5e1baa4fec4152ba127c61218239169d1dee741855f2ca90806399889f07d6008c1ab881b102a186430d89f1070a08041f4816702de183c3fb86e50dce103e24486810d55080644f89f106e60e140a3840f07d613a430c861d2d9e262c0b989fd141637046e58dc7025e00e4b84931f0cca239c476877b0246245c4a8835b2d6e5564aed8201165927f630e861907d60f8c16197e893e327f439983eb0486186430e8239039227c2503ca0d1b8127f6011835707d6598427489fd140e28366c28dcb033a32ba503c3eb13fa008c1ab96610c3a1864121823903925b3c503819d1419281e30c83eb0c3a090c11c81c92d9e281c506c9d11b31281e33386190c3a5b3c09582c3256d27f601183570c3a186412182392cc20724b67962f09ce13a46e089d11365262632086aa881f0fac12186190c3a08e430d86330e2a1c6438b8a0d0392283cb67819d081e143c09293a31369103e71a836f13f90fae274881b047e0f641f58989140e18cc38a89cd0e321c5c3498a0d141e06745028a191c6a37fc139836f2bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c01183570c32186c27392bd29f2155cb3440ad816202b42af8ec5016202b401d802306ae59ccb30962f1daa38cc6d28719195e162ca1840b180ea121474d40ad816202b403a8821048a3acc0a6963b065e03420a6c03b016202b401183571d6637f4257820125ee3b446b6884311ce604a068c06305a2508a058c6190c3a187c66640ad80460d5c30c861d0992131c05880ad1316267c30482430c321874308881f0c3633dc5bc8cef19f22f343d2882703ae092c2828cab01a20f4c1df40d18496187430d861919de075c011861106a20d7465b8431299a0fec0ca8bf8815b01d4050809d0b0a1864056814d03fa0344588414d8076008c1ab88d50a2a59cc76240d18c3a0d0462f40ad807601d40c98243047214440b78da503960f5c230824f0cd202b41c58dd68163161403a8815103e053406880b10c32008c1ab861b0e9a614c30740d18076008c1ab88d50a2a1464b3980d11b5105362888075102a207c3a980b18f420f6412780ad80763b546fe866525ee4b9c22b403b80ea00ec2438e86807702b401d8585048608e405840ad815a161440a86190c3a207c30f814d199a2dac2c597fb19b9053673f8075029a39d40a9c0650e8905360118357098239e4b1d84af040238447478d610c3a18640568e93136a2354134865f0d6605341838779044d0536225873b12c2259431d893308c6163a08dc81f2ff502c60b790ee807739fc03a84851cea27d405688d51d2626d401183570c32187405884c11cf258ec2578e111d1e09a4359865f023600ec4c5914507b21cec12789611bea052633c863a823702b446a85851d26205440f8e430f421df499a403b815a3a4c01183571cea235405884c11cf212bc747865f04023584b1d8e1101521acc13480750c3218740dd8d990076338c73a89f5015a3a4c4da855f08c6119442689b28163186430f8cc8815b01d401183570c32187430f96731d0602b46b082011cf2121473a80b11cfe157c2608ccc816301f474340ad816227a401183570aa259cc7418075090a39d42af80ad070e366406386190c3a08e411f821b1cb607d45e640ad816227a401183572ce63a0c03a84851cea157c30e8619015a15446cc8e43033e2de2056c02306ae59cc74180b10aa23664096803b0a961444056844f048608e40c981cb02a60e2c4398dcb122e0994420805513d2144401183572ce63a0c03a84851cea5adc02e89ee8163008c1ab96731d0601d412186190c3a207c03e8e87016236642428e7501a2262c1c081bb13b20efc465824f11f225f46fa40d1902a08e401183572c6e299a058c07d1d0e008c1ab96731d0601d430e81470a32121473a855f01621e5c4de8e43033e2db2058c07d1d0e18740118357028e031c1218619047208fc30d898b016205740688e8e816301f4743851900460d5cb398e83025a051c12186190c3a08e44c58bc303964d4c1c58dca815b02ac05489d680fb121c03ac07d00ea0b040568d292ac601f2056c11b015a01d403e82c500460d5cab180b10a9a3664749819b029102c603a807d058a558c73f807d00ea0b14ab180ad1d26199c058802306ae04340a684b51ac102c67a38fc30161053603a807d058a558c01b80ad1d26199c14088a112ae2294435885d0236008c1ab8e8f029a080473c86b10902137c73a8e5b00b2564cac782191e8e064c6cc8915020a3a720a6ce8f1ac21bac25d411b80ea01f4162811b103e01d41e28815015a1e841218239039e01f416286190c3a068c4c596cf28963a4c0a4c07500fa0b14288944b0cce54cc50280b180b25952056c07500fa0b1405680b10237558c74340b18162008c1ab8551023601d41e2802306ae090c30c861d0c361fb43ca860f181e16da08dc07d00ea0b14058802306ae58dc2a886190c36046c10082150c1e1efc01b86190c3a12043ca85b70326558c72d8e8f1cf239d473f86b1062e130402c86d72b25046e03e8075058a02c401183572c6e0e0425d963b2ac6384472d8e8f1ac224f471440b180ea01f41629563015a01d41e285e91d0d02b6058807d00ea008c1ab9673058a00dcab18e83015a366442d88792b5502c603a83c50472008c1ab88152c6e1102056cb171656595203ec075078a13a401183571036090c30c861d047208fc40f8d1900fa073c6ef81a3015a361450580b10aa258dc4c58dc71de60e0420696910a2a372a058c4e900fa34646ef8075078a090c11c81cf102a186430e881f0f4237acb6789cd0efa57dc6e540ad80fa13a468c8ddf00460d5c0a380ad2ce658bc5038dea815b13a468c807500fa377c0d185191b9600d40a38ddb133204b4b7d884b10e618cc4ee96b880fb13a403e80ad0ef2372c3ca8deb139a50c2056c07d0ef213a468c8a0b0f2a37ac6e589cd0a4257da03ec4e91a3201d41e2802306ae090c30c861b0902373c225805900fa3614505854d2c8a064c6e58dd7015a37ac1c08dc104d604bc05886611bce1fb41f640b18072008c1ab81491aa212d46f386fb08b604144738841014a3a72056c03900460d5c30c861b0a42199495d814911da35444a882152cce53e203ec4e91a3201d41e2802306ae090c30c861d0472051c0cd81c70bd216dc6f5853f1b965c4c6ed407589d201d46e580ad113e1e7c05884e900ea354468c80ad113e008c1ab8619047208fc30d848d0902) (ReplayFast.packedGroup 6 0x35d2058c0ad007601d401183570cd202c46be84af1ad212146b280eba8925744b7584c111d2243c0aa40b180761b2cae88303047e355202dc03b00460d5c058852301d658ec257820100b6574471096ad1af9016e02d807d007602c4291804301d6116447388b50402008c1ab84af2c76139c03a84851b7e224c6f38d512de60c7c068405b80b601f401d80b10a46010c075845911ce245c09689c7040201d4242837f023607d46ab8d752d6e359208dc05b07220e2c03e80b1025a00ec2918e6b0dde38fa02dc03b008602c429180eb08b223c445382010916016c03a814d1b024b24b728dea81d7016c03a848501d63b047578149032903ae03e803b0162148c03a84850086116447388f11086245c43e80eb1d723a5cad5897d2d6e39246fc89e71c5d03ae01d8043016204b4291845911e221f445388e70246271c03a8485023656ac0a48e450716373cae9838706ea397c0758e2c829300ec058852300861164473891711e6210c056855f098207cc277411b807602c4291804308b2239c091884300fa19b403a8485015a0914750966d1c0609bc127868301a20e8c3a88e370e4a0dfc00887831bbd02c602d8075090a00ec02180ad00460d5c0588661267a239c42188f30236054cb398e9f1d6a1304b3686b103e6124c6ff8199001e093c2438e35075e05247268519052d054e08d803b008602c499e88e700b63b04772815313c1046e01d8043015a02c499e88f110da016c24582010236388c6658d8082370804b1d803b008602b4058933d11e221b401183572ce638646658d708163016c0118357023605340589673095e3b8208dc05b007601d408d8ee52c5e38f40a988e711ca06562438eee82a704ac056805b00ea121475784c11086048c479966d03e6382c0a98358823701d424280ad00460d5cb398e9f1dc2130408d88e7108623cc0f98195033238d20f9c6390c6e086a08dc02306ae1fb4336967302360acc01d8043028e571c22c8ddb0a220e445004199825601d42428e9f015a210c091966d06b237fc0a9c3a3049d02c60118357029a59cc75a405b80b600ec33280430a721174476895111e221f43998075090e02c202dc15300761994021853908ba23a448788f1114e239c479884300ea121408d82b3015a008c1ab819500b626ac71684af0cd626dc11c85132cda07f46f782710d7a1a0c32d871528621de49d584e90e0e370427183412ba5016e01d8665008614e422e88ed12a223c443e88e70246046c03a80730c32187430d8719195e04ac11696bd127650c439e84330496209c02d898d19dd0656479884300ea1214056802306ae187430d827306a24ca44d58e9f095e19ac4db82392cda07f46ff86bd049e1a0c1b0865a82a700ec33280430a72117447388f300ea121430e861b02a606640ca82690d6607cc11c82012c2508e6056861d0c3626dcac4851309820b920f9c03b0cca010c29c845d11da2544473812311e2046c2248719195e04acb5e94310e7a18ec21988270522016cb248986832b054c01d8665008614e422e88ed12a223c443e88e70246008c0ca8719195e04ac49d835b0e7a092ca554195833200ec33280430a721174476895111ce23cc4218075090a02b40fe963b136e1ac40f9873d0c6e121c0ca84c10437124c005846a83e7066401d8665008614e422e87cb13761b2c47888a7007607cc18695d283e7046c15982392c7612ec98c8798833300ec33280430a721174476895111e221f44738917023601d4039812d0e2e4af4a7c96fb0eca13bca18824b0f8a26320a9c03b0cca010c29c845d11e2229cafd819902a6086c13387c503e60992133c03b0cca010c29c845d11da254403a873d2dca2732132c0c70d961f2c4dd8239047f58ec25d42399b7e0ddc706421b84ce00ec33280430a721174476895111e221f447381230236184438c8caf02565af449d83a706b61cf41258433051e07c4a2e87032be6237a0a9c19900ea121c0a941f380761994021853908ba23c443e88e7122e23b408d807500e604b438b92bd2df613bca18876503e626320a9c03b0cca010c29c845d11da2544478887d11ce048c3998075090a02b405881950d9e054c12783a32e2226dcb1d81fd93ee38620ccc03b0cca010c29c845d11d6255c478886d023602a496f8307068e03320a6c02306ae3bdc2578ec08237046c01d804308b22394960852300fa052601183571dde59cc76c411b829201d408d96e511e221f44738843029a00ec021814700ea008c1ab8deb2ce6376c2918999032606642438dde833301d42428dcf0c321874bf4897d05a236ea08dc14911e221f40a6803b0086008c1ab811b1bd659cc3ca87971bb6377cad58dc2823701d40a3866f05ae01f408d83910e9a1d4c500411b902a046a0a4c0752dca05220a9cdf92c7637b20a4c14d02a6066401d866511ce112403a89cd03fa379c4bf821b05a236ec1338148843701d4243803b029a2734a1887790cca1ccc476895111e221f430c861d0162377c6ed97e92c5e064c1fb41fd829a210c056807500460d5c30c861f095e374c260966d1b760b44605415382a601d20ccc07d032b343401d85390cca1ccc476895111e221f4473812300863a840588e9f2c5e38b438c8caf00b65924a18415d85ae4e72056c0ad00fa3b220a6d563007502c601d85390086)) (q (ReplayFast.packedGroup 6 0x1af4335801d017e0bc432d83670f6a103203ac4cf00e9080e7f78fed09823fc203ac0750e2e0d7437782db0d421a9c34b936d087a61dc11996152e2e02dc95182ef0026080a377c35d0e2e01d404c86a10d4e4db4c3b92a32c2a5c5a1aec71700ea0d74379830d0d421a9cc3b96150d4b558c8ed4075899e1c9c1ae90a705f63eac17e90e50e3a1bcc37786a70d52034c3e993eb2a6a4db421e843f30ee08cc11b880f096a12cc45990dd21c6175c86b90db2c560f2c3528f27022600e40d190e109024364260807506722ba2352c0d1090e121484d90e10d4a4362393c2f706ba1bccab1915a86bb133c38b86a70e2e0acc18782f906120d747d28311216e1bbc9f5953526da10f421f9877046608dc4078813107212d425987d3215e22cc85a85d7215a58ac1e587271e42068c0cd81132166406424094a3122a150c85590b109821ce62dc8b068e4f121406884872156425c85986a58b1624e21aec4cf0e2e1c9c35287170e4e0d7435e82f129b202fc0698733804e1a4433587110e53065432d472786ba1af4c3b899686bb0d7438ec4cf0e2d0d762678b65016e0bbcb44864726da10f495194d30466004c16d820384060d74158471791022b02377c6ef06120be4188830f214a434ca6e8fa88e075e5c6a746fb826e00ba379c6ef05820aec163909b01a23c9a377d0c305ee0c34185914b234253747ef45cf8b3a173a375c2e301c61fa496d46d78fc208b22e8c59d0ba1064609d81908c771f3c3e692548c6f199cb8346358e16043cad6987d09c918ce3eb857c8457035c017407d845601f230fc6f313f5187686782b52259173e36184ac892b173c24a461ba48a464c8b891e3117248d230cc16f073518462ce85d682af055c05845e989f612b2250c4a10ba516f608f96fd028a22222b2c1e3005d1466161894a8a2f066c16394328a2700cc9774505846e5112279c15b02d61492194c35d083a0ca2278d39f0d7a12ea1edc4f307b513be0eb882908361784a67941b27dd13a6293859089bf01ac03380ac8993010c22e88e70246093c1d183af0ea2460a263c04b15fd131626284c7211614cc83444c78a36147483844c5a5ea424a246c7b108421fe2245c749123d1196341824f0e22218432d876f01610ece1da83b306ae0f5605f80ac853f0f5414f44638cd6201cc1544619b7a08fc10d892a889f113c23081a3033a4072230cf25033e3c2a227d4af1e65008e01189a08883008c4c244338046522a1ffc023134d0fde011893487e7008c4d643ed80461ea21f5c0231ae5040e011810287b3008c6bd43d7804636421d3c0231b3d0d6601187de86af008c6a342e580464a7a0dac02303690a4601187b2843b008c10e428f8046619a13fc0232ef9099e0118b3084cb008c39342478046616a122c02324d9090e0119824847f008cc39423980464b0a116c0232dd9086e01187288403008ca7541fd804621fa0f9c02329e5076601188368333008ca464195804651b20aec023259d0556011938482a7008c4c8414d80464cba0a4c023100904d601192be8237008c97d40eb804604d2058c023104502b6011824680fb1d9c3d04075898201646bf84e280b7008c13787db0fca1b7c9c2865a80770ffc1ae969a8047008c1ab8075007602b402d80b1018e00fc242811b02921b2c2748d851b9e598403e86cf01d64cf46e9889311ce58ec06888b5155e36fa0a4c11b029205341f98de6829b01f408d807500b602c4242803b015a00fc0118357095e13a40758dcf1bbe282c6e984590abe02ac26088e7108623cc2338635092505260a4811b816200ec01f86690a2e116a058c05b007602c408d8d4d2c4201f46ba411b80b602b401d80750402121408d8da11b3a13040a4956303b2571a0a4c05b00ea5b946c2411b80ea05240de811b09d203aa08dc075029206f40dd802306ae186c30c8511042a12d430787bf2cc200ec08d85152ac60b04726411b8076011408d414980460d5c30d86190a22085425a860f0f7e00ec03e84e901d601140a4811b9dd65aec08d92b28293186430e96cf0e9a235208dc30d1dd503ae02d803b141614546ef40b1816201d4242802306ae080408d80eb2cc200ec02280471042512ca8788e70246052474f82b51bee09bc031824f01a20e8c3a8814d1c59052608d803b008a543c47381231086008c1ab820101d6598403a81491d6a054c6fc897d090e3ae20a9c02306ae59841008eb500ea011c410826f00c6093c06883a30ea238bc0a6c13704fd052608d803b008a543c47388432ba2008c1ab80ad2cda052425a830d1c0d0526056803b02360114a8784c111d2243c10080eb00ea208412280d1065e01d40118357042a011c056803b2546041460b84e281d700ec334805b015a01d46d0848501d6367208dc05b007601d408d86610cca05246c2815d1b69052603a814905ae4e74b35414980460d5c25a8de6823701d42428201008e016c056803b1042046c12780d1074605246e78dd31b0a282c22b84c111ce048c47987512b1237046df8137016e242a0a4c07505a24c6208dc075090a052408d84e91b9d05262748dba8237080403a96e5015a00ec6e9845725ce59b2058c05b007601d401183570486207c6a696611ae202c46a88389090a356c1ca837d1aca36041df8d570cca093c6a983a5123a001c2af87792cf6) (q (ReplayFast.packedGroup 6 0x15742af88f91f6a59b409c8fb112260fb44384309820e09ac1878fa32e2e19ac13b86bd0dd201d418f8843115259b48928fb105660c22236c671123e1dec374426b820e3eac86e810f04d6426c03a831f08da3c9c15e875121ad11b608397170cd609dc35e807504d61e0437490dd213652fc7d5831f004e121424390d921ae438402e867909921db4892951b116223e4477846d0cae260c2c394e28f0319ac01386f9254e1c443d9986489930d0c15981071f56043cb8b866b00ea09aca5f82770d7a1ba4585874506134dbc257878084d7041c1848f270f06041c86e8fab0066042cb8b82770d7a19ac01386830cb601d486c94e100b209ac03f885510be210c478846d0c5e5be486b446da1b211b4235855d07da1d12135c10721b201642258fab0066042cb8b82770d7a19ac01386830cb601d419282b306860b1c86186d90992086c132828f2176437c1f6826b025e436c3a280ab09c624444244783820e43747d583091e4e00cc085971704ee01d419283230902435c8708783097e22cc27084af21c5138629384e130ba11623c1c1072e2e09dc35e866b004e1a0c32d8075064a4f3c3c186a589021c4435382650ced1326335879d0e224eaa184c2d1090a093c083971704ee1af433580270d06196c03a8325090e041c7d590dd021e01d4a7090d904ee5c5c87094cb07da1d14563834306110fb6061984726de12bc0f5c1eb26061eea184cb0b160a157c01190de820f01d4184830d020e1a941f69133056a1322381c89b081913268ed9133020a0c7c33487032ae63dd21f6c0750d4a0c3418482f7020e45941858ff723b60fb4a898f7523ce19a408284c9097e6202264c10509925d248ee44c9816e12048fa806f020a009c06e9433005e068c0ce91a120be0b3c09c867687db19a419280f5016e011c0318117121607f40f9905f23de0fb429182c109924682352c30d06120bdc083916506163fdc03a86a523ce476c89982b5063e19a43818f7500ae1ea608997328e07121476f91dc8d4b009c05b8323064a0944a8986a484a3011c168806329a6094405143ed8a46512a128c25107d9080e05b815d041a01ac0fe410780ea009c08386bd0e061be41018b730cd61c443d492a70f6708f40ca868f0cb51ea6388866b016e2dcc37c86bd004e1a0c23288610cb604d40ca876f1546077c07180130d4e0aba3ccc25112350dae19180b716e61af4013804700c600bc0f1840d06d604ec32d83eb053a045c07183a70145080e03a870304061bc6953823728d1080e03a8703020e0c2418586f90406558c7f5420386160c24388866b0d7a009c341865b04ca3fcc10d8fd5025e091c7fc8ff10e0e0d041618f01049e119424283a326de080c37896bc8e83009c3a0479381a61e5c952474199a60cc437380d310e21d0495241498ece05221f8c72710660fc40698ca88f071ba44e2865b106624da381c1070d7a01d4013870316e619ac37484b50f621e0c3c086a90d2e034c32d877b10661fe23c1c6bd0cd61ba43d88075004e0c8c192868300221d943bd82cf06ca0e623c0c727106632a43c9848c8ef71f941234765a7220534c3b4727887a61dc11b8cd28e070c2c1848ff11fd6041c35e866b0dd20c2c1848075063e19a4ae388e711e222a442f87271e020b0c08997330106016402b8fed1f7e120434089c5064a1c0c0d18fdf059e05349c8472786160c242428fed0dde61847df46ef8d06093c168939107be61da083c2f70612041c03a86ef0df21a9ca0293f725ae5ba411e823700ce456c38b89d31e951c5e01394d307fe056460c46ef86120bdc8ad8aad05ee0c2408384b322be19a4ae388e710861c5c7a582c302261bbcb9994330d06015402c915d0902458c0d1914b059e57ac9c88dbd25151c5e17b8309090a4574b369121049e0b44341864b27211a16c16868506bb1d2c952407586ba51dc1ae872700ea097c221879d0eca5c5c38b82f9062242dcb4483e30e6d1c5e39387652e2e01d41ae825f08861e7438b8f2721ca0bf485396890e6e0acc167909b00ae3c9c0828b3321ad1d9603a835d04be110c3ce934107c621423a8c05700721ca603f885510be22a447882950c5e25a21aec7290d4620f406987130e521a8c069883d0d1e1a9c38b8727004e0d7413b86e5136212d42598733043609941238751155a0be479090b52172044c3e6878515a11d4685390e321b642ec86f90e70a663bc445d95ce86bb51a411986bd06ba1c7460f47178e4e01d416c875105f20c4438b825f268251dc221879d0e6e2144beb475180ea0b64393871704be4d04a3b84430f3a214439b971721ca5a2493e471780ea0b6439393970e2e51a4b8b8277046e0fcca6c4745a1b6130486c427784ee0be41878fa48e7707040d982668e67435c17c90a88e5301d41f18ac08e4f01d41f187268ddf0bdc1848aad1e96044c377472780ea1c9c39494dd304e5a24323863f0d8a05344af86aa8e5301d4393830d05ee0c248b28aad0e52097ca3b9341088660c43ce93908e530bdc18493470e2e3d2c161811315951c9e185830d0612041c7fb94d90d7a19ac05f82f10e3a58541f1934115811c7633580270d1e20f438787288e2f011c560946928d6096c99646f384be047a377c2f706123d2c890803700ae01fc42f88f12b8e456a1b3c70f0e650d76341802729b2) (ReplayFast.packedGroup 6 0x416c29a89c68613086c1dc826b87b2196a128c34506722ad457a8a7715d9080e1a28339156a106c57a42019fbe0c4c8d041999fbe0bec8a5415981ae0a7a097c01f1215041e3308d9712d101d611e8237043d017e03a805f0de2017c03a860b025e017c03a86f92dd2056401386830e2226c410d8247020e0e7c02694a3041a081c26f815f005d041e37c9405154606545b9405f80be06640ac810700ea0c7c10083111e4e435c84d8057057a5cf45994201a1ea3cdc85182bd0ea2044c887419980be05640838075063e066479390d7213643740efc113057a1d420ccc12f096a01d402f81990d96041c17c83250e8208f411b832703be087c100866b07e25852100cc5b1952106c4198c5283bf1d040cc9755004e241ca51419981ea1d0202fc07500be05649864161816e080ca51405f82b2017c083819906223cdc03a812f05f242dc19181612546080c8178035221e044c87a820103be0d0c0f59117090243f402c973300fe18bc42a885f108623c42358459098214d488284b12235080688784bf09ae538425884812236138488b41dfa546080c8178113004e2c2c10090fd098244149b784b103be387412a80ac840301bc24093cf03ba445c3cc819d155506660b0805f025e041c87282fd214e4a8c08381591e4e01d4097805f21ca0bf485383230406407c05b90dd0226435c330851721860b3c36c8255250a080441c873705e9058602f8159025e041c03a8013009a03840b082f90622443c85b8f37205e43d4089868303320d0c0f59117090243f402c97330cca0944a70865d223e0fb4391939e84a3443c26b910509822b1c55b82cf083661dc58641eb833a2394991808283332af420d841516462c04c3b89e51d09058679390dd21ae407c87281130cc225a428b88e72186048c34182cf13ca0abc98390bb07465c44873405f825e01d402f96e902c20c8c0f580e3040606620f5c12f009a05840ccc6bd00ea0c8c097805f004e19ac34184632c2a11b43b282cf07410586097807500be5ba40ac8107155a0cbc39984b3047a08dc0cc80e30a4a12d410f81610272174c12882f9215a3c8485a81eb2161094679390db21c6437c0f5c1130a3616e4587419980ea04bc02f832f046e4fd4083873302b201340cc82f91e42044c026901901c212d485a81f90a6a2ae49ed8aba833312cc79390a7203e066425a90e28333436c29a872d11ce23b447989312b123bc43a290df279e15742b690e1033a13a202fc02700be034c35b868482b304bc0838075063e009c023819905f20c440f586f92dd2242c00f825125ae4f1495392a3047a08dc135910f2146121435390fd01460c240ac91050962087a135c6dd0f01094637c96e9008e242c013825101ea501408b809d115607cc24294e107da09ac887871321fa441424388110982445c5a9899c84d71be4b7480471216009c1f58803049d094637c96e9004e09ac85b832304a109ae37c836883d704bc0238075004e09acbaa8465025e01d41359755297e066418882f9020e0c7c192835d221e428c1b582b3090a1a8434b90fd2a360c242ae91050d8e4dbc25684b103d64e7a184c4c106110dae09780752eaa534c9b6951704aa08f41f283fe86bb01d4097826b2eaa011ca6984b50e8208dc6d88524864b009c85b832d00be034c35b8701064909ae03a94ef04d50c961ae982c84d704bc03a802704d602dc191832504a109ae0cc831105f2041c13590b6833304bc023810700ea009c86e836b21ca0bf485380b703321be438986a71216121424388111076049400f90d729c243845a9866107e64f14a6980a303de064c0ac841687e7121c8708485016e011c37c890b004e0c8c12782511006045c04e94b7133a58e43a24199825e041c1b590e505fa429c05b804700ea009c1f9819908cb03d408b80892f7a0cc401781e310321c0a0ccc10707e604bc1b590e505fa429c05b94d3090e435c870866103320b649b64199825e534c0f78047020e01d49b6951704aa08f429283ff033204940c98417a03e14bc0a743f3825e041c1b590e505fa429c05b90dd0e16011c03a802700c60c8c192802f090a121c127825129c2436487094cb1006045ca5b81f32c72437c3a28cce87db02dc363936f129212b21b5c10721ba04bc03a831f004e19ac24290d90966436c3a28309213609ac37c83691ab250142328b7286d35ba41688063004e094411e82370e2d0c26b3688fb11ee214c488912506820d0c271426b8cd604bc0238075004e1a0c2318063049e0b441b5826b01ea3564a0380110dd2035c3c9836884ef08dc6d8426b80c6028ca9a93d507ba60c4157412f825e4d1403a412f820e09ac1878fad020e09ac1878fb32e2e19ac13b86bd00ea009c1848efb022600e41f686f90e221a3c32d8715048e099410d8fbb1f6a3e9c3328521025e4aec47388ed0246254464184170e790fb601c810704d60c3c03a831f07da3e8c02b82bd0e510fb608397170cd609dc35e86e900ea0c9434184630eca0b3cc3b4309820e5c5c335826b061e09dc35e8075004e12142438faf29c20c2437c87110d4e1a3c3c084650cb64e24191806305ea086c3b7801507e64f1c0514309820e09ac1878fb71f665c5c33582770d7a01d437486ef0eda0c2447388e51f2201241f684c986865eb21f6cfa3063e009c892951b1162)))) (q (q (ReplayFast.packedGroup 6 0x222436584b3096a60c43a0865709ce077c46a835d0b76211419c84ee83bf161413a805f0826239417e81df130e55241e5897312da1c5c49488bd2a2a0c741908bb30b322ec2192c01b00be19bc20e955f05960ddc1708429009e2d0cba5880f27d65dcc12f97012a32034c2098aa316a20484b6a8889024a051434b84e70a06196c36484b1093e0c9446a835d0b765e1c42283390e1613be64984ef193d21165bf8c9b19fa075c43c435d86ba0ce45bf83cb19610c9647282fd03be0f2cbc383250e162f420efcbaf06722f0200dc05f0cde1074aaf82cb06ee0b84214804f07222d0c9f5977304be5c04a8c8aa316a204840798889028a1a5c00d84b3096a156c32b81df10ea0ce46438b590b1a32720efc8cd03be211443f88d59a060ce464e487f86ba0ce45ae950119f9211646582fc83bf3d9c8968c8f03be469a17ecbbb0672340a00dd51904be5c045a1804f00be107421482cb06ee0b845a88aa3024222240a286972abe4fac17e801b10ea0ce443f884516b121fe43a833906ba327243ad79109ee2e421aec87516b1006e12f812111124facbb9801b260a122200dc4f70a02183c46a95010036339217ec25f2e02017c20e842905960ddc170955f27d621fc472884506ba067c0d182fd1e1d23965bf8339165121fe9f5951910fe232c5e948d5a2f20bf492f48cd96b658ac92648cb965a0f2c5df48bb8d0609121e7c16b079d22c612382650aad05460cd8150861b180c05b94d705c9080e227830d06ba080a455c8370416066c2dc48a7903a204c3d045878162046e08d8586913f1ed42084893902e224a44dd4d907d603c405646c587b21ba2178c6c505e1224e364868490ff454c17e91c890f332fc6828cb117a2336c3d381790496270a43ac3cb18f11eee06b8b528e131eec17b830b1f95082e105915705ee434a105c30d0e11040e105810290e7011c10583fe90c3532c6b143d1909230846118c0517e62fec5ca8c0d104e10c40ea87a702f21d8412583d090b7032419c833514051f3e60d833917e110163e782f706163f22178c40505e1215e24e88b290a716642ad484daf4a0d1419c8aee9097004c10584de90935dbc59c4845a6c20bf41014837964a0c34bc54823afd20d0432e42fb9df60bec79046e18df20c7c06486db105e1b843f088218d0a02c2200c81708020efa40fc32d065e019c3fb481bb0623344c3447e580ce0aba264c4c90fc92016402834106862aaa097c01d025d20561a083432f19201e18f80c901620cc43428689055d201654d834516711fde0aa82ae8fcb2b2c1a28c1a8fbf02c40aa8685055d1f4e86590c7098243223e7d7a121511eee7d782fb21551ee629a84c48f67131429c93a48f3b043c0898efb05ee3bf2128c3e904a11e6635c85878f6a196a097c013025d00ee01d85868a0713f428185b68f2709942ac47838f72196a1aec35d1e36067c7c547819f3a3be40cf8f068ee716745a044f18c9e13c23b6c5c32c711d960f9937a8ebb3e7477f474196a20512399d4e12c711ca66af84ba8433086469747178e2e1c9e39385350a6e46b2393d1a90a72473a38bd29b209a1c0e29990588e0360141dc46f18a7214dc90e46ef8a5e14c429592228d0b1dcc3b7865a88070c7c06482eb08061fa4056465dab0e2aa232ccf3505ee3d4232bc59d0ca707942eb45d396fe0d1455445b9a086249a2c3c2f50c9e0db22afc6c30161145e176865a89e71d74bc144e999e2487a189cf9f1f220c4c81744e1983e0cb2232c6bd0cb51056a7187c287e723347db82fb21650fc686582f722a10fae20180bf2cc90c3e18f80c90fd61b7c37382f984ca196a128c237048213cc0e342018dfa21c493782f4833306c40dc80ac80bf066402f820104a24c8400a82f91fa20bcc17786c5061e2204a3483712d410c3e9cb8a090e6d0be602f819904a24c8402880152dca08041f894d907d622041c582f907e6105415e8057061e3fe47f58f971fe21994232430f85f6042c8b38c1322b50be617c830f1f7a3f4c77e8fcd1f923e4c332805708cb14e432943eba72e133c9a0831187ce2142128c20103320fc402f82511fa20da41f3831101a620f46544369887a10fc11b946686234c8400a837107ce034c39b833119520bd411e83ea84a31c9c1b883e701a60cc41968ca9047a0fac60f420183324c6402f4199833208049b64203a0b63dac0ce91c884030b5402f41998d4e1aa402f82d5099e0fc4069843d046e0cc43e99877046a10fc40883c1101e20941248a81268e0a14128820109c20662100d3471502017cb7282d50d4e133cc3b843d049210fc412880f07e21aa40698237066208d440883c10fa60a14128820307720804232851706d20c42128c0e325460944a7d84e18a2e0cdc1a28c9a84a3031c10186cb096a52e4274825109c1145e58d8339153e0f2c57344e984062c6c19c82510da22bd2270c33719462ee44c08c948407080c27083371946106c5dc44e1957a106c591446d86ba4722235d03f03364532232cf7506263c0222cc04f25b1105e05a80e2882b448417d8fbe87e73d2c17d8f0087e3017c33782cb277e0f4c325888127550fae407840c877319ccb0a436b8d1219621b4c31302163dd2188c1131fe108061008311061e3f9a0a4c1490dd106660cc82f9061e3f121aec1a30336423a192d1ab239a) (q (ReplayFast.packedGroup 6 0x17c0e3820289e7011c993879284071a9c01d870f0e2200041018023048e22c40f684c995920d0419a8aea84071a3c01d800105c626c20e3c4b505c65a7c1098393122a154c01189b0836b0fac35e86030882196c40389372639026e9b082f7089d00ee000805f0076026c26482031582582439b81c719da1e0c3f084870b6212042d693b11e125384589811315960b1c15e949b097612f40da81bf2c720e1c2e18323206d071e101803b01360004b04873701a6096c560805f2dd25a7c1ee848707ca1bac0e38b7706610f76b74969f04b613cc1ee87eb0392011c127979906591fae12086d906611e163c297cc8f0702fcbae474f890a532c12746eb890e1412279c6eb008e0732264c09b0076000402f83830cde5b94990838f0a0a00545478ac12c1210749d5944c8137026c1f384c886af0d5c00a801d004a264c48944c98076080c9f584c8862720e41c19321088a10740e98015046e4efca26409b813600ec000805f0f061f8410184f30fd620142d28b13070a0e1c18985390e9d201601d820309911fae04d8783000200ec3f084871e12080c9d8811316424faca4d881515951f8601d82032656132600084c88f9f0bd4c3286830e55080e30582028f07034c101803b00be19bc990841d002a182c39b93ab1d7516e60008822861b09049fb4203807600049cb86a30f0505a60008aca813716e41f381690b7200ec98c800100be20e422282370422201404d969f0f26080c455830d083a5bc204dc03b0002017c2dc8169107211141088805046e007405b9755013649a43c7c3791b79080e01d800100be16e40b48839088a084440293192d3e1e4c1014211846e20e417186990d1a1be49fb92a708c20844009899282d316e401d800102d116e601d800100be034c3c185b9086e1e3c196884b0f770f4c4c945b980be000406987832dd25a7c01d85b9090e4c643c7832f115608dcb8088048f1f00ec3c1805f0c161cdcba94783800200ec06987828b73034c01d93190002017c3c7843710e61eecb74969f0f9e20143f0883722f606742dc47e18e6e5d4c02f47cf80be034c3c784390e251eee02f878f0872034c01d80010e264e5a3c7c0d300764c64000805f0f1e5ba4b4f87930406182c4024793928a21ca3c7c03b00021e0e4af939680771aa401d4763829a180c1964459adca0e3c0e6403bad7e00ea20fc48705b508662f5963880770f8c22c803b19da1d8c02f403b8432028410c943f1066096c02f800101a6161cb74969f101a116416d81cd0a0a071c341829b065e05fc35096e92d3e107401d421981a6161c000805f0f060b446978219065a107ca3e47838b0e116416d829b0d06017c00080d32dd25a7c40686a70852107421580e3002e1a843c1803b1156174a01dd6e906465b149b7803b0c9e12dcad9839c8f07116402f800101a6161cb74969f0d4e080c2e9445980be00042c382cb08b2034c1968763883a5c7a2e9c0010ba5116621484588b0f5afc2c3473f84b64bf49ab88ba8e1b0004426458780021a9c42643438a7257a2178c2470f25006e45d82da8003017c00d80010b0e0bc4105866b04be612c41c878f07b21ba43f0822d2e9a0532105c8510fd6082a178c001268a000438696e519da0d0c2c3805f05e2097cc258839045a0534360974c8687161c000801b0e6e1cfc12c809d023203d41a1473f8b0e006c39b80d300021c34b728485090e33b4940873f01ea0cc4b61868310c24e2239fc0012fc21bca386c0010239161e2c380012689161e35180012fde006c00084e7023a121433594c51542121c049953d0b0e0fcc379870d066a03245ac8c9d11122edc2c686d7190d1c364ff88892fd2268c36bc4f70af9161e0008aa100be097c44d434384b2000402f81192fc233b41c1838f0a09082e1a18850800300041f2820a89df0b0c15e90a0800353bc00043d18cd61b121a1c6d727210ce604494368003006c277825f04160f9c069876300be10ac428841d2abe10a41e9843926322fd4000873f0f9e0d0c19a8c9a8003034c0638587016208b435586410eee00041a183352e5e326a000c00100be104c42483d106721c2c3868bef17122fdc1258a768b0f4d449a786aa88232d645db8c9c87631e642c383b108211d0615e903689df139c105805f070a0dbc1c3870f0e2219ac00d80dd096a187c4bc868f09de121c2ad8741066a032432d802303da321a3a0c9ff0cb6008c0f68c1089df1a3c12f801b16a22a8c09084ef0a07196c4448023028913be064833513fd139eba7895e8417006c105809d04be222c42d83efa7ba03cc07883cf0a09082ea77984b0036222cbb988510e6e5a2498c974b1022216c9f5820b008e1214243917b0f76358a105d84b0036222cbb9885126321cdcb44820b27d620dc16387ce87970fb425b409ba63216e410588ab033e121c8bd401ba85e017c00d838501350d764138d048137006c02f94ef06f20e3c12f974b1022027c5518b4305b622ec44883be803750bc00d809b07de2d0c06e80d7116d0c963328669276a447a00dc3e300350c7620887b50f050bf62ab81ed05bd077e3779092803750f404f801b05b62d0cba5881104be2a8c06e80d7053e22ea00dcb432e9620949f5977304be5c04063951900be104c1c8866f0596013c1bb841d08520b8400d8aa316a2048419296d501e6) (ReplayFast.packedGroup 6 0x1b5e865954b23451ab6132857e8d4b433caa591a6827f04fc05643fb86ca102a1ebc7d70afd0ece9d287b327761312038c7d70ada01c21b5c1f307ad036e06d888a86af0d441fd4301a34e300486740db81b6097c19c82cf04be51dc06d826f28460daca0286f901ea0ecc1ab40db951e0f4c9e286a701b600045eb86a3060119fe53b8c6a8cab42f48849101215e22e486e430181b60004180865517b90c0600080db165e2f640bc843517d21d844bb94ed2f9e2f6c5f58b870f4e209c12581d5060119663168f25057a426206dca8f01b518b615a82c305823cea281c4df05590f0e34d865a86bf2a8408f83c301e209cc1af802e81b7140c41e981881ab035406d802e89df13bc7a182b51e69161e8bb861c8a071a8c06985032a8254f451184871211140ea3b842b00021a8c41e974b28ee0dbc1c280d304be1a3c34d8587023a2a8c5a881210c3e037450885028b0f0004351883d29de1a6c34784850c3e161c6378b49187e31c43168c328b0f00042c397812fe26002316c8272fa10eae00083aa8c071ec4b3245df9ece0b0c86745dd8f5e02c20afc15f02e200ba2e9c16b02b600ba2e5c66130161b4a2dcc1550555161e00085852a7a089a264c5dd18d51166662860e889b11342ef871a889b33ac67285e10bbe2f1a0c4c1890dad055e3b3815680db01b40c2847e884f452c86183032341108607581f30aad1056c2f96f8880b18f4324875a87e712b42e584bc87e314b4a2543dd9b2e4cf21e7d17505fe479a117c4c109c608bcac443b1a15e0c1486e4341a13e43ec19a9102866f11e401743358d6a02bc26095a92cd90c3e8ab82ff23410bde865830322a10a2e3f4802f01d6072a135c65b0d0a086c0c5421d9dfe3c9418c8f6a838f0c547f34103862e0c647ef405f8cfe1dda01dc259079e4eda018c3bf05f6204440e928c8003017c01d81030062082c1f3833700620004081805f0076082c5608839088a08dc197842b19a100c6081803b0002017c01885870d52026e1689743297e19ac17180d3065a138434b96150f320bac21387f3061e34bc2944031820600ec3358031013650fc40988332c2a094419741b384ce5a7a04dc03128aa09aa018c103007619ac02f86a901a6161c01882cf065a138421096148063161c40686a901a61a5c10e82b30206000402f82db27d60a2c19b93f5065e08dc2228825106600c4bd38429083a026c1c997b1082a051c01d866b02061ba435d877d0f8612e43ce85db0ba600ec3658001130e232c57e8af7049613fa04dc09b2f4e00ec33581030dd21aec24087c30e12101425c8bbd0366152cae041b3880a0e74bd895710cca06ccbdc80592d2d026e08181c70ba500c601d866b0206034c19b832f046e111441986e90d7608f400082e3096a184402f800101a60cbc07c969f020600ec11b8445106619ac25a86e90c9e4fd49f58429083a038c00b803106da0e7401d81032b82144433586e90d761ab4000809b090215042e9833507e20d0417b944b22990d0679290d1219a1f4c86481130e710cd61a0819b066a0bdc5e5846a866b408c812901b2052408419a901886830d0417b8bcb1e990d067968f211e463cac7988f29066b1134057826912b1026e19a809b2c56434417b9154866b0d0419a962b0cb20f741d8902c87bb0bdc5e5916c87634434879811303d50cd622782f706690d0608185d32082113c0cd82f71e9d0cde081803b0cd6017c2159614866b067c0d18f0e84ff2454b4f421d80be0e0c165821d0d52034c19693eb04d7040c386421d80761c04081ca8f04d65b9410e81030d4e121c99583f30d4616e43a792d704fd09ae547821d0d4e0cd413593f725ae03f43dd426b8d4e0cd410e810300be0e0c3e1879d066e1a8c0008acf085609ac1c385a52f62132439a878484d71a9c19a821d0206017c1c187c30f3a09aa19bc68f0d46017c21b8383043a040c01d870f0e2219ac00082e30c5a0fcc2dc826b27ea4fdc96b87eb01fa0dac1ec85810d4a196a19ac03b0e22111411b86a7043a4fdc9f5827f84d60cdcafe426b80022bbc19a8aca843b00ec02f826b043a0fac21b827f01760c2e20e966484d7087401d86bd0e1e1c44335800105c65c0411a8237254e1a0c32d821b04d60bee34283be84d7087402f803b0d7a1a9c20e87ce843b00ec02f841d28b5084634293c68407090411b8505090e072a0e4c3e90739071e227830b036b1e043ae41b3880a3c5ca2582fa835f0e0c22c416992de12e2081c03b0e1e000402f810302d25ba4b4f84b30d4e06bc54784810d4e12d4a90871103661c3c33582e30392071c9fb92d72e0208f412080fd0c22264c1b586e1076204d41ec81b50f7906ce33f86830365072635e86030cb624dc17885b6836706cc10e4169800200ec35384b52a4205a41a0833515dd05a63c38168838f12d41718235136206d60da828f0b6d06d601182470ab1040e01d870f00020b8c02f84b30d4e040cb7484d7036a12243c986dd07b906d6347870f0e2219ac0e382372e0206d496b928b0d4a0ed413541c78d1e1c3c33580110d4a4a9a0d9c60325ad06be108970126121d8c42589928207017c000803b09661c3c388868f038e096c222810303925a7c0d7826682071214023808d0366134c08141c984b60724a9c8241030222cc23f8488838f1a3c01d870f0002))) (q (ReplayFast.packedGroup 6 0x1cc28f808901ae037c01780eb03e607b43198001168e31946318ba317be317c1e697de868308f408a83fe81eb016c28f8115011203d428880310c9a146c39b9319090a121c02380d7300e00bc07581f30842155433684b1096a1ed4b44800110121c6cae883408a3f016c0188047012503d602d80310c9a121c023806327560344051866d01ea108411544c5903a224a1e3d759078e310a09fc04327c104ee09d813e87670ecc26285370a3d0d2646083488ce3155c2ad81f30bde143a323c67107b21f6c374462380025ca224ad7272f590dae24a836a8c3b1afc361814d0e6d13c6278910a8bbb20cc2ee45e98e0a091a2afc6bf0abd173e98388330fb608b2284c5c30a110d4e26a835309a516f686591a3237e5cdc8294587847e1fda278cc01241d12b6171939707561384a1c814887bf1dac41c83df1b7a12b43d08725130512b63b583d884a701141294461905a1fe222cd5d304a609ea21ccda729c10e7e9fa936f0ffd0dd6323863f09e1016e243805a86bf16dc9638b5729ed024e3c087990125050e198939681270eac485939680b70eac018814300024fac02d83752e96024c044984b29de097c408864d0bd203441af93210c3a161c5f4975910910dd6b7282e30062050c242800127d6016c9cb94e1073e2c842f483750fd61ee43de83cd15390e7e349869d1072543411b8331065e1184127437580024fac01885e9109e4eac30e42e7883a4dba129c03d00823e620a1c3e7090a000421c802700b600c40a18049071a0dcc1c483d3268e12f425d8487049e146c2f4845930c64e5c4b78105102a1c6c17381632afa445c87d9119213e444c859870b064219e402e85cf0a4230ea0a1c3ab090a10e4013805b00620f4c9a381432782012c1b8828908b218fc9cb93412dfa2a8412f86f30c46094c3d985bc828710e41e9839f06ea121c9a383ab090a0004013805b00621cdc256809329de1bcc311881501e2050c38481ed182230b419e8c62895b12ec25e9347000200c42568b5703da31822f4c031090a1cdc0009781101212b40498814895b12143c0939729c21c221cfc05b073e0eac24280310e6e146c25d85e90f024e5ca7087af0ae612b22f4c02701264d04550825f0de6205431195bf0b7a03c42f4481591121bca403c81d10321cc437f47b381e212f4384872888b353bc3c087990a4a1ecca264439900e0e141b7838300b600c49cb83d30872107421b83ab2a9e024c242800100622a8437986230522121c0788aa12a3a193439b85bd111220246a584589013089c0c49780900f53bc403476d89761db425e48078f0200c41e9841d07561ebe39b824f1d75146e324898888c708f419741538a36496202dc15307ce612c01883e70756016c41c824f08c608fa320c6410dd1016e1d58031272e016c19642e7a41e45c480382e72281054e0a994ed0f5d201690e957d2229200e5ef8beb165e2fa45ec8aa7170d1fae8858bbd241d1f8626e8cb282a7054c71c87ae80b75e543c0830b29b259941b4832900b51f4e25384b88c07180c19e834715e9180e591833b1945054e0a986028f9f483cabe910a8f7b306c4a78c0a82a71e041e9803129b20eac4288781061620cc0a98ca88f730004bbb8c6c8f6f1bfc26c47b590e20cc23d9d70b1215180e1e98031272e0eac40d832f085620cca3c415390661e0430181528f5f00c442847a387560cba3cec24b0296178c27f463da6a2055202dc03127524e241d0863d0c8e192402d86e88f33005c9c645cb8d62172a39fc0012af91b9e068873e80b71b9c02d479380021e8a008c75d00211bc629886f08f0f198c4dc472d8a6a1cb20e9c3d303a51e16aa3891289431d74404434980020d221a7c001069d0d36000834c869700041a543fb8f6a0fea1aec82b06b90f6e3db83da83d307a4250448d906612323c1c7771361194600086508eef036c171475dae560b8a3a7c099011e027c171802e8e1b1a2405845b3807216ca2e7c0012bc905060a094c884871adc12144f3b052221a097c5412ae900c606d87810eee00c406d84850d1e1a8c24384e70e1e1c44bca878105c626c4372861f2656008c27984b9025e0bcc068845900021d7222cc0010e9e55f41a0412f890e04bc05180491162116427083d3049d1166943845889e71c3406d82e30d1e139c4d8870f0e2219ac243824700464cac3c084af308e173c2a996e3271e13ca386c0db05c61a3c27389b10e1e1c442438485048e008c995948109a6028c25780490aa613ce0f683f980023182018c0db0d1e139c38787112f2a1e04171803109e6534c1fc89b08063036c242868f0d46121c273870f0cd61c44bca878105c64cac2228233046a08dc9a489b10c3e008c147821b0062093c95382f30f061c3400082268e1b00043a7870d06811e0e25785cf0a510fe612383a1041a081c1ff42a5a58e0a941fc4781802a4c9a3bbd4d309e651aa3aec2272fe25e020efc52703bd1bbe3ae86ef19e51d8e02196348ebb4874910853720d51d3e8b59207227247ec19a920e868342cc1a0910a8e371c6c90f4739907a4d520efc52d03bd1c6e8789139241e256c8b5470d8b0e300230ec61d06010fce1f984ba8e1312ec25685ef09791c061df982910050bee17d826f0775147e28f87b924351bae7b182c3219519de24086768dc31c3c388868304d5) (q (ReplayFast.packedGroup 6 0x183442841dbb062146c0084091993205cc2cc8255096a087c2ac81db03c2024428d450da72a146c419850c910b4754ab190dc83bb0774110487f8d7a265a266c4cd09b121e65cd9815175121d635d899683c309540f042f180022e6c19f8ba883c3087c0ed81e10a1d02460b2809110660bc2439d40d08e208dc4d44861a19655f48d141e78d7a079ca2d485b833e068c78a4857806a563c29c932325750c9e19397e0909f0a6494b418b8c921dbc0c5484d8a4a21c419746598dae19648df428d857e0a32425d3ab00c121267b68f5d0a423d92422c88f039d20de98e93cf066520b607d86ff11650cae250832b047a227a178c2f10a1d208e07d84d8902b24545c983d68cbb00bc07d88568823104432e833f1721083e107910a901308dc950409f813e1ffe04e8030835325cc4b58885119e06a4b86975e8fef1284a1a85dc8fd71514aba410f8226043c78144478656111c19646558f7a313c32a47bd857a0ad479747b9858630023d9cbb50ab51d067c0810b200517c63a08f1689fb128427e85dd8a4a0caa24ec47508e2127435f85b6812317742f880908f5f00e40218f0a8eff002c2d94209841204c23b5c10b1f751d9619684a10656207440c8525026e3d123b1c525065d1d5e5548b6b09ba2dfa07dc0fb12b91d0e03384d8841f552c907416590260592048c8110121082610782090159195679e957d1e3d147628e86552a961d0a31ec0c50fad147686e95d123a9054e31e82ac805b09949c04029805a00a40a985330a39054e014815324411c1681c850c805b381401692230a2a496a1fdc02707f6102443887048263004c0984753980246323a1d169230e480c45c920c8e5f00fc7d9471397a22aec26e8bc48a3b147490b46d38e261b4a393c01d2cc919668d18521236d021639c808487ab02ec1ea457b832a1d8a00bc0172e7d14de25e8537097511f60d88267294502169f58084854f2f645f58bdb17be2f8c1538be0878f152c2bd40858d46021207fc18d01fd0cd678c85391f190b867bd810b1ffd02163538085110200045f2806106ee0b841e3408589ce1a9c04284810e4e036c19a87a100022b7a19ad39d0966196419a8001157e300423e472789ce1c3c440841d183d11f68d181131eb903fe07f847c8e071c9c826870320b91c6e01f95b68e274b4422d47098436091c1cd46fd849a2aa2356c96b0efd1a762a6854b074118b601c80451e4918968d1956321950cd686390a52196426419a90c8884f46a4ab190d0838f071c38d84268c471a9c189460b90765e222efd1430cb62434356457b848e56fa2bcc3992b3a0e822b2c2c1058e3cba27ac74909ea4a0a29bc4990c1d13ce397839a895b1604c0d8b52892b0144bd9440f9ec606748294313a7d60c4a1efc5790ec90f26138804d016e1fa40ae4313810a0aa412d92fd039e11140c08813107a264c198942b272d0aa611b93e682934264863897d2199021618982a9010a14dc453900d029219acc258e39107260c411f874d09590c4e15480851c722142154c08501b60aa40008313273a13ca189c3c905530aa404280db309618ca154c3df05520c4c20743df85c60aa420780850cd600041ef8e39029260b43a68494881f0214000885125f25e045f286070eae0184313855a8553021400086a30d1e1c3c38882272f022f9415480610c4e22c43c142a98cd60aa43a1857a86274e5c189907e810b0214000840f26320474279d6db15bd103e04283c980022f94152c5df0aca0b1c2ef422b87561c4a042c08504561a7435194c50c4502161158085000226545f28061054a1222187c4d901fe508a152c7530d2601bc23f868b25164fd4a5e876b05d60f24102408584560a94bfb8084854b08ac34e869308f213cc13782a90c4a15ec96382a50dfa103c397859d061d13ce000849580c22f92207c75309e508ae305840f0c1619340008be52f02089c030857b09ee12241138479092a047406e822a8c17182c24440618cb218b4030460b80022f94bc0822708e2182c98c9321002a1c2441e861e8f434d8c652460b80021e84305868a8f434a5c1e3865889e71da469543c982ea13ca1e3c3c707922d320a4c537114e09c40a44799845a196a0a4c6bd02911d8ea31865a8e9b1a0c55243c9879a0f245b147438df2036c171871105f21be438886b90d7a0f643ba881e8e6f1074a77955e8b2b0ea42ca471b860a0c5c85245878072010c78845378cda1e2c3c8874d0d890c3e41c8586838f0c3c8694103820614dc0e390d28e0b08f419946f382760db2207c66f081d040e29b81030e8503ae07592a88b8f17bc2e3400d8ec623c400695a08d87014414446bf82ea276a320c113237118ce9c886810911137e26f94228c4b4a2c57d80848af74ae4945857b0afa1a2457d456585823cca154c62505521a2c155818d30d514de7ef90c30632468228fc6ff09a51036205840d05d615920efc1df0ddd146e327864088674844abe910c884334141ffcb1f09ba337a1a0c049041e08242194253974e075462541498cd61a4c0a441f3a48e45cc91b88b92329045e129828281eb483ca25910a8127255c66b408983ca176202dc0270426251a018c05b0062011c049950d00b600c402380890127045c04940898062146c07a80890cda1d6ca76851e8113016c018834101ea19342428487008e) (ReplayFast.packedGroup 6 0x131c06d88d3096a0b2c13bc4e10f0a0cc42118276898f19cc9ce851b2c2a0b2c25044718df260b2178d4ed096a0eac02796e9065e1d8c4698237085e36c2147c4c7062509865d38261164e4f9441f8ba684c32e9c265826115660bc4353828e84c3036c5d4826109962e6c19e883f08e11d5e354874380620c4a265c4cb29de2aca265d845175253d45d5972f174a20fc1318e8d08e3132c5c343fd8b3611c41fe880909b11cae2388813103a166c603471d8d520c4a37ec03b285e1bf2386c03b00620482382c03b0dfb00c408e45298a9a14a237dd7b7169119164548644869319e402e8348813b19e404e46eba34e433cab182b3062518ce95c857f0c665602166c2cd0375072e9bd9381027a072a360c2cb05ae0212292c03d24e50e9e191816084e309c43f482f505e614941d346438c86193606d80228c87008c16a97b3002a59941b886732c2a581cbca939d28391846ac08743056103ee11e80fa876b0ed415545b59022359a1a4d62306420d24456456784c250b2107cd87041d0f9601283632cc9096632198310c21050601d8b48813b0c8402e85668077027412c803b07ca05021f7c7bd18a105065a881ce81e354fc0a08e6c807702742da83e507de096406d812116a203c4079864d00750fbe12c83e916860fba192d7a90741074619281d08bc731c42f18ba68cbb60f49cc82448b0724342c146478cbe56ea0f3c1e72c2917c640b880f0c8d03ee120814501f5177e12586fc8b9f20f42e743038606456a2e7c023045513d601f8ef887af009427b83d689df2b8c000974518e51136238851e80470f8c01142a7866203f4153402387ce008a1d9c32d272d008e1d980230b9d0ece1f283b3004610de215816487672144011c3ab00450a9e20684e08047008c3478711048e1e0a011c6e500450a3e0008b9b06762e1a0ddc1bb0061008e01181ed87ca00c2073c0e701de2b62011c3e50e1e1c44347866b0e0e0b8c3758383070a0dbc0f6828f11ae10dcbe986dd0f06243427a87730046183c1d9860f1822113427741ed8dd61a3c153848107a60e141c1870f0e224a2c9958783004622c40f6898b14263042153c6eb0d1e12241e985df0b0a0e14387871111ae1074270878300461974b7f95210bd6000415386930be20cec616465d89c21bea2efc70f0e220f4c1c182af26f2235c076865c851f19acb2b86c10cb6177c240828e8dd71bac3878711268e32a437dc69d00025f2a375c6eb0e221c3c360868f07a651a4395874d04661c74b3246eb87a64de2360c6bd07b20ed43a6469395b62acc56a8ae50d262b8a34ec00117c91a4e5538a9c8cff5dc463145cf8b9e214232ec385083a0f4c02984e1055e007400f96650ec519568db91a30dae148c829463d8c2a185c66645ef8bde52e22b2c5650dd518ce40e832e8bc30554158455985565e8c9a8870c8947128c244450d994e0e8203ec5ab0d2601f20eec1dd0af9055e34c8156840309c410041df8b0a077a279c75d0f690c9e360832684e709cc37d446584e21192105c2e301b6285204dc09b041501c6009807082af20d40ab420184022c72184c2730611122e3ae848a852f14bc14b40078cca001a26ec365081905960488165006218ca219cc7118d617845d3422389ae087a0b2c223086602440b283e3000219ccc3b843d09ba146c1dc86e9305608cc26186bb0bae141c0148adb18c60cfc61644dd8ce661dc21e843f0a361ba4c158233046a204435d857f0bae4e542794165844619cc219816501224cac2ad87b302ea0e2471c83b90ec61272111c4dd1d6e005c11192a907c60e82111ceb709ba12cc21982b30122156ca53932b04860f8c26180010445111e20d87128447111c636821f044618943be974689e31d3c24444dd886612e435d9805132d11e63fa8b1088eb110c32e4433812211d416a9877265610ca23ac4af05660244995824307c62be41d0843d102208d400084472f022bc41134447843e13c2048d3470121110e23a8822812302443398479106638e4c02828908860f4c1b88013002a08dc742966524d2111c9cb44cd8002087a261c43f1a8610f224ec001035111e604888510867000433983e3087a08dc0ed81a983522b7a121c3e315f210f4409953a843f31b40f0cadf09ba315a0d4cc33067e31b2048c24307a60f1410f81e1006202442c2800108661c4ca718c6d0eae20ac61f824b2c6205e40d4443397ca4be432a424383c261dc428421f83c20b8c10f83d308724e5a10fc43f087a0e8440982371166127426c41e1800260141f183a107322be44128813087a092411982370902136412180910e261084c1883510d960b8c636866b132e076cb0a86bb28c6087c25c8611018e078420c867e84870f8c21e823704666014159809104462214000866b132e076cb0a946310f231bc12a87cd04861a742194255800230e4572833f18e9090e39a8419188d088e90a95632221088690895632219087e5d38147095e1a742db860f122a21cca6c8c6d0eae1084b068c61049660740f0c7e115ad077611d82410c7905960b2982c81830cc4270823d26fd024612a80910b6e0b8c75b80c1096a038406c8db10fae00bc23c8c970cd6090c428890d10661c142c140c1812216dc75b825505c60784a6f84c3044649d493c84b91b620774110850d0d7611e426680c083c3))))) (q (q (q (ReplayFast.packedGroup 6 0x73400081e92062421415981132a5e19a483841e9a10a01cc165903b00020eac0898a9d023a2e84a6e8b3f064241120bbc241077e1f920a9c1730a9a528c05c84b702ee1b8c372854303d202cc076804d2546105c1718023090e021418586a70e1e1a3c388831d02a50c2e04286a70e1e1a3c3888309055d05de0b9854d294602e425b81770b5602fc2a7843682ef16942d581730a9a528c05c84b7009a005c05f854303d2153c171828108ea16640b2841d0c7a00040bb42878fae160a0bbc2611692092c6388c6f18d62b7c6348c5718da312c129835d0f4a03a40bd875f0dda10c49a64153865e054c00e806b02b9024619394a30172013414380bf002e05dc1ca854d012212da143c389064e0e3c1ca837d06c2186419194a30172005c0268417050e17ec2a9839b0bf6182c185439ba01a549c26d85d70ed2143a143c389064e0e3c1ca837d06c2186419186a907120c9c1c7839506fa0d8430c83230d4e0a1a199d3cf07790a1e1c48327071e0e541be83610c32528c05c82870617059425b428787120c9c1c7839506fa0d8430c8323050e528ca8884b506150c8e99d8312861702e405994fd05c64c5c185839b07560b2c199832306cf000410f8367076b10f4622843e8737201c6f443678822186a1b0c3272946245412d8389071e10f2193c38f07124db2191d6e501090c563c48c4c8617229c80686c90ece1cc434f42cd899231c2164d511042a02fa140c813103a1c3c1e841d980760b8c0ec88e28447134c19384d483f71e6c3c683d083af075c0ea8c4883cb199439e41c5862a55f20e0c2af0c921bca0c5c3610315024633586c3071e1a9c354809082ab205c4088155076906f6353864d06261ce401841bb93261c9c3a64151858a05420dcc52b03f20012066c667006e0b1414040638cd21ea2006d18d00c6449c00680cd2181053e02481bd2b09033615a956280c746340668fdd00c63d6400690c1058642fa08fc05930e9018e031918d0002047a031c2d1090a00c43418b7101a20c7c8c68063019a3f74137800d21820b048c083df03824674c0988e7116a5bcc8a48323015a463c04b919729c20794367963923210336000826f001a43040668f5905a2018c04f8031008e46340c984870cd2466408f82c123020b340e29049005e14bc092814f03de534a08fc00d18024302066c00d21820b0c0008752817f06e401d847c813b21ac974402585964c62006c00d233a00940dd93eb013a1c2c8cb409d800231b201ac32118690096273800d804a3f749ce832b006a00340dd8366806b06ec267800d804a3f749ce82b303764604482800d1eb20b241009127000253748a48321006a2cfc0cf9199000212cc8c886b5015e0274241918e806b00947ee939d001a02847ac400da31a24140dd9181033600947ee84b523364e741598535006a003439640258002047c06681bb06ce03341d5811f004a45240dd9181071e2414b728f59021602fc282832f15a610ac12d832130621974893411f813e4b4a066c0db0376460439c8881120a033405fc10b2ad900960dd80010616047c05280250e0e0acc05f80cdadca3d6205fc0330216033443388bf069d009600086732c2a0094482842f0fe609840fb919a804b047c05f86732c2a581ca2d81bb00020c2c0618025050a0e6c0fd86070c1a088c01d817683f706ec8c286732c2a00048cd81fb085a0982111c6010446465a08fc001018e19cca6c966507f65854a6a9607084a0984119823d230a07ec8cd84af0c02465c08f822287f753640dd830b01b60b2c025430baf66125400a830b073506ee0dd82d5273a0f7c08e8023037746341c4904907064614ab58fdd03ea467418d81bb1eb219844b488f110da57c48cb43e58cc21b4a0e2c73b0f0106ee169919d04da00c40dd8001032607148249199011a0e0c8cb918d230a1c2c330852f0086582c26893a3232207d4092847b1fb90f7e04f802287af538410f4061875601849cb887f065e206c11b930910a1018643f803b006204749ce8aa330620f7c1eb831100c10f7e1d5940704be140a1ebc001096a54845f24367aa6a41fc0b242478cda1e542a582472b7d0d6622d896909e902ae055970328e2519219bc3d7066d07ce0f991e4848f1f9c3ee82470f310bee17d82af01090cae16a86c085e355a4a3895c484ef0f7c056420988d63d32060c82f0cda1f6c36d870f0ef61e62045c72b07f901c606d85ce8097012c1d584e0809719cc038804b01160e0c1bb8425010a0ee4195408b80e2014402586730eba0824042808b07f60e6cb0a874710e20302045c071050a012c104808500a219cc189808b04ee0dfc1b284a12c2a101c230809084ef1d7413b836510e2128435e961506b2180430389af121a16da13bc3fb07361fb4b0a42098ce60dc432183fa811714149cc880109e501c6339875d2f661fdc1758277103a204c40c887108e20c9c3a38365084a1fe4398960705aa10342b9860704760e6cb0b8209011601c49ab42778ce61fdcbd987850662078c1f282412c0e0ee413b838f028a0bc43c1871104c90bc63c286730fee0f940f197b32c0e1a441dc42778ce61fdc35e878503c6581c1b383b8840319cc3ae939d009e131c1788b730d7a02dc3d88425099653b446984b5040209da265c29b053a137432d44c7809e4e7433984712dd2) (q (ReplayFast.packedGroup 6 0x185423742f986824e3a0ffc56107a217f433285a3007e19ec0ff85690ac61aec25785f3080e1efc335899705021ddc347871105f1109630b861511fe23cc42388e708475a942344419833e24c42c9440d91da07dc44b44098b4615a42fe86650a721012203c6130c5614ccbe1440580ee23f4b8243d18ac20f4430984b3096a16a42b485fd0be6125c299890311e6250c47385e5258257743e685ff0b4e0e3c22943ed896615a21e8c00129ba185c30984b309ae31545b984b5281d0f2e30b8615310d0c2ea4d87a106160eec1e58c01235618d48d143cba18a434c330877f16650ae633182b887773d746008f2480ff1aa403f41ed890207b41d6c48701090d9e0008c2c85e70bcc418836685e700ec16f94ef075a162c6428c87107e0bca1d6d4ef075a2fb41e680db191220ac01d803129da323464393eb268e159c1e9841d190231dc63d86170dda5db21d6d4ef07c64fac6434367a9de322a179c59b2a39065e33192ec8197065c0cd80ca84e3126425d41e3840e057c106844081c309c435495bf0cda570c13880e105e602dcb62880124de08cc11e81e301d61434446833929f90bceae1975284fb088c1e542718cda02dc18983670f2a1014ae195bf0d5655d4b6282f30e421c7c09a848129c217341f689491811038601d80b704fa5824ae196c500760384a7e866d083a1432070d6092b865b1405b80e104e2108c93783630eb619d41cb43678f2a56fc327926f2d89051629a814486af216c5ad434990e2501a195c2c705763c3208dc8170235065637c81950d361a3c28b832a85171d1c3aa865a812b073404a828a861f16b42d043038a5a14bc00642d38f960b4a121c31b2529082633587910f161a541ec874b0d8906d6ac092b9279d01f63f6854b095e19b42a285510a2212d42fd86fd05c606d43cb87910f160f6403e41b5837a214415986fd0cda008c6c185a10d7a1adc1818485036a0dfc0a083910096090c1b341b580022d24933844f036a116460088a5041221ac05496770a263dda181c2b30dfa0b8c269848905ae0264118c1dd0002087c11380f4844753844b7822283db1bdca70830e83d7015c0f641458a6600320a0c2cb27550456000886481ef551427f897b028e23641ab839c81e70e0c136804f111208c411e824106ee05141c88413000203cc08a80f7046e4c6416583bb2ee6542464b93eb0e6e0acc165810502820c0c8298f63234644ac8a881eb069246e424091ae860700ec37d414185660b2c01d86970df6050413081050606318427b84fb08fe128c219853f22aa44bc1a491b28607144438b814b1abe413482d914f0b0e0f22118c38f046e018421e41f183de525209fc30322dd047e08582bd080e5a2c08f40a78a72010c224871902560f449ae8343027e1f143e088e711da092c0f8812312a25c44b8d955302f251743b088dd11be236c4688231129a0eb405386af0525101e02c8679057a588a182c30505d10ff64aa84e287f7044c570406180e20b5433780610d020f9c35540618cde0b5498b806087e71acc1e443b387fa3fd21b8cf731f1a1f2c7c5406180e20fec03041ed857a2cca030c37105aa19bc9d5867d03da018425d936f023a0eca1b8c3f300c20e0c1b884bb079e10221fed0130f9640421fdc1ed07f90fce16a83f3002a4c821f9c23d0cde0b540f6806107f6192432783f309b21bdc35583fd8f3e12221fdc66f047a09b43db806109760b541f9861d070611521f2c6ef0de2077c29a926087bf1f2c32f87fa85a70f4431c864683db0b4c0f6406180c20f8c382802287a3197c39e93d726b90f3e9b7896f0ae61cca174c7cb0cbe1accae28953116a048c38c82e887931c2c1f2430387920c5c18143c9a1520c1486b43c7879e443a162c2c5256d0ebe0cd8e08864700e458b40f18b3e03c2010c02106450e6e01d83c886d720ec955428f87160a3a1b0c26f0dc1026e04f809a86b70acc4254359928e20521a6c795078d0cae013857a864f08cc1b543238026110a18ec75d10990c2e7d48c011fc102063508080829b027c986814c85cb12d437e428996e65f1a0f4c54d12290536a6e86fc819f178c630407580020982031c60900e901761ce82052ae10036006909520e2421433080631e3a25a4474890f0e16044c272400da0e2003481880011802003481882c302990036006805d00c30f8c9ce405d801a018c08e8022801b003402e8e3900c100360318f1d05ca425483881e905ca425400082891f42018c78e810b20e21984006877f2e65003619580631e3a41c415e82c720764174341838320c20a247d082e5212a19840318f1d021600cc000870706b21b4c2d988e711e223ac31c800f024621b44618957019e1b5420c835b069a003418f83af05550ae602c82b885130c2c818804f0cde0cac144430ba0e2018c78e82e50a324252172c2e500c63c74163864d20b90b960318f1d01b600043538abf022642120f4c519206105360318f1c80ff0b940a6831280c7018cb72903080c71cfc838405da10a0acc02e903b05a20b2c1678f1d206241740f49091090241d4838805900c50176838830b20ea017418e8855113a01fc78e82d70ca240c203fc2b30072044c03f431d8cf201741598843115259b4892907b063e25bcb119044861712142408f1d212207a41f1905c83d30f1403985850346) (ReplayFast.packedGroup 6 0x55e00081d315c2093462681d501e22c849cb8193079a01e401894bd0f4231640748c6d00023134218932b0b0a055c03bc0772cb1074e01d8031023a000406d8c6d018e4d1c20993eb107e000406d803b1696092c62681d50862097c38693fd01ca176c043815782f20f4c62040f181e20accb0480311072074c17183ab07ce111411b81f903fa1a6434692ab0dca187c9f4826b02ae156404241fd83f2074c159939683f30f9c1d580f1056620e42228235087e10e411f8401297907de16182c7203907d61958f11057a40ca0e9c0f105665824018930081e30f9c0784143800219fa078c0f10566582401888392e964fac3518001043e1592078c2b32c1200c4a8683e703a608dc12f83ab277e02140a1409d81e23c2c15a8f0c801704343318525171a2294005809c83db4b1c23f86870665078ea6c80152f65077e92887cb24a50766341866b061107160bd979a810f521c04341bf837a19340f641b9adca0c4a0a6c14d280d06ae1609542831b0f8c16d415d82ee4fda0a8c0372805053e0a98145802e4aa209ed281027a3edc79990f1222e43ec0858b5e827b30047bd921f05c20ae48fd40f185860af480b40d5a5a21e1a065c49b0a3d032605682f70dad02d637f849b104102b6924910f237a420c90981511f0902ae18f80c910e1000e00180ca814f000c05340a380064d32045c0032951021e001889480ef000c4314069865e006a032c2730e01016e11c8030808f16e434482af0e4e207a015c1df0dde0f940a2908c804f06f41154003804e14ec2408002804f009c043838b0056169a013c02b0b4e009c0a380770b0a07342fe852f0086021c1c880471a3e348c0cf82df00b634dc27695f92b55016e03b80270bfa14bc04386130a8a34fc0dc81f910ee25042f34047804e17f429780430c2a053a015c0770bee009c2fe852f033a022a013c0270bf9000e001853c804f16140018027010e00ac39185ff009a15249c0805b00d2011c13380a3030a15dc72e82131725011e013804d010e152403487232702011c1718139005e0e34055930f03b2019407840ab808e0b8c02680692a222e4c31481e310222d4a051c027010e15243919381008e02440018617017202dc1c082670aee37347158e1303563a52034c25d04ae2e4a02dc027010e1524026806900b6083412d8b9280d3009c04385490e464e0402382e30272013400180b3005e01a429e405b804e021c2a487232702011c02d823b016a057202dc027010e15243919381008e02440268585000602b413b891b031a15dc1ac951103fa373475182131c26149c72e82ff18c1011e09c804d00762e4c02d8207041a0354444818d015900ae2ff80a3010e011c0d1802a814717dc03bc003090a14f2023c047008a01dc2b1408b8c2a58a4aee40778c2a14542c886130c2a24b4498891711da4f642754047837e169a015c38d0b75000e001802b004e185c30a85fd0a7615ac33080ab00ee011c04f8569096217cc29384570116239c0c98843068211a42e0805505a2028a001c02b004e185c3098615096a12cc2fe853b0be615a429380030c6218bc247929908cd000e30b86130c2a000c212846900161242055c5fd0bee1984b9c83ca80ef185c30a86611b6e000c479846911ce2b32015c4870bfa17dc01c83cb11ee210c48088e7004e185c309845b0c62198424783ed0ad5009e2d18087004e17fc1c984530bfa00ac0e285a68057021c01383950bfd009e2d185fd007e184c03b856b004e17cc29a840d08bd009e04381ff0ac615142d185fd00ee15ac3308723007e19b4015852f0a761e54aba87bf0fba1f9c3f8822d004e114c32d81f506360bc405585a90d8e15a2015c0870cda07fc2b185450b4617f403b856b0cc21c8c30b8613080a15a45459595005604f498a849b0dfe243432d82470d02160203bc08703fe158c39185fd0b4618540fb8545095e565c2b487790f2a1e5c03b853b0b76240c297841883ef168c2fe803f0c2617cc29a81f70bce250cb1941ff8b4617f429184ed123223d4480894111da4d742b5861300ee15a4257988f0be506fe1ca8086829f06741d485908117185c30a8591125a24c442188ed0845021e04581ff0ac215ac2d1808705d20e242b185fd0a5a14e429d85ff042a54440a7803b037e17dc04884b10b76169c2b48db7258a03321c4c5210bf90ba62fe80870ac207fc2b5865f0116168c17485a7008a0e22174c0870116168c0ff856b0ac20ba42fb80390cbe0e261c4845c85d3022c2d180870ac207fc2b582e90bfe4b041c4c8e711e636dc258856885d3022c2d1809f0121021e2b081ff0ad6197c04585a30be60ba42fe8ef51b66158c49f894311e623b46db845d2bba4b042b480390b4e17fc05c85f704da024409c80870ffd0ba62b085330bf9022e0ff85610ad6022c2f987c9080e17f2045c1ff0ad6022c2d383192afa17f2045c56103fe15ac17485fd07a2158c1c4853b0a7e031c30986150a7210242e18ce10b2e022c67242e98ac207fc2b583d10ac60e2429d853f0cbe185c2ff8139071e114c18d87cb118e15a45ab85090b7e15b417483cf0b510e2632f86150bfa00fc296845d11da24c421785a7085a163c229877d06360b4c2dd83890bfd10be2fe852d007e197ca23845c885b14b430a858f0efa0e0c2dd43d18bfa00fc72a43418c2e))) (q (ReplayFast.packedGroup 6 0xc4c16586fd00962b4c647980502f1030603983130d4e46e437e80c081934d0c00b406b82ae0614354818505a2090411a8121030a1a8416882b30db201ac0c180c901d60584120813300020e840c8932b03721fccb0a818e826700041d593eb037212c445981328373156c01597810d490646159830a831f1b640c18241046a08ec1ce83ab076e0cbc45d41858db201ac0b0874283070b2c0dc40c980d60324165828e819301ac36c816101921c7409dc2d100610326000866d27560b44159806b0db203ac006816116a21bac43083bb0226067454e406b8db2090411a8481090e0324335806b0f2a05045a883ab09b20004430821f0b4a5084ae0406b8232058436c80eb001a01ac09d83b7032215c42cc859b1ef20fe209dc6d901d60e72064c4870192046616580668193032408c806b01d61b641208235073a08141db813b03820db4159864f2d8a0c2a08cc00101921204111972316a21b6411a866d07ee0d6c18581190267087c43041198b4a508407040c98192046403586830d520ab2064c683090203ac0b0806b0db2090411a823b02320914156818f076e0acc5a88001073a13e41d584d927d616dc10f85110191046612087a281d7019c00082d105961a9c159813302c201ac36c8241046a09bc08c804d005e2d4407585110dae4fac0a9c001075637a410f411982a6000416886d9048208d408c818482a7000416881610db2090411a812102a61e847ed415382a603aa0bfc70b069503ae64b80ea82c305fc0d886d90d062dc4165823b046a0b440c1801b007609041d5832f02c200040c2d32b0f422b7a0bfc17f0db21a0c5b882cb047608d4168818300361a9c159803b039a12040c280010b920f5c32c41858d062dc436c817f05960614187850b039105fe36c868316e20b2c11d823505a2060c00d817f030a2e7cad381eb07262a020f5c6a7056600ec0e685c909025384000821f0ca9079e02287ae83b3010c020976283a7555431b419581e60482005c3190015062e050806682ab4f3c2ba81b482870b34630411f800210ca08ac6a900cd03c61d584d281cf479c3e491e48183000438583fa813b0184048838f099d01e6b048030806b2ff49bd400da0a6413403c803520b603c4788800d004a080481981f529ba044c60a8750801b03c47888f95021a019c15982cb20660274ab98665001901e60788f1100f2407201ac70b01823c4401a905b00ce0acc4a596e52039030601a905b01823e54089851903d640740129032806b000401a903d01823e5407894dd1e2208040fb80e6806b000401a901d01e23c440fb8c00806b00d40788f10806b000401c803507e6416a01ac0c11f2a4e7410080250d4e00d481940c181e23c44086803f018e047403c901d0182413c08a903d023e416c1ee81eb097e40cc3b682cb0ced045608a831f064240cc165868a823f00040bc86e515c103060788f1100f24074063811d05c6000408680590286416c0aa8665001a047c81e817901822b8208fc0f11e2201e480e80590286416c0aa8665001a031c08e82e3021a045408f822f063e40cc82886830596129c0c582aa82f30ee40abc6a700cd0556086814bae660acc033414381e23c440868661082903c6826806705660004b7280e79802407204ec26d0cda1a9c165903300020e44825837f050a0eac823809d20b617c415381e7207a102c535409d85ae3c4404e811320a5027616b8f11059640cc0f5904c80f300043dc904c80e30b0c00081132a5d019e000806701e253d45f240678002019c0388be480cf019c03c807100025c9a045c001186501e6a7780710d3a019c0388001067a30ca038c071011653bc038806700f20d1c41f800127ca2a72045c0670e0e4e5c01d976e80e35bfc045806700f20d1c9a38707000201c459081430e6a10ac5724071832600c40338079067a0bcc0388079268e4fac131806126660e1455184df0139022e0338079067a1c1c04596ff05e6050a045d34727d601c41c3808b001901c641f807081174d1c1c293ea80f34fac9a3883f00022fa4a0a8beb29762cbcb7f8bdf0e6a0e1c0388385001901c6000814b11ae0982033c079268e10ac03c826300ce00040388be7151e022cbe7886f1005022e000806717ce1bd403cc0670d3901c6000806707a64fac5f2406780ce1074000820b00ce5cb43f180db00022b7c000833b186620f420e946904660652033c00100ce0984be7800100ce098400088d7107e31b2033c00104160eac0f781d300ce03b403893972dd2234ca698079272e0004a5e821f0aca1eec1f7407983a607bc03383ab0002082c03893972dd2534ca518ae101e22c849f59347297650545a58c75070e01e44cd96ff18c501c60f780ed151e00c441e83ab0d3608ac30f8b730046021434781bb03b2508c197868502ed019e0e9800102ae2a3c0338b490002074c0ab806715be019c04583cd00e22a3c01887a0811703c403bc00118dd019e547984500ee019c00097c880ef4fac326836a80cf4fac41e93470706611413181f9151e000403b8ad315ae039c0ea8bad00022b4c21a824b078a00c41d58adb070a052c045809d02f6508c26f937902aa1a2c56e8067064e53da03bc24b27d60f14c228001067601e46158c2901d210c40ea807702f20f4c61341f9907a161401341578002055c5a594bb18d9) (q (ReplayFast.packedGroup 6 0x60b4c188165071e0b6c037807d088a204404484d70952184400c806481131224037866b094606d42bf824103b501f60378235046e071cab2406d805a181c0b69609151e096c031c03b05c612bc25a899710a20dd40508844805b12bc01180eb005a00ec0b59609151e056c17198310a3619ac428882d014201b42444027804603ac9958511004e12bc64b860f005a05ac54797c104b6146c40780630396062c988406380760b8c2ec8089011a4d5a016d32b192e183c0988915128e018c21f974b088a0e3c0eb8233046e00b42ec86b90d4e265a016c8990b8a19ac31182db305a1b140ed85e10eea00b2031cc97128e04c4995860f1022203c409806300322e4a031c5d908e6022411d80490afe128a013c0270046018c99581150fe6144425795c10002019c10285a100fe5e046c381e109ae5e72031c0230a2203ac83f8881099e54d4ae08164803f1a9c011807f0d521a5c171807d02aa12cc11c822f1b06146c14095c1023e04f40b994df01b2018ca738555116607cc994850f072e007c16b84a283e7081c2ba8336827b01fc34b8155045e047c99586a90d4e57045cf851b1b0612cc06385f105c601f4365866d002e08fc2a4813d2d6211340f986a70cda01fc171807d0be2055434b822f1b061aa4ae0811f027a08fc2a4932b00460acc000843323764844926822121020dfc6129194827b03b4171813d0bde0f6ca6984a2847f01fc34b8155045e047c99586a90d4e57045cf85110cda58546c182390966031c171807d0d960acc2e88555072a528c1c084a903e6000428e41f383e6087a117c2e3045d047e35384810d5201fc171866d1b06146cae080cb0b4a133408f41f38842111c11f411f8d4e01fc171807d0cda1a5c0aa84b30d5204bc2e895c10b4a585411c8245023e0dfc000843303e5047e159811f0441091611c802326d908e6353807f02aa12cc171807d0d2e1aa433682b30fde0e446c1851b2b8208e409784810b4a17440658001043e08842148432847f1084a718713104e177c53b8cfd068a2c6211cc00100fe1a9c102839305c601f435487ef2b821554995828102aa146c33696150966008c11c809905a213f4bce42398aaa2e7c5a482e30d4e048410f88b3089a04f411e850f137e005a0aac6a700fe0b8c03e869700fe0b8c0aa960f051508be36f828a845b18fc32786bb0a3d08ae0008223840a08369f5979c8417152c3ca85b6805314445c98028804701fc0114209a7d60e1c9a341d7a71e0c4a051c7a70145060e000870b04090536000820481cb1cd43d28761030501fe03f80db07c653b4188407fa9da19ac04f80db30620a0413c982b099e1bf406e80d700fe4e440a680e50722097c6568aa310220a7c00d40e58502036cc18809f0cd660ac03f9391029a1bf406b80dd01be133c25a80c710ea104c06d82793062027c01d841d04be32b405e897906722a8c40880e50cae0a7c00d838f0412214c0008c3304c210cc5a48c3d086a092c0eb8086841325e401d800107f21bec381402b80560fe2103c599031213c2102c1852ea10806c02806683ff4434ae8921083fb443cabe921281e321d407840e781ce47a20fcc02f05361e120fbc63908ed07162c481c4804f20f4013411b901e046a0fac75d069106ae00081aa83df00dc4e04151808a05420dfc6a7037d050633781408043007c01041cf86c24de20e3c6330af905d620f806682ab146cc1887d2827b126430286ff0b8e1674c1884b680db096c03681ce821b0f1c1d8831728fd03de060852f001902d60e3877d22f502c689a8ca123f100660b581850092014403386a703ea07dc00c82db0162104c365829927d60004026817508565704a1781ef04aa0d7464b841d04c2033c61985df01ee0c52058c4cf30ee059428d81752b7d00660c28019087e203c21e823330ee4db40fa81f727d601340588481097a1534086835f0e521762058c175030a006421f881103ea10f411a83bf06a20924c3b80670092014435382db0532133c12a800126da09840fb93eb009a051cbc080cf07020ca4a668371302e0eca00cc1f503ee06149f5804d0026006441980b1016a12f410b817506f2183c13881ec816b019c159800100a2012402694cb044e04f2058c04d090212f42a6835f097500661d581f503ee019c0248051030a0b6c14c86a727d6013400c801500261114ba5823503f202c43ba8411083a1afc17785b70ede0a6415986a1098a02d40aa813c83f3205c1bc83be83ef1e3c32541f580ce1aa40fa8833002601240288067030a0b6c34182b129de4fac000804d0032005464b86bf0d261bec3d041f5802601240288067030a0b6c34182b10756111411b832f124a0054026837505e907be00084ee83d71a3c1e141c189d233c48378531244900f60e08045007a3ff20e0c72f21d906e625c84bb01d6183a0c8cf25031f55f47ae418587c6019a0c1c8272e2a1f52099c1332e1105860cf92b6806b157401a413391e2217c191412196b60d5c207407d8fda082403e95c0821b61dc9b6860e81d71b943f987ed022a0b942288164818303047b3800100ce0acc16b8300818303ac00080c1021a4724100932b004a53746478c32821b03ac0609319234e198407582b3059644b4320957281d7469c00090cf00e60a9460040c180e61bac0008fe52372043406091c900e6) (ReplayFast.packedGroup 6 0x12c04b83a720ce01e44b8805d2419025e0008ffd0976042c10c8ade809700cc03386a7059e468c04b82cb21da0b447bb80c5017601ec8fc80370566229442e8b2b241e008406394ef097a0e9c03c804a818f19acb0a80eb091a0a22062c1ef019a198c90a801f242502ee1d5832f01f2090411b9169012e00cc03382d11eee01ec8fc8059089653bc16590ed006e0b3c8d182b3113a2294451885d12a22cac9078021242a012c03c80190ec6049409c85ed241a3ff474e81b323aa0a849084097832600cc03382d11eee01ec8fc8059059643b401b82b300024bc413d407b80f6096c019806705a23ddc16791a3012e068c240920e812f00cc03382cf00970004025407b80f6019c40594bc80f700cc03382d11eee0b3c8d18001279e1204112920f0346012e9f58b488067019c1d5803300f60cb41988237048203f405d8185063e012c17190ed226a0acc8d182db090a47e489288af1152232444e81ab20ce006404b8899230e2384906407b80ce00cc02580010d4e0614111404b813e0632019c6a705aa0b5c337807b018a00cc1ba86fd24261ba4075804b015901ee8d19135075600048b4832d064208ac01d8b3f00f20e3c044403385ae3ddc16586cb018a3ff403d91d500660e3c83340c585960b5402780b7018a0bbc64b9725101503161d58ba11d6e53f203dc4bb12de4dbc06183ab082652fc198963901fa15cc1b1888c8067051c0858001018e01cc08e8033226a03148d1807900f62a7442c83ab0a0a21a419881c312de480a062c10b000244d402b82b305aa43b43318b8c817b14e416940b186b60c2a02fc05f077902b6a6e816881370e841ce841d2ae1025e09b827307aa1772044c7ad028201841b484cf26961272040c151050501f63e5972080df0d54196406d833a0032034c0390791008603383e30cda01bc1718067090201a403587490e8e007c03680210b62059c05f8536804301b4336806f05c6019c240806900d61d243a3879501025bbc0af817100422b1403e408180da0e4c336806f05c6019c240806900d61d243a3801f029e4d2c29b406d8f2a19b403782e300ce1204034806b0e921c7c39294e10d2e0224036801301020ac4a7b93c727d616da040c08102e901b639282e300d90206336806f05c6019c240806900d61c940448795050a0e54036c0fb095501ae065808080d3082404b8067003e1a9c159806f05c60804034854b0e9212f425b8081093e3adc03684cd04422fd421940698402019c04b86a700de133433687952d8e570c03383e30d2e121c0448481003e0acc03782e301360e4c2148391015a18940358bf5019e0eac110834d087601a41058203065e1972034d4f70b0608ec120806881370224033848100de0b8c3ca866d087a2a0411a85830b6d01b605c88d280d701b40354097812e019c00f809b0976152c243820107c6038204dc0670d2e1204336939f0e4a0b9c1e740978112019c240801f04fa12f2048c1d92041022639185410f2a19b4097806700de0b8c04480c91a76345c04040898a8219b43ca812f0e46019c00f806f05c60224c1c856f097612f43f3855f01010226033801f0bea12f2037c067285e035c00f809f01b61e543368aa300de1694a278567300604bc3ad95c30bd21c8431085d52dbd01be3ca866d013e12040c2801f0d2e2d0c06b80dd00765dcc03e854b0e9212dc9cf81f515462d4403780bc80fb04bc2db95c3050d01e67bb819b20cd01be12f84cf088a0dec0798811077e006a036d563221e3cbc8138661227e066c0be406b856e3ddc8769135230e00dc1d286450161018e03386a700c63dac0c18f6280c7007c033405f80d60efa016c18501d500ae75b806680530c0c6c34027a65616c42d7816480470614013802b088a20f471c843d005a0e4c0c58031011e02641c78c97101e01fc171932b10ea008c01484b90ca6018a013c027062500b60158e39088a20f4c188839005a16849c8402d8e86007c3a1802700da1d0c0138c970056111441c8e3926565b94016800100bd01b6016855a80c7534c0008153086607fa015c25b0e86007c12d8743004e01fc3ab86a702ca026c11540278e3a19ac995807f300a122400f81bd10ea0a0428d961500c6059401384b900da00ac109827e80db2d0c2ad87b301220de4109804d105a1d8c16d80ed03da5602013c07f003e06f4c02866b2c2a146c14088750d2e122499584b5004e008c1fc806d00a6127426b88371a4e0c72036c07f037a601433596150a364cac16584a10939018e33581cd2a6a096c154935725fa0e3c0ed801a80bf033cbc08804805b03ac016805f00622a3c12d809700c5017e0368445046e017a036c0230b4200b403f82e301d612d4408883d0a36007c4cb866b2dca1214168806d06ea08b425082412faa0f04192406d907a146c25788131166204404c82b300fe0b8c0118027265612d400f89972dca12140b28375087612b4338847913161f0c107405f813212bc016807f05c603ac99584b5088a4e9c11981bd132e1214168851b06ea0f64062874f00da061c02f406d8312077428081b8805b1aa403c4023804600b43038547004e4cac25784b500da01fc17187570e860acc037804900fa12140de89972dca0dd4118407d890a0d4a037c06d0e8600b42a8875700fe181c2a384af0cd61a9c24486e92c2a)))) (q (q (ReplayFast.packedGroup 6 0x3db2054cf490152003407480e481533bfc7a480a90d660c1c7ae853925821c6c66c88e7116a0cfcb7940e986fa0e3c7aa8305008d0396365821d03210386413875f038a248c3564069800201a206fc01310a1018e0c2806281af004c28d40d1802660c205ed4f5002102eeb978010814f197c05340b783360b1204cc0592b21025618d80bc80a7019c1f480672a6a02640d780530dce32f2029c0b7012a019c04c83ab04820cbc198936f05a207341cd8052812b026412d95350756019c05b824103020cbc17584030032025205bc09900ce096caad409980ce0eac04c80a300de0cbc16882508147019c9f580010d4e01aa04cc25b00ce202c12d83ab00ce026400c81b107aa0a440ad80f281334dbc03393eb0022026405082cb0a0a5bc405b84ba8133019c1d58099287e2044a4c85f901a20f8204cc067004207249f5801104b6080c9b786f30c9e5b1425d4053804612ea013c027002100d6008818527d5004603398050026008c01a8011090203c201ac001002601aa008c01100ce2e7c0099831022a00d420e880b01ae08dc24540358022019c5cf8115000220340448185192e098406f80230b32004c1028c6f06ba00d46348c571692312c1298b3b02f603a43768431014500d60008c708023061471c80130002081400883f90046161401a8143022a16dcae080d7082603bc0008067030a213c6388c6f18d61bec0728c3e806b004c01181fb002660c428d80910cd611940008205006a0cfc00880230b6e022c25080133062019c33580bb0a3601ec35d83ab03b60a6c11e80f90bb2038428084b501e6223400c80528123121c011403580020222008c0010112004c0008205067e019c050866b287e20ccc18851b18660944008402980ce00a400f82d105ae0acc00081850042055c00180990c4a55f43e781fd204e198414b83ab012204943c24029830a121c0018029003a000c01480fb2dca5ed488890272216067c1a1877d024a04b498f859522121c5401a40fbadca00042de40918b0a0004102932b01dd006e0f381510121003e00d800e80d7006c0d4403d807a01aa013c01b004d00ce00d803281e700f40fc40ef80365e72076c01b028903ae00d96b481cf006c17c4095807a0252071c03d0ba5038601e825881bf006c2ef40dd80361a4a06dc03d08e9036600d81e081af006c0b240178036005a06ac01b07fd033e00d8420819b006c38940cb8036180a064c01b29f9031e00d8416818b006c10f40bf807a226205dc03d0b3902b600d94e2813f006c95140978036038a017c03d005d022600d8ade80ff006c54e407b807a196a032c01b1629011600d8b22807b0b8c00dc185099e00f4033809f04be5d2c08e8b430036204406e8158807701143e485330075011e023805f8002015e03386a70409011e7b8870b1eea011c79380130111011e0c28f5b177a3dba021c183235500f603f809f04be065437e400f801e029497080e28077035422f40098982002200ac03b01cd001e0338ffd000e3ecc3348001007a0accab0400780c204640038f9b1fc619bc7e0801520160aec0218f0505ae5a72021cffd0042401c297804300ae248442a885f115223c422e862f0cc2588c14a90091f9a0c7c00f81e2802b3f0400a96e51e0900567fe8fe3000e3e6c15f8133200e215c2409004800f3f8c7fe80071e0a011c80380212016120480289d51f820a3400a4047808e0e548054047800e3c147fe86652e1214b43be88ed12a2554c00a40079ffa0e54243900b06fa401c7eb852d0efa001c3b883a3049e3f0200ec0012ba100561be8fd680271b7437180db05c606140de86a70e1e1c441d6868f03d600840e7821b00f6004c10887e50e9a0e741cc83eb0331004e0c286e30dba1c3c38881bd075a1a3c06d82e303d61a9c0e7807b04ca086c01081bf073a0e6400981350fbe2084023801d0e9a49bcb4f83eb0a5204c2009c1850dc61b74353870f037a121c38883ad0d1e073c06d82e303d6086c010807b0732004c1ce8817023605dc0dd832f0546017c03282890fa207a2009c0db05c6004c00a87df05f65344186407b84361a9c06d82e32642189c9df80150e121a1441094d102b901e67af84c11ec1017602e8f811e2614c47bd405d86060cd2025d81312d23bfa01dc63b03bd00ce05f814e80372a8c985801a800700cc033804b059e00043538205041a00cc03382cb21da01e49098663059e468c1688f77018a22844ab800100ba45a4ae288a510d6227447988b5006e39ec082803b0dfa037cac6826100f612c49019589118a56c49ac80ef03aa4fac5a481a1000501ee01d92110f924854010920f094a068c5a440798096019c01982cf0d4e01fc115405d8096019c01982cf0d4e0174335961501d602b202ec04b12de00cc341806705a20b3c25d80b7096e017401d8e9d04b6197202ec04b12de12ecaaf83f5016e00cc03382cb21da0b447bb9213059e468c062889d0246017403c8019042a5444906807b0346483c010854d242a4b545ce918680f7041403382b300022cf203cc10500ce00cc16590ed059e468c1688f77018a229442e83af20cd0176025806700660b3c8d180010d4e08141688e9d00f25d92025c06700660b2c87682cf23460b447bb80c5114a217401b86a705660004a77829900f653848fc80bb1656483c0109215018e) (q (ReplayFast.packedGroup 6 0x6c0e89273114a217424080030e16010c8378f7f2b1e47fa002c36f08261cfc005802d0009002e01482c30582003a002c0050902000c000827503a2045c452885d0052013c012800b1fc23e64ac78ffa800b09d40e880290036000493988a510f60734027804b00760b8408581110e82042400e8f991aba3f842988041016e00140938129010d013e0148f7f00024ce402b404ba6625282022c001008900a6039818b00ce0b6408a802927d600040258066809b000402680a100261aa4025c04b00ad013600086a900ae1e84029804b81de203437d404980a6017c01d833f0067019c0458033083a08a2023c0c1033a00a2019c03300022cfca5d8c32806700cc0239415011500ce0008c3300be53d40198001186d00ce02486d12e5e5bfc1b3858d185e00cc0d38c30809301241b39757009216941b34049905201243ce945300e901260008c28808f000461c4039834601b201ac3ab000203cc02240338e6a0382017c04b0c49009613a81d12ac600948d5402b9166009c3e74017800200ac019804d2656027c00b8057009a0eac3b180ee802b0614026802b012e02cc0638033002a016c18940158f5a2be40238511056601340158097017202cc01980352656027c04e8813106601242a888b3009e00bc00a8027007202d409f841b2896439a027c0470092151c015803326560134159816f0a2200d404f809d021a03d41da8226809300ac0268097017200d425b4047805654d4076403b800201fa018d1171802487a014c013001d00968ff906f01323dfa00ed0151f7240441f89000802701cc0098025003a5b9401884870046434c01d80288063014c018807300260094159944b2dca432c0398013008e1984012845711d6255c4738843011e121c06096e500021c2c2e595b921924294061848505a202fc0a4404780a60094243807300265b94011804721a500960398013090e0304b7280230a22009429685270092474449790d5239e013c04681b7035a01cc00980e307aa099c3ec957c809f01cc00980e72a220acc4f58fe8809301cc00984870182145429380250a225b94011805300620acc04780492ac6434a024c03105660e4c03980130092109cab195112199012603980130cc2040cabe804900e6004c8668fa9017e2e4c05281f080831f2402081d30c72065a025c0032ac6409c79790f910ae4442003c487000d011e01882b32895010e0ab8042808b055c035403f82ae02c201ec157028100e60ab80ce805f055c066402782ae031200ac1570159001e003866f00a2018404e8481006a008425d837d26420e3c05182cb0029001e24080210032019c35486a1000e538401e80d301b6136409c8137046e028c2da87c6800f019c003800987c6028a003c0670d4200d400484bb0902001c00c8021070a0b3c1b98015879e1d92003c067006a002425e854d0032008416d8299000e014c75b96f4800f055c03386a9006a002425e854d0002085c71c8053029a037400393eb01b1001e00380552ef1002601780eb0002120401a8021002a00e401f800900063cbc888910121ba1ac403e4009800207443858027008a3cac0048f2c808b1c2c089806912d2041c35888eb0e8a024c88340278e1600040e88f2921d2009c8758113253a13041fe403f82ae060c02a4039806a0054000802103a2120401c804700a900e601081d10902443c87a8f3721fa44140898969098244ea00ac157005e03ac01a802103a2120425887fd002a00ec025911f21ea3cdc87e911b21ca14cc08980590f9a568c032804501961694a7080d4802b000401a80210006005402a910f1e5e4444886803903ee5c82017c001006a008401f8003009e0154017910e80ab1cfc001402f9e5e4444857802f2219013e10a803280970004023403f800200d401081d1090200ec01f8047aafa3dfc3d591fe807f00d401081d1090243d479b90fd022601640a5403b82ae060a017c7c9020100b69f58010804f435c87b87cb21e9009607b8013801e000c03386a70122010a007cf5d001e3dac01180110b4a018c05d8025005a17ac06b8507109202f40098f2528960acc06f40139ec6003c7b58025005a018c7b686650022004c2248179095e3d247b082690d6a02bc25a85fb0bd63bfc01f80bb004e5be41c780d701a2239c006850711e63d94249812d097e01e4420805508fd00960078f6b2a420042007c02f001e0094072802f801e0274792802f008e0c5c0c7402f801e0274792802f1ed203ac7a4803b01d100be007802f009600961c78025008d012e072802f801e02742588f611ec603c403180f90a221b2c25d800f01ca046402880a90d96018c4248139018600ba012c0e50232003c02886610d96012c475895701523bfc0318f6d04861ac47b080c3004a2124299851102723da4017c02f0a1203fc3b640258cc2012c47589571dfe018c7b6831b11da25441ef400f81d203ec0068f5d1a3a0094023800f1dfe02a416e80a706ee3d52012c00d1eba025477f800f81f63d742c3800d004a021479d80631eda14e4960800111ce23c447688eb10fa25444ab800f07be011a007c0631eda14e40278661089205341bb8f55001e1c6414986cd03c9009601280fb800200347928f5d00c65cdc7b640f99eba3db442485390a6614b40068f6905920302078c62d0f2502a605480e980c6) (ReplayFast.packedGroup 4 0x4382005c00322190026001910a800b011c006400380ce002c0c28029002a0004004800f0566001408a95631efe3d5c7bd866300a6000c9f58f132f0204ac28881608007005c00580292bce0acc000827b1142230445288ef0012571c0018f7f0e16043c1a74015800a09d40038014801700140c28275003e0e7400380228013002c0118008801709d40c280050012007c003839c8013002c0048037030a0acc13a8001000e09ec452885d2ac600c48d581a3004a020a005c03705665004005831f0035002e005932b0089006e45088c12ac6000c089817e8017001c004c275030a00a4000801b00120734005803b004b044c0fe400b807211b2004c2b300023004331801b030a00a400580088037061413a8005002b00841ce400980e2000a002c06707c600040048005005209d416d829d0532007400a83810e4a19b40e680ab00f6006cab893eb087a130c83f83b5046e1b1c113802a802b09d400283a100024fac00a804d0111007600380210741006e1b2807b01560bb4231946280130024033400586f20dec1b78275000a008c0e880010052020445288ef0036574402e906d0381006e0028029039a09d4005806705fa0124406809a8017012c0078f7b033e3c4a002c36f000a002c00884b52a41002e00580011802000402b82750052))) (q (ReplayFast.packedGroup 3 0x603401185788007061400081150022001c00183930012089c0d280130df60012009c0011691002602f80150e160022001c001000e1d0c08a807700221a8400f82272f020084009802b002e00fc3be8003003500ae04d85568027000437d8012804300043a192972fc600b4963813b004e00cc1bc8120803f017c000874301820cfc01286fa800f008420e806700be000424380070566120419f802b004e00ba006c015001a1f2c00f4033863e0122018c06f0065000e001876a805b213c019402b873e00ca014c36900650096406803280470bac019401f8006446200dc0031e7100560019116801f0cbc019400d8006) (q (ReplayFast.packedGroup 2 0x10740028011007a00c4064971e800b0cfc02f4003830a000471c8003000a31c2001c0010006007421f8811087a08d483f8c971c72004400482272f0215fc44192e30eb21fac21980270015001602f8001000600743a1843f102610f411b823520fe325c00883a1001a0cfc00c96f502c6089c012800f006a) (ReplayFast.packedGroup 1 0x30a4fac000808900a6019c0018061000e00141658028800f04540018061192e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38374 : (runProg 6 (evenMask 217) (s38374,get4 s38374 0) p38374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h86 h88 h90 h96 h98 h100 h102 h104 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3232 63),(R Z6999 u98 98),(R u1 Z3 1)⟩,⟨Z695,(R Z4240 u48 48),(R Z7740 u98 98),Z695⟩,⟨Z1480,Z5251,Z1480,Z1480⟩,⟨(R u102 Z2388 102),Z6275,(R u102 Z2388 102),(R u102 Z2388 102)⟩⟩,⟨⟨(R Z165 u36 36),Z3433,(R Z7154 u104 104),(R Z165 u36 36)⟩,⟨(R Z888 u26 26),(R Z4694 u48 48),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5481,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6547 u98 98),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3665,(R Z7265 u104 104),(R u79 Z346 79)⟩,⟨Z1082,Z4846,Z1082,Z1082⟩,⟨Z2122,(R Z5865 u48 48),Z2122,Z2122⟩,⟨(R u127 Z2850 127),Z6720,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z543 79),Z3876,Z7577,(R u79 Z543 79)⟩,⟨(R u90 Z1324 90),(R Z5052 u48 48),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2240,Z6100,Z2240,Z2240⟩,⟨(R Z3093 u52 52),(R Z6847 u98 98),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3260 127),(R Z7043 u98 98),(R u65 Z26 65)⟩,⟨Z721,Z4322,(R Z7762 u98 98),Z721⟩,⟨(R u96 Z1530 96),Z5310,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2492,Z6344,Z2492,Z2492⟩⟩,⟨⟨(R u100 Z187 100),Z3491,Z7184,(R u100 Z187 100)⟩,⟨Z952,Z4738,Z952,Z952⟩,⟨(R u102 Z1906 102),Z5506,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6584,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3710,Z7296,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1130 24),Z4901,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2144,Z5984,Z2144,Z2144⟩,⟨(R u113 Z2943 113),Z6749,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z582,Z3990,Z7641,Z582⟩,⟨(R u90 Z1340 90),(R Z5080 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u100 Z2276 100),Z6140,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3120,Z6900,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,Z7077,(R u1 Z43 1)⟩,⟨(R u79 Z751 79),Z4452,Z7811,(R u79 Z751 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5349 u86 86),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2527 113),(R Z6455 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3547,Z7226,(R u65 Z238 65)⟩,⟨(R u24 Z981 24),Z4769,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1978,(R Z5703 u48 48),Z1978,Z1978⟩,⟨(R u113 Z2739 113),Z6628,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,(R Z7378 u104 104),(R u65 Z450 65)⟩,⟨(R u24 Z1194 24),(R Z4939 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2165,Z6016,Z2165,Z2165⟩,⟨Z2992,Z6774,Z2992,Z2992⟩⟩,⟨⟨Z608,Z4096,Z7673,Z608⟩,⟨(R Z1392 u95 95),Z5124,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2319,Z6184,Z2319,Z2319⟩,⟨Z3182,(R Z6925 u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3365,Z7127,(R u65 Z116 65)⟩,⟨(R u79 Z793 79),(R Z4636 u48 48),Z7845,(R u79 Z793 79)⟩,⟨Z1765,(R (R Z5399 u48 48) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6504,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3596,Z7243,(R u102 Z291 102)⟩,⟨Z1031,(R Z4796 u86 86),Z1031,Z1031⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z5838,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z2790,Z6668,Z2790,Z2790⟩⟩,⟨⟨Z492,Z3842,(R Z7437 u104 104),Z492⟩,⟨(R u90 Z1265 90),Z4986,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2193,(R Z6064 u98 98),Z2193,Z2193⟩,⟨(R u63 Z3025 63),Z6821,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4160,Z7711,(R u79 Z648 79)⟩,⟨Z1428,(R Z5202 u86 86),Z1428,Z1428⟩,⟨Z2358,Z6219,Z2358,Z2358⟩,⟨Z3212,(R Z6972 u98 98),Z3212,Z3212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3242 63),(R Z7020 u104 104),(R u1 Z7 1)⟩,⟨Z704,(R Z4256 u86 86),(R Z7744 u98 98),Z704⟩,⟨(R Z1494 u95 95),Z5257,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u102 Z2392 102),Z6291,(R u102 Z2392 102),(R u102 Z2392 102)⟩⟩,⟨⟨(R u100 Z174 100),Z3451,Z7159,(R u100 Z174 100)⟩,⟨(R Z913 u86 86),(R Z4712 u48 48),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),Z5491,(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨(R u113 Z2635 113),(R Z6555 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3684,(R Z7272 u104 104),(R u24 Z359 24)⟩,⟨(R u24 Z1087 24),(R Z4879 u48 48),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2131,Z5874,Z2131,Z2131⟩,⟨(R u24 Z2874 24),Z6729,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z551 79),Z3881,(R Z7592 u98 98),(R u79 Z551 79)⟩,⟨(R u90 Z1328 90),Z5058,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2246,Z6108,Z2246,Z2246⟩,⟨(R Z3097 u52 52),Z6873,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3266 63),Z7047,(R u65 Z30 65)⟩,⟨(R u15 Z730 15),Z4348,(R Z7781 u104 104),(R u15 Z730 15)⟩,⟨(R u96 (R u90 Z1538 90) 96),(R Z5315 u86 86),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨Z2503,(R Z6412 u98 98),Z2503,Z2503⟩⟩,⟨⟨(R u1 Z200 1),Z3498,(R Z7192 u98 98),(R u1 Z200 1)⟩,⟨Z964,(R Z4747 u48 48),Z964,Z964⟩,⟨Z1913,Z5638,Z1913,Z1913⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6596,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3722,Z7332,(R u1 Z411 1)⟩,⟨Z1174,Z4906,Z1174,Z1174⟩,⟨Z2148,(R Z5992 u98 98),Z2148,Z2148⟩,⟨(R u113 Z2953 113),(R Z6754 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z588,(R Z4034 u48 48),(R Z7648 u98 98),Z588⟩,⟨Z1356,(R Z5085 u86 86),Z1356,Z1356⟩,⟨Z2281,Z6148,Z2281,Z2281⟩,⟨(R u63 Z3140 63),Z6905,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3321,Z7106,(R u65 Z63 65)⟩,⟨Z758,Z4468,(R Z7821 u104 104),Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5358 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z6464,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z261,Z3559,Z7230,Z261⟩,⟨Z999,Z4777,Z999,Z999⟩,⟨Z1990,(R Z5819 u48 48),Z1990,Z1990⟩,⟨Z2750,(R Z6636 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z466,Z3765,Z7422,Z466⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R Z4948 u48 48) u86 86),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2172,Z6028,Z2172,Z2172⟩,⟨(R u90 Z3001 90),Z6781,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z613,(R Z4105 u48 48),Z7680,Z613⟩,⟨Z1403,Z5175,Z1403,Z1403⟩,⟨Z2329,(R Z6195 u98 98),Z2329,Z2329⟩,⟨Z3194,(R Z6936 u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,(R Z7131 u98 98),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4656,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u36 36),(R (R Z5404 u48 48) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2551 49),Z6512,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3633,(R Z7248 u98 98),(R u15 Z309 15)⟩,⟨Z1048,Z4805,Z1048,Z1048⟩,⟨Z2084,(R Z5848 u48 48),Z2084,Z2084⟩,⟨(R Z2801 u86 86),Z6676,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z498,Z3854,(R (R Z7446 u98 98) u104 104),Z498⟩,⟨Z1277,Z5000,Z1277,Z1277⟩,⟨Z2212,Z6072,Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6825,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4174 u48 48),(R Z7717 u104 104),(R u79 Z659 79)⟩,⟨(R u90 Z1434 90),(R Z5206 u86 86),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2373 u38 38),Z6231,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3217,Z6981,Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3249 127),Z7029,(R u1 Z18 1)⟩,⟨Z711,(R (R Z4298 u48 48) u86 86),(R (R Z7750 u98 98) u104 104),Z711⟩,⟨(R Z1499 u95 95),(R Z5294 u48 48),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2401,(R Z6312 u98 98),Z2401,Z2401⟩⟩,⟨⟨Z179,Z3458,Z7166,Z179⟩,⟨Z926,(R Z4720 u48 48),Z926,Z926⟩,⟨(R Z1893 u38 38),Z5497,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 Z2680 116),(R Z6567 u98 98),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u24 Z370 24),Z3691,(R Z7277 u104 104),(R u24 Z370 24)⟩,⟨(R u24 Z1091 24),(R Z4885 u48 48),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨(R u116 Z2896 116),Z6736,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z562,Z3885,Z7611,Z562⟩,⟨(R u90 Z1332 90),Z5066,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2264 u36 36) u48 48),Z6123,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u116 Z3108 116),Z6884,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3293 127),Z7052,Z35⟩,⟨(R u15 Z741 15),Z4362,Z7790,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5322 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6423 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z218,Z3505,Z7196,Z218⟩,⟨Z969,Z4751,Z969,Z969⟩,⟨(R u102 Z1959 102),(R Z5647 u48 48),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2706 49),(R Z6603 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z429,Z3729,Z7342,Z429⟩,⟨(R (R Z1180 u88 88) u95 95),Z4922,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2152,Z6000,Z2152,Z2152⟩,⟨Z2961,Z6758,Z2961,Z2961⟩⟩,⟨⟨Z595,Z4046,Z7655,Z595⟩,⟨Z1371,Z5095,Z1371,Z1371⟩,⟨(R u100 Z2286 100),Z6156,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3154 127),Z6909,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3327,Z7110,(R u65 Z69 65)⟩,⟨(R u79 Z785 79),Z4496,(R Z7828 u104 104),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5362 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6480,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3575,Z7234,(R Z272 u38 38)⟩,⟨(R u116 Z1006 116),Z4783,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2022,Z5826,Z2022,Z2022⟩,⟨Z2768,(R Z6648 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R Z482 u26 26),Z3792,(R Z7427 u104 104),(R Z482 u26 26)⟩,⟨Z1235,Z4953,Z1235,Z1235⟩,⟨Z2181,Z6036,Z2181,Z2181⟩,⟨(R u90 Z3006 90),Z6789,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z617,Z4116,Z7687,Z617⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z5187 u48 48),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2342,Z6203,Z2342,Z2342⟩,⟨Z3198,Z6944,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z139,Z3408,(R Z7136 u98 98),Z139⟩,⟨(R u113 (R u65 Z856 65) 113),Z4668,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1796 100),(R (R Z5414 u48 48) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2572 113),Z6532,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3641,(R Z7252 u98 98),(R u79 Z328 79)⟩,⟨(R Z1071 u86 86),Z4810,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2108,Z5855,Z2108,Z2108⟩,⟨(R u63 Z2826 63),Z6696,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z502 90),Z3861,(R Z7469 u104 104),(R u90 Z502 90)⟩,⟨(R u90 Z1316 90),Z5039,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2219,Z6080,Z2219,Z2219⟩,⟨(R u127 Z3061 127),(R Z6832 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z676,Z4188,Z7722,Z676⟩,⟨(R u96 Z1438 96),(R Z5218 u48 48),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2380,Z6248,Z2380,Z2380⟩,⟨Z3222,(R Z6985 u104 104),Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3254 127),Z7038,(R u65 Z22 65)⟩,⟨Z717,(R Z4308 u86 86),(R Z7755 u98 98),Z717⟩,⟨Z1510,(R Z5303 u48 48),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6328,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u100 Z183 100),Z3465,Z7176,(R u100 Z183 100)⟩,⟨Z948,Z4732,Z948,Z948⟩,⟨(R u102 Z1899 102),Z5502,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 Z2684 116),(R Z6575 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z400 u88 88),Z3701,Z7286,(R Z400 u88 88)⟩,⟨Z1095,(R Z4894 u48 48),Z1095,Z1095⟩,⟨Z2140,Z5964,Z2140,Z2140⟩,⟨(R u49 Z2921 49),Z6743,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z576,Z3982,Z7626,Z576⟩,⟨(R u90 Z1336 90),Z5072,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u100 Z2270 100),(R Z6132 u98 98),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3113,(R Z6891 u98 98),Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R u96 Z3297 96) 127),Z7063,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4424,(R Z7802 u104 104),(R u79 Z746 79)⟩,⟨(R u96 Z1645 96),(R Z5326 u86 86),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2518 49),Z6436,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3521,Z7201,(R u65 Z227 65)⟩,⟨Z973,Z4761,Z973,Z973⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5696,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u113 Z2731 113),Z6612,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3737,(R Z7357 u98 98),(R u65 Z441 65)⟩,⟨(R u24 Z1186 24),Z4934,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2156,Z6008,Z2156,Z2156⟩,⟨Z2982,Z6763,Z2982,Z2982⟩⟩,⟨⟨Z604,Z4062,(R Z7668 u104 104),Z604⟩,⟨Z1382,Z5099,Z1382,Z1382⟩,⟨Z2300,Z6168,Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z6915,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3353,Z7114,(R u1 Z92 1)⟩,⟨(R u79 Z789 79),Z4624,Z7836,(R u79 Z789 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5394 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2539 113),(R Z6495 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3589,Z7239,(R u102 Z282 102)⟩,⟨(R u116 Z1016 116),(R Z4791 u86 86),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R Z2028 u104 104),Z5831,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2779 u38 38),Z6656,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z486,Z3816,Z7433,Z486⟩,⟨(R Z1259 u26 26),(R Z4962 u48 48),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2187 u98 98),Z6055,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u90 Z3011 90),Z6817,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4130,(R Z7692 u98 98),(R u15 Z634 15)⟩,⟨(R u90 Z1424 90),(R Z5195 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2347,Z6211,Z2347,Z2347⟩,⟨Z3203,Z6966,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z158,Z3417,Z7147,Z158⟩,⟨Z877,(R Z4680 u48 48),Z877,Z877⟩,⟨(R u100 Z1800 100),(R Z5439 u48 48),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2610 49),(R Z6540 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3649,(R Z7258 u104 104),(R u79 Z340 79)⟩,⟨(R u24 Z1078 24),(R Z4834 u48 48),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2115,(R Z5859 u48 48),Z2115,Z2115⟩,⟨(R u127 Z2841 127),Z6713,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3868,Z7479,(R u15 Z518 15)⟩,⟨(R u90 Z1320 90),(R Z5043 u48 48),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2231,Z6093,Z2231,Z2231⟩,⟨Z3071,(R Z6842 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z690,Z4196,(R (R Z7734 u98 98) u104 104),Z690⟩,⟨Z1466,(R Z5243 u48 48),Z1466,Z1466⟩,⟨Z2384,Z6264,Z2384,Z2384⟩,⟨Z3226,Z6991,Z3226,Z3226⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3233 63),(R Z7000 u98 98),(R u1 Z4 1)⟩,⟨Z696,Z4242,(R (R Z7741 u98 98) u104 104),Z696⟩,⟨Z1481,(R Z5254 u48 48),Z1481,Z1481⟩,⟨(R u102 Z2389 102),Z6276,(R u102 Z2389 102),(R u102 Z2389 102)⟩⟩,⟨⟨(R Z166 u36 36),Z3434,(R Z7156 u104 104),(R Z166 u36 36)⟩,⟨(R Z889 u26 26),(R Z4696 u48 48),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u100 Z1853 100),(R Z5484 u48 48),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6548 u98 98),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z349,Z3666,Z7267,Z349⟩,⟨Z1083,Z4876,Z1083,Z1083⟩,⟨Z2125,(R Z5869 u48 48),Z2125,Z2125⟩,⟨(R u127 Z2852 127),(R Z6721 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z544 79),Z3878,Z7586,(R u79 Z544 79)⟩,⟨(R u90 Z1325 90),(R Z5053 u48 48),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2241,Z6103,Z2241,Z2241⟩,⟨Z3094,(R Z6864 u104 104),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 (R Z3263 u95 95) 127),Z7044,(R u65 Z27 65)⟩,⟨Z722,Z4324,(R Z7765 u98 98),Z722⟩,⟨(R u90 Z1532 90),Z5311,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2493,Z6348,Z2493,Z2493⟩⟩,⟨⟨Z188,Z3493,Z7186,Z188⟩,⟨Z960,Z4743,Z960,Z960⟩,⟨(R u102 Z1907 102),Z5507,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6587,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3716,Z7302,(R (R Z405 u88 88) u104 104)⟩,⟨Z1167,Z4902,Z1167,Z1167⟩,⟨Z2145,Z5987,Z2145,Z2145⟩,⟨(R u113 Z2946 113),Z6751,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z585,Z3992,(R (R Z7645 u98 98) u104 104),Z585⟩,⟨Z1341,(R Z5081 u86 86),Z1341,Z1341⟩,⟨(R u100 Z2277 100),(R Z6143 u104 104),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3124,Z6901,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,Z7080,(R u1 Z44 1)⟩,⟨(R u79 Z753 79),(R Z4456 u48 48),Z7814,(R u79 Z753 79)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z5350 u86 86),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2528 113),(R Z6456 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3551,Z7227,(R u65 Z239 65)⟩,⟨(R u24 Z982 24),Z4771,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1980,(R Z5704 u48 48),Z1980,Z1980⟩,⟨(R u113 Z2743 113),(R Z6631 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3746,Z7387,(R u65 Z452 65)⟩,⟨(R u24 Z1195 24),(R Z4940 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2166,Z6023,Z2166,Z2166⟩,⟨Z2994,Z6775,Z2994,Z2994⟩⟩,⟨⟨Z610,Z4098,Z7674,Z610⟩,⟨(R Z1393 u95 95),Z5167,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2326,Z6188,Z2326,Z2326⟩,⟨Z3186,Z6930,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3370,(R Z7128 u98 98),(R u65 Z117 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4644,Z7848,(R u96 (R u79 Z794 79) 96)⟩,⟨Z1782,(R Z5400 u86 86),Z1782,Z1782⟩,⟨(R u49 Z2548 49),(R Z6507 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3613,Z7244,(R Z294 u86 86)⟩,⟨Z1032,(R Z4797 u86 86),Z1032,Z1032⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5839 u48 48),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),Z6669,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u90 Z495 90),Z3847,Z7439,(R u90 Z495 90)⟩,⟨(R u90 Z1267 90),(R Z4987 u48 48),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2197,Z6067,Z2197,Z2197⟩,⟨(R u63 Z3037 63),(R Z6822 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4164,(R Z7713 u104 104),(R u79 Z656 79)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5203 u86 86),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2367,Z6220,Z2367,Z2367⟩,⟨Z3213,(R Z6975 u104 104),Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3244 63),(R Z7021 u104 104),(R u1 Z8 1)⟩,⟨Z705,(R Z4284 u86 86),(R Z7747 u98 98),Z705⟩,⟨(R Z1495 u95 95),(R Z5288 u48 48),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2393,Z6292,Z2393,Z2393⟩⟩,⟨⟨Z175,Z3452,Z7162,Z175⟩,⟨Z917,(R Z4714 u48 48),Z917,Z917⟩,⟨Z1871,Z5492,Z1871,Z1871⟩,⟨(R u113 Z2636 113),(R Z6556 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3688,(R Z7273 u104 104),(R u24 Z365 24)⟩,⟨(R u24 Z1088 24),Z4880,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2133,Z5886,Z2133,Z2133⟩,⟨(R u24 Z2875 24),Z6731,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z555 79),Z3882,(R Z7595 u98 98),(R u79 Z555 79)⟩,⟨(R u90 Z1329 90),Z5060,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2252,Z6112,Z2252,Z2252⟩,⟨(R u116 Z3099 116),Z6876,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3269 63),Z7048,(R u65 Z31 65)⟩,⟨(R u15 Z734 15),(R Z4354 u48 48),Z7782,(R u15 Z734 15)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5319 u86 86),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R Z2504 u104 104),Z6415,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3500,Z7193,(R u1 Z201 1)⟩,⟨Z965,Z4748,Z965,Z965⟩,⟨Z1917,(R Z5639 u48 48),Z1917,Z1917⟩,⟨(R u116 Z2695 116),Z6597,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3724,(R Z7336 u104 104),(R u1 Z414 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4914,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2149,Z5995,Z2149,Z2149⟩,⟨(R u113 Z2955 113),Z6755,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z590,(R Z4036 u48 48),(R Z7650 u98 98),Z590⟩,⟨Z1364,(R Z5086 u86 86),Z1364,Z1364⟩,⟨(R u100 Z2282 100),Z6151,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u127 Z3151 127),Z6906,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3324,Z7107,(R u65 Z64 65)⟩,⟨(R u15 Z759 15),Z4484,(R Z7822 u104 104),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5359 u48 48) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6467 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3560,(R Z7231 u104 104),(R Z269 u38 38)⟩,⟨(R u116 Z1000 116),(R Z4780 u48 48),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2002,Z5823,Z2002,Z2002⟩,⟨Z2753,(R Z6639 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z472,Z3773,Z7423,Z472⟩,⟨(R u24 Z1205 24),(R Z4949 u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2174,Z6031,Z2174,Z2174⟩,⟨Z3002,Z6782,Z3002,Z3002⟩⟩,⟨⟨Z614,(R Z4107 u48 48),Z7681,Z614⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨Z2330,(R Z6196 u98 98),Z2330,Z2330⟩,⟨Z3195,Z6937,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3378,(R Z7132 u98 98),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4658 u48 48),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),(R (R Z5408 u48 48) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6516,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3635,(R Z7249 u98 98),(R u15 Z315 15)⟩,⟨Z1063,Z4806,Z1063,Z1063⟩,⟨Z2104,(R Z5849 u48 48),Z2104,Z2104⟩,⟨Z2806,Z6684,Z2806,Z2806⟩⟩,⟨⟨(R u90 Z499 90),Z3858,(R Z7448 u98 98),(R u90 Z499 90)⟩,⟨Z1280,(R Z5032 u48 48),Z1280,Z1280⟩,⟨Z2214,(R Z6075 u104 104),Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6827,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4176 u48 48),Z7718,(R u79 Z660 79)⟩,⟨(R u90 Z1435 90),(R Z5207 u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u102 Z2376 102),Z6232,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3218,(R Z6982 u98 98),Z3218,Z3218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3250 127),Z7030,(R u65 Z19 65)⟩,⟨Z714,(R (R Z4300 u48 48) u86 86),(R (R Z7752 u98 98) u104 104),Z714⟩,⟨Z1500,Z5295,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6315,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u100 Z180 100),Z3460,Z7169,(R u100 Z180 100)⟩,⟨Z937,Z4724,Z937,Z937⟩,⟨(R Z1894 u38 38),(R Z5499 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6568 u98 98),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u24 Z372 24),Z3694,Z7278,(R u24 Z372 24)⟩,⟨(R u24 Z1092 24),Z4886,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2137,Z5959,Z2137,Z2137⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6738 u98 98),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z565,Z3886,(R Z7613 u104 104),Z565⟩,⟨(R u90 Z1333 90),(R Z5069 u48 48),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2265 u48 48),Z6124,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3109,Z6886,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R u96 Z3294 96) 127),Z7056,(R u1 Z36 1)⟩,⟨(R u79 Z742 79),Z4364,Z7793,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5323 u48 48) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6424 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,Z7197,(R u65 Z221 65)⟩,⟨Z970,(R Z4752 u86 86),Z970,Z970⟩,⟨(R u102 Z1960 102),(R Z5683 u48 48),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2707 49),(R Z6604 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3730,Z7351,(R u65 Z434 65)⟩,⟨(R Z1181 u95 95),Z4925,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2153,(R Z6003 u104 104),Z2153,Z2153⟩,⟨Z2965,Z6759,Z2965,Z2965⟩⟩,⟨⟨Z599,Z4048,Z7656,Z599⟩,⟨Z1375,Z5096,Z1375,Z1375⟩,⟨Z2287,Z6163,Z2287,Z2287⟩,⟨(R u127 Z3162 127),(R Z6910 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3328,(R Z7111 u104 104),(R Z87 u98 98)⟩,⟨(R u79 Z786 79),(R Z4498 u48 48),(R Z7829 u104 104),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5390 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6488,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3579,Z7236,(R Z273 u38 38)⟩,⟨Z1010,(R Z4784 u86 86),Z1010,Z1010⟩,⟨(R Z2024 u104 104),Z5827,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2776 u38 38),(R Z6651 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z483 u26 26),Z3810,Z7429,(R Z483 u26 26)⟩,⟨Z1247,Z4954,Z1247,Z1247⟩,⟨(R Z2183 u98 98),Z6040,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u90 Z3007 90),Z6791,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z618,Z4120,(R Z7688 u98 98),Z618⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5188 u48 48),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2343,Z6204,Z2343,Z2343⟩,⟨Z3199,Z6945,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z141,Z3412,Z7139,Z141⟩,⟨(R u113 (R u65 Z857 65) 113),Z4672,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1797 100),(R Z5415 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2574 113),(R Z6535 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3642,(R Z7253 u98 98),(R u79 Z331 79)⟩,⟨(R Z1072 u86 86),Z4811,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2110,Z5856,Z2110,Z2110⟩,⟨(R u127 Z2834 127),Z6700,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z504 90),Z3863,(R Z7470 u104 104),(R u90 Z504 90)⟩,⟨(R u90 Z1317 90),Z5040,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2224,Z6083,Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z6834,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z682,(R Z4190 u86 86),Z7723,Z682⟩,⟨(R u96 Z1439 96),Z5219,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2381,Z6252,Z2381,Z2381⟩,⟨Z3223,Z6986,Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3255 127),Z7040,(R u65 Z23 65)⟩,⟨Z718,(R Z4310 u86 86),(R Z7758 u98 98),Z718⟩,⟨Z1520,(R Z5307 u48 48),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6332,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z184,Z3467,Z7177,Z184⟩,⟨Z949,Z4734,Z949,Z949⟩,⟨(R u102 Z1900 102),(R Z5503 u48 48),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6576 u104 104),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R Z401 u104 104),Z3703,Z7288,(R Z401 u104 104)⟩,⟨Z1096,(R Z4898 u48 48),Z1096,Z1096⟩,⟨Z2141,Z5980,Z2141,Z2141⟩,⟨(R u49 Z2930 49),Z6746,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z579,Z3984,Z7629,Z579⟩,⟨(R u90 Z1337 90),(R Z5073 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u100 Z2273 100),Z6135,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u116 Z3114 116),(R Z6894 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3298 127),Z7067,(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4440,Z7803,(R u79 Z747 79)⟩,⟨(R u96 Z1648 96),(R Z5345 u86 86),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2524 49),Z6444,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3524,Z7216,(R u65 Z232 65)⟩,⟨(R u24 Z975 24),(R Z4764 u48 48),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z5698 u48 48),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u113 Z2732 113),Z6616,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R Z7360 u98 98),(R u65 Z446 65)⟩,⟨(R u24 Z1188 24),Z4935,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2159,Z6011,Z2159,Z2159⟩,⟨(R Z2989 u26 26),Z6767,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z605,Z4072,(R Z7669 u104 104),Z605⟩,⟨(R Z1388 u95 95),Z5100,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2302,Z6172,Z2302,Z2302⟩,⟨(R u127 Z3166 127),Z6916,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3355,Z7116,(R u1 Z100 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4628,Z7839,(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5395 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2540 113),(R Z6496 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z284,Z3591,Z7240,Z284⟩,⟨(R Z1017 u88 88),(R Z4792 u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2029,(R Z5832 u48 48),Z2029,Z2029⟩,⟨Z2781,Z6659,Z2781,Z2781⟩⟩,⟨⟨(R u90 Z488 90),Z3817,(R Z7434 u98 98),(R u90 Z488 90)⟩,⟨(R Z1260 u26 26),Z4963,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2188 u98 98),Z6056,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3012,Z6818,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z645 79),Z4132,(R Z7695 u98 98),(R u79 Z645 79)⟩,⟨(R u96 Z1425 96),(R Z5196 u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2348,Z6212,Z2348,Z2348⟩,⟨Z3208,Z6969,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z162,Z3418,Z7151,Z162⟩,⟨(R Z885 u26 26),Z4684,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1808,Z5447,Z1808,Z1808⟩,⟨(R Z2619 u52 52),(R (R Z6541 u98 98) u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u79 Z341 79),Z3651,Z7260,(R u79 Z341 79)⟩,⟨(R u24 Z1079 24),Z4835,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2116,Z5862,Z2116,Z2116⟩,⟨(R u127 Z2846 127),Z6714,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3873,Z7481,(R u15 Z519 15)⟩,⟨(R u90 Z1321 90),Z5045,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2236,Z6095,Z2236,Z2236⟩,⟨Z3083,(R Z6843 u98 98),Z3083,Z3083⟩⟩,⟨⟨Z691,Z4204,(R Z7736 u98 98),Z691⟩,⟨Z1470,Z5244,Z1470,Z1470⟩,⟨(R u102 Z2385 102),(R Z6267 u104 104),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3227,(R Z6992 u98 98),Z3227,Z3227⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3235 63),(R Z7002 u104 104),(R u1 Z5 1)⟩,⟨Z697,Z4244,(R Z7742 u98 98),Z697⟩,⟨Z1482,Z5255,Z1482,Z1482⟩,⟨Z2390,Z6280,Z2390,Z2390⟩⟩,⟨⟨(R Z167 u36 36),Z3437,(R Z7157 u104 104),(R Z167 u36 36)⟩,⟨(R u90 Z904 90),Z4704,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5488,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2633 113),(R Z6551 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z353,Z3668,Z7270,Z353⟩,⟨Z1085,Z4877,Z1085,Z1085⟩,⟨Z2128,(R Z5870 u48 48),Z2128,Z2128⟩,⟨Z2855,(R Z6724 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z545 79),Z3879,Z7587,(R u79 Z545 79)⟩,⟨(R u90 Z1326 90),Z5056,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2242,Z6104,Z2242,Z2242⟩,⟨(R Z3095 u52 52),(R Z6867 u104 104),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3264,Z7045,(R u65 Z28 65)⟩,⟨Z723,Z4342,(R Z7768 u98 98),Z723⟩,⟨(R u90 Z1533 90),Z5312,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2501 u104 104),Z6404,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨Z194,Z3495,Z7190,Z194⟩,⟨Z961,Z4744,Z961,Z961⟩,⟨Z1911,Z5508,Z1911,Z1911⟩,⟨(R u116 Z2691 116),Z6588,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z406,Z3718,Z7305,Z406⟩,⟨Z1168,Z4904,Z1168,Z1168⟩,⟨Z2146,Z5988,Z2146,Z2146⟩,⟨(R u113 Z2947 113),Z6752,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z586,Z4017,(R Z7646 u98 98),Z586⟩,⟨Z1343,(R Z5082 u86 86),Z1343,Z1343⟩,⟨(R u100 Z2279 100),(R Z6144 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u63 Z3127 63),Z6902,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,Z7081,(R u1 Z45 1)⟩,⟨(R u79 Z755 79),Z4460,(R Z7818 u104 104),(R u79 Z755 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5351 u86 86),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2529 113),Z6460,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z244,Z3553,(R Z7228 u98 98),Z244⟩,⟨Z984,Z4772,Z984,Z984⟩,⟨Z1983,Z5817,Z1983,Z1983⟩,⟨(R u113 Z2744 113),(R Z6632 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z455,Z3756,Z7388,Z455⟩,⟨(R u24 Z1198 24),(R Z4944 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2168,Z6024,Z2168,Z2168⟩,⟨(R u90 Z2995 90),Z6777,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z611,Z4100,Z7677,Z611⟩,⟨Z1394,(R Z5168 u48 48),Z1394,Z1394⟩,⟨Z2327,Z6191,Z2327,Z2327⟩,⟨Z3188,Z6934,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,(R Z7129 u98 98),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4648,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,(R Z5401 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2549 49),(R Z6508 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z300,Z3620,Z7246,Z300⟩,⟨Z1037,(R Z4798 u86 86),Z1037,Z1037⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z5843 u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u102 Z2793 102),Z6672,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z496,Z3848,Z7442,Z496⟩,⟨(R u90 Z1268 90),Z4995,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2203,Z6068,Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z6823,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4168,(R Z7714 u104 104),(R u79 Z657 79)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z5204 u48 48) u86 86),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6227,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3214,Z6977,Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3247 63),Z7022,(R u1 Z9 1)⟩,⟨Z708,(R Z4288 u86 86),(R (R Z7748 u98 98) u104 104),Z708⟩,⟨(R Z1496 u95 95),Z5289,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u102 Z2394 102),Z6300,(R u102 Z2394 102),(R u102 Z2394 102)⟩⟩,⟨⟨(R u100 Z176 100),Z3454,Z7163,(R u100 Z176 100)⟩,⟨Z922,(R Z4716 u48 48),Z922,Z922⟩,⟨Z1886,Z5493,Z1886,Z1886⟩,⟨(R u116 Z2678 116),(R Z6563 u98 98),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z366,Z3689,(R Z7274 u104 104),Z366⟩,⟨(R u24 Z1089 24),Z4882,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2134,Z5918,Z2134,Z2134⟩,⟨(R u24 Z2879 24),Z6732,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u79 Z556 79),Z3883,(R Z7596 u98 98),(R u79 Z556 79)⟩,⟨(R u90 Z1330 90),Z5061,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2258,Z6119,Z2258,Z2258⟩,⟨(R u116 Z3105 116),Z6877,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3291 127),Z7049,(R u65 Z32 65)⟩,⟨(R u15 Z737 15),(R Z4356 u48 48),Z7783,(R u15 Z737 15)⟩,⟨(R u96 Z1542 96),(R Z5320 u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2505 u104 104),Z6416,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u1 Z206 1),Z3501,Z7194,(R u1 Z206 1)⟩,⟨Z966,Z4749,Z966,Z966⟩,⟨Z1923,Z5640,Z1923,Z1923⟩,⟨Z2700,Z6599,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z415 1),Z3725,Z7338,(R u1 Z415 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4917 u48 48),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2150,Z5996,Z2150,Z2150⟩,⟨(R u113 Z2956 113),Z6756,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z593,Z4040,(R Z7651 u98 98),Z593⟩,⟨Z1366,(R Z5087 u86 86),Z1366,Z1366⟩,⟨(R u100 Z2283 100),Z6152,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u127 Z3152 127),(R Z6907 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,(R Z7108 u98 98),(R u65 Z66 65)⟩,⟨(R u15 Z760 15),Z4488,(R Z7823 u104 104),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5360 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),Z6472,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3561,Z7232,(R Z270 u38 38)⟩,⟨Z1004,Z4781,Z1004,Z1004⟩,⟨Z2015,(R Z5824 u48 48),Z2015,Z2015⟩,⟨Z2755,(R Z6640 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R Z480 u26 26),Z3787,(R Z7424 u98 98),(R Z480 u26 26)⟩,⟨(R (R u24 Z1206 24) u32 32),(R Z4950 u86 86),(R (R u24 Z1206 24) u32 32),(R (R u24 Z1206 24) u32 32)⟩,⟨Z2175,Z6032,Z2175,Z2175⟩,⟨(R u90 Z3004 90),(R Z6783 u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z615,(R Z4108 u48 48),Z7683,Z615⟩,⟨Z1414,(R Z5179 u48 48),Z1414,Z1414⟩,⟨Z2339,Z6199,Z2339,Z2339⟩,⟨Z3196,(R Z6939 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3380,(R Z7133 u98 98),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4660 u48 48),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z5412 u48 48) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6520,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u15 Z318 15),Z3637,(R (R Z7250 u98 98) u104 104),(R u15 Z318 15)⟩,⟨Z1064,Z4808,Z1064,Z1064⟩,⟨Z2105,Z5850,Z2105,Z2105⟩,⟨(R u63 Z2814 63),Z6687,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z500,Z3859,(R Z7449 u98 98),Z500⟩,⟨Z1287,Z5036,Z1287,Z1287⟩,⟨Z2217,(R Z6076 u104 104),Z2217,Z2217⟩,⟨(R u127 Z3056 127),Z6828,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,Z4180,Z7719,Z669⟩,⟨(R u90 Z1436 90),Z5215,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2377,Z6236,Z2377,Z2377⟩,⟨Z3220,Z6983,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3251 127),Z7036,(R u65 Z20 65)⟩,⟨Z715,(R Z4302 u86 86),(R (R Z7753 u98 98) u104 104),Z715⟩,⟨Z1508,Z5297,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6319,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z181,Z3462,Z7172,Z181⟩,⟨Z940,Z4726,Z940,Z940⟩,⟨(R Z1896 u38 38),Z5500,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u116 Z2682 116),Z6571,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z380,Z3696,Z7283,Z380⟩,⟨Z1093,Z4888,Z1093,Z1093⟩,⟨Z2138,Z5960,Z2138,Z2138⟩,⟨Z2912,(R Z6741 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z569,Z3915,(R Z7614 u104 104),Z569⟩,⟨(R u90 Z1334 90),Z5070,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2266 u36 36),Z6128,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u116 Z3111 116),Z6889,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3295 127),(R Z7058 u98 98),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),Z4366,(R Z7798 u104 104),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5324 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),Z6428,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3517,Z7198,(R u65 Z225 65)⟩,⟨(R u24 Z971 24),Z4753,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1970 102),(R Z5689 u48 48),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2719 49),Z6608,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3733,(R (R Z7355 u98 98) u104 104),(R u65 Z437 65)⟩,⟨(R u24 Z1183 24),Z4930,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2154,(R Z6004 u104 104),Z2154,Z2154⟩,⟨Z2977,Z6760,Z2977,Z2977⟩⟩,⟨⟨Z601,Z4052,Z7662,Z601⟩,⟨Z1376,Z5097,Z1376,Z1376⟩,⟨(R u100 Z2288 100),Z6164,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3163 127),Z6911,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z88,Z3351,Z7112,Z88⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4500 u48 48),(R Z7832 u104 104),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5392 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6491,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z275,Z3581,Z7237,Z275⟩,⟨(R u116 Z1011 116),(R Z4786 u86 86),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R Z2025 u104 104),(R Z5828 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2777 u38 38),(R Z6652 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z484 u26 26),Z3811,Z7430,(R Z484 u26 26)⟩,⟨Z1248,Z4958,Z1248,Z1248⟩,⟨(R Z2184 u98 98),Z6044,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u90 Z3009 90),Z6806,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4124,(R (R Z7690 u98 98) u104 104),(R u15 Z621 15)⟩,⟨(R u90 Z1422 90),(R Z5189 u48 48),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2344,(R Z6207 u104 104),Z2344,Z2344⟩,⟨Z3200,Z6960,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z146,Z3413,Z7144,Z146⟩,⟨Z864,Z4676,Z864,Z864⟩,⟨(R u100 Z1798 100),(R Z5416 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2576 113),(R Z6536 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3644,(R Z7255 u98 98),(R u79 Z334 79)⟩,⟨(R Z1074 u86 86),Z4812,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2112,(R Z5857 u48 48),Z2112,Z2112⟩,⟨(R u127 Z2837 127),Z6711,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u90 Z505 90),Z3864,(R Z7472 u104 104),(R u90 Z505 90)⟩,⟨(R u90 Z1318 90),Z5041,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2229,Z6084,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z6837,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,(R Z4192 u86 86),Z7725,Z688⟩,⟨Z1447,Z5220,Z1447,Z1447⟩,⟨(R u102 Z2382 102),(R Z6256 u98 98),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3224,Z6987,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3257 127),Z7041,(R u65 Z24 65)⟩,⟨Z719,Z4318,(R Z7759 u98 98),Z719⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5308 u48 48),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6336,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u100 Z185 100),Z3488,(R Z7181 u104 104),(R u100 Z185 100)⟩,⟨Z950,(R Z4735 u86 86),Z950,Z950⟩,⟨(R u102 Z1901 102),(R Z5504 u48 48),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6579,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3704,Z7289,(R (R Z402 u88 88) u104 104)⟩,⟨Z1101,(R Z4899 u48 48),Z1101,Z1101⟩,⟨Z2142,Z5981,Z2142,Z2142⟩,⟨(R u49 Z2932 49),Z6747,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z580,(R Z3986 u86 86),Z7632,Z580⟩,⟨(R u90 Z1338 90),(R Z5075 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2274,Z6136,Z2274,Z2274⟩,⟨(R u116 Z3115 116),Z6896,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R u96 Z3299 96) 127),Z7070,(R u1 Z41 1)⟩,⟨(R u79 Z748 79),Z4444,Z7804,(R u79 Z748 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5346 u86 86),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2525 113),Z6448,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3528,(R Z7220 u104 104),(R u65 Z233 65)⟩,⟨(R u24 Z976 24),Z4765,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5699,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u113 Z2733 113),Z6623,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3741,(R Z7361 u98 98),(R u65 Z447 65)⟩,⟨(R u24 Z1189 24),Z4936,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2162,Z6012,Z2162,Z2162⟩,⟨(R Z2990 u26 26),(R Z6769 u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z606,Z4076,(R Z7671 u104 104),Z606⟩,⟨(R Z1389 u95 95),Z5101,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2312,Z6175,Z2312,Z2312⟩,⟨Z3175,Z6917,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,Z7117,(R u1 Z104 1)⟩,⟨(R u79 Z791 79),Z4632,Z7842,(R u79 Z791 79)⟩,⟨(R Z1736 u36 36),(R Z5396 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2541,Z6499,Z2541,Z2541⟩⟩,⟨⟨(R u102 Z286 102),Z3593,(R Z7241 u104 104),(R u102 Z286 102)⟩,⟨Z1023,(R Z4793 u86 86),Z1023,Z1023⟩,⟨Z2040,(R Z5833 u48 48),Z2040,Z2040⟩,⟨(R u102 Z2782 102),Z6660,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z489,Z3823,Z7435,Z489⟩,⟨(R u90 Z1262 90),Z4964,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2189,(R Z6061 u98 98),Z2189,Z2189⟩,⟨Z3018,(R Z6819 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),Z4140,Z7703,(R u79 Z646 79)⟩,⟨(R u96 Z1426 96),(R Z5200 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2354,Z6215,Z2354,Z2354⟩,⟨Z3209,Z6970,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3420,(R Z7152 u104 104),(R Z163 u36 36)⟩,⟨(R Z886 u26 26),Z4688,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1809,(R Z5450 u48 48),Z1809,Z1809⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6543 u98 98) u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3661,Z7263,(R u79 Z343 79)⟩,⟨(R u24 Z1080 24),Z4837,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2119,(R Z5863 u48 48),Z2119,Z2119⟩,⟨(R u127 Z2847 127),Z6716,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3874,Z7482,(R u15 Z531 15)⟩,⟨(R u90 Z1322 90),(R Z5047 u48 48),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2237,Z6096,Z2237,Z2237⟩,⟨Z3087,(R Z6844 u98 98),Z3087,Z3087⟩⟩,⟨⟨Z692,Z4208,(R Z7737 u98 98),Z692⟩,⟨Z1471,Z5245,Z1471,Z1471⟩,⟨Z2386,(R Z6268 u104 104),Z2386,Z2386⟩,⟨Z3228,(R (R Z6994 u98 98) u104 104),Z3228,Z3228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3239 63),(R Z7017 u104 104),(R u1 Z6 1)⟩,⟨Z702,(R Z4254 u86 86),(R Z7743 u98 98),Z702⟩,⟨Z1491,Z5256,Z1491,Z1491⟩,⟨(R u102 Z2391 102),Z6288,(R u102 Z2391 102),(R u102 Z2391 102)⟩⟩,⟨⟨Z173,Z3439,Z7158,Z173⟩,⟨(R u90 Z905 90),Z4708,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5490 u48 48),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u113 Z2634 113),(R Z6552 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3683,Z7271,(R u24 Z356 24)⟩,⟨Z1086,Z4878,Z1086,Z1086⟩,⟨Z2130,(R Z5871 u48 48),Z2130,Z2130⟩,⟨Z2859,Z6726,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z550 79),Z3880,(R (R Z7590 u98 98) u104 104),(R u79 Z550 79)⟩,⟨(R u90 Z1327 90),(R Z5057 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2245,Z6107,Z2245,Z2245⟩,⟨(R Z3096 u52 52),Z6870,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3265 63),(R Z7046 u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z726 15),Z4344,Z7775,(R u15 Z726 15)⟩,⟨Z1536,(R Z5314 u86 86),Z1536,Z1536⟩,⟨(R Z2502 u104 104),Z6408,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3496,Z7191,(R u1 Z195 1)⟩,⟨Z962,Z4746,Z962,Z962⟩,⟨Z1912,(R Z5628 u48 48),Z1912,Z1912⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6595,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,Z7331,(R u1 Z408 1)⟩,⟨Z1171,(R Z4905 u86 86),Z1171,Z1171⟩,⟨Z2147,(R Z5991 u98 98),Z2147,Z2147⟩,⟨(R u113 Z2952 113),Z6753,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z587,Z4024,(R Z7647 u98 98),Z587⟩,⟨Z1355,(R (R Z5084 u48 48) u86 86),Z1355,Z1355⟩,⟨Z2280,Z6147,Z2280,Z2280⟩,⟨(R u63 Z3128 63),Z6904,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3320,Z7095,(R u65 Z62 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4464,(R Z7819 u104 104),(R (R u79 Z757 79) u95 95)⟩,⟨Z1659,(R Z5356 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2530 113),Z6463,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z247,Z3557,Z7229,Z247⟩,⟨(R u24 Z987 24),Z4776,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1989,Z5818,Z1989,Z1989⟩,⟨(R u113 Z2745 113),(R Z6635 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z459,Z3763,Z7391,Z459⟩,⟨(R u24 Z1201 24),(R Z4945 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2169,Z6027,Z2169,Z2169⟩,⟨(R u90 Z2998 90),Z6778,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z612,Z4104,Z7678,Z612⟩,⟨Z1402,(R Z5174 u48 48),Z1402,Z1402⟩,⟨Z2328,Z6192,Z2328,Z2328⟩,⟨Z3189,Z6935,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3373,(R (R Z7130 u98 98) u104 104),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4652,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5402 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2550 49),Z6511,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3632,Z7247,(R u15 Z308 15)⟩,⟨Z1046,Z4800,Z1046,Z1046⟩,⟨Z2083,(R Z5847 u48 48),Z2083,Z2083⟩,⟨(R u102 Z2796 102),Z6675,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u90 Z497 90),Z3849,Z7443,(R u90 Z497 90)⟩,⟨Z1274,(R Z4998 u48 48),Z1274,Z1274⟩,⟨Z2204,Z6071,Z2204,Z2204⟩,⟨(R u127 Z3049 127),Z6824,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4172,(R Z7716 u104 104),(R u79 Z658 79)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5205 u86 86),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6228,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3215,Z6980,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3248 127),Z7026,(R u1 Z12 1)⟩,⟨Z710,(R Z4292 u86 86),(R (R Z7749 u98 98) u104 104),Z710⟩,⟨(R Z1497 u95 95),Z5290,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2397,Z6308,Z2397,Z2397⟩⟩,⟨⟨(R u100 Z177 100),Z3456,Z7165,(R u100 Z177 100)⟩,⟨Z925,(R Z4718 u48 48),Z925,Z925⟩,⟨(R Z1892 u38 38),(R Z5495 u48 48),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z6564 u98 98),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨(R u24 Z369 24),Z3690,(R Z7276 u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1090 24),Z4884,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2135,Z5955,Z2135,Z2135⟩,⟨(R u116 Z2886 116),Z6733,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z557 79),Z3884,Z7604,(R u79 Z557 79)⟩,⟨(R u90 Z1331 90),Z5065,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6120,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u116 Z3106 116),Z6880,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3292 127),Z7051,(R u65 Z34 65)⟩,⟨(R u15 Z739 15),Z4358,Z7786,(R u15 Z739 15)⟩,⟨(R u90 Z1545 90),(R Z5321 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2509 49),Z6420,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3503,(R Z7195 u104 104),(R u1 Z213 1)⟩,⟨Z967,Z4750,Z967,Z967⟩,⟨(R u102 Z1958 102),(R Z5643 u48 48),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2701 49),Z6600,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3726,Z7339,(R u1 Z426 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4921 u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2151,Z5999,Z2151,Z2151⟩,⟨(R u113 Z2958 113),(R Z6757 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z594,Z4044,(R Z7653 u104 104),Z594⟩,⟨Z1369,Z5089,Z1369,Z1369⟩,⟨(R u100 Z2285 100),Z6155,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3153 127),Z6908,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3326,Z7109,(R u65 Z67 65)⟩,⟨(R u15 Z763 15),Z4492,(R Z7826 u104 104),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5361 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z6476,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3572,Z7233,(R Z271 u38 38)⟩,⟨(R u116 Z1005 116),Z4782,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2016,Z5825,Z2016,Z2016⟩,⟨Z2757,(R Z6647 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z481,Z3791,Z7426,Z481⟩,⟨(R (R u24 Z1208 24) u32 32),(R Z4951 u86 86),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2178,Z6035,Z2178,Z2178⟩,⟨Z3005,Z6788,Z3005,Z3005⟩⟩,⟨⟨Z616,Z4112,Z7684,Z616⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5183 u48 48),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2340,Z6200,Z2340,Z2340⟩,⟨Z3197,Z6941,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3405,(R Z7135 u98 98),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4664,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,(R (R Z5413 u48 48) u86 86),Z1791,Z1791⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6528,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3639,(R Z7251 u98 98),(R u15 Z320 15)⟩,⟨(R Z1070 u86 86),(R Z4809 u48 48),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2107,(R Z5853 u48 48),Z2107,Z2107⟩,⟨(R u63 Z2815 63),Z6688,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u90 Z501 90),Z3860,(R Z7451 u98 98),(R u90 Z501 90)⟩,⟨(R u90 Z1315 90),(R Z5038 u48 48),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2218,Z6079,Z2218,Z2218⟩,⟨(R u127 Z3057 127),(R Z6829 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,Z4184,Z7721,Z671⟩,⟨(R u96 Z1437 96),Z5217,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u102 Z2379 102),Z6244,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3221,Z6984,Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3253 127),Z7037,(R u65 Z21 65)⟩,⟨Z716,(R Z4304 u86 86),(R Z7754 u98 98),Z716⟩,⟨Z1509,(R Z5299 u48 48),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u100 Z182 100),Z3463,Z7173,(R u100 Z182 100)⟩,⟨Z941,Z4728,Z941,Z941⟩,⟨Z1897,Z5501,Z1897,Z1897⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6572,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨Z390,Z3697,Z7285,Z390⟩,⟨Z1094,(R Z4890 u48 48),Z1094,Z1094⟩,⟨Z2139,Z5963,Z2139,Z2139⟩,⟨(R u49 Z2920 49),Z6742,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z573,Z3980,(R Z7617 u104 104),Z573⟩,⟨(R u90 Z1335 90),Z5071,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2269,(R Z6131 u98 98),Z2269,Z2269⟩,⟨(R u116 Z3112 116),Z6890,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3296 127),Z7062,(R u1 Z38 1)⟩,⟨(R u79 Z744 79),Z4368,(R Z7799 u104 104),(R u79 Z744 79)⟩,⟨(R u96 Z1644 96),(R Z5325 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2515 49),Z6432,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3519,Z7200,(R u65 Z226 65)⟩,⟨Z972,Z4760,Z972,Z972⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5694 u48 48),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u113 Z2727 113),Z6611,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3735,(R Z7356 u98 98),(R u65 Z440 65)⟩,⟨(R u24 Z1185 24),(R Z4933 u48 48),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2155,Z6007,Z2155,Z2155⟩,⟨Z2979,Z6762,Z2979,Z2979⟩⟩,⟨⟨Z602,Z4056,(R Z7667 u104 104),Z602⟩,⟨Z1381,(R Z5098 u48 48),Z1381,Z1381⟩,⟨Z2291,Z6167,Z2291,Z2291⟩,⟨(R u127 Z3164 127),Z6912,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,Z7113,(R u1 Z91 1)⟩,⟨(R u79 Z788 79),Z4512,Z7833,(R u79 Z788 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5393 u48 48) u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2538 113),Z6492,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3585,(R Z7238 u98 98),(R u102 Z277 102)⟩,⟨(R u116 Z1012 116),(R Z4787 u86 86),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2027 u104 104),Z5830,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2778 u38 38),Z6655,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z485 u26 26),Z3813,Z7432,(R Z485 u26 26)⟩,⟨(R Z1257 u26 26),Z4959,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2186 u98 98),Z6052,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u90 Z3010 90),(R Z6808 u98 98),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4128 u86 86),(R Z7691 u98 98),(R u15 Z622 15)⟩,⟨(R u90 Z1423 90),(R Z5193 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2345,(R Z6208 u104 104),Z2345,Z2345⟩,⟨Z3201,(R Z6964 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z147,Z3415,Z7146,Z147⟩,⟨Z876,(R Z4678 u48 48),Z876,Z876⟩,⟨(R u100 Z1799 100),Z5436,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2594,(R Z6539 u98 98),Z2594,Z2594⟩⟩,⟨⟨(R u79 Z335 79),Z3645,(R Z7256 u98 98),(R u79 Z335 79)⟩,⟨(R u24 Z1077 24),Z4826,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2113,(R Z5858 u48 48),Z2113,Z2113⟩,⟨(R u127 Z2840 127),Z6712,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z507,Z3866,Z7474,Z507⟩,⟨(R u90 Z1319 90),Z5042,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2230,Z6088,Z2230,Z2230⟩,⟨Z3068,(R (R Z6841 u98 98) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z689,Z4194,Z7729,Z689⟩,⟨Z1452,Z5221,Z1452,Z1452⟩,⟨(R u102 Z2383 102),Z6260,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3225,Z6990,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3258 127),Z7042,(R u65 Z25 65)⟩,⟨Z720,Z4320,(R Z7761 u98 98),Z720⟩,⟨(R u96 Z1529 96),(R Z5309 u48 48),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6343,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3489,Z7183,(R u100 Z186 100)⟩,⟨Z951,Z4736,Z951,Z951⟩,⟨(R u102 Z1905 102),(R Z5505 u48 48),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 Z2688 116),Z6580,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3706,Z7292,(R (R Z403 u88 88) u104 104)⟩,⟨Z1129,(R Z4900 u48 48),Z1129,Z1129⟩,⟨Z2143,Z5983,Z2143,Z2143⟩,⟨(R u113 Z2940 113),Z6748,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z581,(R Z3988 u86 86),Z7638,Z581⟩,⟨(R u90 Z1339 90),(R Z5076 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2275,Z6139,Z2275,Z2275⟩,⟨(R u116 Z3117 116),Z6899,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R u96 Z3300 96) 127),(R Z7072 u98 98),(R u1 Z42 1)⟩,⟨(R u79 Z750 79),Z4448,Z7807,(R u79 Z750 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z5348 u48 48) u86 86),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2526 113),Z6452,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3546,Z7225,(R u65 Z237 65)⟩,⟨Z978,(R Z4768 u86 86),Z978,Z978⟩,⟨Z1977,(R Z5702 u48 48),Z1977,Z1977⟩,⟨(R u113 Z2738 113),Z6625,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3742,(R Z7363 u104 104),(R u65 Z449 65)⟩,⟨(R u24 Z1192 24),(R Z4937 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2163,Z6015,Z2163,Z2163⟩,⟨(R Z2991 u26 26),(R Z6772 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z607,Z4092,(R Z7672 u104 104),Z607⟩,⟨(R Z1390 u95 95),(R Z5123 u48 48),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2318,Z6176,Z2318,Z2318⟩,⟨Z3177,Z6921,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,Z7126,(R u65 Z115 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4634 u48 48),Z7844,(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1737 u38 38),(R Z5397 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2546 49),Z6500,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3595,Z7242,(R u102 Z288 102)⟩,⟨Z1025,(R (R Z4795 u48 48) u86 86),Z1025,Z1025⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z5834 u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u102 Z2787 102),Z6667,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u90 Z491 90),Z3830,Z7436,(R u90 Z491 90)⟩,⟨(R u90 Z1264 90),Z4965,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2191,(R Z6063 u98 98),Z2191,Z2191⟩,⟨(R u63 Z3024 63),Z6820,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4144,Z7707,(R u79 Z647 79)⟩,⟨(R u96 Z1427 96),(R Z5201 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2355,Z6216,Z2355,Z2355⟩,⟨Z3211,Z6971,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3432,(R Z7153 u104 104),(R Z164 u36 36)⟩,⟨Z887,Z4692,Z887,Z887⟩,⟨Z1817,Z5453,Z1817,Z1817⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6544 u98 98) u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3663,Z7264,(R u79 Z344 79)⟩,⟨Z1081,(R Z4845 u48 48),Z1081,Z1081⟩,⟨Z2121,(R Z5864 u48 48),Z2121,Z2121⟩,⟨(R u127 Z2849 127),Z6719,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3875,Z7567,(R u79 Z539 79)⟩,⟨(R u90 Z1323 90),(R Z5051 u48 48),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2238,Z6099,Z2238,Z2238⟩,⟨(R Z3092 u52 52),(R Z6846 u98 98),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z694,(R Z4238 u48 48),(R Z7739 u98 98),Z694⟩,⟨Z1478,Z5246,Z1478,Z1478⟩,⟨Z2387,Z6272,Z2387,Z2387⟩,⟨Z3229,(R Z6996 u98 98),Z3229,Z3229⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38374 ok38374)
