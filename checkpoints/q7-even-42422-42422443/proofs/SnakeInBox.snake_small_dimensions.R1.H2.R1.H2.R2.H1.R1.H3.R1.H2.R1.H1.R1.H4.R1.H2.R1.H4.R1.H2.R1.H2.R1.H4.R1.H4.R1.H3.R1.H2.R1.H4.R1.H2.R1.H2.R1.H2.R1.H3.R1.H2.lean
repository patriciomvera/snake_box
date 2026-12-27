import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s31015 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 57349) (lf 57349)) (node (lf 1053944579064422562) (lf 1135039060579942512) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443449555) (lf 1062924286098661384) (lf 16443449555) (lf 16443449555)) (node (lf 7852679251) (lf 115460666966066) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 1098979476296319124) (lf 9297996768450533867548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961242) (lf 972868785353195558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950812216) (lf 8560136020396645777450) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312403) (lf 107214866432044) (lf 10537312403) (lf 10537312403)) (node (lf 68723570810925) (lf 1135026961187029036) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 8707908156658962727000) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 86322065875085) (lf 981884785264377910) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979639883) (lf 1135009369000837178) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 8560054939110678544396) (lf 7315742763) (lf 7315742763)) (lf 3375389))) (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 16040452267) (lf 6715425569931664982032) (lf 16040452267) (lf 16040452267)) (node (lf 16443482261) (lf 1004421473555382284) (lf 16443482261) (lf 16443482261)) (node (lf 68727597867123) (lf 107764756545596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 810737552788455440) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 8265123215508996046876) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 972885278027612228) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956185273) (lf 7305793459875714990136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237139) (lf 131954482479148) (lf 1237139) (lf 1237139)) (node (lf 2105533) (lf 1135002771931070510) (lf 2105533) (lf 2105533)) (node (lf 7315726437) (lf 6936741458422261956616) (lf 7315726437) (lf 7315726437)) (lf 909375)) (node (node (lf 778273) (lf 1008908582051905594) (lf 778273) (lf 778273)) (node (lf 1941707) (lf 1008926169741606984) (lf 1941707) (lf 1941707)) (node (lf 68727060930605) (lf 103364025614356) (lf 68727060930605) (lf 68727060930605)) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 102816619602099) (lf 8265123208911926280208) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415303) (lf 1004418175557320724) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 118760544075846) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035172900632860393480) (lf 1135014318145765392) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622839) (lf 963869282075574316) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 1062960569982378058) (lf 15101304989) (lf 15101304989)) (node (lf 16846315739) (lf 8117459208518689669180) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563844233) (lf 981880387217866798) (lf 14563844233) (lf 14563844233)) (node (lf 11953940559313576148996) (lf 981883680853655604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 8707745983091911983112) (lf 7047274567) (lf 7047274567)) (lf 8658034801)) (node (node (lf 319523) (lf 131948912115779) (lf 319523) (lf 319523)) (node (lf 12322920488879339945998) (lf 9298167932724164952142) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211047) (lf 8560172037099036901396) (lf 7584211047) (lf 7584211047)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 64325524332597) (lf 1116978477548273692) (lf 64325524332597) (lf 64325524332597)) (node (lf 12691900407449987498056) (lf 14966931530) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781975) (lf 134155988795496) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 981891931620196380) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 117653516124204) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 6124949611188743929864) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672121417788) (lf 8560262135479863541828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 927848737702264884) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 8265123228703135580212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161893) (lf 101164465455116) (lf 7584161893) (lf 7584161893)) (lf 3293443)) (node (node (lf 8486322024707295297670) (lf 1117010366271782998) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974417) (lf 9298276029010826690656) (lf 1974417) (lf 1974417)) (node (lf 1657386792662171752) (lf 97867943788586) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3211591)))) (node (node (node (node (lf 155655) (lf 3227987) (lf 155655) (lf 155655)) (node (lf 33538124898317) (lf 702640711539064848) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832787605) (lf 1004384090159480844) (lf 14832787605) (lf 14832787605)) (node (lf 7718199347) (lf 129754318340146) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 1008892084880998428) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139035) (lf 1004418177570586674) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 8707908131370195288106) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147925139) (lf 13086818348) (lf 12147925139) (lf 12147925139)) (node (lf 12685107381) (lf 1117024657037197356) (lf 12685107381) (lf 12685107381)) (node (lf 1925351) (lf 103363220307976) (lf 1925351) (lf 1925351)) (lf 9445872513899808129212)) (node (node (lf 121508719730843) (lf 1080971125167358006) (lf 121508719730843) (lf 121508719730843)) (node (lf 12175328513094792527882) (lf 9298140900131284402234) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 7305793435686459179020) (lf 15906726059) (lf 15906726059)) (lf 3490077))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 131403384971407) (lf 7896017190651223769104) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269854691476) (lf 1099000914021089292) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13724936103172250681444) (lf 118759872987196) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 837759150552727568) (lf 5301739535) (lf 5301739535)) (node (lf 1107986675685277846) (lf 9150593952646429409308) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1567305453124927516) (lf 909835982755938374) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445854497302812229816) (lf 7969885253729721565240) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282159251) (lf 138551552344108) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 7896026217641687826484) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 7231952413996934955016) (lf 7315693637) (lf 7315693637)) (lf 2105583)) (node (node (lf 188431) (lf 1116994973108994106) (lf 188431) (lf 188431)) (node (lf 15906463885) (lf 1080987063388209224) (lf 15906463885) (lf 15906463885)) (node (lf 13429788191944845590572) (lf 115458653700116) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359023))) (node (node (node (lf 882786900221427845) (lf 3260781) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8929061901273753084066) (lf 9150666003643397701648) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 1099000914557960212) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 118760812511306) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971768328) (lf 107212853051420) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 2039993) (lf 1116991671687872556) (lf 2039993) (lf 2039993)) (node (lf 2072797) (lf 1004423677276291154) (lf 2072797) (lf 2072797)) (node (lf 16846119099) (lf 8117540273311982485564) (lf 16846119099) (lf 16846119099))) (node (node (lf 118757323341960) (lf 1080959579020197934) (lf 118757323341960) (lf 118757323341960)) (node (lf 15369543813) (lf 1135006070465953844) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 8560181037701221892104) (lf 16577798375) (lf 16577798375)) (lf 17249050865)) (node (node (lf 1400995) (lf 138546787188771) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 8855446079352376918102) (lf 13893197967) (lf 13893197967)) (node (lf 7449731119) (lf 8707908119275567382548) (lf 7449731119) (lf 7449731119)) (lf 3506491))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93091568025198314593337364) (lf 6862999529118679597084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101272279) (lf 14967046232) (lf 15101272279) (lf 15101272279)) (node (lf 2039929) (lf 6789203551122010554406) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 1080971123422527516) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486450858) (lf 136347495497772) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 106390194929471084095537184) (lf 7231754255613330292744) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067245789) (lf 9003056050843736145988) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 1008905279020490804) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 8855446060660679245876) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 111060070252556) (lf 8121032777) (lf 8121032777)) (lf 3326221)) (node (node (lf 7046897673) (lf 1008926176385433690) (lf 7046897673) (lf 7046897673)) (node (lf 12470512453668972421186) (lf 9127583752) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 132507192107241) (lf 108863060230186) (lf 132507192107241) (lf 132507192107241)) (lf 3424585)))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 1351112876580225036) (lf 810727101253910544) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14832836805) (lf 801717705861644300) (lf 14832836805) (lf 14832836805)) (node (lf 16443662515) (lf 108863999754296) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 8043708243428550230044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 1004413779926663224) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456441) (lf 7748515314347014651954) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147925125) (lf 117660831105068) (lf 12147925125) (lf 12147925125)) (node (lf 12685058205) (lf 810743595270570030) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 118756383326216) (lf 1990891) (lf 1990891)) (lf 1056887)) (node (node (lf 990878240020267148) (lf 102265520717882) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15772278987) (lf 981897974504865864) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 8560181039900245147660) (lf 16846250155) (lf 16846250155)) (lf 3473695))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 1974447) (lf 9150395787665754980368) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 801722103908155412) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 134153036005436) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 13892722831) (lf 13892722831)) (node (lf 3825655861) (lf 9298275991627431346204) (lf 3825655861) (lf 3825655861)) (node (lf 1810651) (lf 1004421477447696454) (lf 1810651) (lf 1810651)) (node (lf 2056315) (lf 8560262128882793775160) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 878301994572759086) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 837768491569725492) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 8707691939896383438856) (lf 15638241477) (lf 15638241477)) (lf 2056415)) (node (node (lf 1269903) (lf 113260637044808) (lf 1269903) (lf 1269903)) (node (lf 1941725) (lf 1135039055815114824) (lf 1941725) (lf 1941725)) (node (lf 16980484331) (lf 129752305074196) (lf 16980484331) (lf 16980484331)) (lf 3522863))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 819740897712635932) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 12348809272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 120960775323736) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 878300893853155356) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558541550600218) (lf 1008906378532012076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 1062968266563772504) (lf 1826911) (lf 1826911)) (node (lf 70926889558109) (lf 9003002003250161090620) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269787) (lf 1135002774548742190) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 8855364995867386429492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 8560280116893024223240) (lf 16040911015) (lf 16040911015)) (lf 17249018081)) (node (node (lf 88859811120685952352403462) (lf 981897981551394894) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1843407) (lf 9298276023513268551766) (lf 1843407) (lf 1843407)) (node (lf 16175194287) (lf 103365233573926) (lf 16175194287) (lf 16175194287)) (lf 3547567))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 134702859460787) (lf 8043591149838238384156) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711885015) (lf 15571083368) (lf 16711885015) (lf 16711885015)) (node (lf 70926621122617) (lf 8560118003799113007142) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161436819) (lf 95668450738220) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 1135020364117164076) (lf 1548349) (lf 1548349)) (node (lf 17248821465) (lf 8559919828922833928200) (lf 17248821465) (lf 17248821465)) (node (lf 139105067049149) (lf 8707908146763358076998) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237020685) (lf 1116999922052169780) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259986953) (lf 9298239976024551850036) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621465828) (lf 127552744914956) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457297)) (node (node (lf 32438747504683) (lf 1135026965952036954) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698602707) (lf 882780300131205128) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 120957688315946) (lf 16175177961) (lf 16175177961)) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 1008885487811002384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14564237461) (lf 882782499154460684) (lf 14564237461) (lf 14564237461)) (node (lf 16846315699) (lf 120958627840056) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 878287698908119056) (lf 10537246859) (lf 10537246859)) (node (lf 135802102669491) (lf 8043744272225569259548) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 1004423675531460664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238745) (lf 7969840217733447778360) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147990677) (lf 123158389325868) (lf 12147990677) (lf 12147990677)) (node (lf 516155) (lf 8855247898978539700270) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 134149546344456) (lf 1990819) (lf 1990819)) (lf 1007727)) (node (node (lf 270363) (lf 963872585778118714) (lf 270363) (lf 270363)) (node (lf 120410416439435) (lf 1008923970718318664) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 91269397528596) (lf 68727060930667) (lf 68727060930667)) (lf 3424553))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 1134986279256653840) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 882786897200971796) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980582645) (lf 127556503011396) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 1008913528579162128) (lf 13892706439) (lf 13892706439)) (node (lf 12416639157) (lf 819754091852234796) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 972888576562495562) (lf 14832853149) (lf 14832853149)) (node (lf 16980599027) (lf 7305793462074738245692) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416376969) (lf 107214061240366) (lf 12416376969) (lf 12416376969)) (node (lf 1613893) (lf 9150422829054728552500) (lf 1613893) (lf 1613893)) (node (lf 1099008067021611204) (lf 8117414143935113560072) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 2105473)) (node (node (lf 122056126677134) (lf 119859854393416) (lf 122056126677134) (lf 122056126677134)) (node (lf 15906611341) (lf 9150548944137946316878) (lf 15906611341) (lf 15906611341)) (node (lf 16980484325) (lf 8560117993903508357140) (lf 16980484325) (lf 16980484325)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834773) (lf 963856087935975452) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348809) (lf 14966882372) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 127558113624156) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 878304192388087836) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 102259413696556) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 1062977062656868447) (lf 778319) (lf 778319)) (node (lf 68726792364093) (lf 8117459212916736180292) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 837768497676632116) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 8265105214304626065460) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 7969660049559096819724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162371)) (node (node (lf 819750800901554310) (lf 1135020368882270286) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101190289) (lf 9298239996915272777818) (lf 15101190289) (lf 15101190289)) (node (lf 16040911023) (lf 120957419880486) (lf 16040911023) (lf 16040911023)) (lf 3260741))) (node (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460757) (lf 9297969746852769595420) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950553) (lf 16376389748) (lf 16711950553) (lf 16711950553)) (node (lf 70926621024345) (lf 8707908129171172032550) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1243022086335799314) (lf 107214463729708) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 33539064438813) (lf 1135024762163740716) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 7231790284410349322248) (lf 942181) (lf 942181)) (node (lf 141304224653501) (lf 8560262143176444936274) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127537679366701088780) (lf 1135014320561684532) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745161) (lf 8265069186607118663734) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355549880550) (lf 6789149493632830849036) (lf 136355549880550) (lf 136355549880550)) (lf 3227925)) (node (node (lf 102816082649227) (lf 1135030262339436640) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 1004413776705437704) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248952553) (lf 101167015591986) (lf 17248952553) (lf 17248952553)) (lf 3359055))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 1053937981793255562) (lf 1135043458626453624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14564352149) (lf 1062972116733624328) (lf 14564352149) (lf 14564352149)) (node (lf 7852679219) (lf 118759201898546) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675319574676) (lf 927827290380369948) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608357357895706) (lf 1004421475300212774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643491687329514818043960) (lf 8707746001783609655338) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12147925139) (lf 4832198691) (lf 12147925139) (lf 12147925139)) (node (lf 68723570810909) (lf 1080987063388209196) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 93467615510536) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 9003056061838852423768) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386186389) (lf 981891933365026870) (lf 103914386186389) (lf 103914386186389)) (node (lf 58829174300683) (lf 8265069188806141919290) (lf 58829174300683) (lf 58829174300683)) (node (lf 7181262891) (lf 7305739392490930634764) (lf 7181262891) (lf 7181262891)) (lf 3391773))) (node (node (node (lf 1204363) (lf 3244381) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 6862999522521609830416) (lf 11745419407) (lf 11745419407)) (node (lf 16443285653) (lf 990868890211549196) (lf 16443285653) (lf 16443285653)) (node (lf 66528306159669) (lf 108864268189756) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1140973579) (lf 878300893047848976) (lf 1140973579) (lf 1140973579)) (node (lf 135801968320663) (lf 8855419025868775440412) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 1004421477313478724) (lf 68725718605853) (lf 68725718605853)) (node (lf 136904835801273) (lf 7969876246530466807864) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237127) (lf 136350381572140) (lf 1237127) (lf 1237127)) (node (lf 2105529) (lf 8265105211006091182126) (lf 2105529) (lf 2105529)) (node (lf 7852597349) (lf 8707628889501600137224) (lf 7852597349) (lf 7852597349)) (lf 115457138689183988937637950)) (node (node (lf 221207) (lf 1008913531397734458) (lf 221207) (lf 221207)) (node (lf 1663117) (lf 1080983764853276744) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314408036) (lf 107762072190996) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391789))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 133602945179827) (lf 9298140877041540218896) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441649815) (lf 990873288258060308) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 127556637229126) (lf 16980549813) (lf 16980549813))) (node (node (lf 1224988445433233416) (lf 85764860043292) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515701) (lf 981883680853491756) (lf 1515701) (lf 1515701)) (node (lf 16980386013) (lf 1099000918181838922) (lf 16980386013) (lf 16980386013)) (node (lf 16846315707) (lf 8560181066288524214332) (lf 16846315707) (lf 16846315707))) (node (node (lf 14564139157) (lf 981891932828155950) (lf 14564139157) (lf 14564139157)) (node (lf 1459221259480481796) (lf 1008905279020531764) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 9002893888271801679880) (lf 7047274535) (lf 7047274535)) (lf 8658034785)) (node (node (lf 352291) (lf 131954482479176) (lf 352291) (lf 352291)) (node (lf 12322920488879339913230) (lf 8265123247394833252438) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211023) (lf 8560181044298291658772) (lf 7584211023) (lf 7584211023)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864341) (lf 1134992876326191132) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054346977352) (lf 14093639762) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577781943) (lf 134156257230956) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1008895937198424092) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109979) (lf 119852807815212) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843297) (lf 6272523563778688778248) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 8560280149878373056580) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111123) (lf 963877534721294388) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575395639430) (lf 8855419039062914973748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 103363488743436) (lf 66528037642313) (lf 66528037642313)) (lf 3318163)) (node (node (lf 3825524745) (lf 1117010368419266646) (lf 3825524745) (lf 3825524745)) (node (lf 131956429406352) (lf 122610042732607) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200723052) (lf 101166478721066) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3277139) (lf 155659) (lf 155659)) (node (lf 59927477723179) (lf 8043483056850111528976) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443400389) (lf 9396019212) (lf 16443400389) (lf 16443400389)) (node (lf 16577896691) (lf 134152364916786) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 1080949679992668188) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 1099000916571226162) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554777) (lf 6936804531906789441586) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537312389) (lf 113260637044780) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 1135039055815114796) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 107761266884616) (lf 1990887) (lf 1990887)) (lf 9335178535360133824700)) (node (node (lf 103914386137229) (lf 1116999922186387510) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328519691862294538) (lf 9298167921729048674362) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 7969876222341210996748) (lf 16040943819) (lf 16040943819)) (lf 3522845))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 8043591143241168617488) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070428668052) (lf 9932890132) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13724918087124272316468) (lf 120958896275516) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301985295) (lf 878304191582781456) (lf 5301985295) (lf 5301985295)) (node (lf 1107986675685179542) (lf 9298167905236374257692) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1567320846287716380) (lf 1004413780866187334) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9187586568371679461560) (lf 8117459206319666413624) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14429642899) (lf 810743601377476654) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 8264961099116549947444) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 7305739390291907379208) (lf 7852564549) (lf 7852564549)) (lf 2105567)) (node (node (lf 778255) (lf 1116999922454822970) (lf 778255) (lf 778255)) (node (lf 1810629) (lf 1117015860944044104) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314358828) (lf 118757188632596) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408175))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 9298275985030361579536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 14966636582) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 118761349382226) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956873) (lf 783715955829489692) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 1135006070465789996) (lf 1531963) (lf 1531963)) (node (lf 1810589) (lf 1062964968028889170) (lf 1810589) (lf 1810589)) (node (lf 9298289549712696230074) (lf 8560262131081817030716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118759605059732) (lf 1080971124630487086) (lf 118759605059732) (lf 118759605059732)) (node (lf 1630279) (lf 7896134304032744914996) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8707754990291166740488) (lf 15638257863) (lf 15638257863)) (lf 17249050849)) (node (node (lf 1466531) (lf 138549404860488) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 9150593984532266614870) (lf 16040714439) (lf 16040714439)) (node (lf 16175194347) (lf 93469628776486) (lf 16175194347) (lf 16175194347)) (lf 3522875))) (node (node (node (lf 9731907719) (lf 3408249) (lf 9731907719) (lf 9731907719)) (node (lf 101716973740181) (lf 810733699665920028) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885015) (lf 14764728412) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393817) (lf 6936777503711955402790) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14161207443) (lf 1116999920441557020) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486450842) (lf 138546787188780) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12987084341976450695200) (lf 7305541231908302716936) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245757) (lf 8117540278809540624454) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8043618171440365453450) (lf 1008913530995081268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 9150593965840568942644) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820872) (lf 115458116829196) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375377)) (node (node (lf 162734700691494) (lf 1080983770423492698) (lf 162734700691494) (lf 162734700691494)) (node (lf 12470404365078690807826) (lf 14966390792) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175194349) (lf 111062083518506) (lf 16175194349) (lf 16175194349)) (lf 3457353)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 1351139265865949226) (lf 819734300642869264) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 16443482329) (lf 1004400582834143244) (lf 16443482329) (lf 16443482329)) (node (lf 16577880275) (lf 111063023042616) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407757334) (lf 8265069172313467502620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 945857083193573432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775325369) (lf 9002902918560800620594) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1220741) (lf 119857706909740) (lf 1220741) (lf 1220741)) (node (lf 16980091061) (lf 7600869301964008489006) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 120955406614536) (lf 1925315) (lf 1925315)) (lf 1056879)) (node (node (lf 990895282651873428) (lf 107214866546746) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13893197963) (lf 1080977167783411784) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 8117540246923703418892) (lf 15772246187) (lf 15772246187)) (lf 3490079))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 16174669969) (lf 9297969740255699828752) (lf 16174669969) (lf 16174669969)) (node (lf 48934106587207) (lf 1004400583371014164) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549875) (lf 108864805060676) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222795) (lf 963877532305375248) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136309) (lf 810743593928343596) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 1062958370959122502) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 8560280143281303289912) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659209) (lf 837765199141748782) (lf 10134659209) (lf 10134659209)) (node (lf 1630403) (lf 8043618184630142189620) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 7231970428395444469768) (lf 16443613413) (lf 16443613413)) (lf 2023663)) (node (node (lf 1826971) (lf 113262784528456) (lf 1826971) (lf 1826971)) (node (lf 1810573) (lf 1135043453861691464) (lf 1810573) (lf 1810573)) (node (lf 139104396091621) (lf 134150351650836) (lf 139104396091621) (lf 139104396091621)) (lf 3162419))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 33538930286643) (lf 837755296490553372) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061472918) (lf 14966784056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113038991888536552793096246) (lf 127557845188696) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9731940489) (lf 819744752848519196) (lf 9731940489) (lf 9731940489)) (node (lf 103916399648939) (lf 1080963973643681836) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 1062972122102333528) (lf 794719) (lf 794719)) (node (lf 68727329366109) (lf 8707908141265799938108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 1135014320159031342) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 9150512901047276126260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 8707908112678497615880) (lf 16577781959) (lf 16577781959)) (lf 2105593)) (node (node (lf 100617059360903) (lf 1008919579315667022) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974479) (lf 8855446081551400173658) (lf 1974479) (lf 1974479)) (node (lf 16040943823) (lf 107763280150566) (lf 16040943823) (lf 16040943823)) (lf 3178821))) (node (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573461) (lf 8264952078723155656732) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711950553) (lf 15838576735) (lf 16711950553) (lf 16711950553)) (node (lf 66528306077785) (lf 8560136018197622521894) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7748434236364146507923) (lf 98959536521251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064504365) (lf 1008923970718318636) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564942040) (lf 8707493781512778776584) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224719085) (lf 9003056051943247773766) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 1135006070465789987) (lf 51131384569877) (lf 51131384569877)) (node (lf 57730333745221) (lf 9298276004821570879540) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621465828) (lf 129751768203276) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490065)) (node (node (lf 90068884478223274941366282) (lf 1080987068958376032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309215443) (lf 1004410478170505224) (lf 16309215443) (lf 16309215443)) (node (lf 16175177961) (lf 127554758180906) (lf 16175177961) (lf 16175177961)) (lf 3244363)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 1080943082922672144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443449493) (lf 909804096918732812) (lf 16443449493) (lf 16443449493)) (node (lf 16309182643) (lf 127555697705016) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279629) (lf 89619861700624) (lf 10537279629) (lf 10537279629)) (node (lf 101717107859607) (lf 8265105201110486532124) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1062950674377728056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 8117414170323392626744) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237015) (lf 131948911886371) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 9150395804158429397038) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 6936723444023752441864) (lf 1597603) (lf 1597603)) (lf 1007711)) (node (node (lf 270359) (lf 963877535123947578) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 1080981565829988424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712109) (lf 93468420816916) (lf 62129722712109) (lf 62129722712109)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 32439284441139) (lf 8265069165716397735952) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151126) (lf 891794096455729172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028021) (lf 129755526299716) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892968591) (lf 1080971122617221136) (lf 13892968591) (lf 13892968591)) (node (lf 12416639157) (lf 837768490630152236) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766813) (lf 1004421477716131914) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 7969876248729490063420) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563860617) (lf 927848737299611694) (lf 14563860617) (lf 14563860617)) (node (lf 1459221259681833026) (lf 9297996781644673400884) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1892455) (lf 8560136001704948105224) (lf 1892455) (lf 1892455)) (lf 8658067577)) (node (node (lf 2214830097) (lf 123156241842248) (lf 2214830097) (lf 2214830097)) (node (lf 1062970471896088716) (lf 8265123242996786741326) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135039063399416036) (lf 7969840197942238478356) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299827) (lf 981870486713892892) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526963769431) (lf 13288333382) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 129757136912476) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 107212853280796) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393259) (lf 1008908577555300396) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 1099008066416705644) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419804) (lf 8707755023276515573828) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 878304193998700596) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 8855401024664405458996) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 91268860657676) (lf 1908841) (lf 1908841)) (lf 3187075)) (node (node (lf 1035927981531652258) (lf 981902379597906006) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16174932113) (lf 9298276025712291807322) (lf 16174932113) (lf 16174932113)) (node (lf 16040714415) (lf 127554489745446) (lf 16040714415) (lf 16040714415)) (lf 3293509))) (node (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 846777897163571348) (lf 8264961085922410414108) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794139) (lf 1004400584578973734) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 7231970447087142141994) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1243022085866012676) (lf 100066497314860) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 68723570860077) (lf 1008926169741606956) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 7305577260705321746440) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 8560280160873489334360) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280084) (lf 837769597188259894) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532535098123534344) (lf 9150548930943806783542) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136355549880548) (lf 8560036924712169029644) (lf 136355549880548) (lf 136355549880548)) (lf 3277077)) (node (node (lf 129204361715851) (lf 1135030264486920288) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 1004418174752014344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974505) (lf 103366038880306) (lf 1974505) (lf 1974505)) (lf 3408207))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 155653) (lf 155653)) (node (lf 1053944578863022218) (lf 702640709660016656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832787653) (lf 1099000913752653832) (lf 14832787653) (lf 14832787653)) (node (lf 7986896979) (lf 120958225186866) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675520925844) (lf 963856087936204828) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 138003542139091) (lf 1062940778773078054) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 8707755008982864412714) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1220755) (lf 10939334700) (lf 1220755) (lf 1220755)) (node (lf 68723570745373) (lf 1117015860944044076) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 97865662087176) (lf 1876163) (lf 1876163)) (lf 9445872513900345131196)) (node (node (lf 103914386186381) (lf 1008913531129298998) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175328519692063694914) (lf 8265105217603160948794) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040960235) (lf 8560117989505461846028) (lf 16040960235) (lf 16040960235)) (lf 3440925))) (node (node (node (lf 1335435) (lf 3277149) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 810727102596153360) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269854691524) (lf 1044912086343999500) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 68727597867109) (lf 111063291478076) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973575) (lf 819744752043212816) (lf 1140973575) (lf 1140973575)) (node (lf 828762948696850582) (lf 9150566931048665137180) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057693) (lf 990899676537126980) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360920) (lf 8560172056890246201400) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1499287) (lf 136352529055788) (lf 1499287) (lf 1499287)) (node (lf 17181409464) (lf 9150548926545760272430) (lf 17181409464) (lf 17181409464)) (node (lf 7047258181) (lf 8560090965708674318344) (lf 7047258181) (lf 7047258181)) (lf 2105595)) (node (node (lf 221199) (lf 1080966176089964602) (lf 221199) (lf 221199)) (node (lf 15906463941) (lf 1117012562409111624) (lf 15906463941) (lf 15906463941)) (node (lf 13429734148749317144620) (lf 108861583835156) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 133603213598867) (lf 8855446040869469945872) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415255) (lf 1044916484390510612) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 129755660517446) (lf 16443547829) (lf 16443547829))) (node (node (lf 1224996691971784716) (lf 89620667007004) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16711622837) (lf 1008905279020367916) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 1004421478253002834) (lf 15101304989) (lf 15101304989)) (node (lf 16846250203) (lf 8117477222917199183932) (lf 16846250203) (lf 16846250203))) (node (node (lf 14564139145) (lf 1008901984982138926) (lf 14564139145) (lf 14564139145)) (node (lf 1876165) (lf 1080962874132201524) (lf 1876165) (lf 1876165)) (node (lf 6912794663) (lf 7969885227341442498568) (lf 6912794663) (lf 6912794663)) (lf 8657969249)) (node (node (lf 417827) (lf 136350381572168) (lf 417827) (lf 417827)) (node (lf 13893198023) (lf 9150566962934502342742) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 8117540251321749930004) (lf 7584210991) (lf 7584210991)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 64325524299797) (lf 6641611578635998052380) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248486510664) (lf 14966997074) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16577650871) (lf 6936741474914936373286) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 1008913529384468508) (lf 12013707411) (lf 12013707411)) (node (lf 138001260044443) (lf 123151745351724) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695256) (lf 6789032397843495747592) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792886373586534460) (lf 8707854102468317904964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627467) (lf 981891933230809140) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 9150566944242804670516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098345) (lf 107761535320076) (lf 8121098345) (lf 8121098345)) (lf 3211529)) (node (node (lf 7046897703) (lf 1135024766928781398) (lf 7046897703) (lf 7046897703)) (node (lf 1728595) (lf 1004379691844468744) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 103365502009386) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3293523) (lf 286739) (lf 286739)) (node (lf 59926403964941) (lf 8264843985735028801552) (lf 59926403964941) (lf 59926403964941)) (node (lf 14161584277) (lf 14966423564) (lf 14161584277) (lf 14161584277)) (node (lf 16846332147) (lf 103366441533496) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 1116978477548503068) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 1004411580903374904) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 9002839868166017318962) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12147990677) (lf 113262784528428) (lf 12147990677) (lf 12147990677)) (node (lf 16980091067) (lf 1135043453861691436) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 108860778528776) (lf 1892547) (lf 1892547)) (lf 9445872510601273245884)) (node (node (lf 121508719730837) (lf 1135007172595253302) (lf 121508719730837) (lf 121508719730837)) (node (lf 99740291233317385788735498) (lf 9298276008120105762874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 8560172032700990390284) (lf 16040943787) (lf 16040943787)) (lf 3359007))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071952929991475342) (lf 8264952072126085890064) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269451923604) (lf 14966489108) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936101522781798452) (lf 127555966140476) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956875) (lf 89619861930000) (lf 9731956875) (lf 9731956875)) (node (lf 1107986125593821334) (lf 9150666010240467468316) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 1004418178912763974) (lf 15101305051) (lf 15101305051)) (node (lf 9445854497302006923448) (lf 8560181064089500958776) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12282159239) (lf 878300895061114926) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 9150404814656219037748) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 7969822176946659196936) (lf 15906709733) (lf 15906709733)) (lf 2056439)) (node (node (lf 86441664369572614215221262) (lf 1135009371618508858) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941701) (lf 1135030259721961544) (lf 1941701) (lf 1941701)) (node (lf 139104396091627) (lf 120956211920916) (lf 139104396091627) (lf 139104396091627)) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (node (lf 8929061900174174208146) (lf 783712100156801052) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571270) (lf 14966669354) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 129756465823826) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956873) (lf 878297595318222876) (lf 9731956873) (lf 9731956873)) (node (lf 33539064487979) (lf 837769590141796396) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 1099000918718709842) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 9002983988851651575868) (lf 2072701) (lf 2072701))) (node (node (lf 118759605059720) (lf 1116988376039227438) (lf 118759605059720) (lf 118759605059720)) (node (lf 47834058006599) (lf 8043708256622689763380) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 9002902895471056437256) (lf 15638257831) (lf 15638257831)) (lf 2105597)) (node (node (lf 1368103) (lf 138546787188803) (lf 1368103) (lf 1368103)) (node (lf 13893165199) (lf 9298167937122211463254) (lf 13893165199) (lf 13893165199)) (node (lf 16175194343) (lf 97867675353126) (lf 16175194343) (lf 16175194343)) (lf 3326269))) (node (node (node (lf 9731907717) (lf 3424633) (lf 9731907717) (lf 9731907717)) (node (lf 134702591025331) (lf 7600869292068403839004) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777879) (lf 14967079004) (lf 1777879) (lf 1777879)) (node (lf 66528440393785) (lf 6936804525309719674918) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12013756563) (lf 1134996726765027356) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486385306) (lf 1008919572671741996) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976450662432) (lf 7969624018563054534664) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067180253) (lf 8560262136579375169606) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 1080971125033140276) (lf 1286173) (lf 1286173)) (node (lf 57730333745223) (lf 9298167918430513791028) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803303) (lf 118756651761676) (lf 136905372803303) (lf 136905372803303)) (lf 3408145)) (node (node (lf 1333122668064718856) (lf 1117012562409111587) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12470512451469747699730) (lf 747672311309844488) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194345) (lf 115460130095146) (lf 16175194345) (lf 16175194345)) (lf 3490121)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 1351139265865949196) (lf 837748699420786704) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14832836757) (lf 1004403881369075724) (lf 14832836757) (lf 14832836757)) (node (lf 16577880243) (lf 115461069619256) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997285959254020) (lf 13086588963) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107957927) (lf 9150512887853136592924) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1004418177973239864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 9002956961756329164850) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1482901) (lf 119859854393388) (lf 1482901) (lf 1482901)) (node (lf 16980091037) (lf 8043591159733843034158) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283)) (lf 1056863)) (node (node (lf 990895282651873420) (lf 927843788759089210) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15772377291) (lf 1135020364117164104) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 8560262104693537964044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 1974417) (lf 1080943082922901520) (lf 1974417) (lf 1974417)) (node (lf 65426915254355) (lf 828743701672427540) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443662517) (lf 115461874925636) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706443) (lf 981891930814890000) (lf 13892706443) (lf 13892706443)) (node (lf 8120639543) (lf 95662343831596) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 1099000917913403462) (lf 14832853149) (lf 14832853149)) (node (lf 8389615675) (lf 9003056044246666379320) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416376981) (lf 878304193596047406) (lf 12416376981) (lf 12416376981)) (node (lf 1663171) (lf 8264979113515059462196) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 7305757404690416893960) (lf 15906676933) (lf 15906676933)) (lf 2023647)) (node (node (lf 1237135) (lf 117658683621448) (lf 1237135) (lf 1237135)) (node (lf 1941645) (lf 8043744299713359953998) (lf 1941645) (lf 1941645)) (node (lf 16175177957) (lf 6936777493816350752788) (lf 16175177957) (lf 16175177957)) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 85766739165212) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 14966816828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 129756868477016) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187981) (lf 878301993364799516) (lf 1187981) (lf 1187981)) (node (lf 103916399648923) (lf 1116992771199516716) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 1099000919121363032) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 9003056046445689634876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 819754099167117364) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 9298086853637220974644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 9003056017858387312648) (lf 16577781927) (lf 16577781927)) (lf 2105585)) (node (node (lf 127005875364007) (lf 1080977173353726030) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695889) (lf 9150593986731289870426) (lf 1695889) (lf 1695889)) (node (lf 16040943791) (lf 108862791794726) (lf 16040943791) (lf 16040943791)) (lf 3195205))) (node (node (node (lf 5033271307) (lf 3539321) (lf 5033271307) (lf 5033271307)) (node (lf 103916265447573) (lf 8855247889082935050268) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843417) (lf 15839518828) (lf 1843417) (lf 1843417)) (node (lf 66528306077753) (lf 8707709970787567370278) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 98966985670700) (lf 1220629) (lf 1220629)) (node (lf 33539064504349) (lf 1080981565829988396) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 81372987424776) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 8560262138778398425162) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569869) (lf 1135006073083625524) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933166948361) (lf 1080963973643829302) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582820) (lf 134149814779916) (lf 131957033582820) (lf 131957033582820)) (lf 3522833)) (node (node (lf 90068884532266470469812234) (lf 1117015863829921888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16309248211) (lf 1004411577682149384) (lf 16309248211) (lf 16309248211)) (node (lf 17248952557) (lf 129753781469226) (lf 17248952557) (lf 17248952557)) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 11745452199) (lf 1116971880478507024) (lf 11745452199) (lf 11745452199)) (node (lf 16443482309) (lf 945832893937762316) (lf 16443482309) (lf 16443482309)) (node (lf 9224480056519836713138) (lf 129754720993336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246853) (lf 107212047745040) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669479) (lf 9150548916650155622428) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1004411581708681284) (lf 1810525) (lf 1810525)) (node (lf 136905641107641) (lf 8560136028093227171896) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5838659603) (lf 131952334995500) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 9297969756748374245422) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 8560036922513145774088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 974959)) (node (node (lf 270351) (lf 981886984287633466) (lf 270351) (lf 270351)) (node (lf 1663173) (lf 1117010363385823304) (lf 1663173) (lf 1663173)) (node (lf 68727060930661) (lf 97866467393556) (lf 68727060930661) (lf 68727060930661)) (lf 3522857))) (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 92487031301390908245950482) (lf 8265105194513416765456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215052822) (lf 1004411578487455764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114405) (lf 134153572876356) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842263877932630150) (lf 1116999919636250640) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515703) (lf 98960878764076) (lf 1515703) (lf 1515703)) (node (lf 1843421) (lf 990902975072010314) (lf 1843421) (lf 1843421)) (node (lf 16980599003) (lf 8560172059089269456956) (lf 16980599003) (lf 16980599003))) (node (node (lf 14564139159) (lf 963865988708352046) (lf 14564139159) (lf 14564139159)) (node (lf 1459205866317692932) (lf 927840484519903284) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7449944167) (lf 7969876220142187741192) (lf 7449944167) (lf 7449944167)) (lf 8658067569)) (node (node (lf 6509830173) (lf 123158389325896) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 9298140911126400680014) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 9002857866071852417044) (lf 1957999) (lf 1957999)) (lf 3473719))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 1008892084880769052) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882121) (lf 14966898758) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 134155183489116) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 927848736091652124) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393243) (lf 1080966172666970156) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827035) (lf 5460866824533992112136) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 9002902928456405270596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 98966985834548) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442498) (lf 9150548929844295155764) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642343) (lf 93467883945996) (lf 66528037642343) (lf 66528037642343)) (lf 3219847)) (node (node (lf 1035923583015338118) (lf 1008923975214694486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1974497) (lf 9150666047623862812768) (lf 1974497) (lf 1974497)) (node (lf 8855513644349823500462) (lf 129753513033766) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342661))) (node (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675520925874) (lf 837755297430192156) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398278219) (lf 882796792805621798) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943320) (lf 7305757423382114566186) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182836931262867980292) (lf 100060054863916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860061) (lf 1080983764853276716) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 8117233999950018412552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 8707854113463434182744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280076) (lf 107214598111286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12101532535098123517960) (lf 1080966172667084858) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925227) (lf 8707610877302113878028) (lf 1925227) (lf 1925227)) (lf 3293461)) (node (node (lf 129205167022219) (lf 1117024662070427760) (lf 129205167022219) (lf 129205167022219)) (node (lf 14832836819) (lf 972852292678778888) (lf 14832836819) (lf 14832836819)) (node (lf 2105585) (lf 107764085456946) (lf 2105585) (lf 2105585)) (lf 3440975))))) (node (node (node (node (node (lf 90119) (lf 3195219) (lf 90119) (lf 90119)) (node (lf 8633913991695749628042) (lf 6641530507245635469328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482323) (lf 666609717040283660) (lf 16443482323) (lf 16443482323)) (node (lf 7986896947) (lf 127555295051826) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 981870486714122268) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 1099000916034355242) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955257345633878072) (lf 8560262121186212380714) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537312403) (lf 4832387116) (lf 10537312403) (lf 10537312403)) (node (lf 11658900734477227884572) (lf 1135030259721961516) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131)) (lf 9445872513900345000124)) (node (node (lf 121506572230797) (lf 1080963977066709046) (lf 121506572230797) (lf 121506572230797)) (node (lf 12175256455500754599946) (lf 9150548933142830039098) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846266603) (lf 7969840193544191967244) (lf 16846266603) (lf 16846266603)) (lf 3473693))) (node (node (node (lf 1597579) (lf 3342685) (lf 1597579) (lf 1597579)) (node (lf 96218744414351) (lf 7600869285471334072336) (lf 96218744414351) (lf 96218744414351)) (node (lf 990910679371776148) (lf 1062926485121916940) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 68727597867061) (lf 115461338054716) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 878301992559493136) (lf 3154255887) (lf 3154255887)) (node (lf 1107986675685277862) (lf 8855446047466539712540) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1567320846489067610) (lf 1062957271447494724) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445854497302812360888) (lf 8707746009480191049784) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1761431) (lf 138549404860460) (lf 1761431) (lf 1761431)) (node (lf 1597507) (lf 819754093060210740) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 6936804508817045258248) (lf 7852630117) (lf 7852630117)) (lf 2105591)) (node (node (lf 778267) (lf 1080971125435793466) (lf 778267) (lf 778267)) (node (lf 13624713357) (lf 1135026961187029064) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314407980) (lf 111060607123476) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 6863008549520194945170) (lf 9298167898639304491024) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 1062930883168428052) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513076) (lf 134153707094086) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784712) (lf 85766403620892) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16711622837) (lf 1080962874132037676) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 990907373118521426) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 8117513251714218213436) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165137297544) (lf 1008913530592428078) (lf 101165137297544) (lf 101165137297544)) (node (lf 1613957) (lf 1116991671688036404) (lf 1613957) (lf 1613957)) (node (lf 16040927463) (lf 8117459179931387346952) (lf 16040927463) (lf 16040927463)) (lf 17249050873)) (node (node (lf 1368227) (lf 136352529055816) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 9298140915524447191126) (lf 16040714443) (lf 16040714443)) (node (lf 7449927727) (lf 8560262109091584475156) (lf 7449927727) (lf 7449927727)) (lf 3440955))) (node (node (node (lf 4899086345) (lf 3277175) (lf 4899086345) (lf 4899086345)) (node (lf 11363716799950966136882) (lf 6715425576528734748700) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956297288) (lf 14496292952) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9150697582724241866934) (lf 8707628905994274553894) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 1080953531236483100) (lf 14161191059) (lf 14161191059)) (node (lf 846779546229620890) (lf 131948912115756) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600517664) (lf 6936606350433440595976) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139105067245805) (lf 8707908145663846449220) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111115) (lf 1008905279020367907) (lf 14698111115) (lf 14698111115)) (node (lf 48933166964805) (lf 9298140896832749518900) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 108861046964236) (lf 7584161865) (lf 7584161865)) (lf 3244301)) (node (node (lf 7046750217) (lf 1008926174237950042) (lf 7046750217) (lf 7046750217)) (node (lf 50033618214931) (lf 666607518017028104) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200706664) (lf 107763548586026) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723149) (lf 9297861653864642740240) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443400341) (lf 765688908842614796) (lf 16443400341) (lf 16443400341)) (node (lf 16443662547) (lf 107764488110136) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 1134992876326420508) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855771) (lf 909828286174543928) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456473) (lf 9002857882564526833714) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1286293) (lf 117658683621420) (lf 1286293) (lf 1286293)) (node (lf 139100906021021) (lf 6715425586424339398702) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 115457848393736) (lf 1892515) (lf 1892515)) (lf 1056891)) (node (node (lf 846763051944411276) (lf 1135014320695902262) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14698537163) (lf 963883575726948424) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 7969885229540465754124) (lf 16846250187) (lf 16846250187)) (lf 3408159))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 1433745) (lf 8855247882485865283600) (lf 1433745) (lf 1433745)) (node (lf 1098999269854576788) (lf 747678908379611156) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 139104933028083) (lf 129754989428796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 107212047974416) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 9298239962830412316700) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 972886377539240006) (lf 15101305051) (lf 15101305051)) (node (lf 9445854496202495295672) (lf 8560235107285029503032) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14429642887) (lf 819750800632234030) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 9297978767246163886132) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 8560117987306438590472) (lf 16443580645) (lf 16443580645)) (lf 2056431)) (node (node (lf 1269911) (lf 1135014320964337722) (lf 1269911) (lf 1269911)) (node (lf 1613965) (lf 1117024657037197384) (lf 1613965) (lf 1613965)) (node (lf 16175177963) (lf 127553281785876) (lf 16175177963) (lf 16175177963)) (lf 3506479))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 810733698323677212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 14966734898) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 134154512400466) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187983) (lf 810737553593761820) (lf 1187983) (lf 1187983)) (node (lf 94905178124558541550665754) (lf 100060390408236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 1004423677678944344) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084829) (lf 8560280145480326545468) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 118759605043336) (lf 1116999921649516590) (lf 118759605043336) (lf 118759605043336)) (node (lf 98531217821735768226848834) (lf 8265069185507607035956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 8560262102494514708488) (lf 16040911047) (lf 16040911047)) (lf 17249018097)) (node (node (lf 3691372583) (lf 138551552344136) (lf 3691372583) (lf 3691372583)) (node (lf 8781650092016033906830) (lf 9150666042126304673878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 101166210285606) (lf 16175194319) (lf 16175194319)) (lf 3350935))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915996995733) (lf 7896017197248293535772) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 15570108511) (lf 15101272279) (lf 15101272279)) (node (lf 66528440295513) (lf 7305739406784581795878) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 1117005965339246636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305049) (lf 8117197971152999383048) (lf 15101305049) (lf 15101305049)) (node (lf 139105067180221) (lf 8560280150977884684358) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537050976269) (lf 1116991674574110772) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964745) (lf 9150666023434607001652) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803301) (lf 120955675049996) (lf 136905372803301) (lf 136905372803301)) (lf 3440913)) (node (node (lf 1400875) (lf 1117012567442522202) (lf 1400875) (lf 1400875)) (node (lf 12470512453668770955282) (lf 828737104602660872) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1974511) (lf 118758665027626) (lf 1974511) (lf 1974511)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 79169669398544) (lf 1433647) (lf 1433647)) (node (lf 16443449541) (lf 846753702135431180) (lf 16443449541) (lf 16443449541)) (node (lf 16846315731) (lf 118759604551736) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 734172510832263184) (lf 9731940491) (lf 9731940491)) (node (lf 101717107957911) (lf 9298086840443081441308) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 972878680957845560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283609) (lf 8560262125584258891826) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312389) (lf 123156241842220) (lf 10537312389) (lf 10537312389)) (node (lf 1135011022429913244) (lf 8264952088618760306734) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990851) (lf 129751499767816) (lf 1990851) (lf 1990851)) (lf 1007735)) (node (node (lf 990895282651824268) (lf 927848738104918074) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14698504331) (lf 981902372551442504) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613)) (lf 3375401))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 16107552912) (lf 1116971880478736400) (lf 16107552912) (lf 16107552912)) (node (lf 48934106587159) (lf 1004403881905946644) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028069) (lf 118760409858116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 1008895936393117712) (lf 11745222791) (lf 11745222791)) (node (lf 8120639541) (lf 1135002771930857516) (lf 8120639541) (lf 8120639541)) (node (lf 16980353243) (lf 945866978798223434) (lf 16980353243) (lf 16980353243)) (node (lf 8255135803) (lf 9003074058645175894072) (lf 8255135803) (lf 8255135803))) (node (node (lf 14563860629) (lf 95668450951214) (lf 14563860629) (lf 14563860629)) (node (lf 1728707) (lf 8855274923874838855732) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 7969840191345168711688) (lf 16443547845) (lf 16443547845)) (lf 1153058960071049438)) (node (node (lf 1826967) (lf 117660831105096) (lf 1826967) (lf 1826967)) (node (lf 15906414733) (lf 8265105228598277226574) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 6936804515414115024916) (lf 16980517101) (lf 16980517101)) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 927827290380140572) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777753) (lf 13154115652) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 134154915053656) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 837759151358033948) (lf 1187977) (lf 1187977)) (node (lf 138001394393267) (lf 1135007169977434156) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 1062970465587028060) (lf 778327) (lf 778327)) (node (lf 68727329235005) (lf 7969885260326791331908) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 878301994975412276) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 8043744285419708792884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 81373255860236) (lf 15503777959) (lf 15503777959)) (lf 2105569)) (node (node (lf 127005338427527) (lf 1135020366734786638) (lf 127005338427527) (lf 127005338427527)) (node (lf 16175079631) (lf 9298167939321234718810) (lf 16175079631) (lf 16175079631)) (node (lf 16040911055) (lf 118758396592166) (lf 16040911055) (lf 16040911055)) (lf 3227973))) (node (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 134702859493557) (lf 9150395794262824747036) (lf 134702859493557) (lf 134702859493557)) (node (lf 2040025) (lf 16375513183) (lf 2040025) (lf 2040025)) (node (lf 66528305946681) (lf 8707755006783841157158) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243008891726479364) (lf 98960543219756) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723570860085) (lf 1117010363385823276) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 6936642379230459625480) (lf 876645) (lf 876645)) (node (lf 141304224719037) (lf 8707854105766852788298) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85835946946058649289785356) (lf 1135006070465912884) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259970569) (lf 1135007169977581622) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093924) (lf 6272640659568023879692) (lf 136355080093924) (lf 136355080093924)) (lf 3178773)) (node (node (lf 90068884532267569981440010) (lf 1117015865977405536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 909801897895477256) (lf 14698569875) (lf 14698569875)) (node (lf 1974509) (lf 134151828045866) (lf 1974509) (lf 1974509)) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 11745452175) (lf 6641611572038928285712) (lf 11745452175) (lf 11745452175)) (node (lf 14832672917) (lf 1004418175020449804) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 134152767569976) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 783715955024183312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617327796375) (lf 9298122869240100470812) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 909834883244310596) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185305) (lf 9002857885863061717048) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838921751) (lf 131948912074796) (lf 5838921751) (lf 5838921751)) (node (lf 1548473) (lf 1080959575597318190) (lf 1548473) (lf 1548473)) (node (lf 1876069) (lf 8707610875103090622472) (lf 1876069) (lf 1876069)) (lf 909407)) (node (node (lf 516129) (lf 981891933633462330) (lf 516129) (lf 516129)) (node (lf 1810635) (lf 1135024762163740744) (lf 1810635) (lf 1810635)) (node (lf 62129722662957) (lf 101165002326036) (lf 62129722662957) (lf 62129722662957)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 92487031319405306755432466) (lf 9150548910053085855760) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 909808494965243924) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114357) (lf 111063962566726) (lf 16712114357) (lf 16712114357))) (node (node (lf 1187857) (lf 1134996725959720976) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 927840484519739436) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 1044946171204460618) (lf 16980386013) (lf 16980386013)) (node (lf 16980598971) (lf 7969885255928744820796) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416360585) (lf 963877534318641198) (lf 12416360585) (lf 12416360585)) (node (lf 11953940559313576148996) (lf 963869282075738164) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 8117450172732132589576) (lf 7986815079) (lf 7986815079)) (lf 8658067553)) (node (node (lf 6509830161) (lf 131948912115747) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339946054) (lf 9150593980134220103758) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211051) (lf 7305793440084505690132) (lf 7584211051) (lf 7584211051)) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3178869) (lf 13355901063) (lf 13355901063)) (node (lf 33538930286613) (lf 1080949679992438812) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769417) (lf 13556768842) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880247) (lf 129757942218856) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 113254932742188) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 76974940848136) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658288700) (lf 8117540277710028996676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 107214463893556) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 9298122882434240004148) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161895) (lf 97865930522636) (lf 7584161895) (lf 7584161895)) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 1008923977362178134) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1843345) (lf 9298240000213807661152) (lf 1843345) (lf 1843345)) (node (lf 1974385) (lf 134151559610406) (lf 1974385) (lf 1974385)) (lf 3162439))) (node (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 9150422815860589019164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 67626206978123) (lf 909818390569893926) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943288) (lf 7453331375972059414570) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1243022086335799300) (lf 102265520603180) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 33538661785629) (lf 1117012562409111596) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 8559955857719852957704) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 9003002018643323879512) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736230924) (lf 963877534855512118) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 1116994970222919738) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 9002758782482003574796) (lf 7315742795) (lf 7315742795)) (lf 3326229)) (node (node (lf 837765199679471754) (lf 1135039058432458864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14564352197) (lf 1044909887320743944) (lf 14564352197) (lf 14564352197)) (node (lf 1990771) (lf 108863597101106) (lf 1990771) (lf 1990771)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p31015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x974167c319059d0b4618c82d089031354240443b89ae10ea21ec4d708790efe26c83be878713641e14387865a0e1a1c5c32d07150e16196838487df0cbc1f744e989a613a2272c4d309c9139e26984e69fef07247fb4f3d89ba3cf27e6c1c71f993eb626f8fac9fbb07247ee4fef85863caa7d3c1bf1f21075e2c18fa6816f02dc0eb433f8c360cfa7a2c3291e893d0e0e58f429ed70c647b54f5d86563d721e7c4e1079d07fe0e481fe84070724101420183920802249c4dd09250e6e19a839a84d7072c13541df838e077a0edc1c703b507860e381e0840b072410242278102089a123c1cb048d092e0e5824a87f70cdc1fd41d9838e07621b1c33306c5115626f845488a7137c229445189be1142127c1cb049d09260e58248849b072c12642078392081a1b0c33306c10d76199835c86bf0ccc1af444d89be1132227c4df089d13ce26d84f28937137424d449789ba125a24ac4dd0929126626e849886cb0ccc1b24fd985823fba7dcc1c91f71146e28d8fd89e83137c7a04f6183963d82804c10f029107762ab81dc8f1f1e3c0d6500780760d02802c0dd1fc5400e28586468f3321bc3cc5001824e3f7c0a44813906a204a3ddc86f0f753ffe0ae818e9ffb18ac1a08ffb8fb6218a7fcc0db1fc53fde10f808104053fd63be88629fe715542a686a68b5b16b42d9851c84571cdc11581b886cb01842ab836486830ca41a04ff18a1a00847bf4fef8cb63fb609282a89fd7059c05681b89fd314b42bb4fe7837a20dc0bd878b8fa21e2a7bdc6bf05d105e60478f7b02f113b626984ec9a7315342bb4cfd8b9a172c28e4cef824a0a92673c82f10db21bc4364cdd99ce33bc0b9817519b933be67e816f19dd33de2a6857299cf33dc67381711a713f96393872d0e053f8e194803b01f63e7c1a04fe1866e0cc42154fdf89be3c5c7e6866108a53f7619a85930a393f6e0218f3a9fb3143401081de9faf06bc0a34fd58b0201cc27e81f310821e863e787a09fa7051c7e8c1af03253f3e7e58fcd80aa077a7e5c5550aa21cda11ec1c504793f2635f82ea9f8f16040e1820b1ead3d9e3a48f669f8b1d341924fc38666152c1b04fc1838e15340ed4f2b86260c923d4cf2b0f513efe053821a9f7b1afc1764fbb82ba06527dcc593011208127dbc73b0c4e1b7a776c5d90baa1472770c43308c93b5e7768ee106e23b5a3adc20d0eb53bb61bb836b1dd93ed61bb852506813ece1e3839a9f631cb439286ac9f5f1cf436f4fad824e11427d5c03906853ea60d781489f4f070c03b81f4868714a41a1475b8a52160419481c300e600e43ad47db90521f6a7d2c1af02991df6414877c8bf317e42f687369f4714cc37e86469f430ca40b88f451ebe3e7e3ee877f8f9e1dfa7cec5090a161b2a78bc5571e2d075e39781d704593e6e3ab83249023135c3fc87ff111221643b58811018a066c21e4f998e9a1c227cbc5c5063a029c10c4f9590fa21fc4294f938b8a16842f14f9189a61d1427546a18d721d1c39b46918d221a8439b4f8f80ee07ca3d9c8770f6538f670781e31ba51d9671d85271c790cfe07883fa85230c6c1484069806a0cfc03487650fa93e3601a833e83bb071c030822503b93e2e44487a89f1320b47c3c87f0f053e16093814c9ee319347b84f838e8a134c2e183c30bca3e0679587f88d731aec35c851c9eff071c0ee4f17838e3c5a7bec52f0d3615ca7bdc1a501893de635e84bb0e113dde0aa84829eeb17142f24f738b8a073c10d4833906a20ca7b8c31b039e171410d81a905253dbe02180e100593db609282bd02993dae35b8157059d3da63638f678b961cda7b2c4db098213ca7b1c4dd0d921cda7b0c61b01e2092a7abc4fd1eae16a27afc25d01b603f27aec545009e0d523b2c8790ec91abe069806e8d571abc39386aa9eb71b4c2d44f598fbe1f4a19dc32906753d5e422887710713d56369862c9ea715fc2d24f5186520d0a7a7c33f0b52211e3eb879f90ca211a3adc1f50f3e1d6c3e983429e9b199409882a89e97035c0374f4980f63d223f7c7ef10ee1f4a7a4c0791e8f04cc0dc4f458a5600ec1a14f438c321b241264f418cca04c4228477b865e180406e83ee8d2b213c3bd46898d121a5439b4f3f8d0a1ee444488689e7b1af424b4f3b80fa027a79cc1c91a0516ae347869f0e6d169e2d584f70b4d3cde09a81b881c701f410e820281c3038c07081b89e6b1ecc43b885e9e6713842ed83ce8e1b082c6f8470b8e161c943864f3180be00b2789c1cb04e63c4a797c1250576051a3f3c8290fcd3c96792879e9e5b1c8c2f288871e5722244284f2990ee1fba3efc75b0fbd3c9e2c0857f1bd5210e43b879e9017049c0dc475f8ebe202a3aec75d10851f863ae87e09e4b21dc4224f238a5e14c471e47f78bf615d23b1c7630fed1e963d288590f0d1e5643b87949e43032478fc8310ee321643b84f1d825604bc0164129825a04a40164f1b824604840164f19814e031a78bc06103bd09ae13580e504953c5604780c0844f071c11381fe9e270394308824a9e2306bc0ca4f0f8a4619d43144f0d838e008428681e09e1706c40ca4d4586d20ddc1b98d449e133c247858f0d1c613c26784826104a6382a786c2571bf53c2e7068f099c3e096c6fc4f0780b201740dc433d86520cf2782cf051e0e00c46ab4f0799ea3c16019803719bd) (ReplayFast.packedGroup 6 0x421e05381f1018a3e5c842cf8b0ed5420e0da8146a10304a4155507f81560f0a83ec5a11f7d41ee252864ea0ab1b2424d464f837a023c7d39055106206943b880c48b8f194408f843c83e71ad40a98319094a1cfc0de84d3105620b43e18f87109e0b44167817b02fa1b8436f8f6700e6160430180db0b4a211442187b3107207cc11e864f0b8e20f2826c5c3209909163618161048a0bba83cc169093141de37088858f16221283ac1570d6e0b42839c17d202e0312838c157090541be0da8148a0db0494155506b80aa3dfa834c38f0929419e80784eaa0cb15347bf40c1a02e0302831c15f093141861f88492a0bf170c1e042118642084282ec55706c5416e3598482a0b30e3c24c5055837a415282bc10f0321413e1c9808a84271cf41098fa6a07b1ad444685c503e221447c587c3207a086281cc3df146206ec0339038a06f06ec1e8903916a61dcc2e1885b0bc93f7e1c785e782d21b2424c45e18bce1c4c2f047a5837a13aa109c82d1062213c42b86e10e32178a108c213062a0842257cb4700ce3f7a1dfc3d5206e2d1a108c21314ee12bc5b581bd0f4a12742508b65077e28c48278b4700ce08447efc0c701523f7a108c2f10eda1e8c186823115922ce458d808f03e20842827ca310d7a2dac0de8b6f168e019c2b383e30e8a0e3c24c849303620fc45ae845909da20bc41887e910ae0dec2f2834b0b7a0f3a1dfc3e104261e9424e8a77095e2dac2508b65037a2dbc1df8b46a09716e43208702877f159c3a286bd07aa412c5a9845708b2170c5ae85e5024e0fc442d8493089e20041bf834b077d1e9653b84af16d606f410982f1209e28c418687a515922ce45b7808f02a641567d390539f1205f2828c7590eee03ea3d2c2f1061a08c45648b391636023c0a981f102fa1e94108504f94ee12bc5b581bd168e08d41178b6f1636159c3a290331ee9413605483c0a0970f841ea8b6f16a6159c3a285c320821792824c52f0aed411e0a9817ca08b1af424c504387a20f745a98b6f015240a62e1834d078512be81284bf042725c44b78b73168e12bc109849d20522dac39f849f16ca057c0878191011a026c04e809914623c6c03381bf01921dc441884ed08ae0c7c0a55041a06213b281fc34d06f5084e2578b4716e60bc41858ac916721ad48148b6b0e7e084c5188067037e13ac415882d10621f0c42787710dc2031c064820d207b0694168503b8f4e01ba814c4751eca12be5b98a77205212ba81cc0c701520f445a9503796a6159c81ac5c30bc912be53b8b4716e612bc5b5873f037a40d4518806709d62b24418808f0ee2032281ac73f046a08bc5b78ac916362234819c4eb206320cc42d44af94ee2d1c17883df1462019c5648475011e06ec27980c90eda3e1c0be8155095d40be42e80c6a05b1fe43b5502b897a13ca814c49d094a40945b550278ace3dd2812c47509e5408e2e4821aa04315347e6501f818e407642e85e4a03705f480cc0c9202f1dc43c350158ebe1f62809c6b30901404605487609f2b3e54370500f8dc24036427882ca0173e9c800cf1f018d1e863d087929ffb20f441547a780a2014c0dc4213846a084c39e8b6e84271ad4117823516362dbc0f885a104261b843d388849fd714b42b94fdf87a62d4a790cf211f4d3f560d688409f9f08c458d4fbf818a178c42ec77510b912be2578b649f6b14ac7fe4fb3839e373a7d0c09900593e4e35988289f1f02a40634f8d8e7e12942744f7785a21f2e3e588369ee303c430d824c9ecf1b7c29386e082f306ec0bc4f5f83863f527adc3351f653d3e1948f4e9eab071c8004f15838e3f3a034c32900d1224e15a8f709123071c7ef488f806603ea446c73d1f25222e2938f549113149c7ad487f83763c5243ec4dd1fd521e601a8fb490ef1aec7b3486f863a3efa1a1c329068521961948f8c90b300ec7d048358b063e3a414c4d51eed207e01d8f5e8fa300f435740e38392038a10cc31d043107d60e181f483ef070c0fb41f3838607ca1c6c32d071913ae26984ea869f0cac1a7435586560d52149c31b052507460e081d084370c7410d4389865a0e2211fc1c5047d0fb601d833c865f0cbc1f6435186560d421a9c32b06a50d5e195835687d30cbc1f443eb865e0faa241c4d509050f0626c83c08f971f443e547c18fa21f023d8c7d10f611e9e3e887a68f3b1f443ce47758fa21dd20d6c83503591e2641a8788900320d440047ed906a207a3b9c8350ee51f3e41a87ec8f9b1f3c3e647698f9e1da2007c829001d2036414880c90af216442b47ff90b21ffa3f5c8590fd51eb642c87ac8f3721643cd47b790de1eda407c86f101d1fa643787e8909f21fc43e481d90fe20723e2c87f0f891e8e43f87a2907b222441e476191121d8240dc88910351fe644487f88f8722243e147b991121ee2329c84f0ca521864278860904b213c4124819909e2062411c86510451fce43287f28ecf21943b3481790f2205a41cc87710711d6643b8758900b21dc4024723911e1c8a443c8930e45219e445872290832244391483f911a1c8a41ec8870e45194e433865289fb20f427e483b907613f241cc83909f91e4e42084fc8f2320fc27e41ad8f2606b23c6c79103591d863c681ac801f1d8400747598eb2003a3c1c1bd09a613ac416887f0f06054c0bd887d0d6a1b7c41588890f86)) (q (ReplayFast.packedGroup 6 0x15041a7514d887e452e02b8362a29301dc2c1838aa28f19cc315514581e2186c12751438f62221a8a0c611049144fe0398094a27b0dd41a0435586e215040268354a2771a9c20b86aca27311dc3545137858e04540a5513580aa0762899ca6b16920bf459850af8c3242ba898c6b50dc13bb631986411dd944be325845d0cf944b62b185e0878302ac1e0512b824e0522865c1a5018d427e24f86b30e7e06f484f8303219544a604d81949e6306e40758f30a24f05a43648496a24b1d1c31c86a8a19b1cfc86651238ea21aa2057c0ad015e00b2260c4c122431d44279511f82a6447635a82cea2371cfc24f84eaa0571d448155119837e2c6a88bc1bf09d94456328811f0525444e252817ca2231eec3e3472390ae1c8a372d00d0dc941de17e9076a21f170c2f14f6f80fa07247b75053837a0554250905309d120460de88109ab305cc0ba8d589603443c58084a114c5443e24f84a514b540d62b29034a21b4434887845b174a127c5d9510f950a12945cf510d88be11645e2849f17a1442e0988454a2131acc83346818c961a02075c0ef01d606e2883c56706f53eee0ca8fbb02b60812882c2c3028d440e0ae81b8a203057417650ff82be0e5424c50fd8e8a1684359849f0dc1413e05a904ea187047c86150fb8b12080a87cc6b702ae43de3e182d0a0e31adc83850f582ba3f22879c4c71f752d76860816916ba0bb284cc1b11fee0bb2408c1530d6e1284168909902f915ee41e88108af315e427f857aa1e302a40dd90efa13e43b678f80c4877f1d140df83bea1d70414089802c946328c406250e9807a027a873c3f108a1406680c8176a1cb14cc32350e38b220812870c1bd213d437e35986e0a1bb098c12e8290a1b742640bd47ff8ffe20c286cc2a50cbe0932083c159020e064286bc23b1ed5435611d82cea1a7039412350d18262114a867c12708a5433627490cba01a1b7a864c7c1110d431e1a38048a0cf1cfc83350c5866e0cd424a47ab83e23e5c3d582d09f43132c0d781230242415c08b8fa0a187194414850c1872e059c24c4fbf8e7a06ec2d0808f1f7d424684887fc9fab047c3288fd4a17f04940a38065018d42ee2368452a14722140be50998f121f223d5c7c50f5541de0a986b520ee05f2109c5a1042541e6021809e8f0712943c150598ed21f72821c75d0fa93f3e01f87a700592dce2a9836296df1af482c4b6b824a052a5aec20303fe164c83c4b53901e20ba5a3c1ef05d92cb642b85e0903b20744164b1b815203121dfc5c301523efa036c06d005a0564080818e842308441f0821107be0efa4b8c15316e512be0ac815b00590efe5b58b6f095e06740cf821107aa2d4c2e18b470e8a08bc58d8567077e3e0c428834d1f162d747b9821b024e2cb40e682bd12e112be2578b6a96e70bf484c44af84220f545a984af015608bc58d44af96de084406b8745045e2c6c1df831d10b621444198f8b09da3dcc22b8f6d1659084625783dd04212ce62b380670bc221740644a7783720a7c1164a318ee21e323fdc81d0ff5204642885e2842329dc2578a31042213141e88b4716a602a459c87110e7213cc22b8f9b028611bc0cb8b5d011a410c1a6881096732dbc25783d116a6170c5a38a77098a28c43ab84f308de159c5ae85e51f02410a4b7c56700ce407a257c96f095e3f3a564c10f029512be518896f07a62d4c0548b47159217ec2fb85fd16d606fc53b8211214642fc39f8b73099e1c2435f8b39217612ba85fc0a9037e0844275849d021e065c0c9808d02ba031459c90bb8ed607c47c590aca1471724054882b10623e2c3fc8771215a0f0c06280c7041a0dc41048ed296cb043c7d4818e92e31994155496f96d608dc8518b6516e6127453b821112e225bc85d809d01320ed43858f990d761afc10286410d7202dc01690bd82b2041c0c950bb893a084485cc10f032d2d9624e8a77093e2d940af8a77042242d60878192a1472b245b78a311f4e20c442b882b103606fc53b8211216a165c2d08b730e9a133c7bc87090e162d9435886bf1672055c241837f2172023485150b9832e42de21183baa16b17842b38b46a1571714053882b10623e2c3b888571f2e42ac06250b38ed22132858c65d0e6d0f062e483c0a15f185439b50ad8b920862855c20d0bc542a601c8094a14b1b1c17650a187e2125c3968450a137029c2e28fbea07306ec84f81f385fa07ca81bc0a7018929de5188a7721360f745b78b470ace019c3ab9039206e1dac39e87f916e6410c2618b5d08d213ca84dca77146206ec1088b6b21422dcc85283d30bfa17dc2578b4716a6426c3b5877101521fe441884eb09ce1c4c22b845907862d741a584c9024e114c853c72d1f3142965b58b6f146242845b9897112de1d34852849d0942426c5b285b10b720e8426e86bd046e126424981b102d2059c1fa82050a3a3f2c2ec822ca14b06ec564808f21473c840338b46a14306ec252909f10621dc42578b6f15920c14327509f894a1cfc275509d9062215c3b8882b1f16029c2e28f7510de079c063509b8422127425087090d7a2d9284cc6b505a1425e2c482009017137c40547eb8fd620c2085c10b020200b284ac1f105a1424e41f9091901e10f2847c10f029d42360af9058a117165c1dd4117813a045c0c8500f8e8a403c7d35087811e421a844cf1f09d9) (ReplayFast.packedGroup 6 0x47ae3a19052a3d347a420d8c2d007613ec1b4852506821f743bf80dd1896104c18f91eb23bf09b48ef51eba3d603f48f6cc6d02e631528f5cc4f04b231528efc7310366184414a824b04920c7c00e91dea3d3312c62981e917d61abe01e80550d5d479e03e821d03fd47961698316a31711f48c59158801b15fc00651e38046005404f4a9b89462a6a8f0c0010681477e0ec91dd843a0bb28edc6fd0b7547661fd842aa3af079c5f5519b8bee08da821c07d04053d3e26f84dd0cf63c862198bc499070cfc1da8c0c986731048cc8c3297b30db41b48ca2971706fc7904aaf84960bba424cbd9155d0cfe19f83a1109122260ba8094909330b463a833f237231c4626839f18da2e2c62c840d18ca320c6348849084631e2424c5210ce6180444488491999320e63891b9189a0e7c6368b8b083231625c5c581041a01cc29083290072320c63c8f4f18d2100c6328fab0eb61f4c3ee87d7059620143b4879f04e602542d48c4f09462e2a7a7cc8318f200e42c0820d00e614841b98f4f06821d6c3e987dd059620143b48273012a313c2518b8b19ab103c6324ccd8da618a2641c3291112211c7d54bd997b212845ef462ba0860d021c0cf5120b2025219fc33f185a10246388c83199a31d42908cd518c215fc8cd841f082a31e462c838118d20dcc7a786d50c5631528dfc4331739466e19f9093884230b2669c37710c933366418c75185a0cfc20f820f041a31c4290833f185a33546388c55189a18ae0c6840918ca316421084c91ea231e418f87d9199a1804629886119a618aa66ac41f00723162669c25104ae0c5c1698c4e999b19cc655c41518d1320e1d8833e97c71624102438189be138462c8c7918ca318462683290a4a00e43008f510386160c3e988390a8615041c04a99a0b20d024f6c08f15d90cfe19f8c2c8a7b2a342508baa89a32f1422c8ba4867f2a64636833f1956320c20c840d18e21cac39a86a509a2103429e847d0da20de41b68bfb238232b229ec4db09be13745ea8bc508b21b42268c4d109ba2f8c66a8cc508fa27b4669853c990731b454c833f195610346388419199a148c3398cc50c0231c48cd8c830a86424a8cdc54121270034669c57f075a334a666c4db09be137466a8ccd08fa424c8df8bc2a127137c26e845b08be2e5a655cc711986466c65586732125466e395873508321a92655cc711956424e20c8cba99571b441bc836d17f2470465546d189b613745d28bab0942043c546433f867e1b442018c648da3318454c86d118f1422605481bf1917422406346d1867e0504636833f18b231c423e84dd17d60ddc36886750d9d1b4623b8ba48d9f050c629400d88fa0cb48ac87f50ec61d7c3c8800d07dd14f623e86010a460cb48ac87f50ec621843af87910c520fa41f7853d0a7e150436786d1023a424a19fcc590e6a2a6439586a518da31c463c833f0ce631a219fc0390a4a3d443ea875d152a0cfa641c4df09c2320c1b28cb0952b150c2a084fb89be13841c0cc4b06ca317219fc0390a4a0ca426f84dd2336330c66a83731ea21f4c79484fb084a0cdc19f8c8b038a20e45d284db09c20e045df84a1021e2a528eac4df09ba467227dc4df09ba13ec2ff9159233a33328cdc0390a4a3d443ec8861233610928e9c0e50499466e29284df09ba039c1fd85ff0a22140c31486cd0da6149463a8c6906e6466a8e8c0d707c5473e2c485baa39b40c42f14a99953230b28e5c47d17152a666368c710846103c54c8c4d18c231642c1852500723d443e98f2922b23192139c61101ca09cc1264a99881e108c0468c710366137462c8c6d18ca318429280391ea211f403a87d30fba1f644028769104a2e2c627861101ca09cc12682d3032a31540ba809509560c04538483f8cfa21b441f432f8c120cba548c47d15222a641a68a86a393115c21551c799ce1a128e2c57f10121d7c3f987d90716000c1a151c38efe03da8e0c4df09c2465a8dfc45d174122261068888a37b14441fd516fa2de1f728ddc4210e0946e626e84e10112164c1cd51b78c2209328dac01b013d46ce4308628a363137c26e9198a35f137c26e84e106ba0d7c284801b073546b61888192a15b02ac85651ab875a466421651a98b6e0f8a8d3c1bd234213aa8d2cf9f01ed205e40b87d4a3471d147d391a1a06217928cfc3b30e11467607383faa33715ac2ef85baa3330cdc19f519780ae0d7a8cac74b098e13ca8c9c6c902d20bb28c8c57f22c714a48b1505d80c241728c7c74f0d59463631586690aed456603a9158a31713ec1f751898a2208128c3c2d31f71461635e8492a30719cc2b55181840645fe2848f7ea2fb04f40dc449b82be126a8bdc2d3049945e603a9174a2ef15041b8804d06a545d62bf8388a2e71afc3825171852a092a8b7c77f01f5442e332910aa1e70c3c879516da02a3d428b5c0570fa12e2e06f860907dd2e26005823e95032e245c584a1150121264308848a2cf459c07e516988fa0fba8b3c6950fb23d428b2c5810b49458e7a888470b49458680a832ea2bf135c197515d8bf615c28adc6750c5522262c08888a2b311f41c5515780ea0e228aac0dd01f5081e28882068fcf1f9c3c851538fbe1f4c1a05151840245440ff51478a22191a7fac5830711223e06d825d228e3fd444751478a4609743019146a2a3142400d81e0a29f))) (q (q (ReplayFast.packedGroup 6 0x12c424952cb8c3e1a0a7fec4d31ffa472a442c6b30946055444252c9866e449c4f84f89894a3e2488952c78b1a0802962c49d08594b0e48489050a394b060e791148fff0d343ff84eca57f151c2ba47ff8ffe41fa95ec01f06c14a7e2e685cf0e521ccc2379243253e13ca121c2bb04854aee28585110bb922160bd88851f6d04b615482a7025a3dfa910c2e924420baa95cc16504050fce1f98450a56f16dc38152b5835e3cf2959c3f5071e124a958c5850b754abe2658196a3d3071c0e582a6a1b7447c17e815321b5175e2eb91e88d0f11b434352ada5521472955c11f247904be228844d025e0d82954c33706661132953c923124a147248cc91712321472121c2431fd94a961328e56a5474a8c582845915ed4a8e22f845d15e54a86721836b1c711c4678e84528d0f0fcc7d646838d0e1c44341529f8e6648941ae8fad081244aa94ec2b524614a6e05e81b8a53312dc24c52978c9a48c411d923510d2066c3dc9214a177049c85d5295824e11b487352938ad22af2948c08104050f0e055811f07854a3e35981550dbe22140bd43c3869a19441e142918f760a42946c56906f94a2e2678708a513057c25c8498a0c712ec831528785a60802942c74309d94a0e011801d01794a061208f4ca4ff04c4156527d87fa0eea21dc11f08751b9625290e106061b927f3cfe709d549ee15f86a69f133e2427452799b5e398412e8e06a1930c34189824ca1230c6c32890c922290f0e84883c2a4ef06bc1565275837a411e17c904690d7213c43552738e8a13b2938c74509c949be23a84bf09e53b5e0d483c29a7b3b5c69e526d86ee0dc4719526b8c8a0d1429c52698a8a0d5a742c13105553a0e7448e8306d23a12933c4bd20493bc66a98ee706d63bc2932c30f0e113cfe79f911485271ee4149524d81da4932931c4cb20ad49860aa90a321bd1a8e3518578a4bf494424c525d85a60a0292dc47524b312f48b0417f894a43847c4817e8f071cfc3c1525780ba077a8bdc27122f5495672f8d1706ee38ea924c07b2491494e3a19234a48b12dc3814d5582d20bba6a7c0611efd353602e92449a8b189c5d74d3d9a9e351469e4d439a9a35541b48d42a4a305a40af8316a49f017c2218362a49b0b54126524b89620fc421251b5802246d2924c185013d491e4238342a48b0a6c0ef5241a482491468583671a1949161b783751c65490e23790cea483344471b836b1c811fae3f584eca47f0b641024f6588ea3d9291ec34d087948ee072824a9db70dc41bb8edaa47311cc1f14ffd8d6e3ff291bc0eb07f548d622f9233a38e13b2918c64d0d0948be02b8fc2a45b339c276522b90da2152914c0e90495489e3018fb4a44b015c1b0423f8c06036c11f423d81b608f2911c01b040548860428202a05711cc8154f5f841a3d7a7adc58b1eb5456e291915a999b149c666521f80763d42884c49f2211444e0de911296bb1b245ae503d85f640f23c1c2f70f054876294833aa40303b490051cb837a472a65dc4a11975486e06890e8a3b714cc8ed48798a4a21e290cc0391ea144de23b9136822f132c08b504b8992412a83dc30520f53dce18e8f72a23f0bf488f50ff897243fa5b7c4b716dd423625c908c9f570ca47d54835838620d2260c47309813fbe3a68fee99a71494669513d8a5644f2868c66521a134e629786991a71485e2a385490e6d403e252900e9df312d477c52158c9a0a42909c4eb0ffe0f0a77cc3f124253bd677a8efb08fa3be2909c15f092d48461318d18a41f14342828570a41b017c1af520b835e0642904c54f06c1481e02d81b8a40b36ac12c8e02a4073f2c78381dea40306cc8ffd0af049947de0e383330aae1ae28e5c4a109d1326622d8c98895711f48e584ab23eb208c4044269847609a28f4c5d30a39477e2d0873d0bc545a605485c3078545863ab84f2a00f01f41024f4f8c7e1aaa667c5c323453326163814a9977055465d4cc5837a05ea65dc1bd02f932663a186809923330c8dc8c86847b180c11e4c1589b613745d08a87094a2e9a548c25d189d21e61b49006865f13ec0d9855b23d20cbc2058879182a3084662833f01ea10740c8855b067e333c0b884df09ba13841ce8a9119753056197841d18da13ec1b68879065e3054219849d09be06cc6488a8508460642648c43309b6137c26e8b9709422e6260ac32f0816319243cc3af065d1b4606e9168865f47a46348c15065e30b420791e918b2156c19f8c2d09f60cac368813f189e319443c84330c12037c8b0487990f22faa60ac55b065e0cfc606832f185a312c789829518a613ec2ad91e9065e30b42078c4b1e260a541d18c690e6a1cac3568c6518c23d3c23e8b9d884231b2368c7350ab61cac3568bd918d2137c26e86d10cf6325460a843307460ecc5cb8c9108fa3262368c4df173a10cc60f86d107663322197c32f23ed3226136824a865f312c8fa805518b247a427d8bd90a4a00ec1a087d3100a03d40db80d700de052c00a91fb23be32246278c6508660cba644c0dd01b632228fec2bd029547ee26f84dd23f3183c1fd51f7a3d231a28fac0f523d206dc0a451ef8c22191a8f4d1e9082e31628f4d1ef23d213ec1b485250ab6303419f803701ba0d043ee877f01ee104c8f9cc0d02e231b28f8c5330b12476a8f4d1e923df10046324fa38a663e8c37e85110b75) (ReplayFast.packedGroup 6 0xc929efc1690d920baa9eec2c906494f6e2a5914aa7b3058c01653d7858e053a1fcc6c107f214741ca849287f30fe432e812ea59b0e5496653d58b9e4afa82ac16920a91b0636086c50a394f4e2959218a02b14ac80a53d18a92197428e400389b2135400153cf82e21fd49e6c82509514f2e1fe8cd6a79317ac39b53c7901a218a1c6c4d909aa01dc2c1838ca78b135c2698b8515e60bec5e6515b84c6456a9d2d3b5274a4eea9e1d3c30681000e3f187df0fe61f4c1c3800306814f0e40b8460a763136426a93b0a783102460e53bf842e08da80ac341202a4ef630084d509ae0fa28fac4d509ae18049dd91f507d14eee26a84d327754ee626a84d70c024ee41a153bb8da6129a9dcd01507d14ede40c87e4a76b136426a857f0709453e26c84d7229d4ece40c8462a76301d41c353afa02a4ea29d6c171275247d425453ab82e212a29d4c4d509ae03741f553a7870e4e96794882081cf039c01653a3809a0d421c5c57f07154de6238937896a749cc5a9843c865f02ac19747a183861e820f5c1eb0f3a21d29d0c65b0e6d4e7e2d08e1ca73b01849ce539b8ade15b428e52a18cb21a9a783cf0703c1363e6c58d8f06d23652936d39b24da4a82256c4ad08ea45829cec55706c14e6e68a8d0b06d234329ccc66108a5438e16d90e2a72f14242808576a72b42bc1244a97869a2a5a309c6170c261cda9c9c54d03bd21ae4358fb6a72318343058736a71f06ec182808f02f94ace36092b2a71b11dc89250238156408a9c5c5c9039e21ba9c4c6570caa14729c3c753058a4e029c2c2c70af14e0e160906ca7030c44192537f897e45829bec745222d3dce3a387028f5315943a080a71eea1ea47b9537b8e82445c417883110da215c33e871d0bc91126224805f06c54de632c8452a6ef0d7497293758aa61cda9b9d2170ae11d4622e8ed688f31d4423c84f2a6e3071c116536f9f7208b28fcc42f23f2109a02dc05b06bd4db62e293168437171410d87a9262f1d0498b432f8b920f04197821aa287136418e85c92286086a76bc5c30e82158c2f2885510b6203c76b536b824a051a76bc8011dad4da62b18684a57b143c95e523d8c96117491e4905920a242401653678c22093a9b2c4ff0a1216ea9b1c20b1c594c2e0e58121024a4c2a9b0c05700dd4d7e0dd8305011e49829aec31126b70b0c1925359899a1c2a98cc74126314d5e321870a8f5f15bc2b686b8865f20043d740ff865e31c207cc0ff000a03e28d3c54b0ae93a463a291a697bf037406d8e90954f2f4c5ef84a3154d4c7e2b385e0a27b165c98f43f38cba0fca83fc5c920fd43fe01a913c8487197c12150638d7a418a343c65d0d0d3a163328e849a9f155c6a750f58d8a43fa798c30f21e901b61998f3080d701ac036531da63a49ca994c115085d17a62f49328a6ab15942b4935397522e8c2508a8aa6a3394c0f28dd6a69f1d0c2744dd983ca37629a6d3451c5d4d2e6b2820d1bcd4d169a2820f041635729a2d3451ac54cbe02a932e9047208c3eb5349810e12340b553439ab608246e541d1809e074299cd3431ca949c69a48e1c99bb33740ba933aa39b1d148e69270906b4ce468945518aa2076a3d0c5830f4220d2819c7452066178a9a4cde3041a3582670ccf103ca33826a9c115029d347e9a48d5303ca347a9a4c1e903c639e29a3ce1d1a2e078c6ee5345841a083c6f25335a66a337a9a1cdef041a35b299ac20d1a054ba699a8d169a6f4ba469b4ceb99d60da46784ef386ee0dac7794ff580ee3fd29a0cde70412359299fc1e31bbd4cf666f82091a054cee6b881e71ab54ce672c81e71bb14cde06e852b1fc54cd66ee81e71cbd012e025804d1ba9489e01a9226a667376c68a8d0103ca341a6edd33303d2078c6ed53339b9e079c70d53318a52149472f532f8aa23dfa996c0351f694cae6848e2d03ce37423f7c7ef07114ca62a393278a5a15d2992cdf303ce372a991cf1b029939de026804b1ced4c8601d8fb4a63f14a43b2531d8e8a468298dc1151fad4c66939856323414c5e2b185e4a62b1ccc2a7812f25c94c4e0aa84a119894c46938930fa06217826c8c36b1b214ae67bd92b91f911f2e87087cb12e14bd639992f4a61b14cc8f752ad8d0e11b4956522d8e86116c9168c98a617092c28b8f1aa61306bc0da808b1e35068e90a81a3059d4c1e0af9056a60b08ec43387c5223d4c0e7b8910aa60304640cb52ff82324aba97ec46f02954bee1d99160a4671d0c325845b24654be60868146a5a3090496882eaa4d3013c93452138e7e484a97bc1bf24a54bd61e59242a5e715fc7ab51d989624762978c0e708494b2e17b8a7c9d633aa475883691d451fae3f5837aa4f34b2c93c52ef8c22092a976cb491686127c5a052e9a5d20dcc1bc8d32a5d33af41ba8d3a9a6f3b2c75d83771a6d4b962a7835c9d1713fc9724db79d3e36dc12e8e8aa5531cbc39486330e091c469548710a5cf4ba497392ed08b626da974d2e913ed4bb622f92e6a5d7116454e52e993c611644e352e793be11744de52e58a021772777c64b16513b8e777836b1dc54b8e03d807903714b86022809ea5bf004400980bc9daf192c1a68ed708794b762c68202a5b708ec86152d9810a06e296bd03124e14b569698bcf08b22eba969c45f08b62e6a968c1af05514b3e19b8331084933b61bb8ceca59b)) (q (ReplayFast.packedGroup 6 0x22640de945b116212742e1874509d620b4418884f10ae130445e8753113a44c44558ed705e20c1417f88c111461afc31d87050b2e178a76bc337066a415445a90fd1dad44c63a2849d05f2229c76bc4c91181229e2d091308983127424d889928b622c42e185651d21126ea2d88b109b2127419a83370982229c18d8ed7117a1d0c32682311176170c8e3882b107a1ac424d88b50d66133c46051c78e86139422f88ae9daf08c424e84c1114e4e1c45182b1099e230445d85050a2622742dd85a106024e7c18f8e2e8983145c01584c1117a4e1c15f865b09760c2c1268fec89830ccc19b910b1166516c458845b0982228c18882b91f8a08c446088bb0b8647342d0889c89830ccc19b910b1166192c22d8743056e08c445d8565238e1392255c4ab0462516c45888bb115e130445e83e322c211a422b8ed711651306a2d83e324724582255c4ab09821d34118945b1eca0f8aa3bd47713ee1d144fe54778e821d0c4f9546586620ccc93689c6898308c4260945b064640941f146d9a5d220d436c932a9ad3145c2828331066e109ca3284248983516c11884c11f360f8a260c2310a2e1414198833706221304323842d031635a2260d45b098208c41f15475862a3f12255c0270032027c25547a38f4627ea58dc1bb0f0e3e1c3b8882d21c22c6c4e9502f91aa442c46f44ab846212ac6b4d4570a0a144c2dd47a3894227c2255d4570b2e516c0158021004e00642db87a3095606ec7f78d69121a24840548905263e019c81754738ee6031a6b4c1bb011e35a47e4c2ff1ac512aea2d94570f4616dc3a68597119223a49158fef0e9a1b3428b802b11a2092c25586bf1f921c1a915c2bd06493f2630f86bf28b623743a68fc905d251cc0d982211f8a1cdc324868d11d61d042b2910f245619fa255c8d10a2e00ac19a833711b209341798e251c4e37ec2558e2a8f4751bc2db85970a2e00ac19a833705e21bf418990c9063e1e8c47088d128e251cc70a847d1c2551ce15b82b111d63f6446a54719cba381412b8e188f4751c404787a31add35a64b68b3912bd1e8e0478335066e1e8c4f58d6b08fa35a23d1c08f03761e8c59c89b28f4702a406282158eda1e8c10a547180421414198850d00320ccc037857524da2422a37c335066e4612a36d0e10f0607caa35c0a90b863efa82fd05f094612944f4505f91ca127c47047fba0be1fec4145469824e113aa33c8310ee24462a32c1190c8d4c6622f9318a8c7159466754618e9649baa2fc639259d517619a83370d7a12dc249545589725152a2dc5db06660cd405d83cea8b338ac386c70d1cb5515e1988335077551560af90c49db30dc476c5085a23242148564f3381763ccaa29c10d0325472e0a981bd0e86116c8e5882f105620b443687c31f0e3dac0bd82550d030974340545185822daa92ed25d0509513e0ab905a9993049c2388cc8a89b0054009818902d5512ea258db304b63672a25c25904ca382aa24d25105ba3e72a22d4450555511e21f842ca88b154c332914aa8870af467742938c9a0a4aa20c1bd09423f9a3f5c45f0ad21faaa1fc46d1f5950f625281bd20cd50ee2a98659229550e624286ca8917122c21654378b0a161c39b5435a5c64a6aa19c65b224950c63a386aca28f14048a353318e661ca43564521a66238ec2908e388c5f18bc31b851ca85f394c33a8e56a85b1d4ca0651738e9a45caa15c59105d550a632c8450a84f36bc12c8e069713386c3398e1e83eb0b345c481f4a84b3e7c07c5423824e19642388450a84306f425084eaa20f49cc41787e9220d507e0df9284a4ff199493f52978ac64a5aa0ec6c705dd444617b823b21ae4444861541b878a4832a0cc3c52739505e044859304051f969d987e4a82b17ec2bc54138a9a1fda9c1c01b00263d2a9b4c77d01f13c9632d93828b53192c22e936883af082c2d48f2503ad05f60a982fd02f949862519260a7bb1d4c9ee5303a6063d32945c74d062a4a2a40ec1bd09423e4440e8480911301d444454118a16140c2bb50b189be42c28bfd0af049d058e0b183f7092906761118f7e81cf0b5412740e3807e039a064c21d22fe038a061c0c3033a032294bc45f0e8a4a5a36dc6250b3a1b6a879c6bf0e9643cc18783b50e11120e275881d09053e0e0548f82a81f16849af53e18d7e3e62911c1db03b214249115063a61e3e9a0d1c2f7034512ee3a993e08753057c83184bb1ef20ea40ca52d983fe020496c540d857e196c35651a18e8a46849be540b8e8a42ac9be50878376421aa04c733265e0aaaa03c20f1ac115ce28785070ae54dc60e49370a80b43446a78e84a80714c42a58576a6974d2c71d5401878a48ba91ac69920914806092873720da0ab415d82e324010f0e2e483c28527117c3a18569056a073c918923510d2066c14953ff8b0216a282cd05906794ff626f84e127cd4fe626d84e127f14fee8ea842486ab10cc1aa4f7d8bf63df29fcc0d30bf60f8a9fbc50b0ae94fd629685f30b750fbe30083eea7e700ec6ce47b5891e12242134267863e37ea0d1c2b304761ad431381a30f6a099a9f8c77701ed068e3dc87c303454fbe1868fc89e570b1479546318c7a18c428e53ed8bb21cda9f5c27904ee052a9f4c2711e994f9e2a5835ca7cb12dc86053d982ce4f629f1c3f1092927b64f68a3aa147428c36f53e1857e) (ReplayFast.packedGroup 6 0x47c0aa8e3509ae127428b85050a2614341e983e113a622e40dd80a90f1e3e1c9c78918886f12f42fc81f71d26221421b8e35103a135c2188239093a115c9738fd9099212c44c289fb13d2194439e86b310ce213c7238faf0c3e0b243554e4785e24f7271ac31d1c8d10de25e85f903ee08e43a2845909ae10c49738fd90992132c258897d139e236c4dc831b0ca243840de86b3105638d421b883c9d2712f42fc89f308b2270a746d011105524ee1a6907e903b170c2e2872193a6516c4a344378b8a16f4390871909ae0ccc19a8155103a10dc3b080a1079e05f449d4e358e8a170c71a48858a0a14342ba45f98bf2221271ace351081391e0be8946910b115c28b8505110a0bc42648e4713c612f474688df031a3f8418886469d1b12c44ef849d1d25391e723902b13bd391e22b81f7110a132419883371c8e34f44b14e4784723f644bf89e50e7e0bc419a83370476266c82a830b13b6237c0aa909f04ba5102442ce8d0d9a4f744f18e4711be07dc11c849d08ae12f425889df13b6221418189631d2b0454161827a9d2722144ed4e8d89922792723c1f70472115c0138513099a3a34723896302fa12ec4bf823b1336057410182e69d1b115c28b8505021e063c7f081af0c8e393e161814a9c8f046431f8fe09a7b18fc69e488593ca06f43a18331066e391c21580f5022a221482f4e4793ca1acc30f86df110638d641994209c0305f449f41f7897a07da459c2bd049507de2fc81f727ba4b9a3adc17d27ba253a2fcc457202d07de22b90171f3e094422b85170a0a17e433481f71fc21bfc32341f79f3e10842fc81f7063e145c128802b04961d6c33b8df88eb7145c128802b04963a3474982b312fd07de01584210a2e0af438090c903ee279431382b71c3d1c0615e817d1fe233ba2fcc31f1f3e094417884570a2e00ac19a8337099622cc125824d20aa07dc4f1865b28a2276c46f815501ea108435491230e7251044ef41f78a2e0944015824d05ae0b4c165824b0a0a07dc37f86471c02115c19883331c6637a46b3875b1c8a0ccc62e865b0a0a144c2dd83210bf250320fbc51704a200ac12682d3059649340138019066e4c2c0fb87010866393a380c3331c8d07de70080210a0a009c289833106660cd47198e3f18ba37a46b3852b00ea1d6c2c192191c8a1f4c38088431e5207dc7fa8217077a16ec11a929a9c030cc419b84331c6a35ac6f6875b07623932459ce0111653a4e19983371d2a10cc74948b38992115c7cf84cb13c63f2421082510ea605f4354872d1abe237c0138513062e2444101808f05de22cc80fc0d71f493f267f086ff13ca187c26584bd0962237c4ef909f13b53e7e7e48f9f08ae407c08a905fa02e258a80fc4570a2e00ac700826f0496257c22e8459042225ac160865b224538061998e01086637fa80bc333066e51a27e4cf9f08ae3f827cfc5170056141437f84211f92191c7cf824b08ae51427e4c2711f3f0cc46fe8e011f924fcc6ce836722aa3e7c19e4fc9866637fa700c3371c013c36119806e9daf06cc39b4ebf8be615d2153c65b054d392e7948e498fa6486269ec1150855333e0ae82e69637519c9be4a019d7e0da476549eb804200647a549d58a36035c28d8021003201ba486cf4309251fde39f8f888a371414198850d0666146c3fb8d3c8a371414286890d0a3634443fb89299ca6079c6eb490d9a22243415c8e170a0a14340f487f71ca524364af851700560cd419b8e491c963db44be824b1c0608ec25f847d1ca2243470b89011c06096c90284211cad2436144817d1e1a375a480c31f1c5122ee21083ba91631cb439286a8912b11f48a447a386360c744984481837e031221ac435090112ae0df90ed09d5126e82f87a311dd05f611784ab02fa132c24d47fb8aca084224dc2310936516c46e88e90152170c25e88e5037e1d144b788da8c0b1d0405485c30aca407a193c3011a0e0c7c684417d89560c9c24d945b02fa24340548929037608c449085c30e7a25bc484417d846205f225fc335066e264c82a89b882fb126c047816d004e006404f81bb093a516c19a8337097e275450080a9018a1db47c3938f02fa05544d3905513d512fe24d808f03761274a2d84bf0c0a27644d780a902a60be48394605811e06ec39e85a120ee51ac4cb44bf866e0cd482a849b011e06ec24e945b097e0c24302830513b202a4062877110623e9c4fd863b85863e6a302c49b0ac3023c6b144bf811e06ec25f8fc912f2259439e85a1060a498225fc2f1097a023c24e84bf0c9e27ac5008b1b197512fe4f989fb13d21cf4a0743278956126c24e84bf04620c9c0b680270032027ca2d85170a0a144c2868561121a248448c8ccf0aca0b2449245618376516c19a8337011e15844ea89f322321db43b88f87106249d427589a728ee415416289eb12da0bfc65d4561811e0c7c010850d05920af47f7920f03be4cec5c589f712d6159417f8e2c8abf023c66f4327846212fc3a6849b28b60c94366849d05e20c3431d84b7064e24844f589d5011e446480b8cba864f134c0dd83270e8a193c7d38895121a2454480882b0152170c66781550d6e0c6441e90330ac2157c3fd881d0c0a4bca31dc1bb0a2e1414289850d1232274c4d1808f0152054c83944c1930a442c4ef449b893612f445c449b893608c445d449b8936)))) (q (q (q (ReplayFast.packedGroup 6 0x11d425e842481270cc419b8115012611d425e84268127024c4e7809314061e144f2864b04661d0c08a817b0a0a14342bb829111de06f40be8953033e0f544ec84378b921ffa21ac1bd24650a462b48291055e0ad40be898f1fe24d74393906c833f15a40108019118201bc97b8f2f056a263a049c233012651540cf89ef093e1cfc0bd935d06221d5421b92d713f9067ea2a873f09a61e14282850d033e15a42bb8291055e0ad40be8ff126ba1c9c3aa906d0f462624498897f13063dd42e2864b0d661c8a148c0210662006419982c31d4a3ab41b58f4b1a5d067ea2a873f09a61e1421a8291033e05f49ae8755136e26e449c89c30c961acc2e285f8886b0abc15a817d1fe24d74393906d12f90a463c289b728aa1cfc08a817b06620cdc4dc849f09d220bc4368c990c3e10d2049c2330126236c47582910f0a237c39f811502f61414198850d066e15a42bb817d097e3fc4161885510b6214443688330f8644bc342861f056a10b446a849d19de126c9a7823911b2066435a82cf05f6232225fc021003205f44668ff105863dd4474823500de4cca049c2330e7e1e140bd81bd094a13a4417882b10621eec4368f8b10ae024c178817d1fe20b0c19287270eaa41b40be8437097e24e449f894b12620ad42d444bf897e270c449897c897f05ec2b48f75253a262221bc9c70eb6409c4fe40938a2e1414289850d086e4a9c21b8785046607dc25f817b094a1cfc0de84e9105a213c7c3882b1036094437089150d6605547c9931320a6437c7b3901300ea00dc2bf80dd01f61ddc3bc8f290ece1e7c1c4809328c63d4a370c331022a1fb221bc1150f0a08cc0fb84bf02f6129439f81bd09d220ac3e1882f10da204c21b86e113dd10de0bd84a50e7e06f4274882d109e3e1c013851302aa414c86f938f011a165c21b817d04060c249a6481386621fb619b84b108591b860bd89db1372192c2b48685055e0a0414282390612447c4cf44bf82f6129439f81bd09d220bc4368335066e187c20990cd0d621ad43598493097e276c4f784c18ad244ba119c4c10f0a277c4fd8115137a23944fb873b0a0a14342bb823313e61b8445c80d70e763cbc4c2811f056a16a44398813247a0f544e946e1903a06ec370896e846726f42b483330fda08cc45c80671a920d341e989d2846705ec1ed8f2f13a626141e18233128d1fb601080190f6f08d4037478588da405a260c9f7022a0cc419b9455099635a4216846d0c3e277c4de856913f61cec4f484d50d661e144f984c102f619f443988130f9e0f4c4e992ab130a3cbc032903e8f0b130471a817b103a158c41f47218eaa4e02260c333066e192c32684c08dc7073481146e18152029c390449b86120ae4120827e886f129439f817b037a13a4416884f0d661b840aa8f8910561f0c87e820d12e222ac1f089a6886b132c216429186660cdc325864d205d09a6392832483ef27540bdc457202e05ea0bfc2af28e905ee0fb8457004e0cc400c83371a7a05fc3c2912111ca109421384370522187c07a896b13f60c0c21a89f304d2126c4f486b302f61e2444186e30b2e08d404f945682f705540bd81bb046a22e2134c17f08ae07dc3c29121052227ec69e88e5086e25ac18183370662109c07a84250c3e145c015833520aa268c1268fd9130a08ec88f87c70f6e0ac4134443582fe115c0fb878522420a444fd843712d638d469e88e51222135c28b802b066a0cdc40e873d086a415424989a3049a1ac47ec89850ca24c1221ac17f08ae07dc3c29121052227ec39e881d1a7a239421b896b06060cdc19884250c3e38d448884d7093627a40aa86b31f5e220c43d87ed086a20f23c2ce8d25cd05fe4888d3d03ee115c28b85050a260cc4286833708b605fc4758425084e03d408a82110c8e51bc4f7878505fe4a9a3c2d3130f0a1eec4b1c17d129e145c0158ff112c6262c09282bd054a43247e2496385624b020bfcd3d08ae05fc21b88d102fa23347f882c91e4a2354372c2b11f6505fe723891108b207dc22b8331066e05fc1488425084e187c07a89cf094206f439f928e852307dc22b945e82ff34f40fb86e5052205fc39f93dd0c724b2418b46e583ee115c967417f852218e40bf429188ae10da0bfc61f122207dc22b8331066a0cdc21380f502fe4154862849312c609cc0a886b1094a3f644bc89af131e08ec08f8651059e0ac414887c682ff06f40fb8331066a27c44b2817f0dca0234845496381ea187c19a833720aa4314249827302a21ac47ec8cc50f021e243e188830dbe25e44d790d5131d244669e81f708ae0cc419a833711be1094213861f01ea04544b18e8d13be06f4488863913ca129439f8303251e276c82a899b04e6436c7ec823b12fd244669e88df1d1a277c0de833708ae07dc1988427022a258c07a84250a2e14144f186470e8651bc4ed815509423f9c17f89109d1b0cdc22b81f70662109c08a84250a2e141423c937f0c8d34f60fb845706620cdc087842683ef0ecc0fb49b3831e22160d7814a816302c41e7446788ce1e3e40b833c8bf31594796443786620cdc69e41f78bf21e3c22c8437097a135c21881f704724b9c7ec84c9099612c44be89cf11b626e418d811f0e7e05540de83d307c250844d98e8d115d1e3e21b84bd0bf210c40fb823925ce3f6426484cb096226144fd88e513d2) (ReplayFast.packedGroup 6 0x99c451410d83960434188827a9147253415a889d129215cc2b28e1a913b144c4998025002e1d5411a832511e2227c433892b0622232c04f808f1ac1099e44985131266072c16182671255224e289893311260b0c17885131266072c44e892b04fa09ec321895105fa228a44ec51312660bd417b88cb28ea2542449c89312551e2e3c582f10c3e144c49981cb113a24ac14188f105f2228e08c88ca913b1e2c289893311270bcc478478b913a24ac3c589510c4e2534451889d12561e2c4a88627129a144c49981cb038e224a433c23b0396219a451c5131266072c15f892f04cf08ec133478b8f16232ca3a8315113a24ac2898933039637ec11d82bd125d22763c588cb0c3e072c1888119050522662b988378aca38b23c5c837129a1e2c4a885131266072c0e38fef12562264677892f056608ec6fc48998f1625447f7892b0a2624cc15e892f0476072c13348378f16254430f88371256144c49981cb038e0b24449cf25125e08ec433c2b11bf120de0e582c5062609f23c5c78b0d9a187c41b483f8e7a229a41bc2c927ba144c0b6831703961f0608a82808f17187c0e5894d0c4e24ac08a82c30501144e0e581c90a260c24174872526b5144e0e581c903ee144c7bd82e90e4a0c944a8878b119624ac18185190a0e4f743238e308f1724ac31382c91299144e495851324b62512289c30d12a2072c0e481f7119605a44a087c10c3e189c4a6847705921e2c28947c1861a25440e581c903ee232c0b4909f12811e2e3e0878b0396071c0e4875311620a9c35482e9125e192432c881305e224f44959313023e4372289c16912821cfc25081bd106e13aa0b4c1690a2520762ea822c90271c9c18483248fff1d0c91847ed862a3e623e3c2eb05ce164482147c58d161a5c39b47a3975a2a242518ba08f0b1744a0446e180761b823bcc7330e521a923adc6570ab11c0601d80dd0dc346941a045dd808201ba28dc8a900ce264228bc8bf00ce272a289c1cb03921b24177450d87e2508a282c5051a660dc475e450586d60da469d44e98a560d02272c3711d410f6e6c283691b0505ee69583691a5d009e1b583771d5900861e783e28033008400c8f4b004e05ec23b851a866f17ec9994335a66a345a199c72f0e0d0cc632d82aa84671cfc274417f86160c920bec2bd01631d34186832481271cb4383402b9a7e351c1b48d50804f009c049945d13de05eca3089f702fa253c7f78211005622f43bc89250f4623ac4d581bd02aa128417f86b703e23ddc273402b804e05f44a780a7012651844fb81bf1fde08444e3878513c6258c03394730f7d009e01380930a2e00ac0be8fef0e021e8c1264027804e05fc0588785136e25fc1498e00833f15a415a92f682ff518404940b1804e1e144ef40278126518401389bd016200841988019066608cc037926c804f1d0c058809328c251740bd80270662006419a819f066e06fc88b88310ee21324272817f013e0eec2db83e328b61414047903707b624b2282c17b11d210d4466417f81260cdc0df817e87b706fc0bd808f05fe40dc0be91eb12850cde04984c90162024ca2e88b509ca228c19b88990ffe22ac0be87a2866f02c404984e51146067c01083310a1a0cdc087842702fa08cc3d19475062a22ac15e814505e60784995419f816222740bd8743033e445c418885701260cc419a84c90a0a0f6c1dd45058b2e16dc896892087b706fc05880270032027c049817f87b6187c0bf922c89cb0cc419b8643022a10b20cfc0b1012600ac0108027003222bc264890502f6507c4188771037e0cc419a817d127240dc21a808d09ca270a058c09328c202c44de85dd0162024ca2e85170056141401385130a1a05f43a68fef046649bc48c82030f4625ac47289e9128e0bfc12689a302aa1adc0f882d10f8e21b415b819f02f615a493c45dd8ef2024a058c0930dc202c42ee43db86620cdc08784cd085902c63a1864b012651740bd817d0f461d6c3bc80b112ca23444ad892d07b63ff2058c75b0e86192c26b87ed11c2232446c88cd02ae1adc17981f105a21f1443385bd0b9202c446e47ed8e8605ec0de87ed0ffe250c21b83d513a11ffe17a84a123951fb60de817b126a10dc1ea89968f47145c0158513061a4ae44598fc48bbb1b84a2e85170056009c289850d12be26e43bc88db094205f43a6890904060bfc8e5899309920f5418692b91f7a31b41f08fc504960a6414a85dd24011de608784cd0ecf0c5406a81968dc30cc419b8643022a1b82058c333066a02c23adc319063a24d2370c4c9085913962db83ba83ef0c2c667419f82f60cd419b8def1bda37ac20a847d1be1024e049819f12f2280c28b85050c8e0adc0fb4435837e502a0fbc1f70f0a2794325817b06620cdc23a89fb139e1d0c2b484350d0a23bc4398833021e4b1427243db8b8a17244b683db12c1126e18f934c85231684717419f8a0a024c28b8647033e1b843ad83030602232408789eb0466126c148475b804e144c0be820305e2145c01588f905f60c144ad88d102ba440417387252456092a24dc51700560af4119817d04965194a25849a8dc327ac3704723837e4002370c17d04661b847f893328dc308cc010850d057a078425fc31f2655126e4b5895f125a0a4c4ab429182fa0084286936b03c24cca119c5050a1a15da0cfc331066e)) (q (ReplayFast.packedGroup 6 0x7c447a409b8392099c055827d03e2026c14685fb0bee3a049a6808d01aa0f741e983af257a39ec73e8369115a26ec84289b084fb0a34055809b051209f4133831d0396071c26785b70abe0c9c85384d502ae0a9c44d80a7037e0afc04684551216172488c8a310ed6046c7c587c3055a21bc7b5828b11f511561e9828c857f09f4144828d0e9216dc7bc80250a2a0afc1e0c3d307350afe146827d0b6e0afa153c3e1051b02ac04d8267038e072414682a703e2073c73242a7851a02ac04d82670396071c0e78e6b047622e447a428d851a02ac04d8267054e12ec2b983c103e220dc49143c18136146a153c0ab0136099c0e4851311f50a36055809b04ce24740f8851a8157072c0e4827d1ef6026c45f85168137158414681cb039209f47bd88ff05120a9c267912902be244c35b83df122e1d14269809b032e3c4413385c5063a146428380250a2a143c1ea890b257a0e6c96180ab057e165c2f1857b10b619244009029121e11542018452857f0a2413e84cf032e42dc385428d851a0bcc13381f1054e0a240e4809b268a0afc1d6934107aa4af4144809b039237a406b8d0306d64bfc4ae428d84ce15842e282a70512072c0e4827d1ef60c740e3809b07be133c8949345268626840af83d509a61d144ce89951322178c055885b10a220047c583c1205242b44cc820924fe357c6b7897b08fe0a342bd4561854e035415385070a1e035c1f0891d0aea1e2a2afc27d0e920a242db8f7912250c9e1ee8916854f0a2413e82a70e920c9c13381c7039215840e7855f04ce073c0e581c726ba23d411d8dcc8ac320a4179935d117e2552193c27d054e072c0e48f7b04ce071c45f88ff12f6073c6e5820b0b6e3772144c3270512071c6e88561105322fc47d4561839e099a25fc4a110510a9e9df8266851312fc193826703e2009400b8289039209f49a685b70396072413e8f7b134a071c6e88267039e25ec153889913510c9e0e581c904fa3dec19344bf8396072413e8f7b0a360c9e7f788b2857f07246fa429182be12d482b427d8396072413e829105d21c9425f429184fa099c14881cf0396071c47f88b9115e23d411d8e6a84fb0a4419385070a2a0afc11a85bb04ce071c13e85a1039e377213ec27d0522099c0e381c9135a073c2afc1f11b9509f61488267038e073c6e8826705220afc2838515046a16ec193855f039e072c0e481f711da071c17f934312ea034413e88970ae64ba410593248abf072c0e481f7050e071c2d085610abe37722b0c267038e073c73a4291864e141c28a82bf046a16ec0e581c90ac207dc46588d3131a23ec18282908ac30c9c2838515057e08d42dd88bf131a23ec45b8290854f072c0e382a6864f0afc11a8267039227fc48e8327039e261c46585611349232e0e581c703920ba4173872d24ed0c9e0e581c703920c9c4d281f711ce0c146e8432784ce071c0e481f105f6399215fc267042e0c9c11b42a7857e0a9a45fc1cb038e510a45bc98d05f625ea44bc1c71a01157e1338305039e234a28dc1c91bc9145e13381c712f6073c6e844bf84ce146428381c7124e4f7445c83251246191c47a82bd0c4e23ec0e78dde864f146428385150a1e145c193855f097e019c96144bf8a2e0c9c13381cb004a072400b84bf013e07dc28d856185f6144a25fc017003e01bc283850f27ba15dc3c584be8abf005c00f806f0a0e143c9ee88b90aee225c25f4327916e158428b873f002e007c0378755004a157c193809f0bee21ea454c8d7011e22a2193c325055e0c9a2afc2670a32141c28a850f11364b0c05381bf018e1dc4418911708be4f749534327839607240fb8017003e01bc2af832712b222a413381bf1e323c7c39f911b09d612744ce815f28a5157e13381c905f607c46904517802e007c0378267116e15840e581c9117e249c28b81bf1e321dac7c5855f03ee26b40f890ad07a6275a2afc927117e009400b809f0abe23b245bc267042e0f7411b48978396072445082f7060622a40fb88968ac327e42b089170396072418282fb134207dc4714561922e22dc01280171196027c2b088e29197099c0e581c903ee2684289c1f11bc9099e133822f0a2523269a88e169183078c6eb48bd8aca179225fc1c7097e4cca3c5c1c703921e2a45cc1cb1d2909f60e582c504f922d60ba88348f171e2c99e8209264922ce45988b511fe0bfc46b48b585e60bd446248b391ea256417c88ce915f22bc47a895905f625d2457c8af05ee0c0447f48af924e0bcc4d648ab824e4de2451c6390d55227e3a285c3203a4462289c2670462144c92d83e2913b36c412a8e0884fb18fc13e4893863e4cca441c5671a2921ee0e4833490cf2cb4438478b838e1e2699d8cde8a2702ec2ed93708513035404f42678396071c1339443125d099e449878b0a2624cc01281c7002e099c164886712563fbc0868951119623c435a815310f6447c455889f013e023c45187891106229c4a4889d051218fc6bf48ab8a2624cc433892b1fde254413382c9021a232c43d911f11e2141c28a81c70a1e08d44a485bb0b42387449b85750512159c73c487b8a2624cc13382c910ce24ac08688cb02a63fbc4a886b511e2224c3c587c90f861e2443d88a3113e08d44a488a78e7a168436e48a3811e4e3c889849d08f22512433c2670592144c433893284cf) (ReplayFast.packedGroup 6 0x1b3e406872b0e6212743818845055e137c26e8c79189631d46168527126e070436988f1125a3184495832d0f221f6c9fe8c5d0d9e3164206841918ca24446348433178d1b3e19d83670d9d24b663c8c750da624dc29391b9189a24b48d78c5c925b0cac2a28fc7125d203663c8c4b18ea149c0e086d311e2248c4068c61237231348d78c5d065615143c88f570fb608347a28c0d074e3162406cc791246070463a892b1019248e300860312463192495c4df09c214ec2a2835d18b9203619688f118f2149c3c88839101a217c368888b18ca46c447f48f18afe160463091b918992116625892b038231c44788a9518f20ebc62c8329125a30b449b89310316315436b83b518ea3f1c62691b918c215fc41c87d3108a217c19d85a30ac618a2498cc71189624ac1d7892d185a24bc63c8931093a1cc439582f10e0e24ca49bc5ff0c0247546324933893a24cc49ac143084924ce62a873109b606cc26e91b123aa313c17585111502401c1668c4c92631b5c497c31f18a924b662c8c79093a03d4216891d23621f74627877f103e0c7c8f6492b98e21274398872b09b6137c0d9873509ba249463c8c0d067e05c407a819123ae0eb43818c750da6051455586a5221a31a2493c3ad0e05249624e8c7918b2303419f80f510b210b4491d1b1189d24865078a0b093e283248ec525243d24667a2803b22dd245e26d84e123a124568f98c2c8bc7170c3a2904d1f02178a489c0a90b8641f22fcc64b0e8217e2488cc6108fa3192367cc690d9e30b208cc1192359243e0db86990d36052a485c01b00dd2426164938c920b30b447fca9118f123ee9fd842e91f3137c26e847d1e4123d64758b6c91e3148c63c448b899218e47f242ad85560ab415d824c890f121c24548ef8e4a1cb489c427784ee4fa221dc6510875204e15c881304d24b422fac5f5279116d62d785b50181210e2d885b90ec107d630185270daa1604316885f10861ecc0fa47e7816a02e42b9412b8fce04ac22748ed8a5e1a6c8f748eb94e6128c5b0421984321c6484a48e9811e43ba473c4770d55239632c86a891c737841068e0891c3083473148df85664a5a46ed057021e221246dc7450bc92366032814e910f029c44348d787e2113a46acf87271d234e08f814891a314b42dd48cf80be481a466c4a326bd1e963a287a4919712140c848b99fae063a45bc1cd1f96153407f48b39c6209746fd43a98e9a0c541d448af817200b2456c2bb16d522a6264870a914b12d4450c15f2169226e1f890e709664ad244cc0570bb9225e0aa81bd0905221e0df900a8fcf1134868865d04950d4e3f3835290f7143c2a6854b106f018c016482988da3e123fbd303273a3a123d8c7330e521a9a317c54d0ae9153e2a793748033006431740e38032038a318c0190c610fe600c83f88d83006436047af80324f423d6c01927b112be00c84ae8f1b00643d7476180324e22372c01921011ae600c939a8d43006499145d780324c222d6c0190bad15ee00c8eec815f0064057410b8032042a2b9c01921d5147600c8f6e8a3700647d0448580323f3a035c01900d50f6600c85ac864f006467e423580321a820b4c0190d7104a600c8128823f006478d410d80323c72016c0190059030600c851c804b158c897401f8c2e12141fd4017802e007c0868922803f005c060889b02d2026c1338217061223fc18989270d6a029c11b801f004a193439d914307a6242a086c0170182226c0b4809b04ce085c18888c503760c2447f81530626249c053831f064208dc00f831d0512243c26b811f0ec21e3441587ad2716242c1eb8572818305a400f8025002e026c133831d0a3623fc06082af056a248c0868327064208d44628927123a1ad42e2873d0512243c26b8651107a221c41587b12046242c1ec8573a1c2245a144c659199211c413c86a88183005c01281690a3623fc00f826701360c84189831f046a249c48e80c10d6a171439e8289121e196431f846b0d51146e184809a82d3007c00b88f501360c7c37240c1802e248c012809b038e24742b98565063e39c2055c0ab138a26ec22d89b4815702ac22f845913c102ae4fa845d13b9009613381cf003f20a400bc7f7003e099c04d80250392005c184810d117e027c05581cf114a25ec46981f1011e3572055c025002e007c133810d013e026c18481c70392372c6ad81f11151007e13381cb004a071c0e48017106e158467787f7003e073c05581f7013e1b9445088cf011e356a00fc267003e005c060897b03e201bc2bd40c184ce2294053809b039600940e4801702d207dc1868981013e234c4c6851b0376023c0aa84a300ca03049c747f78ac220dc06b87f68dcb099c0e386e48b53356c2d48ddc907f14a4034483781360c7c1338217106e466a055c267039e071c0e48dcf1b960ac4055483781ae141c0e3850f1d7e4cca3fbc0d50a3515ee0e381c90af6372a28dc1c7268e072443d851b03c61e2e6ad85a9841a372a2bdc1c91bc6078c79c4561863e026a2afd3251a05146e0e492708a2f06f43fb451585f620fa0cfc64d033d144e3a085a8898b1af492244bb88b20f0a086c2c30219039e07680e688ff1af494c4455898a43ca21bc2bd26d50c9e3a98f2a857f12c495942a7a3b210ba146c1bd1fcd0a2e22c84368513135c848427d8a52168a055c26712b2))) (q (q (ReplayFast.packedGroup 6 0x1aa40c686d105e213ec5dc8bc517962dec54e82ab262607343c08f8b0f86408c7b58b25170e08bc118817d15ee28fc5e7907b17a113ee2d782af056e0034636841518d2107c2048c6518b213ec2d186948da30abc395832489f7319421984fa831b0034636872b031a0c92367c00d082a31b22d7cc7904c630b22d1c1b709c205349178c5d06ce03ee42293b71dc1013e5ce800d81f6013c638800d18a631642d18c79075e248c606833f02e2456c131936910c5168e00681b70846105c0a540fb81f6013c63885250b4600ec5f585af238231741b4833b1ff61b3a2d7c04f185a31c4292841b18d20dcc2d7833a8d9f0034629804f18e21cac26d873509ba1a9c63c867512462e945d5849f1e1d1a7612e8ff88b47013c63885251ea20ce434e80ff0b46249234ec00d18a6013c34ac1e518e116be0068c53009e31c419f8c0d03ca168e0068c530fb221840278c7101fe31e433a8923199a0ed463a40fb809e31c40f480fa8707079c07f404f8b5e013c1ff8c650b461a541c185af009e105c3958731093a165c381841927fa003426f84dd09c211f45de8ba7178e0d346468cb5187a098c30086d1278e222a1c1c5af009e105c3958731093a1a542cb87030b4616bc027841927fa12740d98c5d18c20e9c0c8891507061b3a2d1c5a30da61a5602783ad18e9168e2d7804f082e31e21f7cf29100a462a027c04f18b103f647584a5093e29c2027c5af009e106c49580fd08ee15e41f7869d06d62faa07ec5af0282013a07dc00d18a5013e495849d01f610b48d88c590b4630b447f8c2d18f206dc006873523620aa4810832b09be13742958f450fb2218434a8c7b009e03f406c83fb0a1617fc281918c81fb1a5463d81c11e8a1f743bf87d300761d6407e807102da05c490d8c128d2b036c48c45a3836e00340a340fb81f6316401d8c2c81f731642d185af0d3210046328c2d01ba03ec34a87d90eb9168e3db85af0d3214bc006825118a630b412a8c4f23de1b3437e8c750a5223c41a187d70f3e168c2ef85788f6f1cac00683248ebb0d0c63a85f10af11b8601d916f07d918b612b8c788b5f003439a872b18d218b449586e1282a16bc35446e18c5a003439a869d224a505234ec10f0d9d18b600681b7029516be1b3842318b115de31f86a887df1274398872b256d0e0e26f84e1152e2a7a006c57707de316463c83ad18ea1b4c1c1857707de31640068c690dc216bc24e8731036e1cac38191370fb516be6168c79093a1cc439581b3075a0ebc3818c75032247cc3698a7887df15dc1c1800d07de073424e8339085e23ec2ff8c7909f631a4295836706761f64430862d0dae315413a85ae8aef0fbc0e687310e5615da1c1c3ef039a1cc4395869d0eba187c45b80ff1e460e0a3aec69d001a127462c86e108520f9448246e1801a31a41f781cd09f6103409f8c6517d610cc1b789108d3b09442d7c3ef039a0ce424e800d0b5e23ec28184fb18d20d9c63c852b06761f6443085110bfe1a743708c710ce618a466686cd0b7631d2370c3ef039a0ce424e800d11f6140c27d8c6906ce31e4295833b0fb2218428885ff0dc233da34ec3ef039a0ce424e800d0b5e23ec27d8c6906ce31e4295833b0faa1d743ec88610a2217fc2ef869d18e25044370c6690c52333436693f518e91a7654a91828b5f0ce434e800d07de07340e387310e5622dc07f840f0c1e14bc34d8c2d09f631a4060864719ee0d9c1f6857d0b5e1b342ef87d718ea1e7c13e469d801a0fbc0e6849d0e621cac2128577916e3df407f43838d3615da0e2d1bd073500360a2800c80ef159c535400d87de07343518c7109f61a7403b841907fe00341b883af093a1cc439581b30322249c367400d952a30145fd85230c020ebc5f283ad073a300c0068bf880ef0fbc3518c71039a13ec3708c5917d61a8c1f7869d00ee050c6164077893a03d421691b1189e31c41f781cd09f6149419d87d30fbe45dc01a804d06562a5426f84dd038a036c3ac87b7070620e42ff83fb003a01dc6618c9100e60e8c614407780ee01d464380c918510e0e03884dd09c215f41c1839b19851ede19d87d910c21f743bf825d0c06207c316816d0d9a1b3a370c37106d22fca351c5fb0d451a760e687310e5622dc91a80fe87df1a740a28c4b0d3a0fbc63488f918b21edc63891c118ba0d9c292833b0fa61f7c4228c6523f6008c06c840f185a1274370816d243647ca3dbc69d18d223e41f7869b0f6d23e634e91c118ba0fbc2058c65086624441b68c71073a1a6c47c8c609223137c26e8b97073a244234ec3ef036e1a7449b8c590846052249bc69d18d22fac62583ef036e00d41ba833d0fa61f7c8eb8c7127fa31740a4884519a91a7662583ef0d3a50548eb8c708f6f127426f84dd027e15e48fc8015003a1eda49ac69b282923e626d84df09ba10cc23e88f908be2f0a143c287049524ce5ec84df09c2328c64e8379232e2fca498c53d174924be422892ba7fa3172422c4331eb91b3e26d84dd0f463054250849f151d0fbe367884507de24ac24e89350be614b49fb91d4925b2b0c562849f15950fbe495849d108a10bc1f786ce92570eb4367490589ba137c482919918c90fbe2f986a287170e2c00583ee8fb71f6c26d84df17662f4422c8be08fb7137c3ed880d88be116c5cf47db89b6137c5e6845d1759) (ReplayFast.packedGroup 6 0x113a4b5c81908c104be32c812e92cb1f6c108418d8c620632041c08701061cda4a0c64d1281258e368824a892312442c7839a92c306cc4afc48f1dad250e4a18a1092bb0b9410241d78b02075a11ac48b046912ee57c8aeb15e22adc58384bb15ad20ee1d580d70bf620ec1f1495b8d8212624acc6bd02d520ee1ee84790af10e2e293857f065a11f4300883b09fa1fcc3af838a8fb71f6c22f845d16b10e5e3d683970115255e16487530d51255606b85dc92a7358470c81711b3d25466b38e45041a37a24a7cdf11ade083472d494d873a175a4a5d2a315d22b8422d8ae49293129424f8a86928f05940b0802c928b1aa432a824a817314c49ea8041073a0f541e780b900dd112e2258b7292872b1455c819f157925060e782b51e7d24fe09281b8815b02d405683e28fd71d0c0df80670fd522ce4598da0927b0aec97c48138612204a49cc3f1259924de1f884b1224d24ce09392fc8c770c2431d492f843a505a495c3c506c9186e02e8059037103c6078861b22e108f612e823c924f1afc1868706924b02140dc49238cb649ea48bc0a90b8625ba48ac15d0616063a467c30d1669003600688ce8a9f00342a748cb801a232a2fac00d0be91f1600687c4922300349ca490f801a50d2482c00d286d16ae00685aa91ff00348be48fb801a4b6247cc00d22fd23c600693ec91db00348ff48eb801a4dca45bc00d25c5184e006861290ef00349c84845801a4dda3eac00d1e0d1ede006903a8f4f00349d04737801a3d1a39ac00d24051cae00692168da30034857406d801a01b2367c00d22051476006851c81d700340754485801a121234ac00d14ed1a4600687a6845700341154689801a21da316c00d1f95168e0068f1489f700343484235801a08d2270c00d0d11137e0068f6889bb00347a444db801a3cda070c00d01c10cfe0068736837300340dc41b3801a184c91b418d8ec21aa207fc00d038e1b9c37985b11f960302027c0371b3d003619f81b301fe31c427084df031a465c1b484dd185a136c027800d18da104c1fe8cb50eba32b226ec6cf09b50cfe19f818c89b7136c07f81b30672138426f818d232e32c45ec8c71067f17ec48b41b78c2245ea07fc4db01fe13740db818d02820034636841307fa30b40d9804f0f6d06de0db833f01ea052a19fc4fb1842505419f44dd89b606340a28c6881ff0b243958735227206cc0c6804f001a31b43958735080e137463886ad01fe14940a08c2d200a079464a44dd801a31b4210890e89b71f5439a84570e56003463681b30d2a0d9c2d184330c5a101c26d8845036600346368407009e137c26e8579282217c41fd80d91fc614a42958cda89b706cc0068c6d0c5a101c20488b7009e136c6048c490da200e43018fb508b619dc5a18c370bf64e12316c8eb1882115c0c6800d18da1cac39a84210c5a04fc354462d809e136c08a862c91d703d4475890f282923ae0d9833901ea472245bd3f903191f5627d86950b4610cc0068c6d0faa30b419f8409183d1f560d9869506ce168c21988b718e2013c63c86730fa922de0068c6d080e319234ac6950319218e02a9064865f073c19745a383660d9c2d1804f09be2cfa0d9c1b318b1211616486a8903f142c28185748fb72d0c22d8b3e8d3b0b2410845a388ae06dc08a8e4e8707151441c418d801a31b42d18c2d0842168c616869d17d631a40c68383009e00346368c79124619dc20f932d18b11f5649193208d3b003463685a3082a30b22d1c383055e06dc07a814687070034636869d07062fac34e85a318e24ff462e836b0d9e30b4027800d18da104c1fe87b798f24cdc63245a38d9e30b419c85a28ebb037448c45a3809e00346368c590a4a0ddc8028c65080e46c463c85a3189d1a76634869d17d51cc60aa94408da3137c26e8c328d3b06340068c6d036e1cac39a86d10d3a1a9421081488da3314c2ad818d009e0034636869d0da217ec2658731058a2d1453585c31d211cc602784db058a2d0a368c04f09c20b1c59e469d809e06dc26d84df0292045459f862d968616be22d8210831b0034636836f075606322d1c52b0d3913ee00683b318d90e0e2088c58831b063463893fd17ea0dd464e41b3801a0eac636404f8b46013a0c6c3731265013e0d98383031a31a402780ff0f6e3194638800d18da107462c83730a4a1b4401d83410fa61f7c422869487072fac0278c71070606ca027c1b3009e18b4128800d18da1d7462741b398f231543ea8601009e099461685af18b214ac0d98c7109f604fc3398beb190643fc63a87d90daa46ca0d9c5af18b20994616862d189e013c398881f0fa61f7c3ed8c4b0a9a0a547e681b2903f013c87f813f17d51f6e13287310faa16bc62c84e1036648bc62e836710891cc627d8c2c83672fac3ea85af18b20994616862d189e013c128800d18da1cc40d9841518d243fc3e987df0fb6312c14a8fc123ba434a3edcbeb06ea24ba2d7c2650b5e30b23eacc650f6f003463683e5080e1024482475d899223b23acc0230409013e0278c528c5b18b412d825918f21b46006909318d91a568e08c5c8c5b168c62a45af801a107c63645a3809e0c7c62944fb801a32ac636418d801a104c636404f831a00346368413055e06dc0a5804f031b0adc15882af001a31b40db872b09b6137c39a84dd09c218b42d780f5082a)) (q (ReplayFast.packedGroup 6 0xc348a04d4180fa34fe11092dc9a7b4c3c9be4d359bde082c7144d339222073c11d8e68973b2e7419a47bf8bee2f3a3dec7bf0f7a20cc42b8fa70bc212742cb8f729a57128c5204d21811a33b2227cf411e2e1134227855524ad346e1ba83671a55340e06a878a918323046884549993214b42dd85750a9226a2680c755064933f665a824c99f7449c7b093de99f30bd41818b8c99ef356c0b78d9899e7168c1164c918a223242676ce5519da35b25f5c73f21110a9e5f582a699db083c7144bcfa68a2f3a459c5091f9a2072122d44b116505860b0824499d718fc2174ce3830a06e2501c7331405336e27f900293ab1cb477c49b193aa26c266accab1d61333e574856515cd332629989050dce16ea662c5e71ee1330e9778cb581da03a40dc4cb1842215a42b28b44995b1d1c3534c338e9a30ca2c7d2bb10ed162e2c5858e995732ac75283671d5932ae1b683731d41328e6c9816f1b89081e16f8207049d122624483ba993b198c8354c998a1214042ba45b5807216d2352c72d0e4a1a9230ec7330e5e18742d64c9587ea25c2648c5030b75323677d8edf06d23baa644c5670ad22ab2643cf9d0c59320e6fe8da304b2388263dcdab006e35b263cca4f15960bf455d484989c6212207fc5b901fd225e2508896855b049415641f584b607d2144c2c7051100963a0802498eb06f47c649398d8a24e205cc0b9107531c63088c88927b049449e49278e9a249a5fcc61917f131b62aa833e98d3135c7ea4c6581ae24a23d0c74120691b6e3a086da865b0cb43d0406b813601aa54fc017153d242e009890a98c3096c7024c5d8a12006c7bf46e5a3d21b9262cc36f1d412abe00c86a882cb008c0b28aae8207040c0a54c55a40a38a254fc327153d314e21380eb23f1313e33290ba8b671964a1843d98b661d241ec8169216131361b48eb293af275c19f4c4b8e921c22624c5d10aa131064a589750e5a275a61ec61b1efd30de0e78ab898671af419f4c2d8e5e1c22494c9291a2130a66148d3b03c639ca614c1e903ca346a610ce0d1ba2079471641098222042260fc4571f0a252a60ac93f249a33ba4bac45712e9304e71e8d28981b353ca224c098c5a076a2d7cac50b5e2b02602c5090a22199c26f49498a9e27c23d1c7a312922a3c2508ba69807026c0ca8197007e12ba094c1af011604a2247c48f08592fee995933d264a082499d4bf985c603b4127465d85da05844b182e882cf059c0b286ca8c5738a46b682091bdd15ae292862b0ad516d601d8d56821b043438893990cba16d25fac1e51ba52fce2e8932e97d70384075842a97cb340c1058d0897b34d8c6f94bd184e247ba5e7d34d1ae608246fa483f809a20fa3d6c0870f5a0e6a548ca910d412f2e6f1820b1c192f1e6e5820b1ba12f1608f802d01c2052a5dec59104011e2e938833503c61e2c9a34bb98b220cfa5cec1e9170f397c6b8820d1be5110e006844303712dee6cb8cf303ce35f25b9c20f04162dcc67181e71aed2dce107820b1b012bde57b81b896d7394c0f48d10965b11b48954b25a6564ba4107878895f3049c3334af785ca3b5a578c8770da20a0a4e3c9c71fd92ade042923e8fab3f5c9b587d4955711b433389d390ee274a551c02303fd2a7e2ca80c0953b1cac2ba4a97810a081254ac52d14152a46021814e8d0b1d043424a878a5644f47314a818a5e21dc32347d58a9a1f52475c52d1fd64d9437c86ef11d529de2d0910890932124252849f154528fe39987290d51276619f84df13b10426084802c91173cd44454a038e5a280a4d5c9ab11f5283e3b086a4941b0b74244944c941724142dd41e19fe61a9c32d81e085b7164416d4a038b2a271a4ffc0e912c51b263648d5493fb150c2a08e6e93f714cc8a385ba93f321dc87249f79e9a417216dc2db040127d60478a7492471d4c49149f396ea068c5d749f1801a0d8a4f7c61b03b127ae4e3833e93d31cb416b82a893cb387c6fc825d1b3d277e4ef8ceb06ee36424f1c7470f4d27861d8916093bf36246c6837119d1277614e833e86cb3c5c13b836482573d8409549db8b0e276636180c093af42c433080c093ab2754719836d1c7127561b983671c85274e309842c85df00643d84245848a0bbc36380c09373081428489b893a313241dd49cf8a9e0d824e5c9cb1b8233fc1b58dc29397272c1bb836919f5272e67c83711b7d271e331865f0181271610b826703f20b6408f81b8938708144dec511049d1de631887788b1f163c19f49bba1f220aa4dcc5110ccd26de3a08743175126d67078e1b06d238424d8ce531c6e0da472049af9a22394c1bb8e36935b1b4413549ab85b206e24d4c6ef0df20cfa225c3d32739017e02f844a933f267c4d48ed50cee3b2a4d4c6750cf63b324d3c9a71d7a0db475c49a786ce0dcc76149a59de23b6c6a083691a95268e3b086a6931f04dc0dc45058a0a263c75c49a19b2a33b46c5499f9d3e3a743398e98933b01f43e381fe933701ec04f49998da20a8448280c0932f077c2578129037126560d8819293271cb439286a69323061c0dc498f9d860ddc69a498d8c6a0a124c5c11f0d9d262650483051471110e221835e930f04e445b4985827206e24c1c13b037126061318e3092ff12bc0dc497d82aa1acc851497b82ba06424bcc11f029525d6867894a92e31b04249496d821a) (q (ReplayFast.packedGroup 6 0x4b2132c2651b6e26046d04db784c2097c6d942659c1a387c1328d9e9b1b15948314d139a26363470c49db93b60bb268dc2111a3636da737cf61085139b665a82469b5738a49528daa84b7096c995408b82b6022a704c0550bb9280678b8f331c11269e4d38a011d75274e4e983fa9cd706fc9164e6981de00b2732c64d1ddd396e3638f7e99f3109467c83fa81f31dfc07c47af8f5e433a72bc2c90af1345e123861905d92d6e22d8b5a99f34bc42174be19a2e00b253fccf915620bdc53f495792ae2f8272ac1bd09d9393e7b8842c9c8f30cc25980929c8312f42174e37806a00ec67a4297852e0a6471ac2e31dae06e25c0d13317024b2c5474b8186060bd45c048678e821594433867e9bcb09946d74dcd97660c0c546425b9bda096c6f28dcd03ce381a719ce2d1c5219cc7184e099a9e07642a88059079d38167898f61084d22be2e28840816b02d445743338e520cca049c727012534162eb81488ddb381c6e681e71a09185e3768617287125063a089409c033c5c0ee89ea9bfb05a438342e383720b8c67e4cdd99ba20d2228c12708a2370e3938dc29bef15942f04df582be1252010c3a1004137ce135824b02420522630cc611c5537c60ed89ef17f218b26f7c0ef269137b668c8e6103ce377a6f2cd1904b634126e9cdaf04ca3982444c88904924aec488488985da19740d892bb04690cf6818931e812b3794641833d0fba1da44448d631b7a0252444cde519060cf43ee8769111209646e981731c09025689f809500ea39fa444cda71112355a6f2c5b51905374e12c8c831abe374c6f04889911236b26ebc42b1ec209126e9d059227d31866308e5c9b9738a46e2ce5704b6380a6e1c72d0e66275a6dfcd7b1e2e3cca6dece2b1b4205c46b14db5821e051a66fccdf03d235c2423c8470b49364e0ed862d0d7e25626c8c4ff0a12142c8e989c692b3076c0ec89ef0c5a006c00e89589b1b07a472c4d8585f20c145c04d7783063f5a6a1c30927b925766a18ef31dba0dc47744759810a2572170c59105c21d6447c4d6988ee012a45cc10f117123a60df88e89a5b2ba415a8ace9a53106c3854d1b9a36098c12b8db49a3736f412a8e8e987b005c61e4d17823e018a678c7e72105169e92385a6924b02044924ad595aa084415a8ab899d3027404c811e987b043c28d8146934322dc83c44e581ca23b20bdc9a102f633c41b98ce882f70dd41bc8d8c804f1394013817a8f171e2c6968c3d1d45343e209819685df005c2e585cd05dd340e0c983b3031d059632b816498b3295417e8ad897cb2f9468b4233837e08ca13ec27d068530f61b58ea897732ee480344e59d4a13946944c138072458a5eac58122c5211e4238340825306d409449d98ab227625e5c2f917192dae18282fb14fd09f6423827c92af128c5ea48c188261c1245dcbcb1c3920de319864101811e2e68d8c591a511cd604585d7106d1b1e00e8d488adf159c584456d875645822a4c41d22c1012e92c804a8a3f18b461e432fa73a361211accb5049507f602f83ce831b108c45d41658e5a195454f407f86420b6c19f404b96d63e947b6875300963ec439a933280972dac9ee8f6d002e053c03f804b0a62011c3508115021e108c20f88b112ae3dcc32a8761062e07f40b2404b829e043c7d28f85029a3db40a78b6b27ba01fc178804b031a0f8411780d5046a0cba1ccc54b13e10cbe0918017029e03d408985730bae0dfca0d9241156a2b3c28f832f07322b7a11ac2f10ea603d416d941712920eec25892410a3d06365b593dd00fe053c7b6814d02464e4c0da80170bf608dc11a822d1fb6063228fcae714aa2b9457187450e61063609181b527ba04540898573138a364a03fc5f30bd21522025c14d02463db49c98b6b00fe02fc1f0822f1a0632640a681231eda4e4c0a79347118206d43a993dd1f0a19a47d2851d05b6505c100928712921cac18692410aea35a428f852f077610240258d771a1a10cc687404b9826012c683407f829a048c7b69393029e06d45b5875327ba005c08a85731b221e2c03f818d046e08b411aca3f0a5e4afa0c6c56f0bda15b411a818d062e1b1c2ca4d91829a053c0898115036a2dac9ee85fb046e271418b848b12112dae00b94151f4a3db40a681231b2236fc6be8f1713de495c11782250aaa2dac9b28dc193523f125b5cb6b183e360c548807f1e660f8a6dfd4152665365e6f68d6b041a3932460d393118135de0f18d771bbe095c6e6404b809601a20fdc1fb0459364e04489d1062d2b5615b82b115a9364611881d92665362e2ed8f3301764dba63ac1f318e9362639580c09b0b3a141ae920d0aa60aaa315d0fb0c5535ee2ed8d7a9aab08c46aa4b6b96d6385a69acd351ca9344668883711c8135ee05d822c9183230470b4ce599ca338667081e903c635ea62ec21d1afa204c1008c5d03fd360e5ce92709b0346d40ec4d7f8cee19ec7304d7d843a488a6bcc33f0a9e199a6a4c01b02d6186a3c7c3af1a9111963c784649aef078c71e8dcd244e377a470cd7511c237da693cd2703ce39b26a4c3b3085d33966c28ce503ce35e2151cd491c39089e19082db22a24b1c113833f054626aa6b7c2091bc535b665a824e9ad32e7c2d08b9a9abb0b7c0b54d55861207fa4b5c7d90ce625aa6a5c31311513526a038e0c919b168439e88cc9a8f) (ReplayFast.packedGroup 6 0x34ec41f8ec2812b0b0c04a906f225601ac02483e1063e026c46983970112163c1d8842f18a614cc55291ce8b1f02540a48125063e0f7c1ea912b07c20b2472b822f064623d42c787ad929a252a2c7cc5501fd0e5e469814902460484837912b1a0a0e5c1cf91f88ac3104c1dd40958ac20b0c04a40ef81de021a0e2c1db1b26336a07fccb1042225345638ac1157225045594095857a033c0e283d507c211dc11783230b1e0c7c2bc84130c3e04f4236806b00920abc47f8161091a165c4fd80ff07422604373884517f602541088ac7157219344334095a4da0252246c3bb16f612447cc8845228e018c3d643c38e5a1c9466441c5819e11dc1ea813d08da115c47f81c507620af41f08579063e08bc0b08245129a2af455f8ac115720f0c55941c591fe0f54236806b085a03ac04383bb057a01ac21680eb11fe11dc23683e1063e08bc19189d326ca39e45558960810f021c24681c48823047c2b9814a80d7035c035434788220d1a362c41900950dc65c3833506e22542035c06b0d8a012a480c3e10af235f4999487d85a626f494346c580d6106423b936b1fae0f842bc86a5845e27bc999406b81aa01ac314c10f063e4aba27dc5230c5110464808d1506de390a1a3c9011ca505861f082bd045e0c8c0b0406b87be01ac1a3841f075a0c7c38580d5019e0454206813f020a050c1f084db082213ec3528a9b0d8a2f3c72b8b251cb20b242ad894b089e20d2362c0851ab913ee34e8bcf09f60214362469d958a2af422f869c89f72f3c0428d3f02d60b9427d887d172e253243ec87d1cb113ee27d857890fb0b2465846a580d60d1c08a81430226041420f840d01aa0c7c20880cf075a1c2c04d813f026a31845de887d0d8a2f3c1a2839d0d4a21ec4b846a5868a0e744b884930a121a94228894a8d8b449c7dc82050d8a124a5dec0d507c22c9604b8b25172f0b047a080aa964b395c4a64411875a1c2c67684111b96394404b8a9b9e863a22208c70b159639cc77e8eff0daa3b221a3c2c3068e051423b847508da104403582bd063e08bc19180d507c215e41d683d51152253425d86d91be209141088ab315722b141498abc911337946f6416182c22fe444449ff8ad215945d441f59d0e3c0c0fa8e96868f03541a349599a2e37ca4abc20f1ae10d1e1f083ad1cae255c06b814920de0c7c04d8fa9127e01ac1ef88a907560d1c2148d7d1ec231b49ef8e8a92af0b1c06b814920de0c7c04d8fa9127e44ac1f09385075a25341ef8347129635f4494494d979e35f45924347868e2532480cd1106f20db468648f59be64aec4ff46298ce618a20b0c1b9196a058239ad35512ad18ce3d1845f11e914f69b2866680d7105c211806b01ae053a04bcb011cf901ae16482c300d6025a055c7a312ae443422e8bcd15362f0a04bc5370c8e0f84117832307aa163a035c417083a108c04b8bcb062a056c7d480d100d5025e05583e10c7215e474c853d082e4dfc20e840b1ca2025c72c8e93074e032e2b280ca812f108c20e84170c7202ac728937f2256025a055c4170816108c5cb80d701550e9e5d48bc908ba2f72065c567175502ae20b937f07c2108c205841d0c72190c74c853d0c66032c1d380978156105c211814902460484321863301963ea49f7906f0e9a0af420e8347075a234c04b83d5045e0d7c1ce831f12b21cd45de8708874f24042bc8cb114e62d846e381711dea0e9c6ca4e99883a102c35e8e89873a124a29ec41726fe190c31c841d0816108c1f08e570a7a3a647288e591d122e5ea1f9469172e44aa744d2d5129615942b38e891519032e15e80cb1be53a661f08cb11cb114f61f084170c72190c72b853d19620844729845f16821284535453d8c86108c20584170c7218cc9bf82bd0a7a032c48084d11d2750fca348b978cc20f5491240cb819608d229ec2bd225637cc48084d189a2117c22d8b9689a3134429e84a125d52e5e54284a1172d3a2617f831f1c552406902890097970c540c94b6b96d62f2c5584e678e7e13b2691d2e90abe082c9954b7b981212444f74b7396e6348c1048b7a9a473a2473381e71a450bf652e8b0705fa2b6a095d0d102553a3e292833a81e7005c01680f3013d274e4e9842c9ce339c42164e8d811e2ac2745c8350f124cac12d80fd02ea29e2636c8350f124cac12d817514d2293c17d8a789227244c1084bb789a6135c26c8bb691e300643b088f081173c2c045455183b615447ce8c6c9cbb05141424913945a116c5144863867e156436042619c3238ac1308e5c81e712bc07947d590c61f5230bc73d1225081e6e192ac82c302141034029805205820fac20b03e9161e2c3861683f702cc0fd4e81861a45ca114c58d04511246043849095571c9c5554997838e265a2fcc4d70bf10d4e195835292fb128c4be499983962662634c31b18d139fe2df85c1107139f65838afb09462972170cd3f05c12a962f386bd21822f8a4abc95715522ac424f8aa49cf33a2c73c4e7b84ca48ec7844e7986664ac273ac08f14e539ce5658a4f094a2b125edcd3f067d022e045810a92af255c25284a117b539c60c9815902be0fea4e9c3331c8e1d344e94e358b123fda6dbc92717c504a609482a89adf35bc70649818b124ae484b42e185c20cfa125c5db017638d2124c24b049203b47de422984524a42096c50b0cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a7c52f428b8436297c2e78a5707c2281400c8a6114aa1d0c0339088843700645308a550b7a1ccc98b885b106620040348a0504361d448b48a590696433c921845726fa297200cc01914ba11cc00c925914b9006652a88c500d228140df82ef093a151c52f85cf0b9617442e68a57149a0064531873f05161de452c86870d7100662e685cb0e5e1ccc00c85f51ee5151e39982c9271a0bbc23b85bd00d228140df8b0114aa23149988a3f0ab6151c98e863108b224e452c42ef80d2281452a85bd05de297c2b391a285df2d6c53182c90bda0bba5adc069140a173c52b80a90ba229340df8a550b7a1cfc909828b069622ac52c4ad78e8a41043d0421b94ae176c52680a704362b5c52e4b2588b6507a10dc5db149a0c742e78a5f0e8216f439992f514aa296498b85630436135c32588551e5a07344368513055e41b452882b3149e18ec7f78a530d6a298a56bca570b9e297c2de81bf2632295255cca4d014e2abe063806714a91b7e359873f00d24f7450282f1037e1b7c806911a955710541dd462b8c5633b254dc78926562fec10790fb25d1150e2a1838a953330dc5594a87a1c62f6a53fc039153242a24ffc31f28e927763a388430b622aba4edc7291859274e78f80c28ef311dc3bc49c3867e0a6448849bd946e023c546423f84ba08fa4dbc4cf032d01be00a801d00dd02f602880bc86b30d642294587885e161c215429d853a076a261c74b098616e46fe41f59d9607d4780495f8e86257a4d2c41508320eea4c0c591040525864b08d59194525866dd8d8702e23b224afc7451611256e38e9252928339b411a815d0d8618d417643fda6ca473c1fe49018df21bbc2d889d691eb0a5411a48d388fe4d944ad4705957a2bac56781a315b10486394872f0e09040e09081028e2f1c5c33f48c1854a32747f648bf952e08b23d6d291285623ea3b2c54f06c51d761ba83731a291b5e67386848d4b2e942b28ba28d3b32245468565151516a69388b8703ca16a231ad043133a144411a46299dae0b945dc4615950e1d9229ecad7056a2c321fec09b13b50fce19a934b06ee2e1a16fc085196a0b7c4e14397844a2772197c08505be462467e42498c220922034c0d701aa01a4087832f1fae498a197c62900d108be393872d1182429a0e2c2bd19de41b43938615182a0c92067c639115102565ad8210810f11b4093814a80d3035406b8069010e012a034c0d700d101ae04a8d85151e0bec53e406980d211dc23a80cf010e01ac1f081c526d610542018579045e0c947e287250742124c1f9857924d908be1ea832e838b01a423b80cf010e0f842bc822f07c23f149b281db266501a60678087045e0c947e287270e5214f408a8f2f220a3f5c4f78068812b31645754069810e04547eb8f2f07c211dc2bc847508da033c04d806b07aa48342ac8397012a01a420986350c8a0eec0609417214a2dcc62c84ba80d30e5c128827f00d210b48cc8b5d228901a61f08579012a0ff40348d2d0af233841078d1e80d30f842bc80bf038a05d4034820f19c901a675b8d311d4e148c73b8068812b272c4ef89a502de083c04a439787c215e405f83971852349a29ec0cf010e0c9439384771f8a08bc236806b0a7a4dac836841520ba0f842bc80bf0776505c5e7926d02ea295455e8aeb06060e5a29ec0cf010e0c9439283e108ee15e47e2822f08ea11b403583d50a7a051c7eb920d13de1a743528b8119ca009c4d2820f15a91a9648082ec8d3b0f842b7c579184114f62bc841508360eeca0b8bcf02ea2b5425d8eb51d661b5c74e448b92a24ce41b3934a819f035c06740ff93fe2eaa067c087009603fc24580cf131d122e043804b26d60f8423b857901fe1a92149c33526960dac4a840ff810e03fc23a901e838b3a9475a8eaf0eba36e20bacccf0ad215ba07fc0d701fd0586245912481ff021c7eb8fa5082a11dc20d846d022a100c082806b036208bc0d789ab282a0c847eb80f507aa03fc1d0816102ea071445f926d26660a4c0be83f38f46344a149cd911cb5071699981d918120b746a4417589261bbc9284161908a0d74377944881ff505417883e107761244422870324da49446c188d2815f509c7164095949a295452e8a6105262942043c0d707be0f8472b808707620af404a8135028602bc1f9826b010e01ac08a831f01360c8c16483e101fe14cc4fd840f0b62114207fc22f07c2492c07f816126ca076c74541619b2626045fd878904b620d40ba8a4e81ff34dc07f87a31c5503fe6c9932a815f021c1d88087012a044c08a810500d6050c18f809b015e136c191822f05920af409a83e107aa058407f81c513f626045fd894b18c903fe2128e790366184c723853d12bd021e04a81150286044c082831f010e04d415e82c9045e026c19180af09b60fcc13580ff0812113c210825b129a1a74632448d85ea4caa07fc11500d60f541dd8b7b282e12445e7870905d24cac63c82fd170229fc22f8c64810f02540898115020a03d40a1831f013602bc26d832305920af409a848d010e108411782c9057a0f841ea81610f5a371407f448d80d60f8469b8087096225344694087813602bc117806b07aa0eec24680870849234e52a8ae915ca2b8c4db873090cf342c1bc8e38907f1c9c39691bb214d163e31884248a0b41741168d7b25c90e5e2828ed31d7a) (ReplayFast.packedGroup 6 0x80a13fc99f04fd293e032814c91b707c417c881086370c4418d485d818e217446d4a4d805e027c782410982120a12502c4cb1329278e10882b51655258601b83410fba1dfc53f800b01ed251e1e29224928b01547a5493b84620af489a40b981ae02e2282c39f1e65018e031894680b741746bd805b0a09242633a90cc918f22ec4638be49093212455348c783d22f6472f48c5918a01ec03c898e918b043c83c48c3894a34aa30ec61d079d1c163828ae8870300e41c0469f8076459a2b8c52d26ca1a7c2b848bf917e052a0c7d007152e063a45fc01719d226ca44cc01719d11a8600b84850d4121ee78989448d3f1a7c3478a94904707946ea480397ea383a3eacb8712a20da49a541e1859201a47928fd9086e01543ea81e10c2201bc12647ff835e26aa3fec31f009509fe13f8d1a8f7b33dc6e846d199863152144c6d105111e362018e148ef309448f282648eeb46dc132476783be142c6b647518dfe32b23a5c7571ec90a7639687270c5a0a7237acd01046d1ba63a1845f00ce322a370d46112951b7e6e1844c8d7306d40a5462f821e146c0a4462984aa036c370462381ae4d82079c055038e00f4068813f0272261c0798e6903710406034810123c517362f993268173226405c45cb807a49243db45c7826a26822dec9d70ec9151e7428d4f260514d637a86e910ee3622283c1b102b221ea045c3dd0115131e35f92648987141479944af8a6218ba1efd0070985022e18a85350116131c0c9809b032e027425783df214e276c3a586290e121aec3858507106d14d604584c70ecd034e01e80d30f6d130e55b819087bf0c541ef44558b6a3d421efc4c701160ed40cb419590463d42045c08b232a106c18a84c707421c2a0c1c9930e05022e04584c703160ed46949194811706540c183df002e131c8ca8d290e96106c261870702b611545f183dd0116141e05b8236832b131c18a8194889344fc85993fe872f28440338abc83fb06d40fe416789fe140428185070a6614d42fb80690a8e0bbc1d885b9074227841f18f33084a11240b38f3301760c8c0dc8a971af614146df924b0d960e5a0b3c425089210bc05d85db1fbe33e4223835b06460cfc0dc81670ae5163e15e82348a8f01a42fb84ff00960e844f083e3046e3ccc8a59361024e00fc0a543f78376023c80c434d9c32376472c431b861205aa177c06923350aee6bf8b88852f06c40ae88be85130a5c11a421b832e258400c419b99fa093401180bc80330c6c00c82ef043629842a38a4f27ba0b240348a050336242431c9433061a1cb432c86ab14a20a245298a590ab60ac452f87bd25b5066e0348a05037e0064177821b14c2151c9ee87530576298c39f83170336297c1188a4d014e031c3b8883109d6127458091271ec6179c1fb865b282e258c364419b843629849ee801905de151c18b82c900961d4c03485df046e0d342e18a570176066c39b82d505b20b747ec8cf28337086c53082c9010e066c52c45478ea60b246a1863f022a040c456845d91f21f021a6c34d14c6086c53093dd00d2177c11b873f05de0b240258a05037e0aec8d185e5093a2c0442d87731f1e295c1c78fdf1e660c5c44c811519d50d362b38a548437295410d831ba4b629720cdca5508b2066a177c45708ea066c52e42bb94aa01a40338a048437117c0cdc069140a06fc0cd8a631cce20c43b8821b14be08c455c419b8436297c0348a05037e0064462874905760af41928231149a029c0cd8a61283e20c43b88aae83371d243d386eb03350aee7f78a510436297c0348a05051229840cf8a548513294452782b10e92006416493dd04620c345268d931a66294a10dc2890d9a086c5308069140a06fc939883110ae231c4618df70aca4c749bd8fef0b7e17042938f570c46293a144c21b14c201a45028a630512293c313828b8aca4dea144ca630512294415d828b14b24a0452986b50e8a01a450281bf24e63d3411c821b14c220c442b882b0f8642746fb856526f62b5c52686d514ae02ec167815110150a2e531821b14c201a450281bf24e620bc4368a55004a1884312821b14c201a450281bf24e620c43b8882f0fd2231c46180672632030c9468e7f1c910a2610d8a6100d228140df9273105e21b415a85650ffd086e0348a05037e49cc41587c310621dc410d8a51105e1eec00c93dd05e20a247f7830d149e294c86b8a5b1866196452c82b125b50a260348a05037e49cc41587c310621dc410d8a51063620bc4078a630516192432b865914b210ec2e383e506960bbc52986b505110bbe03487f9140a0bbc3598a5b20aa0dfc1c7904d14ad0bbe3a284d3118a20f42e285c3149a295c23b8f33073e0e741c8858e8517298c3a982c900d228140df927310561f0c418877104362944417880f00320cfc35882891ec6296c58086df0c3e23ba144ca630ea64f7418d881b0e8a134c52983170512296432885c7107a0d2c2e285c3149a295c799837f071e296c580944e843701a450281bf003204941608fd90472086c9ee875305e21e9c35889e914a60c5c167826f034a42fa10dc65b05824e320cdc9e30f1a248a00cc01914c229540cd845f08ba29741778a588337086c52f85d1149a173c52b83e1140a00645308a55051629741778a590c960d3449d87fd1006203c3ba843d0336019c7c742ef8436)) (q (ReplayFast.packedGroup 6 0x68c29783f90a961b7a0d1c4d309b20f4c038840f047e13545dd9127170624e420d8f4116f2005c1d0845100e21364269926b0c7a19045a78bbf03462f021ebc4d909aa135c2698bc307ae2ed203acc0b18ae01c4211841d073a102c03a84d509a632f461f93ad196d01d69d887f50ebe30ac03a93a9198d14b6635807518bd13be64c91da894f14cc37985b10dce16f220fc3d1171d0cee19d8c56871b106c038433b884601c211fc42100e1037e30480df22bd06561b48c6510f101c611f838d00e2309c0ca8c77067630742028c23274a0e7460d433b847e0e3419d8c0718ee13543bd88090fe608fc038838d184e06541ce93b518350cee11f8071071a309c0ca8c770676307420f91f518450e361d7819486bb135c269836f0fca136426b93a2867710340cac33b06ba0e3401a807118ee0654635438d98ee08fc60c8071194e0d741c6433b86ba08fc0388c7706763064653838d994a4e941d18c9e86770d74635833b00e231dc01d8195832a31ca19dc33b18ce30ac0a08be8867701c46398c770a564eec1c68821104a3ca43ec93b506760d9c6378be918be500462d41958a5606549dd435d847e01c463b83b3073e309c60c8c1b276a1fd4794875f0fa63d1460393bd278108fe63b835d0a4e08fc01c93b91ea231e43ec88252776129c65b839f198d129e11f8c7706ba149c63c84ef094e0e7c2048c3e894f00e42938f51094e1f62277cc7706ba08fc01c85271ea21f6441293bb18d608fc07a8339096214b42778e408a5b1c7c26c84d5034206ac38a84d317422eec1e983d50a472f4c4b78a40847f08fc62b839d18bd13a62369468847f31dc1ae84d922f21fd441293bb09d232941bf808d00e2135426989d1099612c425e8bd715422eec1e983d5047e2bea274c3ab09b245e43fa84a7904a4eec635443f89b2135c934423f8b42023c522407580ea136426a93a7047d0d76038835d194e0e74660807500e20d746538c7709b213541c387f50ebe20949de8ccb081a311c11f840519ad0d760388c770a5600e42918cd1094e31e466c8cc1087e32cca00835d1802332c1ba9014887f31dc26b84d306ce13a41afd3b30fb10d7626c84d52802152c1e28c0106ba0dd4077c3f11721003621f83c506be03bc0064523807231dc29580710a46332c8b693bc8a4701c49e5807118ee135426993d30fb2209425481710806311a230c6cd09f501c603883ad076a31dc62b852b18f2302a1c6c4d709a619cc1b98461102e3a3a038c071075a0e841da8c771836327c61f93d30fa61f7c40293bd196e0e34654804d17ee04fc2018c6c871b4f4c3e98805277a32dc01c840302ce32e42538cbf0be2469a038c3ad07420ed463b84d509a601c41c68c8a894f135c269896a871b31dc1da83a1075a129c291807118f2325211fc4d509a64eaa038c4d909aa134c60c8c1b07623d1461187d30fb21ecc7948825071a0e1c1c284a9181e01c42be8173040a305c16582d3047e3042253cc891832306c612852d0be20ec47a28c230fa61f647948825071a129c60786cd239d322626a84d31912322e64f83b11e8a32f464587d89913322464ac4d509a60ec49d893cf1949322e0b893cc991314ac63cce4b276131b626b84d30a5600e47a887d30fb23ca440c93b1191e32e4654867706ce1182632cf59229d25ae1b9896b09d12be65f481e918dd129e26a84d3094d0dae1b4914e809b136426b804d06d60d42100c2d319dd01fe100807f11f61424288812515f1318603980751bd531663678cfc832705741858192830f00f40c387b6937326e4543497d837625f2548c03d1521314e2d09032986f25d410d4559a14e15643844c2d9aae08346cd4c299c26385423e8e18859f054c1674c1597f23582401c8031c712fee72f81e51bb92fe66b881e51ab52fd66d887011c992f6e258816a9663087c96f41c7a3ee071a54bc38f1e651e9e1b4895085c728945a28a6b1662421c58842c195ce023c54541e1a7ba2a5c160865b17b607843d3938d062d07863a981251e4a3f6430c82e3044607823d3c7531e4a0b043d3862d044a41ac6bb851e97b71d4c0928f251fb20b0416a89e9037218b402c41e19fb2474c0f04a97824a44da059c20504022a5c05984da92b74c642b1895a979b01043114bcb8ce646fa5dec0690f6d2e5e1c783ce97130eac214496182e22582257c5fb095d2dce2fd8b7296f700f49b049ed93da2a4a5b9d3dd0af10b6e10e82db06421ffc28f4b5d80d208da5adcd751c62083c73148af84a6097c6ce438382ea1a74047838313790c7618e88ae85770aeca178e16957320ec557c39d079d082e6d8820b1b352a9e5538e3a8707159451a41d7859a075a195c32b07050a6e14d89ee954f379c1058e20954b1324330407fa58e01fa54ad1df0b421cf47ca4a7f83b63024a2489ee917b1d0445e47178e1e1c5a531c04112891c260608169120a1c22530c92f170d296613891b68fff06c43ff44c38176130a2c7c2c30b1d06762858a5880b301640ce41fd8e6607f2330c30d27c10d66330835883f717540fd4a5f99ba4caa52ec2511bad04a68f48128838f071c70048478a52211a086c0170219296e25b8aa494b3140c64a42e38c320b8a287c50f1b2112d60af84b5002e0e3c0b18a5514af005c28d81b894ab045c05a4a5381820e5454f4a51924a) (ReplayFast.packedGroup 6 0xcee2958f50832306444768023035a32d2193c2a311760a6603e90e884e7362c11b421b978e37720ffcced043503a603486fd0c2203a400a90c88397263c4c18048833711046bc40e98c82072c30886eb0dee1bfc19d80e9077609cc0ff819b064e0d420cdc61104e21bfc19d80e90776072c37586f704e607fc1a7804305320c340cd8351a8c20f8a0cdc24d003a0cdc786819a84e709c46a340e9882e1bdc3088271061a1bac1a889c3049a03a4139814a86a31bfc29b861106a2072c2d6916107c50d463088271061a093400e85370dee1bac0e583271386105c4aa804a86770c3419d434f8dee1bac0e5862d0542162c41b433b8c2209c40d391e304990c762978a9c845718b47bf41ff8b5a0e444f541a7862a069a0d6c21f03fd06ae150855503be007447c41a7899a18443a683250cc209b485e824c83473c7c9be41a187421bec37e83b51e16026c30586e707ae1ccc1e7808b00d246a20cac3b50dfa1bec85c419184424b1a09bc135026604dc025412f898e2ee2077c59513ad0006000831c81bf000479640d9800228c203ac001035901c60008840809b000441e40438dee1bac19f40358456147a006c9391b85002630685f4800f0a2412240038a9604bc9f34001806a00042a580710a5e15d42fd80018006000463781e918a1000e03880750006319c6378071083600040d58c6301b2001a000c00917d2010c0018001028a32ba004c0090006003403884d5009a325c5f783a30282323c61a83b50802326c64991c5275101360268af880eb01d420b8c5681b34ebc6694075800600341d78ca080070024001803b00ea0dd426b84d308c620643ec83410a5200341da8c7280eb2fa4026c035008745ac00640358002316a004c1a718ad000e006800303420cec001c0710006103c00680d500122f9c1ba804309aa135c2698b99006a2e82021c00917ce0dd426c84d7083e00245f383750006136426a83d101dd00d61f880028013000461d8b7b0019000e0018c2a800f01c426a84d719a61f4c40283eb01be03646188c71052a0652001c00308ae135c2698c6f18c6001c5f4803506ea118c26a84d7102a206440287d907d213e41a040078002316c0068043027e015c91784dd002e0f345e24003801a010c22b80010006316c02b813f09ba005c208400397d20dcc29284d709a600d41af8340800300240d3800d000232841ab87f10fc210fc63e835d0345000600683a30322002400087e30fe6000c1b38cd1276a32e2001c7df0fa6001c3f187f309b2135400184f70709001e90e8cc0800300341d1800909b2135426b804d087e01d41b38351069e001c00084f506821f4c794838717ee1abc63f4009801206ac631436b8d3250521abc00d076a0e8c65393b5193d06ae200807080f301e403d8982801300341d7800918ad069e1d7800c83471abc5f841a1875e30e20cac1e7185d002626c84d509ae06541b381a107d60fa400280088343136426b88070ebe1f843ec834f06a213d48f04195832a1f4c3ef8805009a10fc9d481a0832b135426b819507d60fa400284f91ea1065640387e1009a10fc0ca81a180ea0dac21f80710342068c69c841b185d068e0a08c44834301341c68be6832b201c3f0843f009a01c40ca807503422ffc69c8bec834300ec40387e1087e00343578191068632120c8c3b5001901d60068bfd0d5e3202004c00909f2454c1a8400d83420e7c0c891610342302c03a84d509a60f540d381a302e212a44108825100a1f649d48fab07420684659800d1995068e0c881a1034630ec1e2941908a230bc5f381e7188a11a49f341a7981601d40d081a300e2069c1ab8c450742311c7d581ab0fa50d5e60580750072136426a84d709a605c42548821104e20943ef877f0fb2486427a8357001203da228c19103420f14234919687ab068c62181a100ea302c0388401198e4ea43af87d91f560e8466b41ab8fbe10fc69c8c2e834f01d42928c0b00720da463283408343302c0d081a30a5a30aa0d0c4bd0323135426981a103222a8426c8bbb18160f54520808f15f5068625881a107c2064460584d909a60f4c4f641a180ea0ce403881a103563f7c1c783d50776005c29983c311a6430424981b117c6183c2d683cf07ae0fc438d81a709ae134c5c293c5147a2f2426187ab16450f5e29986f30b62153c06041ab8342064460584d909a62a4c0478069147506860d084d909a60f5457641a180ea0ce403884d709a60f8c1c783bb15e60f0c8304191834601c40c883d303420ec40cb81ab21ea476a0d5c0710342068c1d881970dfa0bc42cb819107a6187c38f871b09aa1c542698bd317ae1b74440885723be2bea0d0c4cb03220f541e9807506721c7c26a81a103561c5426983bb071e148c5d0419187ae135426984d91776057c0d1839f03210f5e26a84d309b22eec0af8bb709724f8a0d1c45107ae068c0388421081e106c24984950e5a06bc8738bb707a60f0c0c6445187ae068c03884d909aa135c26989e7081e2f0c5dd818d0a66508c08a943f09d21a1c323873306b6129a1ebc071047f108420d9160834708fc038840f08360f5c0d183c509d1068e11f80710836068c8b083f980d20f8a1ebd16109aa135c2698bb7071e2f0a0d1c1a307ae0f741c78bb683470f7400b80710836103c11f84d909aa134c1e98bbb1272))) (q (q (ReplayFast.packedGroup 6 0x20ec7a580551841042e020810b073a0d9a085c3ad01360d142d692a9078e0eac0ce83d1075e174c2e783cb0e521ccc1938423083210349ea8a0f089a042c7678ecb021e02aa085c40d0832108c085810f0e69042e7688ec11d92042c5e58ec6864f0eac3948733255e02e485d93dd064a0514715873501563b2a094ca03025105ce998875a82173b241b68ec082132f3c4a5406b9b42383412a8dfa807701a419287250216053c35c888508a2340c01d827b131a35b417682991a023f1401d8f9b27ba042c35c88851016340c19382850c8a0c94392845104f626346b682ed239e01ac2bc810902e615a42b392d517b905ce9ee8f9b0246252a0a6ce2d0247255c72f403b821622147cd8d011a060c9c35c880b27ba15e44b2826502e600ec296410b9a023e6c03483e3064a1ca4091814d007e042c1b3c3671e95042e085839f11ba048c0a68d011f3601a41f183c9007e026c1c98bc500aa4f742bc83c5064a1c9c867838f073e3f1419380ab0699048e7cd8d0100d20f8c04d8113023e0e4c0918127036a34047cd806907c60c9439483cf06c6142c27f813302164f747e2809b0bae473c2a88127024a04540c68e7b12c9042e7cd8d0100d20f8c19287290e4a4f747e2809b07660ebc1da83a30aaa042c0d781b50246049c0998ce909320ff428e806b064e02ac1cc8c1f0e1a34da085c55500d2053445b83670216478c016436780ae0d9a085c099021515560098a908aa32d9419343fd80d2093c5e24327a7ba3404025857900d60c943948f9b1f8a01a411b890b21d20f8c05d8327083e13dc1e78021073a269c6c78c8d012e1cd41078f00864f34049ee8e17064a1c9c1a1857920ba4d42127c3e307260f3a05ac0b5155d01ae127806b1a024f74034857900963b2c485838321d2361a13fcbb317562a3483d8bae849f01ac19287271f364f741a1810912ca012c03583250e4e09fc127803f0aaa094c2a8424f81da0992084d3dd1a0215e40818115029e11446108e95131a44d410e85bb049d01ae2ba8d5327ba34042ba8f9b1f8a01ac0348aeb00322ba450b8ae515ce05d42bb84a520c61b549bd406b80d2242c9ee8d010af215d47e2809b00d643a42dd8c5d0b161a44084864507fa0c9c60a820f17f516ee192872505da162e08a88848aeb4f747e285750add15de4a58115010d15d619287271a023e6c9ee8fc50aee01a41a185748aef2d245358305157915569ee8d010af203d419287270e723e6c7e28069007e4d843db8253217605442aa856f0aea28945938b3f14d62d0c65881bb056a48ca2bac5750c4e0c0c5448a09150a1a74545845b26f515d65d682b7101a385a2b7cdcd042115564cf85548687049c071845284ff34049ee827f007e0d0a2aacbb317562a34252828c84ff0c943938fed1a024f742bc8fc500d2053c442890b05d615545c08c211f9a336c13f4555829e026c4d9803d12f115460348f1325de01bc0a7454f8fce1ae22a2c1631219150e10e8b5c892f020c2b943439e9601542b742539eda251483641739f8a4f741288cdb1f36021c6cf8da104a636748f7861101da14dc29784130802368c2968dad02e6051c8a58da506d2097c5028c5884bf2e0489387a282e70494914403b84a200ec12c825f01ea4f746808df90c2203b42098e1902e61a745028fd118b100ee706825101ea0c943928fc51f3634049ee82551bf600ec076c4510d72330a01dd1ef0a6e388401d930d1c5e104c2008e2b1c4e0d0c06e87dd0efe03dc0b68735092e449c07691b68a5b36bc716825f1c35148e4828ff7124a2f8c1108af68a0b04d452844f995ca2ba450b8e6b15c1035606a88c489ef2a5c1f144f5824e11b485044dda416051a26cc7470989135e6168db085c3249417044d58b564572269c33f05ae23b2003c251000e0992268c26f24750f5e1e186f310ee0f5a263c9ef02be154225ec1bf10b911fe1d7847f01ae382405c8c1488ff12f420283ad1c3a12f42058e1f1c321b4c1ce808d12a6386405c84bd08160ffc35582bb1c2e23744428ab108fe5184554808709a112f66cf80d71c1202e425e841d098e05c41a644c7873a107470980371c2a386406e83ef27e112f625e80d71c1202e470f83ab073a385470c8e1b1b9e384c0e08542897b0eb470e44a9844a4cba253c54b0e562e5c7ce42199a0e484467a41a1a14e068404941f182a607c410c446388ea22b2222c45b26f9081e00b82070a961eba1c6c1e51bbd07261c68fc500d20e347cd81c90bee08dc10e8589075a16ec9b288d10a660ec41d083e31e664ccc0a0914d08590e360e485f700d208dc10e8589075a38d455b83b1071a23444c19332871b162455b8e3503720c848f88069046e088418686ef13523ee424c84450366263c21641c98bee01a411b82210b120eb40e481670b760e841d88a5b0e9a118c37e838c88c717dc2c481671f8a16ea175c72506420baa1c6c9010719114609291fc83a315140e8443f87423cca168c82b10621f0c3b890cb05a1107e28283e281c701a400b81271f0a3eb40a580571216038a208c7290e6615da1f4cabd169216845a243d593a6507a1e6c5cb1a010e36212861319f10e1e35389930cb630221c2c75d10cd0d9e02883ce86bf2e24215435d9242230c52184a1148d0d5e1e480bc86a315f4609434f95ca006456c903915d5) (ReplayFast.packedGroup 6 0x31c05081c5039a05d415b81ec85670acc6cf86812185094e23b82c91606038c57a8ae708b2094a0f9c2f105ee2b1c7f78b0b1606038c57a93dd1612116c4af80691436247c48d8ae7222e0e940f98add1026067c56943a580d2286c58180e315ea0bc49ee8b0908b60bdc56382c302fa00641d293011fa6023403283d4874b132c00c42f785e205f41d28fc516160c0c17b850b00310e9658182f127ba2c240348a1b04770af428e417d960601a450d810f022a0064563823b05e20c0c17a93dd16162b74584817d0a39094e1fe8e168477149408a8ac7020a2c0c0718af515ce1164129873912be1cfc0f082c927ba21ec5858ad3061a2b7411d8e0284a72c0c087801901ea1cc457e84b100d2286c58180e315ea2b9c22c9117105e21b407a810f00321cc457e8525022a2b1c1d28b0b04a6187c31c84c116110e96581878315ba3f7c1f1425380d2286c0718af515ce116488b882f101e044c00b86bd0e9a1314383904b0b620e941f283f5087603045698663063e094a1d2c425074a4612292c115158e043c00c80f51606038c23b8143080610640a0841b082a257c573873115fa449c56e878316161af48c2874d1f8a0e3c26288eb108a49b2071c0e324b62c0a071c46d0a4a2c2432c88ab0592038a292c46d0a4a199486882bd01c514960348a1b0a3b2b4c28cc19f15cd142e56e85078996064a277c91f12362b1c63a830915b90ff615b82b11612078456943eb93ca0ff41f544e5a26a0a8422642678d8e08aa021c21704ce15ec02144e1834a447226cc0690b8d134e1b582a505090c9e193822c899b18446b6425781ae15e20f8c1f111c2095c4714493a1b241b2114c1b10452258c24944a7878a0eea1abc2230c36265a195c1bf0dd1070e3a381c282170bd408540cd819a0d5a0d5c72703550a6e0d7829a83830704195415b835e056a113c21d044d041e2da8106893718e426c41ad810206b20d3c195034d0b7e0d882de865f06c4197406187c201821efc01714a5063e1ef818e8893083422444938f5a06e223dcbfb1c391186297853482b7056c28341838e8e060a226c12511810e9e96a83a6870b0e144d742a581a2172a120c24105490f2e0a283ca8543258c15084d287fb095c1318d9c871b387c1c68e6083cb367c6d781e51b310f2e2fb847507950fae6d98e0b04aa279213fc27f146d0f2e034823707c60e840e4846d098500263058008850735b414143c7893649c20f8cd6103e235d21c4cd9314fd0d9e1848f9a86bf23a487081a511aa20b219dc08f209a0ca68169118864f088410286bb067d0c762db84c485bb0c140de84a50b42314c38c943c858b01f49704207899a043c4ca4181a7ba0842080c09912f2060408086a083ff0ed48cf41f184ae357a0e1c63711e104ae39689e9055209bc27240d78ea6499c23b85fb103e035c1f181c30592005c51f86a911ca153ca1d812b079d070e2fd80d707c611dc64c806f0172005c31e869b063a18c431c92bf234e081c2a783cf094e0e7c1c791f90e6e0b749ee419d858a3d3a095c39d073e0e3c67c404f809e3582002c00508ee31ea002c2c90b6a041c78281f1000a00dc6b080d71c122fe2002c5b5020e0eb40e181f10b6a041c782845705921aac20e8dad1aae102c0ce8005073a369c2bf847d22b21fd43af83eb08662f3409541f18b6a041c05c8f04816b005c05a83e2838735cc01b8db0833b36a401b8d6a8257359c01b8da4820f359401b8da281b73e2c3e181f081231a2c34b8a0a80e71cf44be40618ba2173c94140299ac235bc93885f700520eb47078329033a35846f18e1900e60e847098583012238542078e1f0a564f4c3e98f29071245241de847b01b6041c030850b0a3232444ee8fe880c3103c6f181c3233a01846fc8603107214ec7f4832111c9018613784d102563a140308fc2820f385c7098de327a61f4c794914908f601cc2c18389077a1f6443087dd0ed214ac01c8e1b05760dcc083919d08624f0c27184a103fe0f8a083c5ff08c2324206dcd611bc649c41d08e13033a38642fb8029075a383c3c680918072225479487d31ea20cec29283271c3d00a693883ad24e217dc0ce8091078614cc8ed86fd0742161408391db0b0a0f0c4a98e0f1b3e37e406d835f04a23e8c01487c5084d0d7e34f8525064f13bc70d40298dfa0f0c92f8028820f09c45e884e10f8a50b470240919c1e35840ce8e191bc601cc4a9804f1b3e49c42fb8e1f067621643e987dd1bf23ca43b48091017e0e8470991491fea11ec61483bd233210bc23483e28053476c2888fa30a121bf42998321141619641fd8029020e0c5a0ffc0bf18c202420cec3b124e105964ea92948217054c86a410980d21bd2055c19d00823d2c1d6810b02120ebc034869108162f3420b9469121638240378537083a108c0cb883b073a152404d83e30bde17f443b855902ca1cb434684931c5602ac714416593b2218c0b54109833a04fc034819d179a0c9c08583ad0082026c4aa890b023e01441b383e30bde17f4454835f075e0eac0038613255e07fc08481b326f2163c14182110c6638aa084c3ad02160d9c1d583af064e07fc1af834507c617f42f7839d1c122f3441d809b07e2218c1e3816502110f1e085836707c6026c1d5839d0bce0104485811f046223ea1b3c56d064f05140cec0410216)) (q (ReplayFast.packedGroup 6 0x44118831f0eaa0af41648069028a04f40ac80af18e2330c6f880231536281404f415980d2005c2f993971f8217b4540904908c2152c5288bcf116e056404f415ba82a02ba086c2c905860844009861f04620af4157810d164e2c4432681cf02b607ac33f415b8586043416482110e761d0c5a494611685043616482c304220074009861f002208c415e82af00d20434510864d02b619fc39d874314665184516415b857a01a41618a210462287c0e782af10d221d43dc879d222a07b4514806516590436108861f00ce04340b781ed0f3621c433f864d02b505be08682110c3e05bc587819f24b62c5a0b7c067014e073c0ad88730ee621fc533874b06562caa0adc069225e19fc3418b290c92115c8959361219d0436108873b0e86056c08681cf165e5184595415b8e861cec389806703da1e5c7c5886f021b2c74a308b16803b0f7400982c304620af4034801d18e2330c022c3d32505007600982c3059200748a38231057a0c7c0088069019a01145288cdb2092076c086814508261004995883502b61c140fb825e82b702bc2b48b0d0bee1b62086ccdb209201a40669147002e052462a890b26c2252c4ba896d0e5a102c91089b10e0901160da8127027a330c4a58c54803b01a416482bd05860334009831f003a252c02281b5027a1b42022c2c9003a252c03482bd058603340098231063e1d54285824918aa05142098045032e364c20981970032505452f404580260b2400e894b0586004403482bd019a0c7c3aa82310a16092462a86410826105c0a286cd0c3e0abc00b88b7013e16dc0b6928b216a05a40ad8521008a3c5c93684f8803b01a40098011063e049c00e8b2c808b157c99592e927fe21343e68307059a1bb200ec017028a242c9b0871112da4e6439983d9080e429a009c10d003a0c7c1618755057a01a416483dd019a09140308fff003208c46f88045028a5054009410d808a04f40a2801d063e0af416482310eaa1efc077cb2d0a15011600e83dd058608c418f8755057a0b24077810d029241bc8958045053617ac2f9800712ca24a2086c2c9057a0b0c18f801107ba03bc00e82310eaa01a409c890b00de1edc9b0862b036208a42f5810d000e2592077c06903e603341228dab1ec2252c2748bcd16590116676906f2256259400385ed1299007600e83dd05860044118831f0eaa0af41648069008a0e948f1899b1e7644ac4ac8245019a25941da8d34808b01a400b8ce920121edc9b08187036205744a088fb048a033402283b7085d011604c80171a6a2594388842f0e5a1ccc1d1834501dd00761ee82c3002208c418f8755057a0b240348145027a22dc04f8a0500d222dc04f801712fe262c4c88941003a23ec12280cd076a005c4c59359098e2f846918b2d28065044738401585925052009d32b0f1222240b787bd03ce33d2008c31f05860af4164806900260054022813f027200f40a28041072e00441ee81f394ba03364a18210802317dc1649415008a00f402080cd13a20b2415e82c30eaa0c7c0228013046204fc09c803d002a0e5c0f983b90bde0f4c16182c919b6005415e8c71008201a40a2803d027204fc008801325be0d844c2815109763ffc17480190e5a1ac485d89b1157a2ba45678ab5142e2b8456f80af18aa19e405381bb0b9231a225dc8770976199c19f87b50d9512ee27488d7080e300c0b540cd85920af4161831f0026005463881f3077212ec66d85ef05920af4161831f002600541188011008a04fc09c803d00820e5c0a28755019a251c4c2839f1806409461b84270e5a19746f744bb808a01040a2803d027e004c0088231063e4ae40668985073e300c6f78426877314242808511228e1aec54f839f189507ce118875503e50e5e0a282310eaa18ac1cb85f7179e07ce69f898104060cfc0f99146872f17dc114cbcf16b634fc1018229272e001c1088673029908be1088abd15320e5c2b48d1c808b08c415e801103b2005418f875505860b240348113165a146492d809d008a04f428585ef12c650541da83d30766348c48786d90976005400985b71ef608bc619816a808b146492d804502262cb411882bd0022076400a831f0eaa0b0c16482af00d23ea4837863512b214742928a5d085e25941dc8d348a4b17ec69185eb0b6e27e228ec94b125231542ad82111cca284456292f71579146608990c68a1723ec6028a5082b3043c00b90b5132a05645f044ef84621d5415e893b053640246c944e1a2963e944f844c18b5a008214cc0d1053112f605485c3097911761d183ce80c30184488441188ee23721fec5d5147e1764318435f894a0d7a1fac0110036074c37243e580d228e2030c24700c239b21d2c98721d10bde2c887588567035c0a086aa84ef113489a42538ea64a8211dc5fb04ad07ce26485b1214d073613b8f1682f7106c0bd417d8996040e087819281c7496c0e68ac70586038c584847703c21d4c6a184110c7e040c22e40e3839a2b1c7f78b0b058607cc0be806914362c0c0df80e315ea116c592882b10621f0c3b8823b064a1c9c1298ad3024a10dc40982a900ca2b7411c84e1018d094e0348a1b0a322c0a11dcac7062213bc00c41cd960601a450d8253161208ec58180e315ea094c584845b12be09440be8069143606fc88b882f10621e643dd886d0ee20acc569843700ca) (q (ReplayFast.packedGroup 6 0x1ae444282038eaa08c403f82031016301213bc5f704ee0d3c1fd85fb0b510fee1f083fb13061edc1e98b3087f70fec68044078f6e0fee11887fe800b00142fd88e687b324941eb8ff7138a08121ebc925017a26aa002c3e1026600141e6c4170bba2214348400582660f342fd834f000a0ee433482770566177c401882306d215042b543cd869e09dc2fd85f70b5234041e683e1121635521e6c3e11216340411883c500fe080c1869146826734041a782770bf617dc1f0803f02661edc0d88231135616a21d2c3a5082e1f521dbc12504ee0cc468083b704820f14118807e878b09dc1a785fb0bee16a21dbc5f70bf609dc836872719de34041a785a903230b4c0c8427780aa1f441f08e0907c209dc02a821d1216460213bc2b30bf617dc02a83e10bbe2e1c5e7934b0bde17f40378f4b005e08c48358d4f04ee14ec4a882a104e20da447086750ad50ace1a780290bf60edc1e282b313690f161e68e0f05670f1423f842305650f361db85fb0bee386c15182db13fa177c60a83c5007219a42b543c58bee0a8c1f0890b07a617f4118807f017a1ffc101880b127e30121dcd43b07a6463c2389196876f0f8448585f724e20a8c871805707a617f44e743a5970e4ce41b6895084d709ac1424397a6960dcc5c3436186460b0c15e8962869f0f841e64347821e04cc45b90e8868b1d3c89d4327864e0cce0348a34864f038c251815502da06ec9c782c10f0e1dc406280a907a22e4a183c5c11ebd0ba61e98578859b019422b83d4858f043c26e42b98a36052a015c02b1dc60ddc76c429b867e11040494295945e27d407141c9946628b424f8a2a80d701ac4578d9f04b237e2060c017018102d602281c880a70c0c39840478592011c1d5847900d20f8c1ce805308ee108c00b86ab0a6210343f3942305361872029c06908ee052c0a780530bb9011e164829501ca011c1d5847900d211dc211840d0d5628fca1180b50537152c270429587560a5423b945105360ae41638e6e8573052c0a786ab147e049c9ed8ab88537514431f8cc2852b11dc03481b120de01043db42838766179a13ec5df04a2241c481834f142d060e31c818283f307e4543426b85024974551887c84bf1804666425b833e1ab212bc02905b23ee2124c3c5134908de20c86aa845f3534206942880fb01f41174235930e486a117cd4113020c8c19f4229852a0c8c6f840df8cda19c433a80de8437335412b878a8417313475541f7913a38720faccdf1ac107ce142828106124512041c03f027e050400b808307922f120f6c03f00d24d84087814126fe07b418681eb09ee08da0f6c13f1f8907ae03787b7121605aa004d0e5001227ea0edc391079d075e99f8e1e839f164c40e41c789a21ae411a41c38d7a4f920cfc23b06d624d402541958e8619fc67384ea830f082c6d0416f8b8605ba0bdd0a70d1105be3a085e482b70ae4141415988da0fea0a4c37f0bc504f6330830d026b01147e2410d86be51b2077c70f0e321792059c10f09b1011692d80450bee01a41f183a1057a280204fc289015d011603485f7063e0c8c11b801707620e841f18f33017635ec2ed8589013e04f40dc89250a460bdc02284410d26324415e8d78813f01a42fb831f076208dc1d683e31af616242ed83a11e660c8c00b8167239e0f5c49387070166161a049c0570ec9018e0ca8332808b16e41eb81c70126249c19340238bb62d7200ec01d264e17a432b8dc0803b16c400b82370e8e007442186a6803b1b9c0e140118bee004c0878069026a26840a1813f05860c7c15e82c90046004400e94151e26108c5e78019046208bc0228f7b070a123456c404588460064210804502f622d469b40458db22baa00ec013028608c416182bd0592076c2778cda8023004c08782c300d204d44d0831f00462f3c00c8143027e0af41648015008a004478b84ef003a4a4c108401d868e2ba457583031c65004616180110026043c034813513420c7c0118bcf002a0b2415e8755046204fc00e8143002e08bc12d826b21a603944d68f610d8642644ac85cf262a018a022c2c30026043c034813513420c7c0118bcf027e08c43aa82bd0592011403482c9057a0b0c3aa831f0462004c09f8023021e04d44d08bcf003a050c00b81db1e2e37c462484ff03ea0f746204045845e096c2f789ac803b142428881db04d60072011c013021e01a409a89a1027e0b0c118831f0eaa0af41648d7d0a0a23ec4928511272e137c135883f228e2a6c00ec25b045d004e15e82c3002601140ac80230ab600740088231063e01a42fb809f1a6a2f3c1d180ef029224ec03787b726c20e941ee83b3075e086c0af94590a422a9c1b98e8f0fa61f7c8fc843108a63d748538e231c8a38fc6f48dff25da0c040eb40ef8ab604e414d8d22813f17dc2f782bd0586004c02281590046156c00e801104620c7c3aa82c91afa027c0d78139133a253204fc87700d2005c0a48a510a1624949b08501228e25b42038558808b008c00e8013002208c418f8755057a0b240a2813d082e0114077855b0bee148411887550bbe01a45e78be5154e22dc1d18e3706ee027c0b681f703ce086c26386cd08022fd4793827c808b01a415e82c30026330c63882310089008e086801305860c7c15e82c90046056c0acc06918e2330c037906e8047043400e80130586) (ReplayFast.packedGroup 6 0x13a2099c0610c721b82030c5fb00c211dc0088d01046217dc740810b00fe04cc2d482311fde17dc74080110e9251d468083890266001421b84c50a1e396a099c01128ea3fbc68082310bee3a043a4801702660e2409284c51cb6099c36384ff0a12143c37889c7028e255472741338d9a17dc1f085df02664ccc23d81eb005e01042d3880282671d2418e4061802251d42fb8e810e920f840258061007e13140f5406180221aac2fb8e8100963fbc1ee874908a201841f583e1000a0332085c4c90bee0f84085870b0bf60f4c1d782a502660cdc9ce926d01a208c44ff8d80826717dc085831f0e15042e1f081331216042c90d41338022190c08582310bee0f840998c4b02f61afc19b8017236a478c0ec8f7f236e13fc4e341338dd60f84008810b04621d2419b91b5045504660ec810da4da0342085c01128e903de9cb82e9073503461ee806901ee0abc06881e102162ba415b8abd1fde204c13e410b81ee0abc6808231021a17ec06881250bee01a400284371342360a07bc0f70022034207bc1e101ee01a40088d010462042c57240f780d203dc0088d0104620064085c10d023103de0de80690022340411885fb01ee385c085882b10623e2c3b8810d0232285c55a80a7018e01941e98adf0dc64cca08cc1250022001401489a1086d043609282db040223ea085c011046203dc0de87550bee43842738e550e862ecc5748931000a131420d843681ef115c0259405000a252a068c125009e36d205fc4cb20ae172c31740b788e219641a140ab8c2201a415e92ef00de37ca04dc0ab017e034405b8a8b26a6026c57380f705862d1417f8e2a81ef026c7e2809b01ee2b9c05b8a8b17620c1405f8ba90e7e02ac5d1905305820cca07bc4570075026e05b8069146a0b04071809b168a02fc5d48069146a02ac5d180b715160bc465d87870ee244645c9878110361f0c9a980d101ee2ec409e8b7d0d6e204446d810b1ed641c40f78b1f16ea08e41bf82bd1e9a130a07bc0ab174602dc54582f1017e2ea465d8f87105a06f488d409b80d228d417880ab174602dc545815501a202fc5d48313022a0b0c5d8809b010e1cfc4be8457074e187c0239328816f034400b80f7176251d418a813d008a4a2c9ac86bb106e1aec087851b16ba081c957818f016e02744bf40f7817e2ea400b8069146a06fc57380d101562e8c359849f021e146c0c98b7d05f603dc0868b45270e046418892ff05862ebc4428e9b09a6021c96989091c59043605f8ba901562e8c24f86b3021a052c22b84771a8a4332086c2c9057a27ca07bc0ab17462cb40a38437220a2e6c1578b7522222d12078cf31061e069c38540d180d202fc5d48a35037e02ac5d184c91762127488d84cb105a2a2c7c38155271e038a05fc74b01562e8c545832728c22ec2055c4ad066602fc1f184b101562ec41998ba9137e270425a8fdf151604345be40ab8e9a1af482580ab01a206c40d784b3066602fc00b83e3057e0e3c2d69185079e0fc4049814708063e92055c31f01550346055831f09663cf41f8904506660ea4160874d0d7a2ea41d0849b0e062ebc1d3840f080223641ea40ab8d7a12cc09a8f9881372ea45458517176101e62e185f88063034403c90e88007000c1d68e2e800700c471480ab1a1203c4713809b06de0de41d78e231c5a358ca01839d075619a40018e251c560ef48bc87f5033e218412f8e308137026c20e80f11c4e026c2118da101ba02ac68480331c560ebc6b18dbd01ee0e743bb83ef1c49026e0788e270b2e026c71883ab1c561c2c36989c9026614c41ce8e25071611f429d8971174d04ce71883ab1c561b4c07880311c5210a42cb870b1c4e18040558d091c5a38cc27d8bb310be1aac3ef835503ce388c6e88557045e4172078c0f1081a3682078c0f1006238a40558d0901ea102c71884051c560ebc6b1813302b103c62058e23036e38b40188e29015634242068da103d238342028e2b06de165c7188e330e16223c36981e7176637ec6e893d701e106de0188e2901563424711836f033e10347188da1075e358c0ac83ab1c5505662cb849d0da605c43858197151d00c601883af1ac500c620c83ad1c5e0e7471283ab1c5602ac6848031011a36846de83ff02b2389c3bb80dd01ed05662bf8f2922b20ffc713413386f238b49ee940281a703441a3407d843a0a7403e404f821e1c841f0806f009e04cc06982468267057448a803d0f6d034e087812507c201bc02784cb0e4246dc7b884931c1210b2027c4cb009e34041528410809f0014027872115aa08c4226404f8996080c09983e100de242c002810f0e42013c06982a502ba06da027c3d3021e11fc6cf872102da005c2fb85df11964c1c1dd804f02ba12447ad839b0afa1424280851109aa09342908e1d0b4a212c0ac877d22c62f7c07b42038266115c002872107ba01941f08a11158a340418a83d315962fac55f41b78eea01aa09dc10f057104ce00b8133007a0402099c4cb11b90016099813b08ee0f8403780050bf636bc1a785f7170e04ec1dc8d0105661aac1e681b71c7226c43148e0682770014680834f0bf617dc1f0820302762e1c11883d307ad080e1db85fb000a0f84037890b1a020d3c00b85f704622e1c3ff84850d72080a002cd01078a101c1f0890b04ee00141db83fa880f0f8401f840687f7))))) (q (q (q (ReplayFast.packedGroup 6 0x2c06883d1071e38640418c1512c2367c08781ed0f45020e68380e900aa020c08f40d180160e7c1fc847901a205d475940d19a0e03a41ce83a10a420e8c06880551e9600fc08fcd9f12c23582068c39f1a0e002c1fc80e9073a0e8429083a3182a25846cf814122c1002e68380e9073a0e84290839f07460f4c005834d182a25846cf803f01d20e8c1e98d07270600e41ce83a10a42047c06882f102cd03462ef83410fae1e7c70e8e0d108e45942be83d91bc5002e07483390bee1484683803900aa4e747a5803f1b3e034410583db02e21154005838081a3341c0688231226900e601c8d60857717dc2ef847b2322384a125d3832435077611d8d068213087416d810881d303a4707413180aa10b207dc3cb03f903a6683847f0832341c05c8a6308fe03a45e6840d1c2e385415d8e1b1b9e38441b680fa806b3d340988665006a0b5c30c87f70496151a01acf4d0262199419f803503ba0b5498141db8e7615940ed871d0e3221ac33f41db8e76179442a885310da213c0ed441d89c2152c2a986ac880715941fdd1a124e61c7436b4329865245a21e1c45b0c962d4c0d48048876320c442b8771105e1fa40338567263e030c1be80ef0a5200e422482d0819f0fe41ce8f32803b033c02285f700390976092849283af09740eb434581720d121aac09d02010446392811085f3043c45f42ef8bee282a127c10f1fa502de16480b680c7018c4ed41ab8e6606aa045c08b26b1071e04587ec834717dc958419b84e20f0a078c08b01e1059e0088d00828f17dc9b2408b8116008209ac77907d504ae0cd833e81b70be406d41118e5e04aa05ac1b10839004e0878012815b02b4127409190b622f2010c1c708da0082011c1bd03760ae2010c02100120ec408a8023004202d48d581468047071c01085f7008a14cc20d8417239e059c1da802301220fe2024c1a30901008e088804880430114212802102ce11f2010c4250bee008c09a86ef0df21bf42dc85b1099217dc01083fb00362d746db805a8553128432740b58bee2d7415480b500b50aa62fb842916b9051e0228281001102467eb8147209e047a013d05d249e11041258f4c801307f42fb8009004e10941e880b50122059c1d085f7076207f42b89365008a0bbc05d85db087e130c116924f0882280468982a906aa1e8a013c42507a2059c1d685f703fa15c493680b50bee009c163c05b16b9009e0fe8441004e100ca1f402b864210ba013c425016a0eb41d083b103fa009c17794470985009e048842507a2059c1d685f707620ed40fe857108ae011421f895d004e277c01589cb04c605c453a820714ca39cc21a8a72812310941e8816707620ed402282c6801314cc048800887871bf41e1442f844a0a821e1c5f7078614cc0fe92b10f8a4c321c5c38b03f910960fe84bb071713c493341fd93c2071e022804b02cf0e2c1e5804502ce043c442801682cf17dc1fc838b03fa13042fb8c91079601141d893650b9a0c5c0e38fa306423f7c21783ad02ce109467c8a0b088e11c20e3c5f7008a1aaca1691f123b6071ca0e81b111662d720fec5f709820e2c1e583f907620eb41d081670642282c0fe93eb265113062fb83f905de0e2c37786f90b6216e421f85db00ae0fea25dc5f707f10e2e02283cb007505ce0b9838a896b158c98844b38e464df2251c49f0425125e042898287df0fbc5744491822a10da001c0031c410d56662854483b71c5c7db40c181820d540ed41ad835a088c2d4448d9bc208346af44858e02365a143c3f111ae2f3421540bf8b864c5a034c5ff050d005e00b8069017d04ee00b813a87b301a41ec41c980d2072223ec01719e10a56034829484ff01a413f43fd802e0ff2238c069002e1302066c06901990076034801c88c3005c5f04129802e04a2229c0691311040600b8100885f005c2a742c580d20b12127c069049d10b600b8496883f01a420f442980d213da1aec06906b909ce0348272804301a4010400d802e0032171c06905c50e0e0348382883b005c52a4411802e1c22203c0691499101603492e087f7005c2de406f80d201ba05ec06901790fbe03489bc87c701a448943e180d2478a1efc06913410f5e00b8836879b01a48da43c5802e27aa1dbc017138d0ea600b89a2874f005c3f3438b802e18c21bcc0170d810d5600b85ac869f01a4924406d802e01b21a3c0170ae50d0e00b851a82d3005c0b4411f802e047a199c06914450c9e0348a32863b01a4512430f80d22882174c06914510b060348a2c805b005c01642bf80d2284215cc06914310a760348a1c84fb01a4509427780d22852133c069143d097e0348a1684b701a4522424d80d2289a11ec069145d08be0348a36840f01a4503420380d2292a100c069141107ae0348a4883cf01a452341e380d228aa0ebc603111608f20dbccf503c636620bdc3090d950566803858d177104ce12d86a8825b4ccc0cf81d71a3103a6211847e80171f7400591c280ff005c3b0943b03b501860088fc50462018400880e900fe1134118806101d2004403f812d061a1baca3a87490bee0cdc16d82670c5a19041ef407f84620044a3a87491b260cdc030863906261bfc0089475021601fc0a0800500322b544a9407f80c218e42fb819f002251d43a482311b260c34189810b00fe16a456a8e170266021c20781130c46) (ReplayFast.packedGroup 6 0xb0402b8d0700bf019c5a1405780ca03a419c80570436015c23b805e80af08440888b4300ae115c2b18065004211b45ac851310e621c43e7885706f640fc9b6834b169e2c5c79980bb0bb6260c22e8ac504ae0a8a02bc2111c2e1f6c0438b43007e3d2c70b806501d20ce402b94151955017e70b814f00ca03a45a183731c36017c0a7421b96861d4c05b82ad083a086a156cb43058205040338d06852b0ccc81e82be850f35ec02e410d847611ea05ec0bd011e0432127c0f7064e2db458d8b54839f00f42d0809a82f339d416040d380ce0c9a01ec03324b62eb2019c03308ee00cc1f2809b09c605e4032803d1716221c0468b2101a6065605b87530592107412088dc81a70f940bc8065013600f45c58a8f011e2baa01ec03309c6008424e81cf0f4600f402381a8807b05e40ca803d049e034c0a5424f835e2ef20e7c195093a0d5446e4179832a05e424e803309c6423c7d2814f0f46072c1c790690932103c47741a9831e0eea0cac2c9006505e601982c907ca06fc04d8f9110621dc44168f87211e053c54780f502f22baa0c7c38f039500ce5d9818f0352115c4068f4107e22e9c0198a8f021e11420c7cbb316ee0ad45bb8bb307ca026c0df85650f5250541fd8b2108ae2034093824f00ca22443028b950bb602ec6bd8195079e235c0e783a3073e2e9c0058033027e2a3c4bd818e832b0f9404d81bf07f62034093845716ee1934271802122d6188c5e68113032a2e9c019827f151d065614383f10c3e109c24e8194849f049c1f2809b20122a3c0198ba711ae0d2c78b824f1f062e52127cd7b06b6049c8958925068d06a61f2809b176606fc20183e501362ecca0f8745037e0abc84e8565056e2c849bd8b490c3e2bac12781a9151e043c1888284849f12741f282c3052a043c1888197049e00ec04682cc852b0f940df84e301362a3c3d1808f022a021c5cf83c3069608f20d4c3e5011e00cc5d3809b0e8a1e9432784ab105e0bc46c282ff03521eec9ef8b490472204c5bb8d4317660ad490a403381361d141f289cd13921284a10882f105a20c44078f870ee22bac047864f02f22e2c2558d8505fe03d40328033014602945a4881316ee350c8828bb3024e20345cf843b07ce4142141c745284206fc84e427f8996129a002c005058d09ce00282e2819f0014067409b800a026a12dc0050529011e002804683db00140f6421b800a086a121c00504fd038e00280e2815b00140564241800a107a11ec005085108de0028272846300141f4422b800a0e0a105c0050d49080e002884881ff001407f41eb800a1a7204ac005012905d6002817483cb001465841dd800a207a0ecc0050a85072e00283f8833b001453a418b800a2cda0b9c005163105c60028b5082cf001412d411f800a08f2088c00516d1043600281ea81ef00145b840bd800a2ab2030c00516c501760028b5c809f2c34746820280273a043a682bd122100463a684c4800b17ec00880130e420184008804f0bee017400283371afa360a02ec0610022004c00c80bd066e08c40ec805d022a441205ec0610022004c0278115017a08c489a834d182a05c40f240bd80de4e0c1e980610022004c0b983dd096208c40b3831b226a02f42bb898311910186030801100261c84008801301ee04349c1806f102608c40b383d3089a02f4137845117b6260a086c0f70022012c20a843681ef03dc0888231021904460098813009e17dc07b8173002200141ee894b023e0eec1e981250f0a01bc9c18013022a04440b5839b23f2025c284898300b20d32088c5f7002649ac08a804f077600441ca8111076e29640b3411f802200140928013048601bc1ee8a6304820ab41a688c90e5a025c1ff8e88822317dc29c804f0bfa0eec1ca8487078904360088125181a313a07bc491002500e608f92e88037025c41a40138022004c0b38173009e17dc01c818b0eaa01841188a7f08964dac09281110456147c20c89a50036494407b810c8317004c0b3806f17e61d5411884e48073004c0b3875500c208c4025894514fe00fc22840138022059c0b983dd009e17dc2ef85fb031601949c18013000a067423d88c912963a1456a80e900720aec8b185a70afa1b3418b8937078106761ee817302ce00442fd818b000a0674009801900ca050402785f70bbe305423d81e5006e05c41a68413071a0fac13180e905762f548c38de2833b084456282bf157a033422f832b20da33bc46480a10cbe49344c1418b8bf600449994173802217ec11881730e9e062c1c3819d02ce07844f7838904f23f5a0cec74f0462062c030817f03c2131a0c5c33702e7062c2fd80050462078489a819d100611dc0278c150bee11ec2ef86ab06a205ca0cec5fb07ba001411881e1226a059c0098061068a0eac1ce872d069a025c92f84770339062e0c585fb0771062e225833682b7108c11b411f8daa37b2068c41b1a1d013e068938324360344009c013009d042e578815a81a3004419b85fd01a2042c1188d0102fe062c9b584c682331e8c033835c81a308c41e683af0bf60f4c19b939d0231020e1d1828280bf01940ee4029807e2512005cd07073e0e841d1839d2706002c159802905463ee45ae81090442461c10f90e304ae0c2c18682eb067e2ef40e581b900be13cc21487a30699002e68380e9073a0e84290839f0746)) (q (ReplayFast.packedGroup 6 0x20ac1bf87c3212a41d413381ef1e6635ec6df803520b9010e02f804d063e0bc4028804300c2170c03a81e309423a442ad8565042211dc4514075811e02a444f80490ab6115c45187fa80c309341548b4c8087017c028804d037a0c840108043011e093408085c304224c6418e404380c2093402e802106420144026805f0202084426281bd15ae010c1f140618d7a014402f8745009a06f419082f10042193c24e87030936187c1088061106242ac3b891191626010c5a5845b05150186028804d05e2017c32780210936084435e8321093a1c0c18681bd02da4df422f827326fa115c1088445063e012c0308b4b0087010c320800c80c30194302821080bf014402681bd02da0c841788021023e096c030817106be01d488c80f702e61db43b8830d1f0e20c40c5805f208e1af424e809500861c0a03ac11f014e05b412d81bd06be40dc07b876b061a036c0c54061809a05b412d811f00a20c8418f805d0bb601d4025806500c20d7c06180f70ee230cc41880958d7a01440de80210936412c0068211012a4a12030c31f00ea012c032804d02da096c08f8051037a0bc403081550942406a03ac04d02da096c178805108ae02d403091eb00e902d602e811f00a20e3c799809b06961fac03ac477042101360268075033a017405d80b501b3057c52b40b580ba01d408f8051063e0674a3a80f705e20c2c0c5804d00c2127c0ab80b508ae08cc41587c31036447483a905b047207bc1bf8d7b1b7e27dc79940b580a201d418f819d28ea03dc030849f023e0c2c0c586b50e7e0364026831f0096043c032815700ba0bc4275848305a20dfc22881ef1b7d01b6846872f0972057c834838f022e058c0364075863e01d405a820728ea0c9a05ac05105e20c7c06c807501be51d41858b3b007a02d422c845f16be02dc10840df863e0364178807514f20c34534805114f229ac05a845708b2117c0258a6f042208ec2d940b5876249ca03ac0d9009a0bc402886cd0b42442403a8213093a02d45388fdf062d02d602882f100ea084c06c85a10d9a013418f810f00ba02d41a1814b08ae49cc19e92ec816b02ec24e815f260e22640dc406d816a01b41e7407581b2014417885a10d9a0134103830b052a0ccc13386b5017601d483340d9809a0c7c02881bf023e081ca3a830b064e0a5419985a104ce02ec03a85151102215c98f831c80eb12740e4930700e32264671404d86420c7c178805100e2047c12682070e8a170ca3a830b064e0ccc8ef83190d6a216c4288853152a013441987c3109e12740e48649114e057c03a92730332447406f82391fda194418740758c3e192422b866b0d520842038c051037e01c403a819d14da170c06c849d096e314c53c40d980a206740df8321004203640808a79062e16840a485e6820318e426240d9833a170c0288211263229aa03ac051037e0c7c178947500ea03645aa82130b421274983808d16722cf206cc0d9011a0a42074c495081a0eea06cc075063e51d402881bf2232227c30b824f0ed61dcc2ad84570ff2216c826837f25123ec43d0821080eb057c18f947500a206fc0b880f70e7e045c148808d22321dc441884ed08ae0402038c051037e0c7c17880e900ea51d4038818b02e2018407b86b502ae02a439f911b093e442441584ab041a43da038c05100e22d542518b4c80e3170c06c885b00e2477c5b340d980a21d140df88330ee6200427684eb1f1e45a41b792ec80e302a42e180510e8a06fc3e4885b23be443c2f2897312ee2cec2cf859b0632055c35b90751ed601c410686070a7e093c19480d909fa19bc21c828f0ca501d602881bf01d20c7c0108317033a29b45388a690e8a170c0ab86b7063201d442d80710bca1e84324855b04221d440c14075815206743a281bf10661dcc03a84ed1f1e046c22b8a4e81d30bc4185830d033a29c453b8a7881bf13d4174405f84b6067465d806080a3037c0288b1727ba03a2028c0df00be2db45628051055e044416085c5014e223481e8fbf10a22cd45398f8b064a05747cb8725168d03a610880df158a044402f8b6d0b42014415782c113c637dc42881250f860c94393906d1fda088c10e8239037205440748b350d9e464c53988cd16c103a617d911c81bf2b14088805f16da168439e8051055e259c4b4802105e20c840748211024605b40bf8b3506321ad42b28df710a6043c42786dd01be189431094150b8216fc3c980f91b91048e0748ac50222017c5b685a10e7a01441608a7302f206ec466909b0c2e2d8458b8b4f24a202ec0dc812513c503a61788ac50222017c5b682c102722cd4185817901d2048a09cc477158a044402f8b6d207a2c5c165831705e20b040888ac500be2db40748123011a0652091c0c30b42085202fcac500a20abc160802128ea1d3453981790376048c17888cf02a6017c23b8639009622c43818065093a406a02fc123119e2b1417882c100a20abca3a8a73037605e4088821113c60ad409c805f018504e62b2874102a61dbc3b5876d0ee621b43e18f8710b6411c0bb88bd1bee03bc07a871d059e11440eb84570cf9048e0288057855e3f12028c05701d22d0c0888567002a34545628015168604442b3831f1c5a0b0401082c90272048c108808d0fa245ac11a86af018601443678773046e216c0b78b4e81d32d0c03382c080af) (ReplayFast.packedGroup 6 0x1a493685571e2e009c9ce4069839e2bac571825f013601cc00c4061875e0c24000831f00ba0c2c186813507c20c841f5842f1af6109430a8217079a086403093471c7a376c0968f451f86098c6f18dcf0fa638442c08795038201a40e84061836e367a00dc01b02ba01ec90d81af07be3ea2028c00101c6006404b8e2b06061594586401b8036014417c80510036012c14c826905d9014600d82a50095006e18f806100a208d497d804303fa01740368223232601d449a83b31a46006a03ac05100c206d41ef878e80e31f1c10f82e680a3018411a83e105860af4059800100a20c7c12289591a820d82028c2c3057a01440218cdb19860c7c0598061046a44ac97d83cd07c24f7c3e382e7058a47e41b1824080db087c02e40618766040a028c2c90ea605fc125804a809309941428000808751840108aa4806b0bc41799357000100961818e2c802f189c0ed4001a4b60002008c4c91152429c3208410801b3ec40cf88b08003009400082c908ee003409d8018801b009415f805100024f74178804708ee02dc1648753006a00347d388310ee206fc3a2805d00960ff403280c71f1e02840d28abf02660a3432a807f01ea18f41534001804a0afc01a8051004208440008ac3157a158c22f937b0c3e00440128049003208440218051057e00d455e856308be4dec293800d1f4e20c442b80bf157e000456188f311ee2b2c31086d509623f7c1c78017062e3b12024c049004a084401a8051057e00347d3883110ae2af405f8abf0176000406c8ac28093009402882bf006a00347d381bf0e8a4274559400180a2009415f8035000200640248283156501261088001004a006402882bf006a00347d3883110ae20ac40d85650f4203bc55f84bf06fe3ccc1a587eb1579010e0288025057e00d40068d8c802f166403687450f221d8c00b90f10956028c8ba40179f4e20c442b87a122ad00061088051004a0afc01a800d1f4e20c442b882d109e20ac40d87c300e22b2c35986db00020bc41858faf157618848389075157a4c5c9b685c106590006012807115961acc087821100a20afc01a800d1f4e20cc0df87450086021c1928ac10b5e1c9c32580011566018456a83f5086e1f44957400d804a003400b8049125a01c6a3a8043857a010a024c017001a009415f803500a222941488165011a16bc02480a100e1005e006816d004a01d49ee8477125a494400b400d804a014400c8e7309422b0c012800d00421d340808211098a187c15f803500a201dc9bd400d804a00843a684c50c82040422b85af001a226a03bc565006901d600e8315003101b62ae85c11d21018601a802500a2100c15f40578c9a0ad42b2868480870094066403581c6009602e803500a2047c012804302e202a49ee82110656026a021c025030219a401a811f004a0144010809b03ca505422f80670fd638b41ea834b011a096c10782091e66033c1208e8307223eea01ac05700a2018422b8025006a007410881bf0aca010a030c057004a00d400e821100a200840308d2107aa01940df856500960abc1fd4061804a00d400e802112ca072c09384c911520d64030405780ae0c72030c64102d23e6202bc025006a0074108805100c201b410381bd00ae256a036c06d004a00d400e82110ac6008404584cf0342043c0cf819713b62f643a6812e80c301440128035003a084422f8563037e010e02b83fa806b01b40308051004a0c9c01a8231021e01d403b832700864df203ac327011a083c10681971ffe127425c8b3b1f4e26ec5b3406d80da12740128051004201d400e870b214e187c0cf809503ca0c7430f821100a200849bd84570fb63eb420583f1081e3b9c5a08dc907da1284a124095803a08442b1845f0bc2215443680570d0501d60308051064e00f403a82110ac6117c69e4075804a4f72036c06100a20094036906300ea00742b3803c80eb014403681e520c501b6030802500a20c9c00e8211063a117c25a406180a20b74366802500c2081c18e806d00ea01de22f818080eb16849888563030101b624e88a10391018601a84cb006a009485c806103960ef42d08051037e008404683af074601b459c92ec80db16843a281bf18a6418c77b84ab17163b942df80a30fde334a030c1cb006a0094010838f009a017e04c806c809b12e40af80e9032d00d60e58051006a29e402f804d093a00947ef8a6905f629ac2b38b731c59013653c85a10099017e01a8a790b42014407e804d80ee418a01ac051011e41ec01a8b6709422e2c0698032806b014483d808f037e00cc01a9273008720c43b880d3018500d622f8459042214345af402580a20bc4026816d00be0b740128327062e193c24e84a116ce3f7c2f38b5506fe0cea012c05100be01340de83210042010c01a8061071e040426284b700ea4614108861f24e620bc436831d004a0fc4174407580420e3c08084b7230a0fc41f14061806a014402682f100be193c010849b04221af4190849d0e06187c030845703ca4dea030c035009a0bc4021831f009601945b7815107ee03d4442403580860c34028805f0e8a01340de831f05e2008401a808f0c9e12845998153210e2c5405d80610eda1dc47c3883102ee4df407a845702c2084422d8b57110a202a030c08f0186019c5a0403586420c7c178833303c6054c35b9421112e))) (q (q (ReplayFast.packedGroup 6 0xb0c0164009801200d400e831f062618e40038e811ad218e403781ed03c2091c0344035800e00140e780350592043201ac1cf003d00b61808000803f001c00292e9002a4d1a004c01f00121274016803512621af40038005282a224c7cc4035805a007c004849d000e00140788b7f006a505418a932a806335ec0e5402d803e002424e802d005f001402e8315038e42d403186bb052d00b6a0a801f00121274003800507de24c435e81c324363e6418f8c14803f001c00281cf282a11ec161831f048600f40e78bab045e06fc0038001060244240e58ba500be063c02640099756001ca0a801f00120c7c0a683b31cb1007e117809b000a51d41f78ddb171500262ad8bab000e001418f800925d24cac41a820f07661e22004c22f013601940f68b8b011a26dc1154007804240ac0109461028e3fa4022800501f64cca002c007071607640028009003e001c81594151b050026004861f003e001c00280550952017408487571f36088c4a2806f007e010c034830908c61d9a004c01f000e51840028009005a00bc0e78d72805f00140ec802d11c2067c003803114c600bc1b84031800a007c0ec802d11c2067c00383f3128a0e9401f893320b900b600f8009005a067c00f800501f607d2016c01f001200146ba401f800a0abc022805d043a00c2004c007000a007c00481d9047e2382004c00728c2051c00f80090b9a03ec8158f9b06220f4413c939d075a39844ae822a803f00b4020800500a2007c0fe88e080a300b400380510a92067c0168041000e138c002810700b2066c0188b8726964ce433d837308cd01667cd800680a3014402c4041800e01047cd40598c22001ca30841308e611a402c8533028e13c40d182ef1332199a02cc00500b20eea028c005082e01241d688e100830b4c113402f87a24e72016c00728c200b41288009005a01ac00282db00e6135c12a8030805b01a403580010622001c8158c5d033e00141e88365005a03ec1d2822b170d00b6025801f88ea001e038831f03b200840028059000e007c6c1804b095e49f200fc00700b20014010807106420174111802d01d6014453184511eaa0eec00f85a2805b298c93e4007800e088c02e4007805a00140ec802100a2135c038831f000e09446cb80dd2706360c0cf84af11c224649a5402d800a0764010805100e2001c1888d97005a00bc4a28406805b00140ec802100a2135c003825101ba45bc02e8225000a0764010805109ae001c038830906420c7c03a81d303aa010403488e1196a06ac34a8f45005a0cfc18d934b06920de2020c00503b2008402884d700e20c7c0038059033e09c45c38d83123a4d2c29b8041025101d602c8a010395001e03a800100a20764010800500b200c426b8263000e238203ac071063e000402881d90042001401884d704aa098c47080ed00e712340fb40518042001402c818d03b201cc0108051044a0172039c07104de09e413a87c080e307640108005179d001e20b8560800b017403883b3000e0c841da801b044e0c7c0398059044a10040028075030a51d404c809d1bea321c1ab407580360c5c375862d0b2a0f5a002c07308ea001402c8074800b01c400d8227000e073400240759e66072a039c0710d5e1ff2038c07100ea0944003819f075e01f4022805d04460c8c112887700e603cc0368be50166061c553852110ca1f74321803d039e38bc18280f880eb001c02c8075140201fc03b83cd03be336ca3081ca80ff40ac0e540778e96072a03ac2bd00e101ce13688f480e3006c8f380070d5e067c7cd8021118d01ae13d806b000101b65f28aa706ee2f6492a400780ba0764013801b044a088c003831f064201a40d5833f196a10bc47c829f0d2a061445b806d080a123c18d406d941a0d3a034c28107d60002003c0490646001a02cc3a107460162003c0070216000202cc92f00620abc02c8335009607a4530806188ee505202cc05d044612a4497805909ae0e7411d934b170e1484030941912a20da41ce934b073e253c5e7832108da496c23b818f01fe082c0d984a109090186497803100b208ec5c3839d073e4d2c083805d04462f3c19084a9267245841cb867b08ca10c449589510866365c11e81b280b304c41d0892f074601645ce803080b324bc1d083a300620abc5e7823b033e1534a09804b00ba01642808503282a0c8411280e1205616ac021818f1a9605ea028c027179e0c7c19080310002010c07281f0808700c41578bcf00020a840f84031979e0bc41e3402b9e660172013c10f026e0f7a00dc01b01aa017401383b30325009e0138b730086006c1e680310056018404183b3076a0f440348097106a417478b846b1026014472c406980d203249748835039e080c08c888280d32f9408c945880c3006c01583cd273a48240138fc300620f849998323139e018411681b106c201c2030c06d05ca110a015c01b0062009c02183af011a00ac0348061039e00f404d807308a60c141808a8300020efc31d8a8880e7072c7cd80451c5d01a6046804301c600640348aeb04be2b7c0dd85c321e202a457280c520561dcc0488ae880d3006c1d780270062018603086a324d901867cd81ca8057176c05d845c804f0c24186800900360c2c018806106d6187c18f800107c20bc41d7808d2666076402e8321005608940fb86c910ee) (ReplayFast.packedGroup 6 0x115c0008fef00de4e0c03285690042000c190921b01c6017400c8023004e0ae43028aed0176176c4c1831b172e063c14d8bcd0911009e00c802301c60194883834b047a09045808e5880370ad4157801b05e2038c02e801904fa2b44566853d11fa009c10b83d523421f2c35a900f0b3a1884183401b80360122018c0030612204c01d804908ae187c013c0e304fa4dec56840078022009c087850700ba15a4a0a8007006210dc67f8d0703960c7c16180bb1c5a000473682591a4900c608785070ad201bc02080011c360c7c15e8050800f000c08794150022009c00382af056e0ad40008ad126ba0c4449e81250e4e0aac35792ae800f000c071810f0ad2117c01882af056e0ad400083110076010c13e83d526f6023430f8e5d000d010e188803b26ba1c9c087893d20da397435780d08063043c28380030ad200c4020c2c31c3500c6071895b037e09dc00088df04fa0af470d4027821e141c00180e300ca10dc0338277057209f446f800106864412008c05d004e115c01094150006038c0ba92a3160a0a74093874500ce12f43438aef01760d6440580310032004418f857702960104000925101ea2c340298afe8023000c0ba9415007638b419182c3002200041818b0c8063043c564831f0586163c0578000804f017400180e30006010c2b38003160a0a743a2931d24e600c403389170e3220bc4158831069612cc57787e910361dc442b8f33047a028c1be8027263e0dfc57f8529097e0e02021cb05037e0a7201ac02100a900c60339106805f0d2c120402780ce030a00fc021096206a200dd36700d500261918288800f0b0c45c400380ba00d40018669000e50542b48009063e006c00f802f029a0ebc036401f800600d42b48009003619a4a0a8385006a000c33494150ad2002418f83af0099006e18f80030cd250540038145058604fc037814d08a2000400d80508013496c0044015a82a386a004c005006200240018669282a007c0134009802a012c1528003006a15a40038669282a386c729867708be0014021800917f5010e0018669008500260028009182a0adc15a838d011e000413c8311115a29ea00ac0030cd250547cd8015005e00ea01ac0030cd2013c0e794610086026c0018565009e073ca3081cb0bb600146bd874d0cd25054003831f1c5a00d400082ff05e6132433090a7029a04bc53e404f800619a4a0a809b0aca001c72f4035800e00d2017c01f005e0abc013404d800e0532017c01f043e001401782bd038a4c6c49f402f803e088410f80030cd200bc47f83230586050c17b832f0002091405788770256105c9368565013500be10f80070546035400d806b099a0122013c0052665007e0a0821f130606bc00f8145000a01ac16f82ab0e4e0c9200fc04d028a087c0018669003e009c102810f130606240178321062200040c8914707d5009e185801f809a438c110821f00de0c844c1829b05b205ac256823c8013079c2d08166800701640278027003e0c7c00187530012001c02d934b00be018c03488e52672122c1ba93db066901a6031805b00b2013c013800320560024003823b052609240e540638012013c013805900b6017c003934b003e0c7c00187530d4e0fcc5c3943b0f4d017e003819f07e60e5c0a0933880b70164027801f063e000c3a9800900b6067c20d800d0d5a012c4d886590125016e001801f063e016c3558753000e1a9c32a865700b214e47ee804f004e269202dc059009e009c00f80030ea6001c11d805b0d1e2a1c0448aaa80b71ff400f4059809e007c18f800302b602e4362404f8006011c0274055894e072a027c055009e067c00f80030ea60024003805d27060a9405b8059150e016c1d240598d1650ec4d84055809e000c31c801f063e1d4c815800500ba012c3458015150e07e41108085011207ec3e2887708021b2c2098494809f016400f8309009e0c7c002806300aa3a141cc80032056072c002823680ab007c18f806900b20c240278055036a017a02ac003009e007c18f805903e610ac34780690ea640ac00282e100a9018e00f831f00d2000c02c8309009e00140d781b10662017e0ee8d6c80b3000c00f8753063e00041f58191000a40ac02ac2870395013e00f831f00061d4c81580070f62264c12986a71246195432b853900d20ea40738949039603041c880bb0b2a09ac0c8404d8102125a00fd3dd00050056002803080070024003804d002a0c7c027801f028a0b0c11a8ced000205341b981eb05fe000a00fc04f009a0c8c18f8015000e001400f932b1a46083c3c4801b200e2dac2c881fe80a3091c057404f821e141c02682c300020af40278323063e0054003800526562534691830105e605641d981a11719013e026831f002a00240028145058601bc02e874b057a043c0008507048e31540e580af1b160dcc5e68c82809b001c002805d009a013c0878507187a072c6c58bcd22d609fa027c74b009b5054002804f28c20132027c05d282a0014021804da66650540038005270611ec90d8c15017a16840274043a82a001c002874d1fde3f14186933303da0a949c1806f0b5206b4871825d039608844dc880b1b160a6c4424041810e07b4414403f800200d63218d4a805b0d9c0004009801200b48159461039e001c002941508f500b60049461007a073c18f80071c5e)) (q (ReplayFast.packedGroup 5 0x2003c003000e00b4815801128c200f456c83190d6a49648158ae901c611bc1e88ae100f22b7a003c003000e006c0308007800e008c0ba80271ca5001e0038021007d001e23b800704be002423b8007001e115c071937d105e21b40718ae900ae2b3c0148436801f115c071802100ca0504019817515d2097c48189071cbe46846d784bd283e4dec1ea846d096616742cc871d0b8200dc417862115c2028c052880f001d002623b800715c9001605b87530126011c06b89b080030064001800104a2001418f801d00290016002813f000605140008251063e0b240048031002500261648008800b001400cc2c90021002601e831f0002000c00c81750049001618f8001000a002400ec003003a043c0098175034e02ba004c005063e0004128803d0012005615e82c902fa1c12004c1cf060238ba002c00909920012009c2510242004c12240058012000c16482bd0002094400f8005063e04f43859141005d002616482bd0002094400f800524b60c7c01e8035082609140048014803f496c00f803909920c7c7cc813d0e16276c35e8423039604141d384db02d601ec02a80ac8073007c16482bd24b60c7c00082af007a00e401a84090842113c00a40358136094401a8b81060633ec0f587a31cb1007e164925b063e0004157912b20de00e426482af00020c7c164803900060c8c12889db02ea007a01cc003007a00e40ba8e2c807309442b783030c4e08045448e6b150900d67168e2b019612940f540098452088c112800880030b0c0004031815600be0ba80ae80473d3c000401f813e0002007c79106a6003c08e843c803708ec025401580724caa002c0d50282050c08780010832105420d8475020a044c00f8035004226940e583930792263c00a816b000a02c404b947105aa098200ac10508c1004692d8007803600442b49415000e005470d8e2d028a0b0c09f8001015e02ac6e94015803600442b4831f0029001e00d8007002215a4a0a8003005e0c7c011402f8036001c0088003005e00640de895b01c500be00380030032000c0088569005e0004a0a8e2d06062c1ca0a8e2d00020bd40108003154a2b6a017c01b000e00442b4941500060b0c011cd2f00ce038c00c802312b60ae200dc011056e000408a8011056e00047f7801b086e004415a80070ad25054001805d003209f4568853d00ce1fac252802f1aa100a608a80008037004400d814100520abca0a8003056e4d44013c5770001006e0378065055e001c008856900060adc15a80011fde00c401384510aee006a013d415002215a400382af056a0adc00080311fde000c22b803b1c5a017401382fc8077) (q (ReplayFast.packedGroup 2 0x24000800522c212747cd82f120565184071800700222bac57482b7002d001623a8001800a00840038011282a05d45748001001500169ee8005063e001c008941502ea2ba4005c2b71c35001618f8321000e078405b8477001a10740258065000a2b3c15881cb0476002c0154007800e0026022831f16e6) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31015 : (runProg 6 (evenMask 217) (s31015,get4 s31015 0) p31015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h76 h82 h84 h86 h88 h96 h100 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31015 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1071 u86 86),Z4728,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2165 106),Z6023,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u49 Z2920 49),(R (R Z7221 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1338 u82 82),Z5137,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2318,Z6275,Z2318,Z2318⟩,⟨Z3094,Z7441,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z486 76),(R Z4268 u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1518,(R Z5411 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2526 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3223,Z7846,Z3223,Z3223⟩⟩,⟨⟨Z702,Z4450,Z702,Z702⟩,⟨Z1885,(R Z5671 u100 100),Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6943,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1159 88),Z4813,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2181 106),Z6084,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2966,(R (R Z7238 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨Z300,Z3994,Z300,Z300⟩,⟨Z1382,Z5183,Z1382,Z1382⟩,⟨Z2352,Z6551,Z2352,Z2352⟩,⟨Z3115,Z7643,Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4304 u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5472 u100 100),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2542 49),Z6782,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3245 63)⟩,⟨⟨(R u15 Z730 15),Z4498,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5779 u100 100),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2768,(R (R Z7042 u18 18) u82 82),Z2768,Z2768⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1262,Z4894,Z1262,Z1262⟩,⟨Z2223,Z6148,Z2223,Z2223⟩,⟨(R u106 Z3008 106),(R (R Z7260 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z374 u24 24),Z4048,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u76 Z1430 76),(R Z5334 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u106 Z2387 106),Z6623,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3162 127),Z7701,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4350,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1736 u42 42),(R Z5546 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2597 49),Z6846,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4579 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),Z5834,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2811 63),Z7134,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1301,(R Z5086 u86 86),Z1301,Z1301⟩,⟨(R Z2263 u42 42),(R (R Z6204 u18 18) u82 82),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3061 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4172,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R (R Z5376 u86 86) u100 100),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6715,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3201,Z7760,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),Z4392,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),Z5577,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2660 20),(R (R Z6905 u18 18) u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3325⟩,⟨⟨Z969,Z4686,Z969,Z969⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5871,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7189 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3701,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1084,(R Z4758 u100 100),Z1084,Z1084⟩,⟨(R u106 Z2169 106),Z6032,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2932 49),(R (R Z7225 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R Z5153 u100 100),Z1343,Z1343⟩,⟨Z2331,Z6428,Z2331,Z2331⟩,⟨Z3099,Z7486,Z3099,Z3099⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4276 u86 86) u100 100),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u96 Z1527 96),(R Z5415 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2530 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3227⟩,⟨⟨Z707,Z4460,Z707,Z707⟩,⟨(R Z1894 u38 38),Z5701,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),Z6992,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1171,Z4820,Z1171,Z1171⟩,⟨(R u106 Z2185 106),Z6100,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2986 u42 42),(R (R Z7243 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z4002,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1390 u95 95),Z5188,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6571,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3120,Z7655,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z550 79),(R Z4312 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5515,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6819,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z735 15),Z4506,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1960 102),(R Z5783 u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2778 u38 38),(R (R Z7047 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3536⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3814,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1283,Z4901,Z1283,Z1283⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,⟨Z3018,(R (R Z7267 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4128 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5338 u86 86),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6660,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3166 127),Z7723,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4358,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u106 Z1758 106),(R Z5550 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2622 113),Z6853,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4585 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),Z5857,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2826 63),Z7170,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3595⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3858,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1311,Z5103,Z1311,Z1311⟩,⟨(R u106 Z2269 106),(R (R Z6216 u18 18) u82 82),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3071,Z7320,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),Z4180,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1495 u95 95),(R (R Z5380 u86 86) u100 100),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2477,Z6721,Z2477,Z2477⟩,⟨Z3209,Z7767,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),Z4407,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,Z5581,Z1821,Z1821⟩,⟨(R u20 Z2667 20),(R (R Z6909 u18 18) u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3380⟩,⟨⟨(R u20 Z990 20),Z4696,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2104 u42 42),(R (R Z5963 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2886,(R (R Z7193 u18 18) u82 82),Z2886,Z2886⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4785 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u106 Z2173 106),Z6051,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2947 113),(R (R Z7229 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3885,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1364,Z5167,Z1364,Z1364⟩,⟨Z2341,Z6464,Z2341,Z2341⟩,⟨Z3106,Z7591,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z499 76),(R Z4292 u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u96 Z1538 96),(R Z5421 u100 100),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2534 113),(R (R Z6759 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z719 u80 80),(R Z4474 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u102 Z1900 102),(R Z5763 u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),Z7006,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4824,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2189,Z6119,Z2189,Z2189⟩,⟨(R u106 Z2994 106),(R (R Z7247 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4020,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 Z1396 20),Z5192,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6584,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3124,Z7679,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),Z4320,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5522 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6827,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z748 79),(R Z4558 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5787 u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2787 102),(R (R Z7051 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1288,(R Z5075 u86 86),Z1288,Z1288⟩,⟨Z2238,(R (R Z6187 u18 18) u82 82),Z2238,Z2238⟩,⟨(R u63 Z3037 63),(R (R Z7283 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4136,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1471,(R Z5348 u86 86),Z1471,Z1471⟩,⟨Z2401,Z6683,Z2401,Z2401⟩,⟨Z3189,Z7729,Z3189,Z3189⟩⟩,⟨⟨Z618,Z4366,Z618,Z618⟩,⟨Z1787,Z5563,Z1787,Z1787⟩,⟨(R u113 Z2633 113),Z6878,(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z943,Z4632,Z943,Z943⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5862,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z7177 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3620⟩⟩,⟨⟨⟨Z194,Z3862,Z194,Z194⟩,⟨Z1321,Z5110,Z1321,Z1321⟩,⟨(R u76 Z2278 76),(R (R Z6224 u18 18) u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3084,Z7340,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z452 65),(R Z4254 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R Z5396 u86 86),Z1500,Z1500⟩,⟨(R u104 Z2497 104),Z6728,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3213,Z7794,Z3213,Z3213⟩⟩,⟨⟨Z689,Z4416,Z689,Z689⟩,⟨Z1828,Z5585,Z1828,Z1828⟩,⟨(R Z2694 u100 100),(R (R Z6914 u18 18) u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3395⟩,⟨⟨Z1025,Z4708,Z1025,Z1025⟩,⟨(R u106 Z2110 106),Z5991,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u104 Z2897 104),(R (R Z7198 u18 18) u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1153 u24 24),(R Z4795 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2177 106),Z6063,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2956 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3980,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1371,Z5178,Z1371,Z1371⟩,⟨Z2345,Z6480,Z2345,Z2345⟩,⟨Z3111,Z7638,Z3111,Z3111⟩⟩,⟨⟨(R u106 Z504 106),(R Z4300 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5428,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z726 15),Z4490,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1912,(R Z5775 u100 100),Z1912,Z1912⟩,⟨Z2755,(R (R Z7037 u18 18) u82 82),Z2755,Z2755⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,(R Z4867 u100 100),Z1235,Z1235⟩,⟨Z2197,Z6131,Z2197,Z2197⟩,⟨(R u106 Z3003 106),(R (R Z7254 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4036,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 Z1421 96),(R Z5327 u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u102 Z2383 102),Z6611,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3151 127),Z7688,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4332 u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1712,Z5530,Z1712,Z1712⟩,⟨(R Z2593 u82 82),Z6835,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3264⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4572 u100 100),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u102 Z1970 102),Z5826,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2796 102),Z7115,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1294,(R Z5082 u86 86),Z1294,Z1294⟩,⟨Z2247,(R (R Z6196 u18 18) u82 82),Z2247,Z2247⟩,⟨(R u127 Z3050 127),(R (R Z7287 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,⟨Z1481,(R (R Z5353 u86 86) u100 100),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6703,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3197,Z7737,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),Z4374,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z5573,Z1808,Z1808⟩,⟨Z2645,Z6896,Z2645,Z2645⟩,Z3317⟩,⟨⟨(R Z964 u84 84),Z4648,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2065 104),Z5867,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2850 127),(R (R Z7184 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,Z5114,Z1333,Z1333⟩,⟨(R u76 Z2287 76),(R (R Z6232 u18 18) u82 82),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3088,Z7395,Z3088,Z3088⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4260 u86 86),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1508,(R Z5407 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2511 49),Z6738,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3218,Z7834,Z3218,Z3218⟩⟩,⟨⟨Z693,Z4420,Z693,Z693⟩,⟨Z1838,Z5628,Z1838,Z1838⟩,⟨(R (R Z2698 u84 84) u100 100),Z6920,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3415⟩,⟨⟨Z1063,Z4718,Z1063,Z1063⟩,⟨Z2121,Z6000,Z2121,Z2121⟩,⟨(R u88 Z2903 88),(R (R Z7215 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1072 u86 86),Z4732,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2166 106),Z6024,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u49 Z2921 49),(R (R Z7222 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1339 u82 82),(R Z5149 u100 100),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2319,Z6276,Z2319,Z2319⟩,⟨Z3095,Z7451,Z3095,Z3095⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4273 u86 86) u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1519,(R Z5412 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2527 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,Z7847,Z3224,Z3224⟩⟩,⟨⟨Z703,Z4452,Z703,Z703⟩,⟨Z1887,Z5683,Z1887,Z1887⟩,⟨(R u49 Z2719 49),Z6973,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),Z4814,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2182 106),Z6087,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2969,(R (R Z7239 u18 18) u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z302 15),Z3996,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1387,Z5184,Z1387,Z1387⟩,⟨Z2358,Z6552,Z2358,Z2358⟩,⟨Z3117,Z7647,Z3117,Z3117⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4306 u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5495,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2543 49),Z6791,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z731 15),Z4500,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5780 u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2774 u38 38),(R (R Z7043 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1265,Z4897,Z1265,Z1265⟩,⟨Z2224,Z6155,Z2224,Z2224⟩,⟨(R u106 Z3010 106),(R (R Z7262 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4125 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5335 u86 86),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u102 Z2388 102),Z6628,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3163 127),Z7702,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4352,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5547 u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),Z6847,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4580 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),Z5853,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2814 63),Z7142,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3589⟩⟩,⟨⟨⟨Z139,Z3848,Z139,Z139⟩,⟨Z1304,(R Z5087 u86 86),Z1304,Z1304⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6211 u18 18) u82 82),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3062 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4174,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1492,(R (R Z5377 u86 86) u100 100),Z1492,Z1492⟩,⟨Z2454,Z6716,Z2454,Z2454⟩,⟨Z3202,Z7763,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z657 79),Z4400,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),Z5578,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2664,(R (R Z6906 u18 18) u82 82),Z2664,Z2664⟩,Z3326⟩,⟨⟨(R u20 Z978 20),Z4688,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5934,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7190 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1085,Z4763,Z1085,Z1085⟩,⟨(R u106 Z2170 106),(R (R Z6035 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2940 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨Z1355,(R Z5154 u100 100),Z1355,Z1355⟩,⟨Z2338,Z6448,Z2338,Z2338⟩,⟨Z3100,Z7567,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z496 76),(R Z4282 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u96 Z1529 96),(R Z5416 u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2531 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3228⟩,⟨⟨Z714,Z4464,Z714,Z714⟩,⟨(R Z1896 u38 38),Z5704,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z6996,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1174,Z4821,Z1174,Z1174⟩,⟨(R u106 Z2186 106),(R (R Z6103 u18 18) u82 82),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2989 u42 42),(R (R Z7244 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4004,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1392 u95 95),Z5189,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6572,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3121,Z7656,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z551 79),Z4314,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5517,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6820,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z739 15),Z4508,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5784 u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2779 u38 38),(R (R Z7048 u18 18) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1285,Z4903,Z1285,Z1285⟩,⟨Z2235,(R (R Z6172 u18 18) u82 82),Z2235,Z2235⟩,⟨(R u63 Z3024 63),(R (R Z7278 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4130,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1447,(R Z5339 u86 86),Z1447,Z1447⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6667,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3175,Z7724,Z3175,Z3175⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4360,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1765,Z5560,Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6854,(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4586 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),Z5858,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2834 127),(R (R Z7173 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3859,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1317,(R Z5105 u100 100),Z1317,Z1317⟩,⟨(R u106 Z2271 106),(R (R Z6219 u18 18) u82 82),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3074,Z7321,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1496 u95 95),(R (R Z5381 u86 86) u100 100),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2478 u40 40),Z6722,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3210,Z7787,Z3210,Z3210⟩⟩,⟨⟨Z669,Z4408,Z669,Z669⟩,⟨Z1822,Z5582,Z1822,Z1822⟩,⟨Z2668,(R (R Z6911 u18 18) u82 82),Z2668,Z2668⟩,Z3392⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z4700,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z5964 u18 18) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u88 Z2889 88),(R (R Z7194 u18 18) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4786 u86 86),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u106 Z2174 106),Z6052,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2952 113),(R (R Z7230 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3886,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1366,Z5168,Z1366,Z1366⟩,⟨Z2342,Z6471,Z2342,Z2342⟩,⟨Z3107,Z7604,Z3107,Z3107⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z4294 u86 86),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u96 Z1539 96),Z5423,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2535 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z720 u80 80),(R Z4476 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u102 Z1901 102),(R Z5765 u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),Z7027,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1218 88),Z4825,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2191,Z6120,Z2191,Z2191⟩,⟨(R u106 Z2997 106),(R (R Z7248 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4028,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1398,(R Z5313 u86 86),Z1398,Z1398⟩,⟨(R u106 Z2380 106),Z6595,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3127 63),Z7682,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4322,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5527,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z6829,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z750 79),(R Z4560 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5788 u100 100),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2790,(R (R Z7052 u18 18) u82 82),Z2790,Z2790⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1289,(R Z5076 u86 86),Z1289,Z1289⟩,⟨Z2240,(R (R Z6188 u18 18) u82 82),Z2240,Z2240⟩,⟨Z3042,(R (R Z7284 u18 18) u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u104 Z392 104),Z4138,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1478,(R Z5349 u86 86),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6684,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3194,Z7730,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),Z4368,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨(R u113 Z2634 113),Z6881,(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z960,Z4636,Z960,Z960⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5863,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2846 127),(R (R Z7178 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1324,Z5111,Z1324,Z1324⟩,⟨(R u106 Z2280 106),(R (R Z6227 u18 18) u82 82),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3085,Z7350,Z3085,Z3085⟩⟩,⟨⟨Z455,(R Z4257 u86 86),Z455,Z455⟩,⟨Z1505,(R Z5404 u86 86),Z1505,Z1505⟩,⟨(R Z2503 u80 80),Z6729,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3214,Z7795,Z3214,Z3214⟩⟩,⟨⟨Z690,Z4417,Z690,Z690⟩,⟨Z1832,Z5586,Z1832,Z1832⟩,⟨(R Z2695 u84 84),(R (R Z6915 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3397⟩,⟨⟨Z1046,Z4712,Z1046,Z1046⟩,⟨(R u106 Z2112 106),Z5992,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u88 Z2898 88),(R (R Z7199 u18 18) u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1154 u24 24),(R Z4796 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2178 106),Z6071,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2958 113),(R (R Z7235 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z288 102),(R Z3986 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1375,Z5179,Z1375,Z1375⟩,⟨Z2347,Z6487,Z2347,Z2347⟩,⟨Z3112,Z7639,Z3112,Z3112⟩⟩,⟨⟨Z512,(R Z4301 u86 86),Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5429,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z6768,(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z727 15),Z4492,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z5776 u100 100),Z1923,Z1923⟩,⟨Z2757,(R (R Z7038 u18 18) u82 82),Z2757,Z2757⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1236,Z4879,Z1236,Z1236⟩,⟨Z2212,Z6135,Z2212,Z2212⟩,⟨Z3004,(R (R Z7255 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z346 79),Z4040,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1423 76),(R Z5328 u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2384,Z6612,Z2384,Z2384⟩,⟨(R u127 Z3152 127),Z7692,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4340,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5531,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2594,Z6836,Z2594,Z2594⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z760 15),(R Z4574 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1975 102),Z5828,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2801 u86 86),Z7123,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1295,(R Z5083 u86 86),Z1295,Z1295⟩,⟨Z2248,(R (R Z6199 u18 18) u82 82),Z2248,Z2248⟩,⟨(R u127 Z3051 127),(R (R Z7288 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4152 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1482,(R Z5359 u86 86),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6712,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3198,Z7739,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),Z4376,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,Z5574,Z1809,Z1809⟩,⟨Z2647,(R (R Z6901 u18 18) u82 82),Z2647,Z2647⟩,Z3318⟩,⟨⟨(R Z965 u84 84),Z4676,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2066 104),Z5868,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2852 127),(R (R Z7185 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1335 u82 82),Z5123,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,⟨Z3091,Z7434,Z3091,Z3091⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4262 u86 86),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1509,(R Z5408 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2518 49),Z6739,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3220,Z7843,Z3220,Z3220⟩⟩,⟨⟨Z694,Z4422,Z694,Z694⟩,⟨(R Z1843 u40 40),Z5641,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6929,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3417⟩,⟨⟨Z1065,Z4720,Z1065,Z1065⟩,⟨Z2135,Z6008,Z2135,Z2135⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7216 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1074 u86 86),(R Z4752 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2167 106),Z6028,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2926 49),(R (R Z7223 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1340 u82 82),(R Z5151 u100 100),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2327,Z6287,Z2327,Z2327⟩,⟨Z3096,Z7459,Z3096,Z3096⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R (R Z4274 u86 86) u100 100),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1520,(R Z5413 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2528 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3225⟩,⟨⟨Z705,Z4456,Z705,Z705⟩,⟨(R Z1892 u38 38),Z5694,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2727 113),Z6979,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),(R Z4816 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2183 106),Z6091,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2976,(R (R Z7240 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z305 15),Z3998,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1388 u95 95),Z5185,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2364,Z6555,Z2364,Z2364⟩,⟨Z3118,Z7649,Z3118,Z3118⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4308 u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5497,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 Z2544 49),Z6815,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z732 15),Z4502,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1956 102),(R Z5781 u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2776 u38 38),(R (R Z7044 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1280,Z4898,Z1280,Z1280⟩,⟨Z2225,Z6159,Z2225,Z2225⟩,⟨(R u106 Z3011 106),(R (R Z7263 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4126 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u96 Z1433 96),(R Z5336 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u102 Z2389 102),Z6656,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3164 127),Z7708,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4354,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5548 u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2610 49),Z6851,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4582 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),Z5855,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2815 63),Z7163,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1307,Z5088,Z1307,Z1307⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z6212 u18 18) u82 82),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3063 127),Z7296,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4176,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,(R (R Z5378 u86 86) u100 100),Z1493,Z1493⟩,⟨(R Z2475 u40 40),Z6719,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3203,Z7764,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z658 79),Z4404,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z5579,Z1817,Z1817⟩,⟨(R u20 Z2665 20),(R (R Z6907 u18 18) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3352⟩,⟨⟨(R u20 Z979 20),Z4692,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7191 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3704,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1086,Z4764,Z1086,Z1086⟩,⟨(R u106 Z2171 106),(R (R Z6036 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2943 113),(R (R Z7227 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1356,(R Z5155 u100 100),Z1356,Z1356⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,⟨Z3101,Z7577,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z497 76),(R Z4284 u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u96 Z1530 96),(R Z5417 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2532 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3229⟩,⟨⟨Z716,Z4466,Z716,Z716⟩,⟨Z1897,Z5707,Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6998,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1181 u95 95),Z4822,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2187 106),(R (R Z6104 u18 18) u82 82),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2990 u42 42),(R (R Z7245 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4010 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1393 u95 95),Z5190,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2375 106),Z6580,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3122,Z7657,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z555 79),Z4316,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5519,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),Z6824,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z741 15),Z4510,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5785 u100 100),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2781,(R (R Z7049 u18 18) u82 82),Z2781,Z2781⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1286,(R Z5073 u86 86),Z1286,Z1286⟩,⟨Z2236,(R (R Z6176 u18 18) u82 82),Z2236,Z2236⟩,⟨(R u63 Z3025 63),(R (R Z7281 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4132,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1452,(R Z5340 u86 86),Z1452,Z1452⟩,⟨(R u106 Z2393 106),Z6672,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3177,Z7726,Z3177,Z3177⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4362,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1770,Z5561,Z1770,Z1770⟩,⟨(R u113 Z2624 113),Z6855,(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z917,(R Z4587 u100 100),Z917,Z917⟩,⟨(R u104 Z2010 104),Z5859,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2837 127),(R (R Z7175 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3604⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3860,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1318,Z5107,Z1318,Z1318⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R Z6220 u18 18) u82 82),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3075,Z7332,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z449 65),Z4186,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1497 u95 95),(R Z5393 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2479 u40 40),Z6726,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3211,Z7788,Z3211,Z3211⟩⟩,⟨⟨Z671,Z4412,Z671,Z671⟩,⟨Z1826,Z5583,Z1826,Z1826⟩,⟨Z2678,(R (R Z6912 u18 18) u82 82),Z2678,Z2678⟩,Z3393⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z4701,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2107 u42 42),Z5967,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2892 88),(R (R Z7196 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4787 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u106 Z2175 106),Z6056,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2953 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3910 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1369,Z5170,Z1369,Z1369⟩,⟨Z2343,Z6472,Z2343,Z2343⟩,⟨Z3108,Z7622,Z3108,Z3108⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R Z4296 u86 86),(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u96 Z1542 96),Z5426,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2536 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z721 u80 80),Z4482,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u102 Z1905 102),(R Z5767 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2750,Z7028,Z2750,Z2750⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4865 u100 100),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2192,Z6123,Z2192,Z2192⟩,⟨(R u106 Z3001 106),(R (R Z7251 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4032,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1403 20),(R (R Z5317 u86 86) u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u106 Z2381 106),Z6600,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3128 63),Z7686,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4324,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5528,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6830,(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z751 79),(R Z4566 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5823,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2791 102),Z7096,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1291,(R (R Z5078 u86 86) u100 100),Z1291,Z1291⟩,⟨Z2241,(R (R Z6192 u18 18) u82 82),Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R (R Z7285 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4140,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1479,(R Z5350 u86 86),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6688,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,Z7731,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),Z4370,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,Z5565,Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z6882,(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z961,Z4640,Z961,Z961⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5864,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2847 127),(R (R Z7179 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3864,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1326,Z5112,Z1326,Z1326⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6228 u18 18) u82 82),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3086,Z7351,Z3086,Z3086⟩⟩,⟨⟨Z459,(R Z4258 u86 86),Z459,Z459⟩,⟨Z1506,(R Z5405 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2509 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3215,Z7809,Z3215,Z3215⟩⟩,⟨⟨Z691,Z4418,Z691,Z691⟩,⟨Z1833,(R Z5614 u100 100),Z1833,Z1833⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6916 u18 18) u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3399⟩,⟨⟨Z1048,Z4714,Z1048,Z1048⟩,⟨(R u106 Z2115 106),Z5996,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u88 Z2900 88),(R (R Z7200 u18 18) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1156 88),(R Z4797 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2179 106),Z6079,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2961,(R (R Z7236 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u102 Z291 102),(R Z3988 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1376,Z5181,Z1376,Z1376⟩,⟨Z2348,Z6536,Z2348,Z2348⟩,⟨Z3113,Z7640,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z525 15),(R Z4302 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5430,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6776,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z728 15),Z4494,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5777 u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2764,(R (R Z7040 u18 18) u82 82),Z2764,Z2764⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1259,Z4890,Z1259,Z1259⟩,⟨Z2214,Z6136,Z2214,Z2214⟩,⟨(R u106 Z3005 106),(R (R Z7256 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z349,Z4044,Z349,Z349⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5330 u86 86) u100 100),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6615,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3153 127),Z7694,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4346,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5543 u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2595 49),Z6843,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z762 15),(R Z4576 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z5831,Z1977,Z1977⟩,⟨Z2806,Z7127,Z2806,Z2806⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1298,(R Z5084 u86 86),Z1298,Z1298⟩,⟨Z2250,(R (R Z6200 u18 18) u82 82),Z2250,Z2250⟩,⟨(R u127 Z3056 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1483,(R Z5360 u86 86),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6713,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,Z7740,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R Z4382 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),Z5575,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2652,(R (R Z6902 u18 18) u82 82),Z2652,Z2652⟩,Z3320⟩,⟨⟨(R Z966 u84 84),Z4678,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5869,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2855,(R (R Z7186 u18 18) u82 82),Z2855,Z2855⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1336 u82 82),(R Z5128 u100 100),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2300,Z6255,Z2300,Z2300⟩,⟨Z3092,Z7435,Z3092,Z3092⟩⟩,⟨⟨(R Z484 u42 42),(R Z4263 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1510,(R Z5409 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6744,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3221,Z7844,Z3221,Z3221⟩⟩,⟨⟨Z695,(R Z4432 u100 100),Z695,Z695⟩,⟨(R Z1844 u40 40),(R Z5669 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2700,Z6930,Z2700,Z2700⟩,Z3418⟩,⟨⟨Z1069,Z4724,Z1069,Z1069⟩,⟨(R u106 Z2163 106),Z6011,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7217 u18 18) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3699,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1075,Z4754,Z1075,Z1075⟩,⟨(R u106 Z2168 106),Z6031,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2927 49),(R (R Z7224 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,(R Z5152 u100 100),Z1341,Z1341⟩,⟨Z2329,Z6348,Z2329,Z2329⟩,⟨Z3097,Z7480,Z3097,Z3097⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4275 u86 86) u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1524 u32 32),(R Z5414 u86 86),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R u113 Z2529 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3226⟩,⟨⟨Z706,Z4458,Z706,Z706⟩,⟨(R Z1893 u38 38),Z5696,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2731 113),Z6987,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,Z4818,Z1167,Z1167⟩,⟨(R u106 Z2184 106),Z6095,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2978,(R (R Z7242 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),Z4000,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u95 95),Z5187,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6563,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3119,Z7650,Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4310 u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1659,(R Z5511 u100 100),Z1659,Z1659⟩,⟨(R u49 Z2546 49),Z6818,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z734 15),Z4504,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1957 102),(R Z5782 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2777 u38 38),(R (R Z7045 u18 18) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1282,Z4900,Z1282,Z1282⟩,⟨Z2229,Z6163,Z2229,Z2229⟩,⟨Z3013,(R (R Z7264 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4127 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u76 Z1436 76),(R Z5337 u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2390,Z6659,Z2390,Z2390⟩,⟨(R u127 Z3165 127),Z7719,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4356,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5549 u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2621 113),Z6852,(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4584 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),Z5856,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2824 63),Z7164,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3593⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3855,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1310 u18 18),Z5102,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z6215 u18 18) u82 82),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3068,Z7305,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),Z4178,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1494 u95 95),(R (R Z5379 u86 86) u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2476 u40 40),Z6720,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3208,Z7766,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z659 79),Z4405,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1820,Z5580,Z1820,Z1820⟩,⟨(R u20 Z2666 20),(R (R Z6908 u18 18) u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3375⟩,⟨⟨(R u20 Z980 20),Z4694,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2096,Z5959,Z2096,Z2096⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7192 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1096,Z4767,Z1096,Z1096⟩,⟨(R u106 Z2172 106),Z6043,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2946 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z261,Z3884,Z261,Z261⟩,⟨Z1357,(R Z5156 u100 100),Z1357,Z1357⟩,⟨Z2340,Z6463,Z2340,Z2340⟩,⟨Z3105,Z7587,Z3105,Z3105⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z4290 u86 86),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1536,Z5418,Z1536,Z1536⟩,⟨(R u113 Z2533 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z718 u80 80),Z4468,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u102 Z1899 102),(R Z5762 u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),Z7004,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3462⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4823,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2188 106),Z6107,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2992,(R (R Z7246 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),(R Z4012 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨(R u102 Z2376 102),Z6583,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3123,Z7675,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z556 79),Z4318,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5520,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z6826,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z747 79),Z4512,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5786 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2782 102),(R (R Z7050 u18 18) u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,(R Z5074 u86 86),Z1287,Z1287⟩,⟨Z2237,(R (R Z6184 u18 18) u82 82),Z2237,Z2237⟩,⟨(R u63 Z3036 63),(R (R Z7282 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4134,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1470,(R (R Z5342 u86 86) u100 100),Z1470,Z1470⟩,⟨(R u102 Z2394 102),Z6676,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3183,Z7727,Z3183,Z3183⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4364,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1786,Z5562,Z1786,Z1786⟩,⟨(R u113 Z2632 113),Z6875,(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u20 Z922 20),(R Z4588 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2029,Z5860,Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R (R Z7176 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3861,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1320,Z5109,Z1320,Z1320⟩,⟨(R u76 Z2275 76),(R (R Z6223 u18 18) u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3079,Z7334,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u95 95),(R Z5395 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u104 Z2491 104),Z6727,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3212,Z7791,Z3212,Z3212⟩⟩,⟨⟨Z688,Z4414,Z688,Z688⟩,⟨Z1827,Z5584,Z1827,Z1827⟩,⟨Z2684,(R (R Z6913 u18 18) u82 82),Z2684,Z2684⟩,Z3394⟩,⟨⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R Z2108 u42 42),Z5983,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7197 u18 18) u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R (R Z4789 u86 86) u100 100),Z1129,Z1129⟩,⟨(R u106 Z2176 106),Z6059,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2955 113),(R (R Z7233 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3978,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1370,Z5171,Z1370,Z1370⟩,⟨Z2344,Z6475,Z2344,Z2344⟩,⟨Z3109,Z7624,Z3109,Z3109⟩⟩,⟨⟨(R u106 Z503 106),(R Z4298 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1551 u86 86),Z5427,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2537 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z723 u80 80),Z4484,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u102 Z1906 102),(R Z5774 u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2753,Z7034,Z2753,Z2753⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4866 u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2193,Z6124,Z2193,Z2193⟩,⟨Z3002,(R (R Z7252 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),Z4034,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1409 20),(R Z5326 u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u102 Z2382 102),Z6607,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3140 63),Z7687,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4330 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5529,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6834,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z753 79),(R Z4568 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1969 102),Z5824,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2793 102),Z7107,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1292,(R Z5080 u86 86),Z1292,Z1292⟩,⟨Z2242,(R (R Z6195 u18 18) u82 82),Z2242,Z2242⟩,⟨(R u127 Z3049 127),(R (R Z7286 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4142,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1480,(R Z5351 u86 86),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6695,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3196,Z7736,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),Z4372,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,Z5572,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z962,Z4646,Z962,Z962⟩,⟨(R u104 Z2064 104),Z5865,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2849 127),(R (R Z7183 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1327,Z5113,Z1327,Z1327⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z6231 u18 18) u82 82),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3087,Z7368,Z3087,Z3087⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4259 u86 86),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1507,(R Z5406 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2510 49),Z6737,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3216,Z7813,Z3216,Z3216⟩⟩,⟨⟨Z692,Z4419,Z692,Z692⟩,⟨Z1834,(R Z5616 u100 100),Z1834,Z1834⟩,⟨(R (R Z2697 u84 84) u100 100),Z6917,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3412⟩,⟨⟨Z1049,Z4716,Z1049,Z1049⟩,⟨(R u106 Z2116 106),Z5999,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7201 u18 18) u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1158 88),Z4799,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2180 106),Z6080,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2965,(R (R Z7237 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z294 u86 86),Z3990,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1381,Z5182,Z1381,Z1381⟩,⟨Z2351,Z6539,Z2351,Z2351⟩,⟨Z3114,Z7642,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z531 15),(R Z4303 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5470 u100 100),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2541,Z6777,Z2541,Z2541⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z729 15),Z4496,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5778 u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2766,(R (R Z7041 u18 18) u82 82),Z2766,Z2766⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1260,Z4892,Z1260,Z1260⟩,⟨Z2217,Z6139,Z2217,Z2217⟩,⟨(R u106 Z3007 106),(R (R Z7257 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,⟨(R u96 Z1427 96),(R Z5332 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2386 106),Z6619,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3154 127),Z7700,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4348,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1735 u38 38),(R Z5545 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2596 49),Z6844,(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z767 15),(R Z4577 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1998 u40 40),Z5833,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2808 63),Z7128,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1300,(R Z5085 u86 86),Z1300,Z1300⟩,⟨Z2259,(R (R Z6203 u18 18) u82 82),Z2259,Z2259⟩,⟨(R u127 Z3057 127),(R (R Z7290 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4168,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R (R Z5374 u86 86) u100 100),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6714 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3200,Z7759,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4384 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),Z5576,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2654 20),(R (R Z6904 u18 18) u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3324⟩,⟨⟨(R Z967 u84 84),Z4680,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5870,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2859,(R (R Z7187 u18 18) u82 82),Z2859,Z2859⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,Z5136,Z1337,Z1337⟩,⟨Z2303,Z6263,Z2303,Z2303⟩,⟨Z3093,Z7436,Z3093,Z3093⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4266 u86 86),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1517,(R Z5410 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2525 113),Z6745,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3222,Z7845,Z3222,Z3222⟩⟩,⟨⟨Z697,Z4448,Z697,Z697⟩,⟨Z1871,(R Z5670 u100 100),Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6931,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3420⟩,⟨⟨(R Z1070 u86 86),Z4726,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2164 106),Z6019,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2912,(R (R Z7218 u18 18) u82 82),Z2912,Z2912⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31015 ok31015)
