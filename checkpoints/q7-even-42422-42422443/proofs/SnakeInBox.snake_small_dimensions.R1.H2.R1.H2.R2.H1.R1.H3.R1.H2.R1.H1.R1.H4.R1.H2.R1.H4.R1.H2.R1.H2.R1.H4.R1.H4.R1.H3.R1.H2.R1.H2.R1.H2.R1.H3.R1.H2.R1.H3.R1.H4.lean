import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s22699 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116988373152940056) (lf 155653) (lf 155653)) (node (lf 4093992973) (lf 1004396186398179364) (lf 4093992973) (lf 4093992973)) (node (lf 5839167513) (lf 1044916484390125588) (lf 5839167513) (lf 5839167513)) (lf 2072701)) (node (node (lf 1155085) (lf 8855364982673246896156) (lf 1155085) (lf 1155085)) (node (lf 1098981675118133396) (lf 111063492804656) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1990885) (lf 891803990382477350) (lf 1990885) (lf 1990885)) (lf 3227925)) (node (node (lf 1269787) (lf 8265069182209072152622) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705503264) (lf 1099008066416705644) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 9150666052579048063144) (lf 115454224498736) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490145)) (node (node (lf 1368227) (lf 9298167937122211463254) (lf 1368227) (lf 1368227)) (node (lf 999912930287337614) (lf 1098953083654373384) (lf 999912930287337614) (lf 999912930287337614)) (lf 7718199347) (lf 1134999476013858856))) (node (node (node (lf 1335443) (lf 1008919572671741976) (lf 1335443) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 105014367060004) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 991257) (lf 747687703466000420) (lf 991257) (lf 991257)) (lf 1139548161054703804)) (node (node (lf 13892706439) (lf 7822203205952626606120) (lf 13892706439) (lf 13892706439)) (node (lf 2039977) (lf 1044940128856637490) (lf 2039977) (lf 2039977)) (node (lf 7852597349) (lf 891806189405732906) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 51129237020685) (lf 8265006138411358617658) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 8560027915313891016712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234301610) (lf 8560136024794692288562) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539313)) (node (node (lf 127005338443943) (lf 860285394489851912) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410953375891) (lf 8707601870102859120652) (lf 120410953375891) (lf 120410953375891)) (lf 139104933028083) (lf 1008908582051905594))) (node (node (node (lf 11074117765) (lf 1135026961187029016) (lf 11074117765) (lf 11074117765)) (node (lf 7583703081) (lf 122606687223846) (lf 7583703081) (lf 7583703081)) (node (lf 53332555816989) (lf 90165322580004) (lf 53332555816989) (lf 53332555816989)) (lf 2023615)) (node (node (lf 12013707411) (lf 9150449844055423057960) (lf 12013707411) (lf 12013707411)) (node (lf 4362575931) (lf 107764958068804) (lf 4362575931) (lf 4362575931)) (node (lf 16443547845) (lf 8707746001783609655338) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 1319067) (lf 8855419045659984740416) (lf 1319067) (lf 1319067)) (node (lf 581641) (lf 846751500763267080) (lf 581641) (lf 581641)) (node (lf 16175194347) (lf 8707908141265799938108) (lf 16175194347) (lf 16175194347)) (lf 3359103)) (node (node (lf 57727649128485) (lf 882810539720867852) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327135158293) (lf 76971183046668) (lf 64327135158293) (lf 64327135158293)) (lf 16712130803) (lf 1117015863829921888))) (node (node (node (lf 1122313) (lf 7084387479601361141788) (lf 1122313) (lf 1122313)) (node (lf 1548467) (lf 105014769614890) (lf 1548467) (lf 1548467)) (node (lf 1827023) (lf 8707745998485074772004) (lf 1827023) (lf 1827023)) (lf 17249050849)) (node (node (lf 10182981046451145187332) (lf 8855446054063609479208) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953559197) (lf 14966030416) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 103360267518000) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 2214830105) (lf 8043744303011894837332) (lf 2214830105) (lf 2214830105)) (node (lf 14698504331) (lf 846751502910849032) (lf 14698504331) (lf 14698504331)) (node (lf 111225344864161882050265136) (lf 8707809067571555745862) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 756694358065217564)) (node (node (lf 3959775243) (lf 882810540257738772) (lf 3959775243) (lf 3959775243)) (node (lf 117112082825364) (lf 1062926485121794060) (lf 117112082825364) (lf 117112082825364)) (lf 17249018089) (lf 837761893560287256)))) (node (node (node (node (lf 1106053) (lf 954865381221548056) (lf 1106053) (lf 1106053)) (node (lf 3288637453) (lf 1004400584444756004) (lf 3288637453) (lf 3288637453)) (node (lf 991319) (lf 846758099175309332) (lf 991319) (lf 991319)) (lf 68727329235005)) (node (node (lf 1155205) (lf 9298113862040845713436) (lf 1155205) (lf 1155205)) (node (lf 11437512784544503578646) (lf 12818546736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990887) (lf 6936777503711955402790) (lf 1990887) (lf 1990887)) (lf 3375385)) (node (node (lf 10537361555) (lf 9150539919346505515054) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 6936606350433440595976) (lf 565315) (lf 565315)) (node (lf 1117024664621449384) (lf 134148203872304) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3228003)) (node (node (lf 10773348921001831055364) (lf 9298239996915272777818) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7583965263) (lf 9003056017858387312648) (lf 7583965263) (lf 7583965263)) (lf 16577880275) (lf 954858784151855150))) (node (node (node (lf 2483101701) (lf 963886874261880856) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 1062954526426628132) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 6936741473815424745508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950)) (node (node (lf 87970460827784) (lf 9297942731852075089960) (lf 87970460827784) (lf 87970460827784)) (node (lf 94905178124558541550600218) (lf 1004410481660166204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 1062942977795948586) (lf 7315693637) (lf 7315693637)) (lf 3408175)) (node (node (lf 85837127663781805736280076) (lf 8265096210403906191418) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 963883583311200390) (lf 6936723444023752441864) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 1062947375842721842) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309941)) (node (node (lf 8486322024707362447522) (lf 1004418174752014344) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8929188018558074372242) (lf 8707610877302113878028) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443662549) (lf 981890282822516800))) (node (node (node (lf 2617319431) (lf 1117024657037197336) (lf 2617319431) (lf 2617319431)) (node (lf 32439284424723) (lf 1062954526560845862) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057749) (lf 1062939679261065252) (lf 68725987057749) (lf 68725987057749)) (lf 8658067577)) (node (node (lf 12013756563) (lf 9150512894450206359592) (lf 12013756563) (lf 12013756563)) (node (lf 8389107771) (lf 1098986074036666436) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 1044928579018293290) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 1826977) (lf 9150666030031676768320) (lf 1826977) (lf 1826977)) (node (lf 5436383241) (lf 74772965097480) (lf 5436383241) (lf 5436383241)) (node (lf 16040943823) (lf 8707755023276515573828) (lf 16040943823) (lf 16040943823)) (lf 3539327)) (node (node (lf 11342766245) (lf 1044957718492545036) (lf 11342766245) (lf 11342766245)) (node (lf 7852433477) (lf 1098955282677366796) (lf 7852433477) (lf 7852433477)) (lf 16577880279) (lf 756690501989793816))) (node (node (node (lf 92368171745412) (lf 8855274910680699322396) (lf 92368171745412) (lf 92368171745412)) (node (lf 12685041813) (lf 1044957720505810986) (lf 12685041813) (lf 12685041813)) (node (lf 17181712606) (lf 8707773020082839044132) (lf 17181712606) (lf 17181712606)) (lf 17249018049)) (node (node (lf 14295474325) (lf 9298239969427482083368) (lf 14295474325) (lf 14295474325)) (node (lf 1135012671898730652) (lf 134155384815696) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66528037642281) (lf 891820483057057840) (lf 66528037642281) (lf 66528037642281)) (lf 3162451)) (node (node (lf 6509830169) (lf 8855419056655101018196) (lf 6509830169) (lf 6509830169)) (node (lf 15906463885) (lf 882780299124572168) (lf 15906463885) (lf 15906463885)) (node (lf 132507192107241) (lf 134148203970640) (lf 132507192107241) (lf 132507192107241)) (lf 864780749122306076)) (node (node (lf 837765199679471754) (lf 105013293219860) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134154714382484) (lf 738671705970737172) (lf 134154714382484) (lf 134154714382484)) (lf 8389615675) (lf 963862685005709336)))) (node (node (node (node (lf 1597573) (lf 927847081589604376) (lf 1597573) (lf 1597573)) (node (lf 7315267597) (lf 891817740586237988) (lf 7315267597) (lf 7315267597)) (node (lf 8120967253) (lf 8707754996888236507156) (lf 8120967253) (lf 8120967253)) (lf 139105067180221)) (node (node (lf 5301985295) (lf 8855419025868775440412) (lf 5301985295) (lf 5301985295)) (node (lf 16577388711) (lf 129757338239024) (lf 16577388711) (lf 16577388711)) (node (lf 1925315) (lf 8560136018197622521894) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 12550627475) (lf 9298167915131978907694) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 6125057697579801018376) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 129749620588592) (lf 7181262891) (lf 7181262891)) (lf 3178857)) (node (node (lf 1368103) (lf 122609103093823) (lf 1368103) (lf 1368103)) (node (lf 102157552558725185994768402) (lf 6125057699778824273932) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16309182643) (lf 1008901980485607470))) (node (node (node (lf 2483200005) (lf 1117009263874179096) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 860280998456541222) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410684874907) (lf 765702101975515172) (lf 120410684874907) (lf 120410684874907)) (lf 2105567)) (node (node (lf 10738581640) (lf 8264979106917989695528) (lf 10738581640) (lf 10738581640)) (node (lf 102816351084699) (lf 122608163717180) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 7305757423382114566186) (lf 6778560549) (lf 6778560549)) (lf 3162419)) (node (node (lf 846764701413228692) (lf 8855365002464456196160) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5436399685) (lf 765686706665242632) (lf 5436399685) (lf 5436399685)) (node (lf 139104396091621) (lf 8560172059089269456956) (lf 139104396091621) (lf 139104396091621)) (lf 3187075)) (node (node (lf 1384489) (lf 860268902083624972) (lf 1384489) (lf 1384489)) (node (lf 6241820755) (lf 7305676342096147333132) (lf 6241820755) (lf 6241820755)) (lf 16712114405) (lf 1135012670153392192))) (node (node (node (lf 10134560903) (lf 7822176177757792567324) (lf 10134560903) (lf 10134560903)) (node (lf 12550856883) (lf 122606955397162) (lf 12550856883) (lf 12550856883)) (node (lf 12839492374438441811996) (lf 846766895268331556) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658034801)) (node (node (lf 1220629) (lf 8855392010868080934952) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 1004418178912763974) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 882803388063301680) (lf 16040927463) (lf 16040927463)) (lf 3473729)) (node (node (lf 1826971) (lf 8043744299713359953998) (lf 1826971) (lf 1826971)) (node (lf 860241) (lf 7231925392399170682888) (lf 860241) (lf 860241)) (node (lf 16040714415) (lf 1098986069003206724) (lf 16040714415) (lf 16040714415)) (lf 116561319460888)) (node (node (lf 128104447402121) (lf 860277698713649172) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995510293) (lf 8560136003903971360780) (lf 51132995510293) (lf 51132995510293)) (lf 16577650871) (lf 954848888546885656))) (node (node (node (lf 5033517067) (lf 7822284264148849655836) (lf 5033517067) (lf 5033517067)) (node (lf 2007229) (lf 1099000916034355242) (lf 2007229) (lf 2007229)) (node (lf 843877) (lf 1044925280483508260) (lf 843877) (lf 843877)) (lf 9482761497348356702400)) (node (node (lf 5838675991) (lf 7822257252446690033710) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 1099000918718709842) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 1044942872669356080) (lf 136905372803303) (lf 136905372803303)) (lf 3359067)) (node (node (lf 15100813469) (lf 9298167936022699835476) (lf 15100813469) (lf 15100813469)) (node (lf 129755929673868) (lf 9002893888271801679880) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507124990184) (lf 9003074085033454960744) (lf 132507124990184) (lf 132507124990184)) (lf 1080953531236483100)) (node (node (lf 8633913991695749628042) (lf 122605479362580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951430) (lf 765693305882492948) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599003) (lf 1134999473395925016)))) (node (node (node (node (lf 1597575) (lf 1080969471201902616) (lf 1597575) (lf 1597575)) (node (lf 7315365901) (lf 105014366961700) (lf 7315365901) (lf 7315365901)) (node (lf 8120868889) (lf 8707908119275567382548) (lf 8120868889) (lf 8120868889)) (lf 1153060609606975724)) (node (node (lf 1695887) (lf 9298167905236374257692) (lf 1695887) (lf 1695887)) (node (lf 2039991) (lf 882810542271004722) (lf 2039991) (lf 2039991)) (node (lf 1597603) (lf 1062940778772955174) (lf 1597603) (lf 1597603)) (lf 3227941)) (node (node (lf 14698373275) (lf 8265123229802647207990) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 7231862342004387381256) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1099008059235991600) (lf 15906726059) (lf 15906726059)) (lf 3408241)) (node (node (lf 56628540137479) (lf 860277697908342792) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605092925651) (lf 7231862344203410636812) (lf 133605092925651) (lf 133605092925651)) (lf 13724936103172250681428) (lf 1135002774548742190))) (node (node (node (lf 10000343173) (lf 1117010363385823256) (lf 10000343173) (lf 10000343173)) (node (lf 4362477615) (lf 860290894061338662) (lf 4362477615) (lf 4362477615)) (node (lf 1126021967331868826) (lf 846766893926055972) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2056415)) (node (node (lf 5570207763) (lf 7896071247040891846696) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 1004413780731969604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241445) (lf 8707709972986590625834) (lf 15638241445) (lf 15638241445)) (lf 3359031)) (node (node (lf 221207) (lf 9150539929242110165056) (lf 221207) (lf 221207)) (node (lf 663623) (lf 765686708812726280) (lf 663623) (lf 663623)) (node (lf 1135039063399416036) (lf 8707755018878469062716) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3416479)) (node (node (lf 26940786663433) (lf 1004393985764278284) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995625029) (lf 801717702841729036) (lf 51132995625029) (lf 51132995625029)) (lf 16980549845) (lf 1117010366271782998))) (node (node (node (lf 13355835527) (lf 9150341751067296202780) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 1004410480452206634) (lf 102816619585683) (lf 102816619585683)) (node (lf 778319) (lf 9002857874867945439268) (lf 778319) (lf 778319)) (lf 8657969217)) (node (node (lf 10182728842672787832836) (lf 8855401018067335692328) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 139101174472891) (lf 1099000917913403462) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 1062947375842476080) (lf 16040911047) (lf 16040911047)) (lf 3178821)) (node (node (lf 1564815) (lf 9150593980134220103758) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 8707664918298619166728) (lf 1663051) (lf 1663051)) (node (lf 62129722695729) (lf 9003074065242245660740) (lf 62129722695729) (lf 62129722695729)) (lf 123158389325848)) (node (node (lf 15637749897) (lf 1004396185324437524) (lf 15637749897) (lf 15637749897)) (node (lf 117112149942421) (lf 8707745985290935238668) (lf 117112149942421) (lf 117112149942421)) (lf 16712130805) (lf 1080949679992307736))) (node (node (node (lf 11476787339) (lf 9298023790048298139676) (lf 11476787339) (lf 11476787339)) (node (lf 12684927125) (lf 122608163455024) (lf 12684927125) (lf 12684927125)) (node (lf 942187) (lf 9003074047650059616292) (lf 942187) (lf 942187)) (lf 3326211)) (node (node (lf 14429642887) (lf 8855301942174068244526) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 1062977068226936936) (lf 1564847) (lf 1564847)) (node (lf 132506789388457) (lf 1044943972181000240) (lf 132506789388457) (lf 132506789388457)) (lf 3539291)) (node (node (lf 303139) (lf 9150566962934502342742) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 8707754990291166740488) (lf 44535523139655) (lf 44535523139655)) (lf 1990771) (lf 864783498371137576)) (node (node (lf 7315267627) (lf 1099000914557960212) (lf 7315267627) (lf 7315267627)) (node (lf 9076798001593970114710) (lf 891794094777827348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250203) (lf 954858784151683096))))) (node (node (node (node (node (lf 548869) (lf 1135002771930857496) (lf 548869) (lf 548869)) (node (lf 7315365931) (lf 105014366699556) (lf 7315365931) (lf 7315365931)) (node (lf 794711) (lf 1062930883168043028) (lf 794711) (lf 794711)) (lf 68727732019293)) (node (node (lf 1206980094170578948) (lf 8043735265026314502172) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1499191) (lf 12818448432) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 91264834207782) (lf 1876163) (lf 1876163)) (lf 3277077)) (node (node (lf 3959660571) (lf 8855364992568851546158) (lf 3959660571) (lf 3959660571)) (node (lf 12953559201) (lf 6051162634893771505672) (lf 12953559201) (lf 12953559201)) (node (lf 1080992019110461608) (lf 6174670896) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3514795)) (node (node (lf 1400995) (lf 8855446081551400173658) (lf 1400995) (lf 1400995)) (node (lf 1071978770998050958) (lf 1044909887320719368) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577896691) (lf 837765199141748782))) (node (node (node (lf 1597587) (lf 1080977167783411736) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169894) (lf 122606553104420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794139) (lf 8560036937906308562980) (lf 1794139) (lf 1794139)) (lf 1153060609204256956)) (node (node (lf 13892968591) (lf 8264925063722461151272) (lf 13892968591) (lf 13892968591)) (node (lf 136352328237224) (lf 1044957721042681906) (lf 136352328237224) (lf 136352328237224)) (node (lf 7047258181) (lf 93463857463338) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 51131384569877) (lf 8855301948771138011194) (lf 51131384569877) (lf 51131384569877)) (node (lf 5839118407) (lf 8707601867903835865096) (lf 5839118407) (lf 5839118407)) (node (lf 1941613) (lf 8707755013380910923826) (lf 1941613) (lf 1941613)) (lf 3178869)) (node (node (lf 100617059360903) (lf 1004411577682149384) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092909203) (lf 9002749775282748817420) (lf 133605092909203) (lf 133605092909203)) (lf 16712114419) (lf 1080966176089964602))) (node (node (node (lf 13221601413) (lf 1080987063388209176) (lf 13221601413) (lf 13221601413)) (node (lf 7583834161) (lf 1004418176765280294) (lf 7583834161) (lf 7583834161)) (node (lf 68725718605909) (lf 945846087204601892) (lf 68725718605909) (lf 68725718605909)) (lf 1958111)) (node (node (lf 14161191059) (lf 9298023796645367906344) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 122608700588100) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547813) (lf 891806190077001770) (lf 16443547813) (lf 16443547813)) (lf 3440955)) (node (node (lf 1319063) (lf 8855446067257749012544) (lf 1319063) (lf 1319063)) (node (lf 7047012361) (lf 882780298319101960) (lf 7047012361) (lf 7047012361)) (node (lf 16175194343) (lf 9003056046445689634876) (lf 16175194343) (lf 16175194343)) (lf 3383707)) (node (node (lf 57727112224777) (lf 1004410478438940684) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241820741) (lf 76971988353036) (lf 6241820741) (lf 6241820741)) (lf 16712130791) (lf 1117015865977405536))) (node (node (node (lf 2751668233) (lf 7600896313666168111132) (lf 2751668233) (lf 2751668233)) (node (lf 1466533) (lf 105014769713194) (lf 1466533) (lf 1466533)) (node (lf 1843297) (lf 891802891542118436) (lf 1843297) (lf 1843297)) (lf 17249050817)) (node (node (lf 117108525670547) (lf 9150593959243499175976) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980123837) (lf 127558314950736) (lf 16980123837) (lf 16980123837)) (node (lf 9076870068535266164902) (lf 1044938474622779440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162443)) (node (node (lf 4362346525) (lf 8265105231896812109908) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 8560136001704948105224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279995991998988336) (lf 8707908146763358076998) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 783715955829489692)) (node (node (lf 7181131819) (lf 1004410478975811604) (lf 7181131819) (lf 7181131819)) (node (lf 134154714497172) (lf 1044912086343974924) (lf 134154714497172) (lf 134154714497172)) (lf 1153058410315284712) (lf 864783491727163416)))) (node (node (node (node (lf 1138821) (lf 1080966172666970136) (lf 1138821) (lf 1138821)) (node (lf 7315267621) (lf 860290893927120932) (lf 7315267621) (lf 7315267621)) (node (lf 712729) (lf 8560136008302017871892) (lf 712729) (lf 712729)) (lf 68726792364093)) (node (node (lf 1286285) (lf 8265105201110486532124) (lf 1286285) (lf 1286285)) (node (lf 11437512784544503480342) (lf 14966030384) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892547) (lf 7231970444888118886438) (lf 1892547) (lf 1892547)) (lf 3391773)) (node (node (lf 10537361547) (lf 8265105211006091182126) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 8707493781512778776584) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 115454895603760) (lf 1925227) (lf 1925227)) (lf 3260771)) (node (node (lf 11342749829) (lf 9150666047623862812768) (lf 11342749829) (lf 11342749829)) (node (lf 62128917192783) (lf 666609713886167052) (lf 62128917192783) (lf 62128917192783)) (lf 16577880243) (lf 963865988708352046))) (node (node (node (lf 1409392645) (lf 981901273039798296) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971407) (lf 1062972118612672548) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357895706) (lf 7231889378995314442276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595)) (node (node (lf 87970460827784) (lf 8264961092519480180776) (lf 87970460827784) (lf 87970460827784)) (node (lf 103916399648939) (lf 1004411581171810364) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 1098971775351783466) (lf 7315693605) (lf 7315693605)) (lf 3440943)) (node (node (lf 103914386186381) (lf 9298167921729048674362) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035941177349128326) (lf 747672310303211528) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091627) (lf 8707908135768241799218) (lf 139104396091627) (lf 139104396091627)) (lf 3342709)) (node (node (lf 8486285992611741450374) (lf 122604674056200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206032956583854226) (lf 765688905688498188) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139104933028069) (lf 1008911880586788928))) (node (node (node (lf 2617368583) (lf 1135039055815114776) (lf 2617368583) (lf 2617368583)) (node (lf 63225878470707) (lf 1062972118746890278) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555767837) (lf 1098968476816900132) (lf 53332555767837) (lf 53332555767837)) (lf 8658067569)) (node (node (lf 14161240211) (lf 7896161319033439420456) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 1099000917779185732) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1062942977796210730) (lf 7047274567) (lf 7047274567)) (lf 3375425)) (node (node (lf 1269911) (lf 9298239982621621616704) (lf 1269911) (lf 1269911)) (node (lf 860229) (lf 1044909887320358920) (lf 860229) (lf 860229)) (node (lf 16040943791) (lf 107758314192964) (lf 16040943791) (lf 16040943791)) (lf 89620666875928)) (node (node (lf 128104447402149) (lf 1062954524816015372) (lf 128104447402149) (lf 128104447402149)) (node (lf 5704818709) (lf 7231970430594467725324) (lf 5704818709) (lf 5704818709)) (lf 16577880247) (lf 783712100156669976))) (node (node (node (lf 1138699) (lf 9150422815860589019164) (lf 1138699) (lf 1138699)) (node (lf 16443138197) (lf 1062954526829281322) (lf 16443138197) (lf 16443138197)) (node (lf 15101313184) (lf 90166128148516) (lf 15101313184) (lf 15101313184)) (lf 17248952545)) (node (node (lf 14295408773) (lf 9298275998224501112872) (lf 14295408773) (lf 14295408773)) (node (lf 532543) (lf 1044950575089516626) (lf 532543) (lf 532543)) (node (lf 7584161833) (lf 107757508788272) (lf 7584161833) (lf 7584161833)) (lf 3227987)) (node (node (lf 6510092321) (lf 9298140914424935563348) (lf 6510092321) (lf 6510092321)) (node (lf 15906414733) (lf 882780299929878536) (lf 15906414733) (lf 15906414733)) (node (lf 141303419347177) (lf 1062977062656868432) (lf 141303419347177) (lf 141303419347177)) (lf 963877533110681628)) (node (node (lf 1053944579064422562) (lf 122605479264276) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5839151175) (lf 738671708118220820) (lf 5839151175) (lf 5839151175)) (lf 8255135803) (lf 1008898681950502936)))) (node (node (node (node (lf 1138823) (lf 954868679756480536) (lf 1138823) (lf 1138823)) (node (lf 4093943821) (lf 1004411579561197604) (lf 4093943821) (lf 4093943821)) (node (lf 6510256153) (lf 1044916484390387732) (lf 6510256153) (lf 6510256153)) (lf 141304224719085)) (node (node (lf 1171595) (lf 9298140883638609985564) (lf 1171595) (lf 1171595)) (node (lf 9076653868811560468630) (lf 134153237332016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 8707709970787567370278) (lf 1925283) (lf 1925283)) (lf 3522847)) (node (node (lf 14698111123) (lf 7822257256844736544822) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 6272631650169745866760) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 134148203970608) (lf 16040960235) (lf 16040960235)) (lf 3244397)) (node (node (lf 30239724216359) (lf 127558314950719) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438002440724053245970) (lf 6272631652368769122316) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9224480056519836713138) (lf 1008913530592428078))) (node (node (node (lf 4630683653) (lf 1135023662652096536) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 105014500917286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855771) (lf 8560054952304818077732) (lf 138003407855771) (lf 138003407855771)) (lf 2105535)) (node (node (lf 10738565256) (lf 8855274917277769089064) (lf 10738565256) (lf 10738565256)) (node (lf 138001260109995) (lf 1044957721713770556) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 846770193803214890) (lf 15906709733) (lf 15906709733)) (lf 3195187)) (node (node (lf 846764701413228684) (lf 8043735284817523802176) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 581701) (lf 6936741458422261956616) (lf 581701) (lf 581701)) (node (lf 16175177957) (lf 8707746011679214305340) (lf 16175177957) (lf 16175177957)) (lf 3219847)) (node (node (lf 26940786663461) (lf 860277698176778252) (lf 26940786663461) (lf 26940786663461)) (node (lf 5704933445) (lf 765688907835981836) (lf 5704933445) (lf 5704933445)) (lf 16712114389) (lf 963886881576763476))) (node (node (node (lf 11208302727) (lf 8043537106642709839900) (lf 11208302727) (lf 11208302727)) (node (lf 12550824083) (lf 860285396771553322) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 846766896073637924) (lf 1826911) (lf 1826911)) (lf 8658034785)) (node (node (lf 15944596496403) (lf 9150539916047970631720) (lf 15944596496403) (lf 15944596496403)) (node (lf 8389107741) (lf 122608834805830) (lf 8389107741) (lf 8389107741)) (node (lf 16577798375) (lf 97861903990832) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 1237135) (lf 8265105228598277226574) (lf 1237135) (lf 1237135)) (node (lf 663561) (lf 801715505831755784) (lf 663561) (lf 663561)) (node (lf 8855513644349823500462) (lf 1044942872669552708) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 117658683621400)) (node (node (lf 11342749833) (lf 1004392886789505044) (lf 11342749833) (lf 11342749833)) (node (lf 64327672045589) (lf 8707709956493916209164) (lf 64327672045589) (lf 64327672045589)) (lf 9150697582724241866934) (lf 963856087935844376))) (node (node (node (lf 9597722763) (lf 8265006121918684200988) (lf 9597722763) (lf 9597722763)) (node (lf 1351829) (lf 105015306240048) (lf 1351829) (lf 1351829)) (node (lf 942181) (lf 1062939679261425700) (lf 942181) (lf 942181)) (lf 3162371)) (node (node (lf 12282159251) (lf 8264979110216524578862) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 127558314950748) (lf 1581247) (lf 1581247)) (node (lf 132506789404841) (lf 1062957271447273520) (lf 132506789404841) (lf 132506789404841)) (lf 3391835)) (node (node (lf 1581217) (lf 9298239993616737894484) (lf 1581217) (lf 1581217)) (node (lf 15839346828) (lf 891787498379329544) (lf 15839346828) (lf 15839346828)) (lf 140753663541484) (lf 1116982328255512604)) (node (node (lf 3288686629) (lf 1044957719029415956) (lf 3288686629) (lf 3288686629)) (node (lf 999917328870719638) (lf 8707628896098669903892) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980598971) (lf 837765192095219736)))) (node (node (node (node (lf 1204363) (lf 1116998268757737496) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 122606553006116) (lf 1433647) (lf 1433647)) (node (lf 991329) (lf 6272640672762163413028) (lf 991329) (lf 991329)) (lf 9445872513900345131196)) (node (node (lf 11745222795) (lf 9298239962830412316700) (lf 11745222795) (lf 11745222795)) (node (lf 16711688375) (lf 1004411580500721714) (lf 16711688375) (lf 16711688375)) (node (lf 8929278100447367282850) (lf 8707908129171172032550) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709)) (node (node (lf 8043618171440365453450) (lf 9298167919530025418806) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 7305649318299359805448) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 7231970451485188653106) (lf 16040943787) (lf 16040943787)) (lf 3457393)) (node (node (lf 88859811084653856798556166) (lf 1004392885984198664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211795902611) (lf 7305649320498383061004) (lf 118211795902611) (lf 118211795902611)) (lf 13724918087124272316500) (lf 864791194952532022))) (node (node (node (lf 11074084997) (lf 1135024762163740696) (lf 11074084997) (lf 11074084997)) (node (lf 7583703087) (lf 1004410480183771174) (lf 7583703087) (lf 7583703087)) (node (lf 1126021967331803290) (lf 882795691481890852) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2056383)) (node (node (lf 5570453523) (lf 8043645199630836695080) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 122608700489796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443613413) (lf 7305793452179133595690) (lf 16443613413) (lf 16443613413)) (lf 3424567)) (node (node (lf 221199) (lf 8265105220901695832128) (lf 221199) (lf 221199)) (node (lf 7047094343) (lf 8560054936911655288840) (lf 7047094343) (lf 7047094343)) (node (lf 1957999) (lf 1044938474622943292) (lf 1957999) (lf 1957999)) (lf 3473789)) (node (node (lf 57727649128487) (lf 860280996711710732) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327672045651) (lf 846753699786522636) (lf 64327672045651) (lf 64327672045651)) (lf 16443547861) (lf 1117010368419266646))) (node (node (node (lf 11208417415) (lf 9297915703657241051164) (lf 11208417415) (lf 11208417415)) (node (lf 133603213631667) (lf 891817740988891178) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843423) (lf 7305793448880598712356) (lf 1843423) (lf 1843423)) (lf 8657838145)) (node (node (lf 10182981046451145187346) (lf 8265123222106065813544) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685107357) (lf 122609103142986) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 882808885621522480) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 1826959) (lf 9298167932724164952142) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 7231970428395444469768) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722499121) (lf 108857825820742) (lf 62129722499121) (lf 62129722499121)) (lf 136350381572120)) (node (node (lf 1044928033423917192) (lf 105013292957716) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134704470319253) (lf 8560181039900245147660) (lf 134704470319253) (lf 134704470319253)) (lf 16712130793) (lf 1116978477548142616))) (node (node (node (lf 11476885643) (lf 7822347314543632957468) (lf 11476885643) (lf 11476885643)) (node (lf 16443220133) (lf 107764957872176) (lf 16443220133) (lf 16443220133)) (node (lf 106994141370981130044981282) (lf 765703199339659302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244301)) (node (node (lf 14429905047) (lf 9150449847353957941294) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 1062977070374420584) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 1062958370958917680) (lf 136904835899561) (lf 136904835899561)) (lf 3293533)) (node (node (lf 319523) (lf 9298140915524447191126) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465414) (lf 74772965359624) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852679251) (lf 1080956277062172707)) (node (node (lf 4093992997) (lf 860278799299035172) (lf 4093992997) (lf 4093992997)) (node (lf 6510272597) (lf 81369229557780) (lf 6510272597) (lf 6510272597)) (lf 16846250171) (lf 963865983540641816))))) (node (node (node (node (node (lf 155659) (lf 954863182198259736) (lf 155659) (lf 155659)) (node (lf 7315218445) (lf 122606552743972) (lf 7315218445) (lf 7315218445)) (node (lf 8120967255) (lf 1098959680723877908) (lf 8120967255) (lf 8120967255)) (lf 68727329366109)) (node (node (lf 1155211) (lf 8265096193911231774748) (lf 1155211) (lf 1155211)) (node (lf 65424633258023) (lf 14965932080) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876131) (lf 1044926379994775590) (lf 1876131) (lf 1876131)) (lf 3293461)) (node (node (lf 6107144219) (lf 8265096203806836424750) (lf 6107144219) (lf 6107144219)) (node (lf 17248559293) (lf 6272523563778688778248) (lf 17248559293) (lf 17248559293)) (node (lf 1117020816129425576) (lf 127550328799280) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539297)) (node (node (lf 1466531) (lf 9150593986731289870426) (lf 1466531) (lf 1466531)) (node (lf 1071978770998018190) (lf 1062924286098636808) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846332147) (lf 864786796906020910))) (node (node (node (lf 7158066364012550996100) (lf 1117005965339246616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 1044940127917113380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51133398278219) (lf 8707610890496253411364) (lf 51133398278219) (lf 51133398278219)) (lf 1056891)) (node (node (lf 9597722761) (lf 8855220874082240544808) (lf 9597722761) (lf 9597722761)) (node (lf 1531963) (lf 1062972119552196658) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 93464662769706) (lf 7047258149) (lf 7047258149)) (lf 3424553)) (node (node (lf 51131384569869) (lf 9150449853951027707962) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 9002749773083725561864) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501035) (lf 97862709542962) (lf 8389501035) (lf 8389501035)) (lf 3228021)) (node (node (lf 127005875364007) (lf 1004413776705437704) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056162730178) (lf 6936723446222775697420) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 139104664576213) (lf 1116994973108994106))) (node (node (node (lf 13221666949) (lf 1117015860944044056) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446953) (lf 122606687322150) (lf 62126769446953) (lf 62126769446953)) (node (lf 51133398294557) (lf 90166127886372) (lf 51133398294557) (lf 51133398294557)) (lf 1958079)) (node (node (lf 12013723795) (lf 8265069178910537269288) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 1044957722250641476) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369543845) (lf 8560181056392919564330) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 1319055) (lf 9150593972437638709312) (lf 1319055) (lf 1319055)) (node (lf 663621) (lf 891787497708060680) (lf 663621) (lf 663621)) (node (lf 16175194319) (lf 891820483728162884) (lf 16175194319) (lf 16175194319)) (lf 3441023)) (node (node (lf 57727649128457) (lf 1004411577950584844) (lf 57727649128457) (lf 57727649128457)) (node (lf 7852499029) (lf 1044912086343614476) (lf 7852499029) (lf 7852499029)) (lf 16712130775) (lf 1135030259721961539))) (node (node (node (lf 11342520455) (lf 7822257242551085383708) (lf 11342520455) (lf 11342520455)) (node (lf 1466517) (lf 122606955757610) (lf 1466517) (lf 1466517)) (node (lf 6510321745) (lf 8560181053094384680996) (lf 6510321745) (lf 6510321745)) (lf 17249018097)) (node (node (lf 14295408787) (lf 9298167911833444024360) (lf 14295408787) (lf 14295408787)) (node (lf 139101174472861) (lf 129757338239056) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908841) (lf 1062952873400696880) (lf 1908841) (lf 1908841)) (lf 3244363)) (node (node (lf 6509830173) (lf 9150548947436481200212) (lf 6509830173) (lf 6509830173)) (node (lf 15906463941) (lf 8707709954294892953608) (lf 15906463941) (lf 15906463941)) (node (lf 111225898279995991730552880) (lf 9003074066341757288518) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 819744752848519196)) (node (node (lf 102816082649227) (lf 1004411578487455764) (lf 102816082649227) (lf 102816082649227)) (node (lf 1098995421161226388) (lf 8707908114877520871436) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056315) (lf 927833887449874456)))) (node (node (node (node (lf 1204357) (lf 1116994970222805016) (lf 1204357) (lf 1204357)) (node (lf 4094042125) (lf 882810541331480612) (lf 4094042125) (lf 4094042125)) (node (lf 8120885273) (lf 7748515297854340235284) (lf 8120885273) (lf 8120885273)) (lf 114852675792889672121417788)) (node (node (lf 10537246853) (lf 9298122869240100470812) (lf 10537246853) (lf 10537246853)) (node (lf 12282388647) (lf 127556167467056) (lf 12282388647) (lf 12282388647)) (node (lf 1892515) (lf 846767994779959334) (lf 1892515) (lf 1892515)) (lf 3490077)) (node (node (lf 12550643867) (lf 8855446057362144362542) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 666607514862911496) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 1098993765584617520) (lf 7315742795) (lf 7315742795)) (lf 3309923)) (node (node (lf 15369314469) (lf 9298240000213807661152) (lf 15369314469) (lf 15369314469)) (node (lf 7584096337) (lf 8559955859918876213260) (lf 7584096337) (lf 7584096337)) (lf 16846315731) (lf 981880387217866798))) (node (node (node (lf 2483134469) (lf 1008922871206674456) (lf 2483134469) (lf 2483134469)) (node (lf 855780147877691534) (lf 1098983323445657636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825607806998102042) (lf 7305676355290286866468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2105591)) (node (node (lf 9530605704) (lf 9150404808059149271080) (lf 9530605704) (lf 9530605704)) (node (lf 103916399583387) (lf 1004413780195098684) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564549) (lf 8707664936990316838954) (lf 7852564549) (lf 7852564549)) (lf 3457327)) (node (node (lf 6936696433977169445004) (lf 9298239979323086733370) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575395639430) (lf 8560036922513145774088) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177963) (lf 7305793462074738245692) (lf 16175177963) (lf 16175177963)) (lf 3252619)) (node (node (lf 8486322021408760414342) (lf 1044957718224109576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8929206034056095482002) (lf 6936741460621285212172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139104933028053) (lf 1008913531800387648))) (node (node (node (lf 4765048839) (lf 1135043453861691416) (lf 4765048839) (lf 4765048839)) (node (lf 11289920813158002606098) (lf 1099000915765919782) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057693) (lf 7231970443788607258660) (lf 68725987057693) (lf 68725987057693)) (lf 8658067553)) (node (node (lf 14161436819) (lf 8043735271623384268840) (lf 14161436819) (lf 14161436819)) (node (lf 4362575901) (lf 1004413780866187334) (lf 4362575901) (lf 4362575901)) (node (lf 7047274535) (lf 8707908131370195288106) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 1269903) (lf 8043735292514105196622) (lf 1269903) (lf 1269903)) (node (lf 565257) (lf 1062924286098276360) (lf 565257) (lf 565257)) (node (lf 16040911055) (lf 1044942872669454404) (lf 16040911055) (lf 16040911055)) (lf 95668450738200)) (node (node (lf 11342766217) (lf 1098983321835044876) (lf 11342766217) (lf 11342766217)) (node (lf 7852433429) (lf 7305757406889440149516) (lf 7852433429) (lf 7852433429)) (lf 16577781975) (lf 837755296490422296))) (node (node (node (lf 5033271307) (lf 9297996768450533867548) (lf 5033271307) (lf 5033271307)) (node (lf 1548453) (lf 1062972119015325738) (lf 1548453) (lf 1548453)) (node (lf 140752589668512) (lf 1044925280483409956) (lf 140752589668512) (lf 140752589668512)) (lf 17248952513)) (node (node (lf 954848892909928580) (lf 7822239238048180518958) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516155) (lf 1044957723190165586) (lf 516155) (lf 516155)) (node (lf 8121032745) (lf 945863679390810160) (lf 8121032745) (lf 8121032745)) (lf 3277139)) (node (node (lf 1319069) (lf 8855446078252865290324) (lf 1319069) (lf 1319069)) (node (lf 15839346884) (lf 8560172030501967134728) (lf 15839346884) (lf 15839346884)) (node (lf 1153054011731837160) (lf 1099005860212703312) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 981874339434151964)) (node (node (lf 1053937981793255562) (lf 1004418175557320724) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7986667591) (lf 6936723450620822208532) (lf 7986667591) (lf 7986667591)) (lf 16980599027) (lf 1080956277062172696)))) (node (node (node (node (lf 1204359) (lf 963875879145439256) (lf 1204359) (lf 1204359)) (node (lf 7315365925) (lf 909832139095752740) (lf 7315365925) (lf 7315365925)) (node (lf 991317) (lf 1062930883168305172) (lf 991317) (lf 991317)) (lf 141304224653501)) (node (node (lf 1171591) (lf 8855446047466539712540) (lf 1171591) (lf 1171591)) (node (lf 1581239) (lf 134155384815664) (lf 1581239) (lf 1581239)) (node (lf 1990851) (lf 9002857875967457067046) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 12550627467) (lf 8265006136212335362102) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 738665108900970504) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 1062977062656868400) (lf 16846266603) (lf 16846266603)) (lf 3285391)) (node (node (lf 30239321546759) (lf 1004379691844468744) (lf 30239321546759) (lf 30239321546759)) (node (lf 102158438020455122562727954) (lf 738667307924226060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2007157) (lf 1080959579020197934))) (node (node (node (lf 4630814725) (lf 1008923970718318616) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 122606686961702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1126021967331868874) (lf 8707628904894762926116) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2056439)) (node (node (lf 1204243) (lf 9150422822457658785832) (lf 1204243) (lf 1204243)) (node (lf 7010609527555859234970) (lf 1062954528037240892) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 846770194608521258) (lf 16443580645) (lf 16443580645)) (lf 3309875)) (node (node (lf 270363) (lf 8265096213702441074752) (lf 270363) (lf 270363)) (node (lf 7047012421) (lf 7231889363602151653384) (lf 7047012421) (lf 7047012421)) (node (lf 16980517101) (lf 9002893916859104002108) (lf 16980517101) (lf 16980517101)) (lf 3375485)) (node (node (lf 22542605918217) (lf 1004392886252634124) (lf 22542605918217) (lf 22542605918217)) (node (lf 7852433491) (lf 8560054939110678544396) (lf 7852433491) (lf 7852433491)) (lf 139104664461525) (lf 1008923975214694486))) (node (node (node (lf 13355786375) (lf 8264898035527627112476) (lf 13355786375) (lf 13355786375)) (node (lf 16308986035) (lf 860290894329774122) (lf 16308986035) (lf 16308986035)) (node (lf 794719) (lf 8560136017098110894116) (lf 794719) (lf 794719)) (lf 8658034753)) (node (node (lf 15944596496389) (lf 9298113868637915480104) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953559227) (lf 1044957722384859206) (lf 12953559227) (lf 12953559227)) (node (lf 15638257863) (lf 97862709297200) (lf 15638257863) (lf 15638257863)) (lf 3522881)) (node (node (lf 1564823) (lf 9150548944137946316878) (lf 1564823) (lf 1564823)) (node (lf 7047094281) (lf 801715506637062152) (lf 7047094281) (lf 7047094281)) (node (lf 1974385) (lf 8707908145663846449220) (lf 1974385) (lf 1974385)) (lf 117660831105048)) (node (node (lf 15637749925) (lf 1004393986301149204) (lf 15637749925) (lf 15637749925)) (node (lf 64327135043605) (lf 7305793435686459179020) (lf 64327135043605) (lf 64327135043605)) (lf 2039929) (lf 981870486713761816))) (node (node (node (lf 11476770955) (lf 8855301932278463594524) (lf 11476770955) (lf 11476770955)) (node (lf 2007205) (lf 122607492284464) (lf 2007205) (lf 2007205)) (node (lf 876647) (lf 8707908128071660404772) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 14429642899) (lf 7600923345159537033262) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 129757338239068) (lf 1564859) (lf 1564859)) (node (lf 136904835915945) (lf 1098986069003108400) (lf 136904835915945) (lf 136904835915945)) (lf 3440987)) (node (node (lf 1843361) (lf 8265123247394833252438) (lf 1843361) (lf 1843361)) (node (lf 129755929673868) (lf 891787499184635912) (lf 129755929673868) (lf 129755929673868)) (lf 140753663541480) (lf 1134996726765027356)) (node (node (lf 4094042155) (lf 1062972117538930708) (lf 4094042155) (lf 4094042155)) (node (lf 1108007568553951382) (lf 846758097833033748) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846315739) (lf 864786790262095896)))) (node (node (node (node (lf 1335435) (lf 1135012667535654936) (lf 1335435) (lf 1335435)) (node (lf 26941189349415) (lf 945860936114782244) (lf 26941189349415) (lf 26941189349415)) (node (lf 794649) (lf 747687701318516772) (lf 794649) (lf 794649)) (lf 1153060609606975676)) (node (node (lf 13892706443) (lf 7084333443002902364200) (lf 13892706443) (lf 13892706443)) (node (lf 1581225) (lf 105015306485810) (lf 1581225) (lf 1581225)) (node (lf 1876069) (lf 846770192460939306) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 1286173) (lf 7600923351756606799930) (lf 1286173) (lf 1286173)) (node (lf 15369674949) (lf 738665111048454152) (lf 15369674949) (lf 15369674949)) (node (lf 16846250155) (lf 846774591849726002) (lf 16846250155) (lf 16846250155)) (lf 3482023)) (node (node (lf 100617059377319) (lf 1004393985495842824) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361361107) (lf 738667310071709708) (lf 133605361361107) (lf 133605361361107)) (lf 13724936101522781798484) (lf 1135007172595253302))) (node (node (node (lf 13221568645) (lf 1008926169741606936) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622121) (lf 1004411579695415334) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555817045) (lf 891802890870849572) (lf 53332555817045) (lf 53332555817045)) (lf 2023663)) (node (node (lf 10134659219) (lf 8265006128515753967656) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 945863686705791044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 882798990822244394) (lf 15906676933) (lf 15906676933)) (lf 3473719)) (node (node (lf 188431) (lf 8855401031261475225664) (lf 188431) (lf 188431)) (node (lf 5436399625) (lf 8707628889501600137224) (lf 5436399625) (lf 5436399625)) (node (lf 7584211023) (lf 1062952873400860732) (lf 7584211023) (lf 7584211023)) (lf 3506557)) (node (node (lf 57727112241161) (lf 105012756086796) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158341) (lf 882782497342357516) (lf 64327135158341) (lf 64327135158341)) (lf 8121147479) (lf 1135024762163740739))) (node (node (node (lf 13356032135) (lf 8264925057125391384604) (lf 13356032135) (lf 13356032135)) (node (lf 133603213598867) (lf 1004411579963850794) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827035) (lf 882795692287361060) (lf 1827035) (lf 1827035)) (lf 17249050873)) (node (node (lf 10182981044251920580612) (lf 8855419032465845207080) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091067) (lf 1044957722653294666) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 891816085010481200) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 8191210140627507527822) (lf 9150666037728258162766) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 7305757404690416893960) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129454063665) (lf 1044943972181082182) (lf 62129454063665) (lf 62129454063665)) (lf 136352529055768)) (node (node (lf 1400875) (lf 122605479002132) (lf 1400875) (lf 1400875)) (node (lf 134704470204565) (lf 8707754992490189996044) (lf 134704470204565) (lf 134704470204565)) (lf 17249018101) (lf 1134992876326060056))) (node (node (node (lf 13624500363) (lf 8043708243428550230044) (lf 13624500363) (lf 13624500363)) (node (lf 16443220117) (lf 122608700391472) (lf 16443220117) (lf 16443220117)) (node (lf 1892581) (lf 6936741474914936373286) (lf 1892581) (lf 1892581)) (lf 3293453)) (node (node (lf 1677893641) (lf 9298023799943902789678) (lf 1677893641) (lf 1677893641)) (node (lf 11806492703664705601568) (lf 1099005865245966440) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803241) (lf 111056043720752) (lf 136905372803241) (lf 136905372803241)) (lf 3318163)) (node (node (lf 417827) (lf 8855446079352376918102) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 1044909887320621064) (lf 131405532717255) (lf 131405532717255)) (lf 7852679219) (lf 1080956280485314600)) (node (node (lf 2885984269) (lf 1004393987374891044) (lf 2885984269) (lf 2885984269)) (node (lf 712789) (lf 945837291111579668) (lf 712789) (lf 712789)) (lf 16846119099) (lf 1008901980485435416))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864793387331960856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094042149) (lf 860285396368900132) (lf 4094042149) (lf 4094042149)) (node (lf 6510272537) (lf 7231970434992514236436) (lf 6510272537) (lf 6510272537)) (lf 68727329366077)) (node (node (lf 10537246859) (lf 8855392004271011168284) (lf 10537246859) (lf 10537246859)) (node (lf 11437512784544503578662) (lf 115461539381296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1925351) (lf 1062940778772693030) (lf 1925351) (lf 1925351)) (lf 3326229)) (node (node (lf 6107389979) (lf 8855392014166615818286) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151776) (lf 630578717843881992) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117024664621465768) (lf 129749620490288) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162467)) (node (node (lf 1351717) (lf 9298167939321234718810) (lf 1351717) (lf 1351717)) (node (lf 6510223439) (lf 8707908112678497615880) (lf 6510223439) (lf 6510223439)) (lf 16443662547) (lf 954858789453594670))) (node (node (node (lf 1409359877) (lf 1135020364117164056) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 1044957720103157796) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626206978123) (lf 765702099828031524) (lf 67626206978123) (lf 67626206978123)) (lf 1056879)) (node (node (lf 10805682313) (lf 9150368779262130241576) (lf 10805682313) (lf 10805682313)) (node (lf 33539064487979) (lf 882810542942093372) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 1044928579018031146) (lf 7852630117) (lf 7852630117)) (lf 3359023)) (node (node (lf 85835946946058649289785356) (lf 9298023806540972556346) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035945575865442498) (lf 747672308155727880) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389533805) (lf 1044932977064804402) (lf 8389533805) (lf 8389533805)) (lf 3277173)) (node (node (lf 6715398561535624495238) (lf 122604673957896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8043744303020015894674) (lf 8560036924712169029644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549875) (lf 1135009371618508858))) (node (node (node (lf 13221798021) (lf 1135030259721961496) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 1044957720237375526) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 1044925280483147812) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 14161207443) (lf 8855364989270316662824) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 1062957277017636932) (lf 4094124061) (lf 4094124061)) (node (lf 9003074085041038983332) (lf 8707755008982864412714) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522875)) (node (node (lf 1564833) (lf 9298167925027583557696) (lf 1564833) (lf 1564833)) (node (lf 7047094341) (lf 74772159791112) (lf 7047094341) (lf 7047094341)) (node (lf 16175194287) (lf 8560181070686570725444) (lf 16175194287) (lf 16175194287)) (lf 3506559)) (node (node (lf 10920940892388331929608) (lf 122604942491660) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6241820693) (lf 1062926485121531916) (lf 6241820693) (lf 6241820693)) (lf 16712130743) (lf 1135043456478969976))) (node (node (node (lf 11342520453) (lf 8264979100320919928860) (lf 11342520453) (lf 11342520453)) (node (lf 2007219) (lf 1044940128319766570) (lf 2007219) (lf 2007219)) (node (lf 106390194929471084095471648) (lf 8707755005684329529380) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17249018081)) (node (node (lf 117108525670533) (lf 9150666016837537234984) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091037) (lf 134153237332048) (lf 16980091037) (lf 16980091037)) (node (lf 8121098345) (lf 1098981670956531760) (lf 8121098345) (lf 8121098345)) (lf 3490127)) (node (node (lf 4362346521) (lf 8265123246295321624660) (lf 4362346521) (lf 4362346521)) (node (lf 13624713357) (lf 7305793433487435923464) (lf 13624713357) (lf 13624713357)) (node (lf 111225898279994892218925104) (lf 129749620588624) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 837759151358033948)) (node (node (lf 129205167055019) (lf 1004413777510744084) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098995421161226388) (lf 9003074034455920082956) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389615707) (lf 954855485616750616)))) (node (node (node (node (lf 1335429) (lf 1135009369000722456) (lf 1335429) (lf 1335429)) (node (lf 7315365937) (lf 1004410480049553444) (lf 7315365937) (lf 7315365937)) (node (lf 794709) (lf 882786896999645204) (lf 794709) (lf 794709)) (lf 139105067245805)) (node (node (lf 5301723147) (lf 8265123215508996046876) (lf 5301723147) (lf 5301723147)) (node (lf 12282290327) (lf 129755190755376) (lf 12282290327) (lf 12282290327)) (node (lf 1990891) (lf 846767995585265702) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 14698127515) (lf 9150593962542034059310) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 8707529810309797806088) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 127550328897584) (lf 7315742763) (lf 7315742763)) (lf 3342691)) (node (node (lf 1026913085091496068) (lf 9298276029010826690656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728595) (lf 8707529812508821061644) (lf 1728595) (lf 1728595)) (lf 16846315699) (lf 1008901984982138926))) (node (node (node (lf 4630618117) (lf 1080980466318344216) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 1099000915631702052) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003407855819) (lf 7453250307880231714852) (lf 138003407855819) (lf 138003407855819)) (lf 2105583)) (node (node (lf 10738581644) (lf 7084387486198430908456) (lf 10738581644) (lf 10738581644)) (node (lf 138001394393259) (lf 1004418178241675324) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564517) (lf 7231970447087142141994) (lf 7852564517) (lf 7852564517)) (lf 3522863)) (node (node (lf 720662262378037388) (lf 8265069192104676802624) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 8707610875103090622472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484331) (lf 882808886426894396) (lf 16980484331) (lf 16980484331)) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 1098983321566609416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1744981) (lf 7231889365801174908940) (lf 1744981) (lf 1744981)) (lf 16980582645) (lf 1080969474624847936))) (node (node (node (lf 9597689991) (lf 7084306414808068325404) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357025861650) (lf 105014769352746) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718556701) (lf 7305757420083579682852) (lf 68725718556701) (lf 68725718556701)) (lf 8658067521)) (node (node (lf 7748434236364146507923) (lf 8265096200508301541416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 122608834707526) (lf 8389140541) (lf 8389140541)) (node (lf 6912794663) (lf 9003074050948594499626) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 1564827) (lf 8265096221399022469198) (lf 1564827) (lf 1564827)) (node (lf 7046995977) (lf 1098953083654111240) (lf 7046995977) (lf 7046995977)) (node (lf 16040911023) (lf 1062957271447371844) (lf 16040911023) (lf 16040911023)) (lf 107214061027352)) (node (node (lf 15637749927) (lf 1099000914021089292) (lf 15637749927) (lf 15637749927)) (node (lf 64327672045637) (lf 846753701128798220) (lf 64327672045637) (lf 64327672045637)) (lf 16577781943) (lf 864776894657298456))) (node (node (node (lf 2885804043) (lf 7600923335263932383260) (lf 2885804043) (lf 2885804043)) (node (lf 1548437) (lf 1098983323848310826) (lf 1548437) (lf 1548437)) (node (lf 140752589668512) (lf 1062939679261327396) (lf 140752589668512) (lf 140752589668512)) (lf 17248821441)) (node (node (lf 3691192343) (lf 8264961095818015064110) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 1062972121699680338) (lf 516151) (lf 516151)) (node (lf 108807751488355205487820840) (lf 107758314094640) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293523)) (node (node (lf 12953329821) (lf 9150593983432754987092) (lf 12953329821) (lf 12953329821)) (node (lf 13557596300) (lf 8707745983091911983112) (lf 13557596300) (lf 13557596300)) (node (lf 1153054011731837160) (lf 1099008059235991632) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1008895937198424092)) (node (node (lf 1053944578863022218) (lf 105013293318164) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 65426781003847) (lf 765693303735009300) (lf 65426781003847) (lf 65426781003847)) (lf 16980599019) (lf 1116985074618007576)))) (node (node (node (node (lf 1335431) (lf 1008911876090232856) (lf 1335431) (lf 1335431)) (node (lf 7315169293) (lf 1004413778584485924) (lf 7315169293) (lf 7315169293)) (node (lf 696345) (lf 945837291782946836) (lf 696345) (lf 696345)) (lf 139104664527037)) (node (node (lf 1433743) (lf 9150593952646429409308) (lf 1433743) (lf 1433743)) (node (lf 1499305) (lf 1004406082942500914) (lf 1499305) (lf 1499305)) (node (lf 1990819) (lf 891803991053746214) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 14698111115) (lf 8265105215404137693238) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 6936714436824497684488) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1099005860212703280) (lf 15906726091) (lf 15906726091)) (lf 3375473)) (node (node (lf 56628540153895) (lf 1004384089891045384) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410953392339) (lf 6936714439023520940044) (lf 120410953392339) (lf 120410953392339)) (lf 112434676557187077582389332) (lf 1116988376039227438))) (node (node (node (lf 9463472261) (lf 1080981565829988376) (lf 9463472261) (lf 9463472261)) (node (lf 3288719401) (lf 1004400584578973734) (lf 3288719401) (lf 3288719401)) (node (lf 999919527894007962) (lf 801730896981262372) (lf 999919527894007962) (lf 999919527894007962)) (lf 2056431)) (node (node (lf 3422724115) (lf 7600923341861002149928) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 1004411581708681284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 8560136020396645777450) (lf 15638241477) (lf 15638241477)) (lf 3326259)) (node (node (lf 270351) (lf 8855392024062220468288) (lf 270351) (lf 270351)) (node (lf 4765294601) (lf 7305676339897124077576) (lf 4765294601) (lf 4765294601)) (node (lf 16980484325) (lf 8560181066288524214332) (lf 16980484325) (lf 16980484325)) (lf 3391869)) (node (node (lf 57727112241189) (lf 860278797688422412) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704933397) (lf 8707628891700623392780) (lf 5704933397) (lf 5704933397)) (lf 16980549861) (lf 1008923977362178134))) (node (node (node (lf 11208351879) (lf 8855193845887406506012) (lf 11208351879) (lf 11208351879)) (node (lf 16308920467) (lf 882810541734133802) (lf 16308920467) (lf 16308920467)) (node (lf 778331) (lf 8707709969688055742500) (lf 778331) (lf 778331)) (lf 8657969249)) (node (node (lf 46731190542357) (lf 8265105207707556298792) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557187741) (lf 1062972120894373958) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638257831) (lf 1044932977064558640) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 1826967) (lf 8265123242996786741326) (lf 1826967) (lf 1826967)) (node (lf 860169) (lf 8560090965708674318344) (lf 860169) (lf 860169)) (node (lf 62129722695761) (lf 9003056050843736145988) (lf 62129722695761) (lf 62129722695761)) (lf 123156241842200)) (node (node (lf 128104447385737) (lf 860280997248581652) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470319301) (lf 8560172032700990390284) (lf 134704470319301) (lf 134704470319301)) (lf 8121131113) (lf 1008892084880637976))) (node (node (node (lf 13624254603) (lf 9150449837458353291292) (lf 13624254603) (lf 13624254603)) (node (lf 2007189) (lf 105015977410608) (lf 2007189) (lf 2007189)) (node (lf 942183) (lf 9003056033251550101540) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 12282159239) (lf 8265006131814288850990) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 134153237332060) (lf 1564855) (lf 1564855)) (node (lf 136905372803301) (lf 108857020432432) (lf 136905372803301) (lf 136905372803301)) (lf 3490139)) (node (node (lf 15101075617) (lf 8855419057754612645974) (lf 15101075617) (lf 15101075617)) (node (lf 15839297676) (lf 8560181037701221892104) (lf 15839297676) (lf 15839297676)) (lf 140753663525096) (lf 783718705078321192)) (node (node (lf 3288686605) (lf 1098983322371915796) (lf 3288686605) (lf 3288686605)) (node (lf 1108007568553853078) (lf 882786895388868628) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846315707) (lf 927837185984806936)))) (node (node (node (node (lf 1597579) (lf 954876376337989656) (lf 1597579) (lf 1597579)) (node (lf 61026049810471) (lf 1004418176631062564) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120967193) (lf 6936723459416915230756) (lf 8120967193) (lf 8120967193)) (lf 1153060609606910140)) (node (node (lf 11745222791) (lf 7600842277067709333544) (lf 11745222791) (lf 11745222791)) (node (lf 2040001) (lf 1004418177570586674) (lf 2040001) (lf 2040001)) (node (lf 7315726437) (lf 882798990016774186) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 33537050976269) (lf 7822284280641524072506) (lf 33537050976269) (lf 33537050976269)) (node (lf 14295801989) (lf 738665111853760520) (lf 14295801989) (lf 14295801989)) (node (lf 15772246187) (lf 846774592655032370) (lf 15772246187) (lf 15772246187)) (lf 3506545)) (node (node (lf 96218610196615) (lf 105012487651336) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410819158163) (lf 8560027917512914272268) (lf 120410819158163) (lf 120410819158163)) (lf 13724936103172250566740) (lf 864793393975787578))) (node (node (node (lf 10000375941) (lf 1117012562409111576) (lf 10000375941) (lf 10000375941)) (node (lf 4362477609) (lf 1004413778718703654) (lf 4362477609) (lf 4362477609)) (node (lf 68725987057755) (lf 909817289648767012) (lf 68725987057755) (lf 68725987057755)) (lf 2023647)) (node (node (lf 10403094675) (lf 8855301938875533361192) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 1004418178778546244) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 8560172049193664806954) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 86441664369572614215221262) (lf 8265123235300205346880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 860231) (lf 801715503818473480) (lf 860231) (lf 860231)) (node (lf 7584210991) (lf 1098981670956695612) (lf 7584210991) (lf 7584210991)) (lf 3539325)) (node (node (lf 26940786647049) (lf 860290892316508172) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734814781461) (lf 891789696731316236) (lf 46734814781461) (lf 46734814781461)) (lf 8121147447) (lf 1008926174237950042))) (node (node (node (lf 7305658333200028598407) (lf 8264961085922410414108) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 1004413778987139114) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827031) (lf 8560172045895129923620) (lf 1827031) (lf 1827031)) (lf 17249050865)) (node (node (lf 10182981046450943836164) (lf 9298140890235679752232) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100906021021) (lf 115461539381328) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 103359462211632) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 1318945) (lf 9298239990318203011150) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 846751502105542664) (lf 14698537163) (lf 14698537163)) (node (lf 111225898279995991999184944) (lf 1062958370958999622) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 138549404860440)) (node (node (lf 3959808043) (lf 1004406080929234964) (lf 3959808043) (lf 3959808043)) (node (lf 134154714497220) (lf 76971988615180) (lf 134154714497220) (lf 134154714497220)) (lf 16712114409) (lf 783718697226534936))) (node (node (node (lf 7453250302387237781643) (lf 8265069172313467502620) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443023509) (lf 122608834625584) (lf 16443023509) (lf 16443023509)) (node (lf 1925349) (lf 846767993437683750) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 10330320810210796666888) (lf 7822347324439237607470) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 96718788228421268288176160) (lf 1099005867393450088) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117024664621465828) (lf 1062960569982206000) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408225)) (node (node (lf 1351843) (lf 9150593984532266614870) (lf 1351843) (lf 1351843)) (node (lf 1071978770998051014) (lf 1062924286098538504) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8255332403) (lf 1080956277062393896)) (node (node (lf 7315218469) (lf 860280998322323492) (lf 7315218469) (lf 7315218469)) (node (lf 8120885333) (lf 81370034864148) (lf 8120885333) (lf 8120885333)) (lf 9298289549712696230074) (lf 1080959575597105176))))))
set_option maxRecDepth 524288 in
private def p22699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbac6f3472d806637d238ec66d0ae5115e22b8dc88e0705e46db46fd806636e237bc65d1b790c061758300844b0bc4112446788aa119a145c2ef0515066e0bd819a84430bc4110428785de0a1a111c2f1044506260bc8188849f05f412746d785d635ca17ec2eb05f90c6e184831a87270c3c1c94391861e0e42215c457085519e636b86788dab1b5c36a46c78dae1b1a357c6d70d5d04fe381813e8d1b1c0c34646e78e061b9a364c7030ded001e36480068d3f1b2434f46b78d921ada33bc6fd0ced1bee37e86fa8cfb1bf433e46ef8dfa1bba38dc71d0e351ab638e86ac8e4f1ce439b46f38e721bca360c7390d811c2e3a1870a8de31d0c37846b98e861ae238ac7150e4d1b9639686e48cf71cb433d47078e621c1a339c7310ce51ba639886e88c531d24314470f8e8e18a2386c7450c511c2e3a0862888f71c2c23d47098e1211ea383c70708f51a4e387847a8d231c3423d413f8d2204fa33cc693027d001e33c80068cef19dc00346738ce6001a154c2ed055110b622b842c8853115c214437b88b20dea1aec30d06b90e561878394982f0f2c60b4e1583963852708c2f51c210c8618883209c0706047014e09830638226ffc2f51bfd381e18b8e069bc712dc6f14dd389c2374a712c1731bd9375e2c88dd69b530c246d44e2382e211ba6e3c45d1b8d15de17c85769b3b13146ce422f85f208ba11ac2f9046907a60c181e883db060c0f641eb830607aa21ac45d08690d8e18a8362870311841c0437f88c20dfa1c2c46107090a4e17b8292857b0bd415e42b785ea0ada15ac2f5056906b60c081ac835306040d441af830206ba0f7c18303dd0eb618b83ac874f0c5c1d341a78302069a196c31306590fe622f83f887ef117c1fb43f588be0fd212fc18504bd07c60c181f086570c4c195432786260c9a194c31306510eae18b83aa87e3117c1f843f388be0fca6c5c5451b1510e622e8438886f117421b443b88ba10ea235c45b08d511a622d8468865f0c4c1974d77897e37421d2c317074912660c18d768033126400c4deb82de37aa6d2c45f1b4915c60c085709c43151c2ba472f80ae06aa118c1a7035a136c11846a58e5e1a9235dc72f0d75387e6cd824c8adf151c2b74e1d82de0c1a70dc6850e510cbe02e84e1065d2f0e04f809b0049047e5ff8ce1023e2f0a70cc2f9012e15da70bc47d031d38560bf84d71baa00240d64e1389661412347c6d70d1d38462f982b69c1f079c15b4321807a0c82706c4d70a090ffe20c841107fe20d22a1c5430a82126a6f9c4d70a0124962628df290ef18b431a861890d7249443b82c110d5382e67a8c05077e3432704c3150a3e126a00cc48b003206b215cc2f50571381e06183aa9c0b137c701c05303590e9622e845f0749137e26f84db0c8d09360be824c924b0b1c16689249c03083c10c8b949bff17cc15c43a9862e0ea26fec03900d137ee18984d5065530be0c084d703511a9e61786a685770bd415d4d778a3e01f40f7423385f208ca5dbcdfb176e2eb40fc8bd2976f35dc0fa8bb69bf72eac5dd8203178d36061068d809bf308bc6fbc54f0a96126a36fc6fd0dbd1a1637e86849beb0c240908da91b721b84343c6c90d0d37ce023818e9be3121c24485fe9b1b13846c6446d8cde11b26f7c66f02ee0c1a6f6c097015d37ae1728de98cc60c1a6f3c64f05f937960b983069bc712e42598c609bc317b432e86469bbf0c4c230845f065d37360ba8dcc9bbb176c2f086469bb703f41e680dc8d6315f41e680b70b3a366c12740b38e621ac2056c0b3028a02b26ecc0990155375e06683ac85130bbc1444dd58972063a6e9c28d1b193746020818e8d171d0c35345ef8e721a2a2f6c5ef0bda126a6e7c1731b9b025c0584dcb9882320c0da8b46831f05fc0c741ab830206aa6c6c1811b193726082842a8707118405183829b8f17d41ce84389b8b1b4c380c7030e01370e0b980b09b8300fc05e80249b7f0bd42fd85410c8d36f62d6861c9b77025c0b980a89b730f5405b80de9b6f12940c44db58a8e15ca6d9c1790d2a06226d8c5f30c8d36be30283d30b3936b6028804f014e0ab40ae47138e5a1c4a6d5c6070b3919d633a87270b3936a6256803307aa0c6a6d3c56b0ad2191a6d2c5d101f60fd26d1c0df1b431a6c341c7150d05367e2a285728aef151c119446f88b611ba2b8c4d7039e0a3c02d81ac817f15c43178576817b02fc05e815c9b3b12dc25e8c749b371ac43988722870715441c1462385f208c2310c6210c56188a6ccc461070530be3a187168dc71cc4371473386d631ba376c50f0a1a30ba375c6750dd91ace372872d0dd51a8e35187330d65365e39986a29b2b12e426284bf1aa908b617c822c9b2336445cc84b7173d1a8639886a09b270c441904d91897213145eb40f581ea03e401240f781ee03cc012430785e60c1a6c7c573096615d26c6c05d0359362e22e835f07051afe35f87430e690bfe17582fe9b13019403380249b0f36145d5821719513616105820903e62eda6c1cb95189208146134ba398f2312c1088ba29793085c1058bc89b0308440fb8cb89aff104c20883fb1071096e0c0848904b606ba6bec6330c56043415c4d7b9af633642ae8d2a9af7156c2ab8cd69af3015c02d815c982f0ecc1e18c169aef08641078203175535d6101820f042a309a6b9c16b05f9) (ReplayFast.packedGroup 6 0xbe428c8f1e8e831d044dbc26715911d065198abd0af609841328aa713c20f043a04521936e3c2c50c8f0f14b6289452d8a1103e6148450c834714f5296e4db8f0b142229840f98a82944b0cec52d4521863228444db8a670a422892533c9b71e16284410481fd149d28964db8f0b142226ec0ff8a6a8a430dac1b3852114d5286661789b7151a28440f98f0b14cd284670b8a11039226da508cc2f144a26dc7878a110676286270bcc2f136e3c3c7768e17144a28441a189989c2f385c4db4a6b936e3c2c5358a7b151e293c1b581fd137929ae4db8f0b041207cc79489bb06d629aa617c9b705ee0be40e78c2e9e5307cc7858a569e4f02dc05c8a071466287270bc2f705f2069c00482f705f2385c0d44f0b85ea0bdc17c81eb1e1607a2792ca5703f62a9a791c2f505ee030412f4f218e2a166a78fc07503e1148631d82f50c8a0bdc17c8f1f090e14840d7801303d13c7e17a82f9041607fc0f58a4e9e3b3bdc3a14f1b8e461d0a78cc41f12e93c462508f109e2f101c4c24f15895e0622789c459012204fa6d0c0b71b413c462be8a389e1f0bdc17c8f0d89c201740d74f0b890e004c0d74f0980aa0cb2783c0710a220d72782c6df063528e62eb83cd0b3528c608e860105d127ee2ea82a2936f28e44fd8a31147227ec7818f01136d28ce17a82f7019a164412f4a31946207cc51946af8a7e088c35786289e070bd417c8efa808f011c2628d929493011c6c94a39946609b451c8a491e0207d45184f0185ea0be47334a499472083c5244eff8cf61a62743c0451d0d3bf625b8d929df701d40f44da181ba36843814ef9806203746d081889d0f13047434ef78e2a1a6a4dbca49042e26da77ac0451b253bce26083209de315f42cd4eef896e0c82776c2f705f23bae02981a685db0bb42f4870a8d731ae4365458f83060604117458b8b1e162a774c5e90c1916d62d285b51bed3b9e0ba866b08dd04ce045816d02653b9608c85fd0871388e0498095004911b63338e2282ef05dc2364ee38b9e0a4a760c2d303be39aa00cc09700323b046e74ee1889a04a2361c6bb0d853b7e67c833719e13af668a8b87037e31d246ac44d11a9006614a829d1c4a01d40c1809702e63af4183862b0c5e08cc00c8dcf006e014c7018025090e07bc0888edd84a60ae275ec29d1c4a01d404b82d50a9607bc2438ebc9b8301d40c18dc09db7111c222897092bb0e344ae4881871a0e1c4404d6b8a4e35aa284c1650a113b6607785bf05153b5e76b82170422311a76bcbc504162e7a76acc751a2a08245f24ed39d9e2114768c40910693b3e205842112fd103e20e841b081e20c2766c41d08361f6a763c41d1d8d3b2e21f87dc9d93179c37f4ec78836100c41c40cb8196031c0ae4ec5807a01a2761c00b002601a2760c623045a153c14e82951c053afe1718de89d7b380c6e74df58cda36d2073c4f9017d021e07381330262021c6fa4d8f8c5617dc2fd8d8f09353aee426843f107d3ae632b85270bce10fc3064e8983da15247444eb78712256275ac08b015925761c3895c9d67154405183849d6307f45014eaf98722eec0fe8c9c9d5b0aa475482fe9d570aa4754c6c10d993a9e03a8e958a3207b271dc16b1c75142608185eb08820aa474a81288a0f141c23e85089d4b027c0d182329d470e5c1fa4e9b8aa23a6a750c51d03dd04e609c82a88213179c30640e38212038c0974e9f81f60fda74ec19f0a951bfe32686fe9d37028c1194e99870612647144e97887605346cc4e519ca204a274ac68d0d892f7e5ef820918d53a4e270805d065938a60518e289d2318ec30f4dd98116376273ac2f51ce93a3e01c8e8d9bf20092745c14d01613a2628f8d989d0f0f746c94e3582d638d2742c2ff02523a0e34686d29d03068c12c80249cff19b46f24e69820639a273ec1090216009273dc11102b939a61658e689bd305cc6f44e7983be327273bc5c90c8d39d62fb82b90b17162c3234e7382de19b41834e7185a2193c17f4e6f889a19342334e6d8c6e0aea735c1031cd317a41544e678a3207aa732c4c11b252ece1048bb29cc719ac7114e618c9e397272fc66d0ae9397617f860d0e4e1b32073c08d01ce04ba72ac6591ca9396e33084688a9708b4119854b03dd39665ce8bb303e62f0212ec5f704b9395e04a80b084bb044412e82bc9cab390c39085629ca7046421d4e518d1e1cfa727c175013202c2215c2171765041e083842a9c9b014c0d54c7b83fe31ea37fc6ff08cd392e26b81aa9c93043c21d40ab829a02aa723c5e708553916045816d1c7d189e04580ae8acf04642fe843a8ac3159c31385609c87058c720c65905fd38fe04c80ae9c7b025c3114e3b8cb60bfa71cc5370b6a186271bc121180138ae04b8e2a9c6b196c17f8e339b8a119a718c10302511b5e32d86d68e431b543904e2f969e18145a64e2d88ce1c0438f4e2b8a8e188a714c5510c45389e25b84d50a09383e2f384288dff183439386fe9c0b06f46234e01811604ba6fcc04f00a205726fac0e3004919de33b86909bcf12cc2804ddb827e1c3a6e4c545070936f61ac85e708ad36e661d84ad189536de1de8bf69b5f151c1174d738d8e1c12118c18104611d2617c8df88e8f060470246b182fa1ac23a2c0271bb51d0e2538dae8e8312bc6d5473985f2383a39bc2151c0111b622d846c8e63)) (q (ReplayFast.packedGroup 6 0x101441240d981b22bcc22d845d12ee1f540a4815113f609dc09849fb84e2036606c89f315fe2bcc22d845d12ee1f54074826f13a22acc5768609077620ca06ccaff15e6116c22e89770faa04740a4815101a20f4c098826104da0b845518a27016e15f401884af01b219fc341868501661a6c394824d0312166c14181b113f5284622f845d139927fe22f845d08c20c9c194848700260d8a4bbcaf30c7218c40a4815113fe284430e8277026225da508c60104c2185c137826d15462bfc4f98a27016e15f41e984af00620374503ce1b0b3927fe31c863113ef187c1388618908305240a8845d107e110421e87db10620b9c0748130907b116c22e87d50292054421f843d106603a470047d58faa27dc41e844d108127de2208447108d25de22d845d0b72169c1d28aed076220ac41684410fa11a5e34b86e092a3116c22f845d08c225d44bb838b12a127be32186310ae927a62ea845b08be107c76749e180a601a2061c0c30759274622f845d13a126564ca89c893af161c1d249d181860e9a4e6c3171bad272e141824c9373271419789b893830154194499588be118419a89c5069e0ca402a8994937f22244ddc43f110526de2fe81190575201e16882cb100d26c632785e71cb915fe2bf85e9049d26be16e8dfe8fab1f5476587d693430f5c19048f18cbe36c2055c141015523b6333846891430a940f746ef8d0a1bbc06e8393881a0e4a026c04d0335219616e81ee87a30f441274789838a312a35bc28d03591ace790847a8d2f1a1c06e43bf8b6e186a134cd970d2d097e34e86df006a0786258831a80df012c0f0806f04be09a435b89be84d312c401a83af04d228944324269896200d41d78268854f093c37e82cb0b39097e0f0827107d101be0f083af0096097c54c89c113c201bc05b852104e22b242be8a6b114101be4f08031154e0a9c03784ab0d662b1a153caa71532278405b8031075e1a7434280df02462b020f0c2a7077e07844f043d181661a520f0c04b03c20f441e98ac083c327044d0825f153227044768f0314ae02dc17a82f911e209c41258ac9095e0be43c482f511e200c429088a103c6078433b49a19e06295c50c8520914300c425788a1031123b67818a570a420bdc17c8a1911d90f461388ac8877f0a9c025825f077e26c41e884b1006a148451289af031119de0bd8195032e19da1e8c3d504e227321dfc3bf13420f444db49a1877e26844f749b7879e09c44fb49a187aa09c457b491382c63a121dfcf03077e275c7818a53016e12c401a852104e229bc2be88a1031206cc52748a185ea0bcc34e869b0d0a1c5406f8a310b390efe48983bf154222841a689a0914329cc29082f9036608740ec88a0922726dc489827103e62a4a489c0b7096200d4184852102f60bd417c857d144a06244898195032e064c47881e103c619da4dbc1f313b5244e17a82f705f2244c0ef88ec923f02ec2c08394854f012c15389bf123e3c0c52a491f923e07fc55a49b39e261c3a48fca1114aa07cc53b48658a4206240d98a76854f012c15386b783f608544dd8f0113950a9e02582a70d66085456346b3942207ec52b43bf868e2a72153c2a7077e07ec78189d6877f07ec1e88f0314c501be2908189036607ec03742a7896200d4134c52103f628940c481b300df3c0c527404b84be28344d9806f140e1acc4e8826904ee28b41df857d095a282c15380010d6e012a153c2a70afa093c05987230b3a1ade3048a208d67281c0a3814f01a20a0409886b28d27093c35b86928d670f2c50582f505e63c0c4ff82a70d6616e443282cd123d1ace17a82f30d6621b416788608d670bd417982cd05a6249a037c25f141a281c35982f505e609bc13889d1145a02dc019857d136e1ca434280df023a01bc17449b7895a00cc17a82f30b3a1804174811d01be1a0c36e831a80df28b42be84ad00661804025c59d1e0a1ca2003c17b00de012c00346b384de09c44e883d514590efe1e78a2084bf0efc131825f04ce28b212fc3bf04c626cc12f82699e0627fa12fc3bf04c628344db89b304d23c8c4e882f505ee097c05a8a33143a0ef42bd89e90d6628a45308abc84d328cc50e83bd0af6123c52d89ff04d228a456f86b386d2288450a80710a2210941ca86b306b92b7e793826513a109a62478a5b13fe2b7c4e882690406282a56fca33143a0ef42bd8a670e5216743038abd84c2282a4f4ca670e5126de1df89b7095a098c50649b7877e099c1318a2c877f0efc25884af136d26be0d989bc8e8300d43a043e582b2051c05743bf957a09941df8adf006a27a41f289af03121a74533c6df1b5126be13389af06922b9a1f2c9e9006a28cc13383e515d6299c57e43e582aa18cc0a3864103b20fd41f2846f185d299e5338188985f0f2c4658403119d27a61a289e895bf14840d989bd0a4206cc7818a4f03f6098453b4abd84ca28cc2908abd13c200c44db8a67031229ae0d98a7a94cf15ec1e080b90d2a1a7434d86e90d0a1c541c980dd081a166a530c3c10af636aa52dc2f505f23c7a3a0ca2503110efe1328741077e0d1c4f443bf8e8200d429081b70e0628cc1df834715bd0efe34e86df077e0c6a512cf050d391d064e08521036e1d04381803113c23c0c1348f248e83270434d8715144a1d045634a259422295c0f98a7a9433087453d4a1185ea) (q (ReplayFast.packedGroup 6 0x62434d8715147113b651e84a10d2a1c8c33c80310312132c55b83d509da166a23bc03b00d110a623b84290ad920f61e0859a8d6f2864566830d00ea05f6059817d0e0e093c28588a088ef28b451e899308ee11c450944778cf228f40e6805308be1174252803114fe07040c48695016611dc2bc8581133a0eb400680688cff23841c388c68cf328f427283b504f515b622f84611345132e01e835a88ef0a0c1468a9b016e0932238ca3d03a60f6e01d89e084ff3bdc0c4406d87b6132c266827f0652175c31f84e50c62178c22e883f08b62114036884110790f6e26584cd09920f6c07e8471132e10a650e8a3d039a014c35b43db899a132c31f84e50c6209fc2f183290bae00bc13d899506960f6c1b3806d0ada10a2238c4cb099a09fc19485d7135211c423b859b0e4602cc26480fd132e287451e8a9b132602dc4e5427f8996133413f899d13ae0f5c4d240dd8062037213fc9a5071e26a426584cd08e211dc264815702a209d413b826704e219e413f80cf006202e44e180dd0cfe1a0c059869b0312070c4cb8a1d147a2a6c4e5899293870c44321815b01fa265c50e803d147a2aac0c081cd00a639341098025132a01d431149b984ee0f824d6c7130a5126a626584cd135a26a419449ad878a01b24d4c3af099613344eb899d076201b24d2c34b07b5268e54d832f146d267622f846114860cbc568499788be11844d1832f1339265622f84611371264e0e68e028cf3117c230867893130dac507497980ea07b24bbc995138525660298ec48deb1174230807706c515fe441889a833726341c3895e805f001c0178a1903361bd41b2857f12b21a063408a5892eb1a0455d495986ca001c3408a0f04f2080455446f58dea25640178a19040a27624acc6f5033600bc50c8273040a28024aac68f0c51254630285968deb001c37a802e923f15ec2cd46f593fe0cfc56b419b805e28640cd86f491072624220898c8deb085c0fe8a6c8337001c340802f06ca082453e4049899a01240de819a8d6714640f74681869e0cd41a3867b959e28744d34679899a132c4fe832f142500be017827a8aff278c2bf89e5143a0d3c4cb457f866a278a13fc45f08c2133426589d5065e279213dc00713d60cec4f28a1d06aa265a017c02f04f609fc2bf8679000e18c431f85e30adb28842b6842506ae0cfc4d48a1d15a119e613d802f04fe15fc51080070bae116c22f845d15e2109420d840912e915fe0038357067e269450e8acc8853117c23084cd099628fc1978acc87b7117c23084cd099628ec1978ab684ff09ec01780070c6218fc2f183db15722b2c2eb8429147609fc2b6c45b08be11744bc8985080e20fa13fc4cd02f6175c1e284a1061a109455f80c304fe15e4359442988be1184197833f156d0f6e1a58006876b00e41adc1cd13c10ca622f8461149a0cbc56c427f88b6117c230835b12b2255420389768187117c22e80c284f7001c06cc357067e26ac50e8ad2808b011425e8d9280db117c23084cd099629141978ad2805f00bc03680d904f509f628c853884f702041b740d989823bd2036c9d7010205240a8845d13e2279c09789ed084a01b41d8888280db279c4f889d713da1094040845b08ba04944ef806d12ce11344b5861713ea0dd410b84c11492274a036c9d7076227b2017c02f00da277c10689dc80db09ec4e9820913b900be1ed83dd075e001c036827f141e288c50f8a17094600bc18d84250db21ba448f826b141101b61ed83dd075e001c01684a5042609f45548ab1155e2ab4212831b0db21ba448f826b152d001e00383291589001e036800701b2190c31883d707ba2bcc57689f301fa26b450e8ad507d60ed41b3836b15ba15b4571842512a10ed6036800707ae2bb406c83dd13e603f44d68a1d15aa0fac579845b08be05240a889c9025e04841c9c41d111501b60038329158a1304512800706522b1426080d901fa0c844d6400780da001c5628aff0c7218c422d845f07260dac1da439388160362036c0d908162bfc0038ac5072627243188a5300da2b7431c845b08be0d941dacaf315c62bec30c84650c0a2602036caf300da0c4422f845d084a2bb46eb8a21154627cc05b802b0242037c340867b01050e4e57f8393079a27ca1c9caff14420ed4576400795fe001c1d789fa800f001c019803513e609cc513400795fe12b418d86dd0e2a001c2bd859b15fe001c21480d90af612b418d86d90dd202e41c9442995fe001c2bd8a53095a0c6c36e871513e6167457984250c0a2b7457d8a1906d229a450a89c8800f294c57f84ad06361b7438a86d901661b8406c899308be114c22e8aed062e375c551857d000e27cc4e8859b15e62bfc2be80d9081a107c22d845f0b3a111c074888a800f15f434384ad06121bf405b859d0b360584082857f049e09342238429059603bc37a86f90d761b1c33c8ed9000e39aa529c0d90c62116c22f863f08ba178c5298f1712f1294e22d845f08ba103478c4a318afa1672516c0551bbd27ee1ea83bd13f627ca50ec45f08c2270233ac6750db90ca61948a1c92d30e2c4b44a259dea27ca510c3d913a128761998ad49113116c22e888912d611044b84a1988ba118403e851f06c5285610081fd156609e4513469780661a5c6d449fb93a22bb2194c45f08c20d341948055135925de22d84611042) (ReplayFast.packedGroup 6 0x190c0098df915ba0efa56fc28f0359299e5338de295bb0ab42a54aad98ea2ab4591477b8ef62c8a35cced90d720bf255cc17508fe11f46e68ab894cf0d14637477f8efe299c63a4ad5855a01ec2a5477f8ab21dfa564c6d505f92b1603a822c957f054c0544abd9b9e2ae60588aa38132154a54cc343069e3522261cdc50dad0c26136818c8563032c1d6418d8612063415884b50986083c62a42b1841e0ac2533c55b18d90ac615886370c5e186c62a8c59096e3134533862f1bca18bc54c8aa311d208fc4a54aa38c0a314a550c0551bf52a661218527048237944614a6783b22c5c35ac34918a1131614f8506856312e4262847f04e6084410781f917a2350c6988c0b196e268c13182a51a4215f405b86b4831b0c240c684b5098631d20c6c3090562063463a81d916463674630877b869231ba1dfc09704590ac631b862f0c360c2454c848308fe07d41df8aa9186a01d44d18a5b03da30943bd8abf0562094c00c8abd047e191432188bf03722c8c01b80a71d191dee554862f0482022c55143bf83ea083423f84b9077e2f9466682410ef6268a35ac24f14ce1ad254ccd410972315a4b9c243047623ea4afc8e7048623023bfc55d18dd1a4e04b816d016104b60b6812c877f18bc1df86930ef7098c55f46938c6e18bc54c8aa2877f0efc47482c911650efe1218aa31c3a230c16488ae861318dc31783090aba0efc349818d041e0d1c62684c1063a186c62c8c530c0a0f144b946938aba139423f847d0c6e18bc0c68c5703ea2aa461a807503da154411481db068e318426083670c3631e46398c690c12257c1bc8c670a4b015419543bf86120efc292820f08fe1a4c554836715411a4e1a38c4c8a4b083c31b862f0986186c13984c508fe08440fc8ab90a4a06ec5d28263158914960fc8211098a15743bf877b11d21494349834717951a4e13984c3098a11fc24e8263158a13341a38d35195e301c68d89a30afa02dc1528692958b2fb46458c9518fa32246d489a30afa02dc36c82a50166093a55cc4c514b62ac61a38cae877f157431b862f1562315c0fa8aa9186a296c61281bb0116215c16983bf11d12ac62ae847f0c6e18bc26284c304e6186c55881f504c62ae455f89a3158312641b84abf8c6e18bc15c8141021a0c1c55e823f12960b4c43a4abd91d20b3c45f4ab997e6333c6608cad1b5215f405b86d90dc202cc343824f058e1bf2559c57d016e093a558c4c5068e34ca557c55113a92ab61a18c6695532aa4107820d17412aa65cb821118ad296e23f847d14b52a8e1218de515392a8631b862f0c3e314c62b855903f230a403a89a303da08a460f81bb011623a442b84471ca6237254ec8c305a6213a54cc10d152f098c15c4a6f869e2f62534c16d0151298e05b824c86130c24531820f14d129ae6a8834f170129a663784c503a6353c1a78b7e94c7314426281d31a5e0d3c5af43098612298c107820d17c1298e5e782111a79296e11481ab002607b2184ca6114b6298c1528a590612083c64681bb14d10c2603a849d193231bc26684c50986353c6b7827304c60c2460a8d29016e36a42be817d0db129a624e8c8d18a234f40bd84cd0986156469f827304c61dfc4748c091a3a149405b857d0d25298e23f89a314b1298631b862f077d296e272847f08fa296c0d585531c9a015c02e838106ce274252dc22914b3296410781f51995296669e81f91965295631b8d8e94a706147404951894e2542526c43f1d9129260188da0948f3b5c76a497f82ca3b823a3ceed0e8d0ffe1ff897e8d6f110435b4a4580620622478c2f511e1290e1788f129483110476d49a5859a26924d0c4c1134128fe0b18e709477059473747398bf61ce24f5c03b13d528e604c8dc886530ca45234a37853a0ba251ac20703e632da516c141029a02ba513c20703e632ca512c33b068e316a3bcc239046e1de250ac10d057927ee2a581e893eb174474f49f389a2134c32342898b7e0a22039c07500e6188a4f8c39713cd27b605f836b015927ae0eb8dd493cf043c21c49df82e211aa4ebc63d0c6e164c2a149d589b20caa4e8c9df13a2275c1a189d493a3277c4e88b6906762db24efc9e713ae277c4ea49e793a22d9a4efc9d706aa35124eec299054206a24eac9d51a99275e1a489d693b30cd41a38c6293af0d3c19b8d5c93ab0d5419e8d4693a327445be833516e527461a3833116ed272e13282610261272629081b50366267a3aac461013205723a9c7530eaa126a4e1c5d51d9e3b423dcc7b9080e1f024dfc16b02ce21124bfcd7f108a35fc200897e8a93152424d49a98a4e192c2b149a58486390a4d1c07503dd267631786370c31265632e85e2914305d4057484182da376237ac6430c6215ca35bc10502ca04a2126c57d049919e619f806c8adb02e405b8a9e89db0484238c0311b460622214c9bf11090ca6036833b14810c3e0e9806884f702dc2be8e1f1e2101b60368357132d01b650e806d04f609d4509427b943a09ec555820714fd09ee138806c8187082c51a406d8852122c19480c3143a01b2061c45f08ba15ec2be899d1bae15b2036c471142605e451e805306521284214848d09161224243806d09ca13b433c802f04f6265401c80c30dea2674566830f0e0e144452e8075004a02d406086b70ad919e62388a13065200c42508a7f0382)))) (q (q (ReplayFast.packedGroup 6 0x330c19a8cbc831b063455c49d993b231725eec251135d20de41b81c503822c725c6c14b05252b8e0b282c71c6120de63681bf16f91b5e32d8e330dad13ee1a7834318b509a658e8c5d069e31b20c6c23b0486107447b40d3890a034c14e8269090a0634104820b08fa13ec57185510a4a2f7462c8c2f17c909a662c847d09f612140698ae30aa2149404b806700ca09a40c681f3041606c4241847f0c8a190c0538b8d00ea268c6e08d890222032c0ae80c501ea082c6448823106e0c8c6b18d5f1a4630446b08a49068e0f046a484c11ac932261218811102a0e241918d5e98b313ec24281d901a52bde14e894192822ae611d82430fe9250640c82390ffd13ee24280d3053a1214069818d030e09a457b894103b613ec62c8ab918fb210c20d884898b32bdc242818d01a609a44a0818703b613ec1218ab9102e302e20d881a9283082c0f98940863700d418d426988fa2b8c2a88485031a034c10581f3041209a4605852503b231f462c8be498fb07341df8067012e1214241847f0c8a190c053807513463624088815d01ea0a8460c841d1d9d302e0c38c0b1282076a605c4fb15722ea620e8b8f8842262a571c485031a034c10581f315ee2b8c10481d917ca0d445f04ae383b211fc4bc8ae306a2333257bc485031a07cc1058af6971b3334663833b19952506114894095ef11fc4a08979015909a624280d305421214069829d04d12b8e4bc8cca84d31074121823b090a0634104820b040e034c0d881870906127423e8c9515c6076c0328b8f0aa2025c1df8525171a029c57b8269006215740c48c9b1816358a5c6cba917a62f74137804d171a1a840188db284d3120c24e80a715ee32646af803104d12e3e242818d041207cc105847f18fa2e3a571c243047612140c681f30416034c0c381cd15c6322264ac1d908422ae44a24c8d871224ba645c08901ed2e3e5c789791999322655c88f698fb090c11d84e711f52fb62dd8bec98f303240ae4af78c8a190c6e08af698e70d5465b4269809a09a40c44c5997ba30be19d8be0960b2c145d8834317692e3e5c78be4981709a40264ba1866e2f72597c0350311250659e8ccb06aa0d244a04ae383b608a4665855d1999296e5c38d55066e358a4afcccd167a0d3c660404d899e0132069c0d312be05cc5d2473182c60b44398495f81a606345d0895e8de71bcc366495f831a227410580d3031a154404b820912be228433f8be092bf08241218551116e0e245f040d381a606343178173060e11fc23e80190aa6026455e8187053e09c42838ae3098d250666684b719810f460828e510211034e60c889d031a07cc105808b185e034c1e881c1036608fc0df89431282257c6058c9a92bf18dc321862f0e8e0a644a4841f1031250659e8a5b165d0f460c6889d011630bc56a80d38aa207cc10582430482257c45e884f01a6025c24186450c86021404483d1032225040ae80f511731f8c20388b887a3332c52d8c9881a711fc24e80a70fc62dfc665802913460aac1528d2904de09c460a8d6f0312034c2be83d0985f22742a881f30416081c65c8a5b192606cc617867f1a7930be69e895f8486257a60cc62f08d1255622a895512fd304e2ae8d3c8987130c51d4ba18366082c6c2820914b62ea25c7c55d17c12e365c68559171d2bfe1708e1c95e3040c2f48af095bb0cac04f822c955f302402e8aae954737b45514a67822236224afc8b7071622f2414c05b03591316204841510510c264af823f04822522181caff174106360c6830906060764262418d86120c0c0c6826d1826076444e855109ca2a8456e8a67066608446c84c1386120c0c0ec889d031a302e0ec8c12974b11fc23e8e2515472a8c0574303831a09b460c818d061209b43bf80a5014e0c0c03381cd08fe302c4bc8afd06a22e92605c4830c8a190c3178941077e057403a80f508de0a847638ecf10852fb618e84c695bb2e6c1088c66860711fc0c6830918162b74181847d0aa602640578bed15c700dc034805515c52fb60c6826d17d92b767128037012e0c0c56e4c0b831a0c2444e809704da302c60cca4706a21ae2609c0971817029c01b8add93c22b7235ccc6f04222e72184c6b9061212dc47cc8f906a60d1458c48f998ba0d3458e489d91f2090c11d824111392b56470841d0fd91ae6184818d15aa1ae2573c34317352b5623f81db08fa2b542a9809904e2131c573805d052e06ba5f9c11905791ae60c68bf30d72302c47c46b98032025c2a88bf30612063423f86b9077e18bc31e80ad0162268c0a182ab05260a8c13885e298170c0c55e4ba5974a31d247cc8f9117e08e44524c0980ba06aa588cb1103762c8235cc47f15721ae433f823f180f24c41c3894295bf016c56f4bf386121dfa5f6c271098d2e8661a81f717412e960fc8c3296ef31bc57e821113462e72562c09b15892db60fc8b1295ff08440fc8b928d7331bc57e8211045225e45ce46558caa059c35c4afd98de07e46184ad58aa2076c0cf822913aa2ab655681f9186630c41aa8b129283053456a822c926f24dc4a0844312952bee4a18239121923e611f823711f12bde57d8af69387270c4b74afb8aba156c60c4af7982a15646094af39d8607b2578c5bf01de376a576c57102b92bae029805105252b9e0568ae386ce0e0255ec47f08fa2af256ec0690c8a) (q (ReplayFast.packedGroup 6 0xb5475f818d08221fe2144c091010e038c12e87df1cfe0b5475f82610fbe31b40478653031a1d343a785430fea10143fd425d900208dc3f7418d846e1f243f086bf0fe1038e14e8091010e3b9c3f1841b100208e440d4091810e18bc0718793046e024412e889d031a239a13cc1411d150976048879304720a740718949183204fe20f8942812304fc0488793047231b4731841d128904fe04885450f26021c09f8793047218bc14e8091083a11a44a240218046008412e8542827f08dc6918859119239fc75f82d502c20a5447588b5115a3b0408180ef14861b1206ac41d082e25ba048c09111fa0352078ca2718a207d461840918f2608e404880d5051203c4074808b02da28b409740f18c5e11a420f887281ab1fcc773881081233b9c04780870f2608e406a8545114e107c49787ab0f5a078c2a1809108b2251c0b082f101e2248476081030d8a0a5c09f80ef122903c622c864902c20bc429d827904aa24fc3fa81050bce03c449d48a781aa20463c98239083e34720c6c46903191fce773818c8f27021c210862f083a11a4487470d828626ca35fc44d1d821afc36282110d1a2b8a35fc2d31d821afc77442ef80260caa144c177031b3afc06ac18d046e14ec20f82890a8a39fc14e80d511c90a2620f818d046e038c14e88e084f304646e3418d8c5e05cc18380e3010e023c0858261083e1e3c3c98543083224143fa840d1215042e20f890c81c7021c11d824101c6229c14e897281c73064043818d0476090420d829d1145021e2a38cc9010e038c60c884281c7021c00c8cc90a8e154404782431036205c3fe8e5b10220e2427388ab1ad6207204fc013013e152a043cc19010e33242a38b8e810f021c72d82430032332461740878486090400c8cc9011e18bc14484690e1e025c2a388ab117a34d43d6894502da022c05480e30ffa01946c484e70216291c0438279025d0a26121824100323324047862f0e1e34fc23485510c6e18f44a288730f5a22f449789470ca20b4c6fb84590a4e16a414b891501de0a242f485e71242322449f42898b7e0bbc31b853b0c7a1c2c38687350d7618341448447048e1fcc49f4d3f999200641218c191a6b251468ec419126933262a3841d0032106c4248cc38486206a12bc497092a095c12a8e9d0049325e0fc8c28976f36045db4c89873a09542c94c638b4e200a610c03d06e12cae59581bf18413176268850296ef005c19548fd8b7223f257ecdd1031e00ec0564af1822a07b22d2c5a511fb18dc31788fc9573054c0584a97811602b40578a2d01c604bc01c8e229367054c057490187320fd247ec5350c3123ce248855291df18dc317861e91870e741af84349157144c29c48a98b72267242ec51b12f1200e31b862f0c391ff626884fe8a9315342a447f784aa0ae23fac6370c7a0e642d485928fe70e742c943f184da2a5a07cc39907ea0fc407c832a8fcb0c5c18983f08b23061418b859109351f2e01b80688f23319419b8c5e8e1f060c0c083be8dff03d41fb40ff81fe2bf2363cc630366325a2dec38711e9092e1c388b6811f023c0698c890496151c05f84f91d7e1f7a047c0d31912092c0478547100608dc07387f08497034c2de853101ce092a344c07903d9092e2de8e5b01a6092c2a38677883a078a2dec24b011e034c2a385bd09f2322405f4629957231740f98cc88b7b16f411c8237118516f647e823f1151092e0bb80d31a3a3afc0698533017e13e4047824b046e239420d88ea8497034c77380d30a8e023c12540ff841603fa125cebf083a2442047c0d31dce023a078c0f10b7a26ca07fcccb03e631ba047c0d30a8e023c07f8cc30fbd03fe0698cc3011e034c2a380ff04931fac11b87fc81ff034c73f82bf011e15142a3847f01fe15a425c824b046e1f941c38c6d05aa1f2412487e084970afc3fb838718da0b543e587f304932ddc22681650bd2082c37f40ff995a034a047c0d31a3a023c069854701fe330c0f1c1e3046e34d20f1c8f7047e228a07fc08f01a6330c0698547083e348a047c0d31a3a034c73f85450a76107404782371986035617888c511c611643248c6d052a0b5442a88ab15e222c2047ce7f0a8a151c24e853b121e24043c8864908b231b414a829d05aa217447788a311e6058408182ef01de16fc2f482ed0e1a1c3c31486890d7604fc3638ed90512023c73481b9049609240f180ff01aa19da3f1c7fd0472205a3efc7df047e08dc3fa47df8fbe08e43f14d35847222f2691cd23047e08dc47d4d23914e08e44604d1d89ee32b2596c1c103662cb268dc0b908e12bc6048816115e1308e0e281b9037e308a667c1f316790c0e6c28302998713e46564cbd855607aa656c533017d3266664834f1979325607d829294c30b8c5304c898a66034a636c2e11ce530463ff82370fd92e96120823b0fbd2af6562854a861307dc5cc40d381a60c24608817308fe11f400c855301322af45d2803706d201a402a838098230a74184cc8918da0c24608823f0fd932261848c111031189e0b68626861331b406984b3097618f431785e308420c2263ec141087131b61508c1118da306463e4c6d854230443178469175131764ec8c6c9823090c60882410fc60904317841d08d222f2608cc19048630441508c59902e30be210894498230a841218c0b883a302a55cc9d903e6) (ReplayFast.packedGroup 6 0x3400a8068880b10143dc875a880b10143ab840d0f69101620f84050ea5034e29a80d29623360c6118d8703fa2f1a069c0d30a951b3e26884b70a050f262158b1117c207f4637424b84960f241e58c048d4b1a9410b820518551a965d781ff1731071e0e386a50d9d2afe63a8abf17c9348e6918d45067e3532691c34b06663572069cebf01a5289e007801700d1034e6918551003e034c0d58e5b0c7a322457b863d01aa1e4c5c78a269a5f01547624d239d7e007c64480d31a6a14dc6918a27064234ba69ac05513a934be31e8af7010e1eb2691c63d003e322457b82a301a6021c1308aeb00d2275466ac03d0f5924ce199834b068a3572438c93510e21104499427b9a1e344c66a827b17fd347601d8cca86fb13641be85248357014c0d54439829610e24e1c12101be001404143c18782270c7054cb39966338a665c4bf031d32ce61c81b718fd2c462158cca8353136c0d4493d880e24f22b1c6571c5a158a0dacb11036932661288e1099231fb420388d88803100446b442b992207fc2154c91973a08146184c8584ce0a4a611cd8303fe361a5a1cebd10cf2d340e18c488823219c2084b2d917a0b3442a4a278b72200a390c7211c8119fe33f8389071a2312390c721144d034e06980ac9623308c5968b1096530a8c593c28d050122a62578d188357136c0d545b79b7212bc2588cf4849733d41e68bf6836b06d45a5824b162906d60da8e05183906d60e181b51909154e07e8bfe8783382c1e083d519d9092e0e181b7164d06f62bd859c81c7038c5b18b17036e2ca2071c0e318aa06f460f40e3836a070c64840d3803e3afc2a980d30a8a151c42e85b7011e374407f8e5b03c6092c11b823f01c5092e1c3824b113f08e444f45b78b6e034c2a38553003e217445480891baa32cc6c98d1c955b2ab46758c9916852ab65568c9906622d12556caad168d34764908cc90692333e5a68b1503fe2cc2664c9b319e5331e0ff8c9e996732342db4c99867a0d2467440d38b6e007c268850301a6323625b8c7998f2322e1a98345168531e65a3834d19d516de31e85b715ee021a2dbc5530c6e18bc61780431152364c2db86188aa714d4289801f1d7e322463c82dd13460dac617889d0aa2154c4e84c8989a212cc2814c7986d6200c2d78087185d318e6538ce303f6311a617cc2f168e34141a78cea985f30bc1a38355168530be5a5834919e1304614982a28aa713645578552980f1d3c13c80b10eaa01625fecbfd16962d1419a8b4297fb3b7c1a1834f19d1154e1df8552881f0b0c2074b8f8546098464a4b3996722df620d841d0fdd2ce63f5842111c52bde2d789949317262c59a8b3b068e2ce24c5cc9906aa262a578caf116c62d6c1a38b5e95e32bc41aa834f1a5d2bc669883491a752afe0fe8ccc803f007c2a548b5830a22d255ccd41069e34ca208c41110e52ab619b8cf68d731ae41058be104121ae2329cc41042e2f022dec6530b7927de6238ca703fe34524d9cc9f03fe30ea497cc3d03fe3282490cd07194607fc62047ad8f5a26cc678833119f11eb66758cf7066a3412329cd75195207ec6244169925e05a22decc9d19ca07fc61c454b8c6e18bc4fb4411858e2482207c1031225062e0bf818b004905a60b4865284af0b34160886884ab301c1c68c8c803f396c12a8551081e0a8412b863d0e1e019c2a78525003e1bfa12bc40f054209542a8854f0a4a1c3c29b8e5b0c7a37dc2d382570e1a290a12bc067012e1c3c32286370c8618f404280a71b12095c0658592881f095404b870f0a6e14d4056836b010a16f4207831313a1103e2a88df718c60b742a587ad13a10e8e0e980ac84ab103c05680651cb618f4386825513aa0a845214255881e28b438685130a6a104429b825503d6153404c863d015a396c150879307ee0fd41be807f07461f063e0842108361d5a1d1c49b0746362220acca7178a07f4623440f86d6396c1508aad01ab103c06a882d082a2112556c5b9100609bc1f445bd854216f2533c6590601290e1fb8792944f19642b149c39b6e2ff24d9c33b068e33a24c5c349197d095616e893f04aa06142a4497396660d24659425585ba095449f46ad85161ab411149658e36157a433c2cd0582219a4aec6590abe1c847204945810a322a49fce1115e237fa497c16902ce058c3eb492b92560b141688866925724ac1618898922b28ec6b98e68921f257475b898a8d5b1ab435e46ff8dfe1e4a45ac8b5004923f620f88f681ab108406a48f3871a0e2441048b58c8a190c0628c78915b045453348a782ea38fa408c1cd05251f063e0841d0eb510461898410859721cc49082cb128d2006400855d0ab22dfa400cb7d0ab62e1a208c31508221fee04c8380898b025402f416982d605940b487ce882f13142058421082e2592262c4c510620ff441c41f18a3607c23fac9f50f251fce25a87fc8fe312dc3fe47e389b20c9a3f0c143157d1f264a588750596248a3d6c05d13a91e4e7638ed28dff1f9437f474f82862ae2329c81702c221ca1ffc3ff081e270a2dec4b30ff9104624588f280b301641954289999e2c8a12ec51b03d9092655681f30416333466383431679063603d815c81c716f447b4091841632e2043c0870122038c0c68ba518210636043809115ee038e77380870122038c124825d0512194c3ef8e7f18da))) (q (ReplayFast.packedGroup 6 0x206c168828b108a113412380970c46077411989bf0c9a1d743ad815f03420424056808105ae0aa441f83d10a12148c40680e703ce126c3c987b901a90b5e40d82d10985057e00c881b047e1fba084c143048e025c31181dd04661d743ad81d10aea02fc3168523021220fc1548915101a057c0f28cbb1b12100c41c83a107f10aa61c38d8b10490426226864d149a04241c3873d104a1b246de83828207213400c881b05a20a2c422844d048e025c31181dd046626fc32682f90eba1d6c081880d03ca090c11f88490fde02c46c481d1055220fc0578081017e148c1e841039cd2040c362868d015e02044bf42a988ba032c772428b848e025c11988a11b9a0a1e044835a848f091c60c8844848f0a2c42682470552113475d87db021e04ca123c28b109a021c2a388490aa220941c5865708c6116431b853b057e091c40d89a90a4e1c7c38b87190e021b9c3938a3b1d721f6c41f82d7101a3ba41768449050d0aa6145884d010e151c4248551104a0e2c317853b0552149c2b142a982ca05ac3ed8e1d10350a2e043854710921544412838b0a760aa414582e50a46158c0b58de910350b9615488ee85170aa414587db0c6e18bc3ae875b0c3e187425d85b51bee20c42c2843d107d0aa614587db010e118c15f82e5048e206a145c6370c5e1d743ad828b08961104418883f1c7216d46fb8619073a10d41b283de85170594043854710921544412838b0cae14ec2b184670e0a1b544d2881b05c6148c31b862f0eba1d6c30d85a714c237da123c8450aa220942a38849071618dc29d865b08aa26fc1758e3b1c6a1c8436986cb0dce091c4268ebb089a180c22487db0e160a1e4188e4913e20d6441c83ed06f5091e291875d0eb626742da80d482bf05d4422816d0fb611340b9881b059a196c0af80991b320d641af883f020a179c72386f90de21a3c36a8735025228fc108860c8227044c1cf8436844705b409842218a4226640dc8a02827b0b0c72181031d5504ee2fb87f68273006414f88310272077409d87d10ff2077c40482211cfe26dc417882b0ca214fc11d8223106604f41698527053a04243f3873b09d22592111ce7f105e14fc14f88310ca204e40ee8663193217cc708829d100a091c13387e7032616fc30d84e9050e148c4b286bc844304e43fc81df05aa20220b7c5ed1bcd04e614a81391d7e20ca09cc139105e05bc11d80190ff104f609d87d1089a04f4337882c82df201409c882f053a1f9c293864b053e006441887f909d2064c29f82230d4e157a09ec44d08d220b209cc29d027a39fc40287e7053e0b5400c883110121fe42df8193027104f600c829d0ff208dc3f3413b82760a7c418413b803237ac419813b101217a417086490ff2077c6368def052a0a74417882d100a1f9c5d284550b7e064c357413b821a0b840b78aff139635f209cc2c90bd2077c09c813b027a0aa4361828a831b07a403c818c82730b240ef85e904421aac35486bb0d8204e41454a8b86de35241bb4a7b8a4e26c2251c4a9094612b46b84501890e11fc2804a57890e11fc27f4a2385f219ac2a38646941b18dc15c46a58d4a330463081fd17b126ae4d58a0d1e060bd45604a0d93562b1c53d81f914ad26ae53d89ab1e0207d452b49ab94f62a9c7808a5703e609b450641d789aa075c25c85030a0a09fe3328572824b04945c5812317750366570827f144603640038a6515a60cf44f589aa94cb117c23085f8938f07444ac427f84fe29940f98a8a84ff190c0ad845f08c22bd45458209138e3a9c119836b065e2b0c570833115a506f6257827f03792bd657a820b15150e562bd83949b431d5c0518cba9b3b0be42a786469593150c2ba45f989aa0c9a08bc1170bf11cfe564873e8b7716ec24d4d9786be3a5a4f3c35f06d916162c2858713cd32fe08c85fd05710c962a6832507090c5618a84bb197d17e6089802485fb3a0c17e446b82ea11aa2fac5f50bf2126a6c8c5451b31363e25783bb0c1206f26c3c0990709172626985c90935361604c8d989af3010c6c94cbf8a2e126a187c03b061d11d623a852886bb14341ae46d782d61b5a2e3c2f70b8e191a65dc05d1b092cd627b84f109352c6e6bc81ae8f2332ec65f8343166913ee58d84fb0f213616270832a96372c8458c8335163517362e683f69b070abc7504d758a8e15dc6ba822e9b03121c23f850495db2bb42bb4d7f8b1a16243234d75813607ba6b9cdfb09aa016402e85768b0716142c186469ad7073c70648c38bea230a6b2c6651b69358e25984fe9ac3170c2e0849a9abf17142f14d5d8cd615d26a8c5c507ed35360218efc9a93145c1b14d4389ba191a69fc9f309fd2f0e74982330aa21f8a5bbc58f004a2f0c02982328d1712345bb4679891201622f6c47d090e14e22b2c5150a710896122853d0712159209bc6370c5615ca09ac2390582077c32c853f026a089409b813b1d5904d6354868b0d821b2c15481351c81038627984f90bd9036e33c80068003038400080da991313542814125824204945fa4c239c6e2f12206c313081930266238c41067630f2602c2c511350b2e49582ca97c308a40d54b1191ca111c42a4aaf89d61582480c30316211ee62e489008f6b17c421d475789c23022377c0b90ddd1abe17886ae89b7136c557454b8ad23222206c4d90935034e069854a801b) (q (ReplayFast.packedGroup 6 0x193c2dd82fd05fe1b4c3648129012226c4291831705b61e0a18bc7990bce007c083835906e504a63cc82fd012216ec1d887850ec60ba408c878d088e04a43c784690cd61e541218a7a82530ec43c287630b761e64327809105d204643c685e705fa04a4291873f062d04a600f817f0306240200fc2fd01220ec4045801f0252049e08c82e8803f022c3b181270b760ec43c28e5b0f1e12542f786cd1c76269411f87950eee197c00f8572892b022c72d878f0ec6049c04085bb0d6e1e342f881190f062b8c22587870b72125430c44e381fa292217ec3b10f0a059c3a641298f321e341d887850c9e02042dd808b0ec6041422382fd0251049e04080910b760ec43c28523024e1e64327808b0ec60ba40b1811903321e32093c091024e0b9c3b1412787621e1429a87950122185c30a861106d20dac04085bb02c6269436984690d1a1e3c35b878d023210ec3c1810115c6049c22580d107d21e1a048c5bb02fe060c30684e30b7a196c0f980908cb705fc0c18657992e315a306c17f030618343128651972e07dc614462583e608245d6460d82fe060c75744e38b760ec43c28485092618343ca853904861804670808b09c61d8a2ddc3b10f0a0b0416787830b761e62306c60d01161d8a306c17f030614d477387990f1e11346708c5303e632d21d8c29f076117ee0c08c7e87631d342108796823304641d844e38f3217ec3c385b91cb61e3c220878d0be2138c30e45fb8896170e72d878e8b7706140c182dd1c21138e3cc84958cc21e3c32e8797083e1d32248c4d703a2380a245c2b9056a14744bc44838c7a18bc2f143f38b86138a1f0c3f307c20d141998b72886b00442fb85fb16690ff61fe834106a6356a1fecb7b06722dd21f9c3e116ce0ce45b443e186820d4c1a68d44824b1114227844b130d047e092811e876306140c185fd05790c5e226860c86270c4c5ad83431a610c4e19b833516c50c461a78cc4837717cc16e86f681db18d430e40d781a60baa011c66b0ae50046189831700221f941f9862d028611bc0dd4011892a120c248848b0b760ff43a987b7002211b41f087bb08321eca008c311062e00444dc83de80230ff43b584910916120c24a875300460c4400883170f6603b406b8c17181e0ec460643fd8c4a10d41fe4625881610243ae45bb892a120c248848b080616ea30fc3511a8d0ff620583fd0ea106ee0dd861f083a10843e1461f83761d6420d875c8b7710743a941658e021b240b245ab82a2191a258c4b1165d115e08682b482cb115c31281648b1f16e4310443781a638f21f0c311062e03a41f0443586220c5c2d983de837717143f240e7943a06ec17c84350b5610dc07386650c8e163c70c40e7886a039c7738b38886f137421b85251b1a3a6a073c4350b56187c0dd82f9143a363421b858f0c8e19943368a23047e316420d841d01cd163e2d586510a3a16ac328858f062616ea328cdaf1b42188a2ddc4e11d8629540f7447780aa1f2a21ac0550376025c3248d8d0532374c21b87cb1976229c71484db09c22f0c03480391d8611dc50e83130ca21acc51680fb0032025c513800d1d860be45ee85bb1b3219c421a83f48ca301543e58069007a0dda324ce9b13aa08ca23bc05508ed10d6323842f086916ee0f382f9135e19c43238d830bee16ec140461f8376015474d89d505d510d66bf83aa87a315cc2ba84d51c25075e12882928377187c231843516720154034803b1d861f2c0eb875703760f4221bc4dd0ba23c220ddc20903ee08440dd84368c3f0154034803b144e3b0c3e581d7086a1d5c50e8313010e187c328832b08fa121c24484dd03da195c324858705e619bc6f78647060618442f64657810e08dc12081e31cbe2432328c099114e02bc0b981e28c3f10d404380550f96075c32888a70c3d194621a808703ae194430fc61f1cbe078a328cec300aa0cac24381ed091211f421a80690076289c3e581d70eae0c4c32485871d7e14e448046498cd62b2230fc8e10476228a0ebc43500aa141c26a8aa11c2616ac0eb87cb01323b0c74483028c0713742e28f0883773a5460d81bb18650f4630181b307a1180e5d381c1172117a621783e6886b10d42dac29f113910d602a83130cca16ac2ba857309aa2a84784809905ca145c21a45ab8a8a34d221ac6650f96289c38680af166a10d40a3858d02bd144e28985150c8d161e2c2889c876f0edc1834585810e0baa2b1c2271cf61aca2afcdf709361464311431587d20c541f0453b8a26146471e44e9847e090c47044c38f92130c43482d11259130e1618c04860b360c182864688cf206449e894288b316842d5849a88ab147415c4437886e06ec0e08c24886f31d40d98c9a886b17141fa43f9846615dc1f6c08f11550bb628c82ec87a306ec5cf43b7828a08ca1d0c57d049d0e7e32f8574862b161c18a41398272204a1bdc62d0c7a15d21adc3b70ddd0bb635981eb00f208ca175c09704650b9604c8d9082cb0594220846685af14644d142a9857e0aa41038aa885531cdc6248213178d0a2e2e88c94849b122424084fe848f014c0e88068833b06741194199888e0f42081c0b302f615f405b87070ce6066412640e781ce040c424415f88be39da073c0e70cbe14d46da40e781ce1f6c084c0970c4d039e08180e71091040e00c8cc281cf040c0a1884d0032) (ReplayFast.packedGroup 6 0x187415f85350a46190c0ad845b08be114c22e84611322047417182dd110a253c4b3896312da24d449481050a7a090c4d281630cb217ac09e895d0da61b2c09a81dd0d921c2c482842d07de196a097c08d08b6117409789bb110904be22d845d089a111c4b3411d8a6a0474220866b15b5047629a808d08c2221c43d838b15b5023604682710cdd0236337826d04c21a3c0a881490d1a04bc04686310c7e17542f1811d13a627e425783c5074a166c39486df06363bf44f1411d8c6218fc2f185d5023a0f1c1d3856d145e00c406f86830dba15e40f08aca8af318c431f85e302a20524346812f011a3bf22b6c3a7078e05440a4868d025e04741d2856d01be1d14019803113363bbc507456d8d061a1436e87291b52166c4a884af131228aa1d3c45f08ba02d41d3856c874b15e42bd857d074a2a7a347c45b08be0ffa346c26f0cdf0544099466b88ba11844b4894c8cc3285c2128a1e8cb708d40c8806c8bcb05ac2f2464d8942129451742c5900e1f3416287ce8c1b14b429983168bf7117406985af0cba17c430c86470beb14bc29b85608b4716c42d183168bdf1d5c4fa45e783aa24922afc4470abd137e1998bda821f043c26f45e584861c822d5c16d011616ac09745c985aa39fa2e1c07d0a3e07b226fc16d1c01036e0c884df09ae036a050c0a10049170615e815d044e1cba2afc1051c1e1bcc398448d870632ea242c48d090a141202fc48d09ae135402f8024828711bc0a18ea289b313646a140118022157a22cc01108b116fe00885f48b7700442e441178022045a2d6c01116ed16ae0088e7c81c300440704561802235822a4c0111169150e0088944831700440c5453f802222b2273c0110a9112a60088a96893700444eb44978022388a24ac0111bed124e0088a5488db0044529445780223a3a215c0110a8510160088748879300446f040f7802203da07ac01101e90ec60088d88804b004401243178022126a17ec2fd03e62eca17ecc3103ee2e72173c2e717450bc6516807e85cf08241058be6856b18dc2ba4285829e16aa0b2c44102c903e62e080f884432724110419d8a8e067210fc779001d087603a8d8283bf00ac4e140f9891203e20bfc64d0d7d046651289d8821b3c0c6d6410781d204ba080c4a90a510246048808b012228b409940ef975607ec5ca409181de396c04840ef820203bc0c281830122384400781df0f4206140c180911c22003c0ef8767020e0b3475f879e820f060c0bf85bd030a024470885350f460e3466f410181de07d40f9821c81df06140c180911c2203bc08081070f3d03be0488de9030605fc07782c718520244007810d047208ec10587af0a6a32e2086c18301de0b1c64e41019bd20242077c00f02021dc429f823b021a0b043b4829f053a0a543a587730ec21d940c980ef0b7e1ab2086c00f02021dc411d8183193904060c28183012238440078e7f02021da2083c18503060244708800f020308e40838c9c81230464080809107620b9c007810d1dce23b410f81df0f3e1d9c3d187a50472058c29f852709ce257210fc485092614e408c810101220ec4173817f030630a465c820b0a4e1e8c3b887af1cd23aa451f410d8232043408083b105ce003c14282b503be087a15ac767089a1e82142c769089a1eaa10fc091001e060c11c8c9c8233024417e410d801e0b9c080810d0f3e08e40488ce0821b0244007818303be32d2080c18503060adc31582b5021a04641d8810108d20bc42268284820306140c182b5021a0f24040800f043e08e41d8864f02020adc2f2809102fe244c18b85230b790c5e73081670e950bc63b6843f0edd0a1622387be843f0f240c28183056a043404082e70ed20ec408c87a9088e0c5c3cd814102020adc31585e50122003c178818108de347c65a8c8f0f560a1410f864d12a90f26306809187620b9c0c28183059e0b4c04884570ed10ec6173818503061ec41d882c1059a1e9c22b87748763003c17387b10472060c1d887810792064c3ce83171cf21e9a1e4c00f05ce1ec411c85fa87630a841d8421d801e05fc0c08183187230a410e8c1e87631d7c21087c685cf0ec424284931cfe14e417343b1853a12142498e7f0a72003c0bf81830efa08dc2de4317830a06040c182b7056a18d45c642fd81161832173c00f02fe060c11d85bc82e3125c0c2848509260604246828b05321012007c70f001d04a60c281831429041e16082cd0ecd02463d882c90f3d007e24284930a71003e2dd83b10f0a05fc2428183001e007c0948171012214d417383451cb61a943c78d931c76106c23286d30f2e1b242d6810685cf04a40488535003e05fc0c183c881231e540488129071a170a048c3b10f0a0b9c3b18795134a1b4438d81710252007c048817f0306396c3c783c90856106c20186150c2e15843cb878b09ca357a083c1290a6a197c00f837301b221dc30c899d06b223c42f285f10f06041c3c642e782520b9c04841718252007c1d8878502fe060c12183030a6a1e52094c3b10f0a04a40b882430f2a398c3a6841d0f1d05c60b8878f05fa1e1c209874c85fb0bf43c68129021e007c07482ff82da04ba0b8c2fd0f1a0244094810f003e05c4137812e85fb04a43cc801f02fe1214249848d03060bf421f878f1cc611b43ca85390f2e13fc29384e7157d0bf63cc83b10f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x61e0c383eb037e07045c44401924a074c5b283551a79016e02d805702b50fee1a98d3c85b317cc16c861c87df15146cc83830d110cbe26b84910ad6124c18b85cb02b90c162a3866d05e605cc04b8305065e15d2182ce2b1cfe151c33682f3055a01ec18286b303de15bc2ed8d8087d7312c68b81c3169d07c611481f087bf18f426e8d850655001e00385c08793001c26c43a7800e158a1d2c0070a250c160038304831b001c0c64395800e36721aec0071a7d0cbe0038aec8653001c6bf431b800e160a185c00716350ac600385c684bf001c4f9424f800e162a065c00701950816003845683c3001c73a41df800e37e20cdc0070e8d065e0038ddc832b001c1e44179800e369a086c0070219058e0038dbe817b001c05e415d800e191a0adc00702b905460b684a88293001c6bf82b0826b04d40a488cf080e232a0a4c413080104d63f387e907f61faa06ec3831d11036624485890526204472640c380a60744725408d8b02093a036c52d0ae5001e00380d8805f12ec0614007811a117c230802f03220cbc06e806d000e2b3c09a8353132d04d61da813507d212d42ef8d6a826b073418f89e081bb04d40178631011a16cc31f85e30532124406e412f89ae140a06ec34101b900be0978007005e177c09ac45b08be1e4a097c351067e0d5c33d411d887e214a061c5190c2e14e2017c02f01860ccc19c8aba81bb0ce44d340c381860dac08e402f805e030c09780dd14ca0dac56c8a13147a04d453289c5005a12bc0c4869d0d361a1433e8715029228845688d8f04de2aaa0a4c9c5011a0ebc0ef89e481bb04bc06e8a13147a2b642578ab7011a0ebc18d86e10d3e00d478a8135836629fa06eca65005d030e017845f08c204d406185f915b1030e09a80dd018618c431c8619005e02341d784af02a2056c53289e515ae28843028ad10af605242cb87230dc61ba40b18acd084a00161ae80050729058e50c836714ba08144e2415b88be11842fc8ab682a304d4017845f08c2054430285f915ad054606e84af011a0ebc18d86dd0e2a0c6409a802f02a20f7c22f8461142217e454d4151895e28c209ac13506722b9209ac6310c72186409a860508b6117c0a881579302107441d415188b61184201832312b5052620d845b08be10244c040dd818618c431c8619005e04bc22f845d145e28ac4e9860501ba29945098333141e288450f866107d625ea06eca2b143228040fc8a04818704bc0618a2f13fa28ac253817b01ba055c0a48a17143228044ff8a130616133c34886df040a36a44da8367141d0526517815702f628ac0a8814882af15ec2be81e1143d054622f84610992133c1938a1282930c3406e8a2f094e04f63838f1a81bb14342878a1714322802061c0c3095612bc58040c381860374580413586722ba206ec20b1529030e068808d01860e3c1f140c381ba030c52540dd81a202341f486310c721864017808d075e04d40d881b31522181406e859f0baa1bd428340dd8366034404680dd07c6284453a40dd806207fc39486850e4602cc3028179011a0ebc05b857d14c603740cb8195029219cc035813c8293116c22f87bd080e1f1209ec45d08c21c1c0be850b0a1a0d8c52f4135811a0c7401883af03121a7434d86990d0a1c54389813d0292181409a80b70afa3be44f4859a829302341d7864302b616742cf84790afa175409a8529041607fc2aa84ff090e08cc53c8a75197a294209ec0d1011a0ebc22f814902a20afc0918609026222342058000826b117c22e8aa5139a2bba017c12f000e1934194808d0c86056c119813502ae04f40b1819b141e26d401780d10e5a0f9c0f0ca111411066e104897682c7001c04683af02c504f6097832902b6190c119813502ae001c326808d075e27bc09e8163940a29f40db8740827b001c097815b0c8608cc09a8157027a3a9c4ba868103e60d1c507413d86da28644ba855d011604f451581f314d9055e00386390c6227bc08e836b0c32055c0b18a1b04162b920b1c36b0c6218e430c815702b605242ae80b10116287409e833b15ad04f631886390c32116c22e820b0c0a220c09e415788b611845428a910aae18140cd413d8c7218c430c8a2b0ab2181444d4135952a28bc10481f3139e29c41058ea7160104be09781d302b60524058412f84ea18c409a8273025e02340ab863f07c6178c5088c10826b023413982750bce0fa2097c631029209b4183410584be12c2046c105011a116c22f85af07fd04163188639011a18640828369023b056c0a480ae811b023408e812f1111047622d845d024a047421e84431131047622e845b024a224c224888e820b023422d845d020a047409e813502c60784092844b0a6a260a0f0c45b08ba0e1c4474163887a110c22288990a6a225209ac135088a116c22e846110fa112c4ab413d820a047422d845d08c204f4222844b0712255a09ec105023a02341c4813588b61174230887f087a21f208ec3c515d10416291808d0c7218c422d845d08c204bc444861d0a6a0afc082811d110a21ec443838b0a7a17941718870823b0474220845d08be2584203882a823b148c046812f111218e4318861d08b614d44b6845d12ce109c230845b129e14f415f864302b60b8c16e89351252090c0b181351caa04f44ae890506f2077432d41058c7218c4046812f1112) (q (ReplayFast.packedGroup 6 0x143621683071552143c0fa820f186a28a4286450f860e2aa42168a0b18ae07e4614850d90ba25e4243847f0a3a065c27f44d9885a22740ec83070a1e07d426c8ea706d61434589450f885a22740ec8307162e1364753836b0a1b0d3426444d9885a126c44e445b86360c5a216c30709b2116c1078c75085a2c8c1aa8c6e88b70c1c62a845b085b0c1c26c8aa9085a07d41078c3512f2121c42e85c318ea361463785250676319a216c30709b22aa462b81f9185225e4243885d0b8631546c28c510a4a10b2285c1f5041e30d226cc4d91d4e03c4183836b0992142c0fa83471865142e26c8ea701e20c1c1b584c9068e3152272c42d18a9136618383fb09b20c1c106835117391366183835118a112c632881f5041a2e4a217c4b1085d132662681f51855116e6288355162d0fee62a820d173d0c1e10381f30416082422d830719722ad45e9885d12f2121c23f851d032e14140ec820704160eb61fd8b64860f116c25983ad02e639fc6f483070bda178427f43ad88b607cc10384c91d4e0dac65783ad03b225ca1d6c20708b6132475381f306d632bc44e80f106920cc41d68b328993081c3128e950016004c249849b83b202b2249c069015909662b48e950a320bb403d825888b7116c10582070926170c753885d12f234f46a08d85090e0d5419d8b650a4a34e2249c45b041607cc1038cb906d603c45588cb688b7081c1048bd106a22f3a22bc173015d10d6307861302b9096e26b80911d2a1464259801300f607ac18b825b0bee0ae211ec03700a608f2217c89f116d08f64bc8075090e08f40f4442d8676313a1eec331189d0eb61918cb0873b124c15d4323885a2a8215bc34916250a1647d823b1291096604884f3096615ac0f08316847b024401281af02220964245419380ea07a4048803700ca14fc245825300490306060802482c32bf425c8cac8293312c5e48d1882371ae43298d0681b3184412f40d198822f041098cde80db17b427f404f89e6183200bc60b0c1235ba002c4b7138e07647628051009e0364057817301a2051c4508eef002e004c550845b002a01b400240d18bbe141415184d3190901b625b80d107c61e4c2ed85e10236140c0368317073a16341b1817906e5046e24484f104be0eb421785f10aca0dca06cc1d91d8a2a84028845b002a00140688eef096e0d9c05380d90a0e140c36785df0bb6178424483e302920eb40ef863b0875036677781d915423b14028845b08d6029c1b5801702a212dc4e3804f047a004c20189eb002a0014068879309e219942ef857300da0f8c31b8645085626742c881df073a036408d82b7057e058414f8192840b24bc67d4193933a133c0dd84650faa115c20583391216245c0c98c808377311465281ff1a21055e2578a44800b07645508ec500a2116c0ab8015002e004c77783af096e0544142836b06ce029c23584d907ba0f6419187930936140c36784c9000a081413781bb0869126e1ee849a880707b42018d8086473b1400b8eef009e014c11e84b706460f7414f889d0937199424d857286471414283808709a61c7419144d988d63b14550805108b61e4c142836b13d63b140278053047a004c25b840309b213765f48bef03fe300a26ccec500a6013c11e846b053e133e33b87de896308fc11b88f4850b12dc7628013009e014c11e81571542014422d88a1015e05cc3c984031dde051c4f5801702a20a1444e8339187a32840fe8bbe850b16cc25b82850a960c0c24d833917f1126e1ec826509350a16332806d096e15842788361032a0a1417484350c4a0ce4627443586723372036c54100d9100e74a81ed04ba121c13f85028647099457582a282af3b140278053047a004c0ab8bfb124a2fac0f9820b17e23a5460a415784e63bbc2358aa11d8a014422d801702a20f641ee804f00a608f43c985db0bc20a7c13782650646055c44e8c4119be18841b5839384262f020abcaa11d8a014422d8793053e05840ab840b08061f5c42382d1102d055e1c9843505a2055a21ac815083a24ea1c9c3930fa50c8e5508ec500a2116c3c98017096e126c2b983610a6a0a140b0423d8aee1b3c119416189622a84762805108b63b140298aa102c2102c20188210fd60c8c3638cf682c33b143c98053009e139403084cf106a235c445898112a6058414f893b0c9e1cc4368871b044a25f42bb890b047a10d414c8916899f10743e9883b089a1b5c14f881489633b142588eee898703fc49042fd9cb2020417e8c4103fa328a258c01702a10b2e1c38902850b0b2c20e8403058a20ea083c10705d106ee283814f053e065c12a81bb023617c4261838d125506ee12a81bb050a12a6168847b88f6209c20e895a88f70e241c3898c850b22041428433871221fa142c843081625f20a4c14f1d8a01440278aa11dde116c1f1814908660a1221ac1930c9e071c18040058a4205ec5478a8115122a4c0028a8686c30bd421a815c800b129c286830d084a15ec384847b0dca1bac002407f892e00941d68085022e0d8403f44618222009222fc2cb083621aa22ec4b71b0e151462e445b8b9a354420344578fd6102c46b44538f5a34d461740f381e6033a222cd9f085b0da41724427884e0e341c48d871189109e47083871b0e231a209ce090a320dc208ac1e5022a39b43114407896e14121f5c4b31911) (ReplayFast.packedGroup 6 0x24946e8847d011e08cc02c831281e701240c583db008201240c5892515e10106024818b008203cc236c03b031e023c17540f380823a6c107850d0092062c4928363066a374423e808f00b208ca020c04903160f6c04b820f05f21434024818b124a02441b18335008237440fa805d1b1a3a4c23f8075134611b407b8299004a09cc08880f302b60e6c0ba80d48a1b062c02484d9897e2bf21eece0d053238521b1c20f041a13620fac1f507ba14341b141f583ea083c6668cc10a1b0d1c52c433783ea083c4af418b809207540c54211866e34e41088bcc8a1734cc1088bca89df034c45544e5828e0564058442d874a14e4069825a856f052c29f818c84b321d41638922831701240e980ad09de139412c8049056e062c52c835107b90ade13c82b686f30de41b18ab9069e10b215bc4ef09ca09640248af1056e07e4131830706f231cc52c44ef8092074c1b58af109cb01240e984e483170194048807512f207a428e853f03151396272820f03ea0964024827904c60c1c59e8ccd06aa296206fca0701bd139612c8ea706d607d402481d313150cd652d8a9916de0cd45bc43118f2213941888b3689cb0cd419b8b3a891b10c44e88d8500b10eb61b583691b0a0eb212cc48d04b20baa249c31b157208442498bd089b32c2c5378be48963089c218448d83920122189c3130a1e34b2218cd99075910b60fc8cb6880322cc452885711c205fc474412d815604b20c5c18b1dba07a21eeccb703f235021bccb6503f22cca1b1ccaf03f234ca18dcb6504222c22183c075091607a215bc4011a81096e12d8538850f197430d42598542021a123c0150b59012612c82471d360c1c258831b050e10b403a8049012e386455e8233011e153c69a848d0a0613940248287048e096404b8233011e38642a7831b085a01d455e8307091a140c3bf8e9b0c6e0d8c69a84b1041e0f74633837918d1091e18d8307006e091c1438259063612c402482b7041e31541a3833b08610ade63a83470676318415b8c6689630a1c0248c51041e31ba183c259060e0c6c048809704f22af41198637011e1fdc24a4307850e096418d8049060e083c58b8c5106920cf4218cc4d056e313a183cb2306a631ba143c259060e10c4143831a88630c6c1b5804911f109a6134843116320d5462f4431868e0d2459043ad997627421b1c51f06c60eb4218851f09320eb42c882b8885b0124285865687f7024404b80110a8e38ac13c81e105ad0c1e04b8306874f151c03980370b5a0be404882d7074e044407b80c509220ae4315857487bb231c11f801912610eb603a851f09323b941b1431b809212c4554825905f20244056831b075a151c1f78e18875b0124554831b0966096404b84b10a320244216431b84b2025c056804915520fec18d8b9d068e0cec5cc8b9b00aa1364324431b80920fec1068c5104b2025c0568aa9068e31341b283830676313c02a8cbb0c91081e54e82cd059e216a078c31b049e0a02024c259040e07cc105820901e22f4c65c80750092025c1ee8e19046627ec0478c5d075a123631b8091006e029c032853f0a920ae21eec0490416081c078820917a609641ee8d33091a34f45b28367067a0e0c65d8d3887bb0f740e88d3d01ce0cc469c448d83a20014073845c87bb2d941a48d3c8093082c10380f104b2086c6a081c1094a0f7474d8c93099a025c11980870baa01243508711182613ba024c049009a2d9469a8d3887bb081c078820b1a8207cc65c820917a60964113822907ba34cc69e833b1a7232ec1b38d9887bb0d1c69e42b786ce1232078c25901e20adc1ee850d1c3215ac25982d70a8e146417c809109ae0cbc18b827903c1143e69b834f16b9143612c82b71c320adc12c85470aea18ac07883dd040e0dac578807505ae0be4048803700a6009408882b9018a029c1d343dd84b20adc70c8259056e03c41ee820704122f3c2a382f901220fbc5848349067a2f2c5e684d986ca12321f7c4b30a3207441978ec303dd0f7615b820704122f440788519179e0d1c19d8bcb179a0d941f78cba856f03c428c82590122025c18383dd09660adc29c430781220c1a1eec20707ba13641b581cd15e113661b58af10993014c3e543dd84b2025c078851901220f74259842d8a720adc0698232856f0be411484d7056d0f7612c809701220c1c103820917a210b41ee4493869e2f2a216c1cd01590f7607882590452070404b8209040e22845e780ad01ce109a183c3f9046614dc04384950b42200a15bc4ff04b715840ca40f1840e07cc312836b195e096471480f1068e28d41a4833116662a846584259885a0c1c12c8aa904b607d41078c35145221744bc848708fe14740cb850503b22c8c15b8c6106a61cca15bc48708fe14140ec877a84b70c1c12c8aa9085a282c62b81f9185221744bc848708fe14740cb850503b22c5c1a98c5084b310b418382591d4e0dac07884c904b607d41ee82b6873b02441ce43dd83b2039c1988c2c84b70c1c12c836b1d4e1324078825b06922c5a12dc30704b23a9c1b584c9085a03c40ec80e707b9096626c842d060e12c474a825b04b2002c009849289b310b4183850d0966136428784b106d61324289852901e207d415b4529860e10b428684d90a262c5c259850f09620dac35a84c88a2712cc0ec85031bd217b2287cde904f9))) (q (ReplayFast.packedGroup 6 0xec4063811107c6364a088c36d003f005401d801f0c22185402d8065061e044404382dd1cce07d40f9836507ca0bf46c283c9067604620f9c1f5069609a208cc49303e608245d8401f853a007c02d8065061e019c01d827104de09842d5801f0222016c01d82e90a7e0a1425e8118850b09f418941198bda0a1400a88a1114e024c02c8e950231044614e803b02221854234861706d609bc142c3e901a904461b580151d4e016c05280a700ce019401d801f01160214174802504e20444137826105ea14fc065862b019e0f9c23480f507fd094e29b852f045d0446042808b004a0ba4088825284d30c240f98209175d096e15781ea83eb07d40f98209176907e64a382391221016e056808b00b602fc056805b03f2092614f80871cbd07e600a8ea700b600ec29a827902be07de0d682e883e302fc05682791d4e14d40af8a37035b098415e415f8c560ad2087c10f0bfd016e056805b052a057a02dc03b04da057c14e803b05c20b5417181ad06d605cc1798015010a07a413c817703ca016c0da840083cb130c3bf855b0aba07cc66641ad807609b40d6405b80b6069a0d6c15f02e60bcc0d6801504d2301c0f9848712f2262a0afc0ad007609b40af8015113a076c14b801500763c340d6836b049201d416e81e8835b005427d836303e63a9c188415f807609b40af419d9e1a27420afc015113a0a5c00a889d03b606740c8852100763c34124897907b6121c185817512820a840af8ba8833b0dac1f685ed06d212320afc243047623f414241358512082c5b640439e1605143448487061500560218135002a38f41df862f0c6e021c14c819a822f197c08b8611033504d600a8043007638f41df84db026a09b412d836b08da08240fb81f509260d0c589413f853e021a09ac0151c52010c65d815f124a07e208bc5470436003c17c852b0cbe14c4308822f02b9001e0d2821b001e0be415581e5055a03dc00340158032005204fc2610525005600a819d017d005600a8043012e067401d811705be022c24c8a6906ea3b14029809e822f010c00a8097033a086c00781f10932034c11982db1d4a045c056895906e1045e01d80d30932396c0ee8081043a02240d68135022e1ed209ac03b057e04d41218241115e213c45d850907f104d609a823f129204fc40c42db808600540f88499033a0dcc01d821d054619742d78618826b04d41fc41f1802a0b7401d41ad8cba0ac200ac043012e067401d801509320ba40458a691d8600344fd81f1184216b200ac03b05b6025c00a862f046600ec15682f9035a0a3e14c828f0ce205d40ad41ad807609b40ce81ad048f291c1a886b8835b005431781e5008618b404b82331b1a06b433382470e9e02b44e883f706ce0ff42b387d5083a102c274893a835b025c31782330ce2228404489e11b99005601d82af055a079c0ce821b001e0be400a81ad045e057414c8086835b067401d81e7055a0abc00a821b001e06b42b083950b46178a0d6c0430545005604b82f9011e05741198291002904d63f6841f11cd00560218097011e08cc17c815d08fa06b40cd8d8d00b60a8c2e28015124a274200ac175002a12045f683a900863b9409a83fd047e090449b43f989d222f20cec37900321464021821b001e0be401d819d05ba185429a86110a6e1acc277801305da057406d822f035906760ce809707f106762638053008612c4762804301ce0672263c0ad0963010c03a84c70a8e12c4123c2470f9512c626385470aea1994316803b05ae0aac02184b10aee054c60844b18a8e0da41b584b0898f00ec16b82ab043a03cc02182f90bda09f404b808f07f22b7c00380a707590c261848c2a89272e6c0fb8c2c88db2c140f981f515ce2c0a129c25305790f7628a83358bee0c5a123c009048d06760ce8209066a2f5419f8bd6866b0d2c26f419d833a316c19f8c5e833b0d2c1998c648087010c19a8097033a38640d08992866b0de402180bf015a010c0ed8547075907e618881f906690f6e156812b05d10f261e4832a8087010c1bcc26d00750c6e16e82d701590c4e15e82dd0ac908be2e785cb062d010e150831b1b9e0a84021415f9c5232ec124404382be076c01d8087015a067c10d800f00e6010c01282790e9e37341378261019e03541cd879282bf0a840ed822f0076068412d819f062602b410e815e86c713ec105833482bf025c17c89d108623734749849905ba09c433884c702be382219bc5d90bba057208cc2fd023207cc1048bb5068e2eba08cc11903e908be150822f063707342c2422f854208ba12dce291976096a189c2290aa2275412dc4fb03e60c42117c08703b60eb4056421185da08ba0facc3303ee2e7a0c7c52f04b5062e10d800f05f207bc07a804881e70ab403d86b280930ab40ad40418c2218540ae403b8092062c2868041007612e46ea8dd10016100c5db403b80821434024818b124a03cc01d818f08fe3b0c0f681f481e70104286804903162494108837901e6124a108c0410a1a01240c58925066e0d8c079c97908fe3742020c50d0092062c4928041097227ac6ea8dd1001203cc74d8dfb0626142c108831a862701240c580410972374428680f31baa002474d8dfb13d62494107820d17b22e8458540f389720f72020c049031603cc23680410a1a24942498049031603cc2368e9b0082) (q (ReplayFast.packedGroup 6 0x8e08b80231d4e386409a8547075a045c0118ea71c3204d41b5819f03420b5c7808183000e13e408c8e93155904d675381a1012e01d428c800700ce0744053836b03163c243d64117815a008c28c81cd1c321a240ec88a1197a09b40d8800704de09c408b403380662fa208bc0d5075e045c1a88c471a1e335c6008d17184602dc2578470822f31045fd8bc119a6341468184a5016e13b2070c35119e1008e0118e19039e02fa06ccbb9042e3362011c023017d023e25588a88047126c77d82ab055a0a9442e80231e06076413684f30b8607cc00385730cbe023c603816d04de09c421d80d901c2045c232842106a638bc4c741178aa62d22070c7d506a62d2206cc0071882341c5fd8d0919a6340c25786050d6102be05380bc811f3b9c316874f1485021e12f8e1280e7170c1b7405b82a615c4119403b87aa1a5a00fc5d10f25005627c84f30c6a03840b182e8800f005401d805b003e001c2598073010e227417c808e810f12cc17986690bb60e940438538811f14ec29c8615010f184412f850280e712cc0b78df30c2a161c1798072800f02bc02d8087002a036404b801f011e08cc26b8e030536001c4f5830301ce00ec7618d830562199c0bc40d9800e005404389eb060602bc00f805b007622740f982f303e902be00f805b03cd007e003805b002a00ec00f82f9012e1c3c70c854701b212cc29d8e25015a02bc197811702da0ba206cc01f1aca007c773805b060a021c15180e70fe9021e00380ac803f001c00a813f015a016c0738a39000a12cc57e8ec30806007a039c0d902dd001e01d801500b6078c09a800700e6023c043417993ea05e411f824108cd05e60bc83f8810f0be471e821d032d01ce04385011c7a01cc432413583c6006400381e300b6005409a808f1c7904d601d805b03c6001c09a801505f208740fac08f032d05e645c8243192104d604b82f9010e161c1518e3d052208741ed828f02b9001e0f1870f05f2016c00a803b1c5638642a3821d00ea065c00384b30a7605e4359832f045e373c151400783c60be400a8547007638ac10e81971c32016c07f8089011637d46da82a30cbe0ba400380a7002a04d470640d981b2379a0f1c05b03c6227414f81e78a0e00520f1c13f03c600ec00a805b06d6176c2b4856b096603fc040829f04de087c037808b0329078e09f81e300b602240428177002a15a42b58e13090a0f4426986fe83c7005409f805b0076087c15182610966150c7098e0d1dc504fe0f1813f0e39078e02d8ee7099d023e0478c5c832b13c41b0819505d105fe4bc847f080503fe25c8dd0817b029405e83b080b70a7400a805b01fe12cc0f181d102fe13bc17541e381fe00ec00a84b300b605fc29d85390c2a0be4308825f0472078c2b0842c82ff00540ec81e300b623b40bf41e380b603fc00a803b096613fc2f686150c2213941ae40ff802a0764056801503b203fa067c26104de033a0d6c57f089a10fc44840ff85420de4042805b01fe005402d808705d6068427f8135896e06b207fc01514ae07b409a835301fd05fe0bf8940835f13542e6416385ea05740b1833482330f740bc85bb0ba206bc0f38e2a80b73b9c02d801509fa021c01d81e303b2022c29a8a3705ea15ac222836b09e609e41f0868b1ae61834127811883cb039401241e3802a076401d805b0116005427e80870ae6197c51b862d06f21d3c0d6836705ca159c521801509fa021c2b9865f1ae607e40f1820b1ace0d4c5c241e398d60d4c58f41ad91f2082c095c12b16de0d145bf412b869a0d4c6a7411981163a9c0278535146e17dc15e410b9b361d0a02dc05b0159031e2e182e5000a0dc202dc1d90029007e08c826906620bf200ac01f002a078c05f889d02ee016c0d6801f01ce029400a81e3017e2274053829f010e0e141bc803b05aa3bec0f280ff05c60bcc3e581df0256109c48780c7046e042a0f1c01f00b634740d6836b002a3a9c05280e703c622740bb862906d20e040fa8087084e090411b82cb121907d600f80150b6a078e02d801f01ce28e47738249003e016c68e81ad06d6005475380e7085e078c1c38628809301240c641ad835a091a079ce9501e63c04049815a835b007c02d8d1d01ce00547618e9503e9052e1d285a2803f007c02d801500760a840438ee7041202fc753815f0aea18b4319865f04761e4c04583f7146e052c0d6423b814a029c0338369011602141728a3713821a2c1444209803e0a84043839f003e3b9c1508015056a096c316866d0e1a0a4c11d80d51d4607e45ef835118e208245f141f98faa107421081f9130a111c44b42b5803e3b9c150805b00ce05b471f825b0c5a1c34057829307ee0fd43458497052b0e6c06a4293803e3b9c150879284b7007c15080870ae908ee0e9805a8043008424b41f583ea046419d82fc8473003c11d8238803f0a8400f417f883a2bec121823b11ed031e3ec880b0ffe210c0bf884a803f031c00f8247807609b412341f38a3a096a063c03b04da031c00f8e5b002a00ec16e8efb03ca0b8c0f940c780b6074c14e80c6851314fc07a815a818f00ec138826f04c2031c144808b146d0a2602d801f03ca08e40f9853f050b0af431584688473003c11c87ae83e700545d48940822317f45f940c7802a016c05280a7006e060c2e18f03056e25e403a815b08fe) (ReplayFast.packedGroup 6 0x57c0d54137811602ac17f4107810e027c3328009000e041c1b4836b05ca114c2ba4107810e027c3328e21001214cc00a813706423b0c74a815f020d04de04f80870cca001c09b857483f70d5c5a241f18896112442d41ab815a09e40458ea703ed043e08782e882c7001c617409f813e021c00389ed185d031e69189330672187a04fc009013e0da4172836b010e001c063809f006e021c1bd8015144e004c15140c788a6397a04fc09f007a1c34043837b002a003451389e1092e115c0fd409f8e1a021c1bd8015018e058c2a381ab013d058e0638015144e021c00a870d06f6027c6ae815f001214b465680070f5a13843ab8e9319760c5c7158e99055609c42c9839901a9031e0438007018e04de2a28452818f00540438e5f0545021e0048007096615ac2b48087018e02b41b5808b0a6a14b42228163026e0652063c087001215a42b584b3002a031c09f808b0a5a058c51381958ac20d820b1c29f05d103ce67b833319d5031e043829f001214b41f2808709e215a42b584b3002a3b0c513856102c606543598e4505fa00141a281f4810f002404380f3001215ac23480150ad20f4401b84851c26134c06340f386d600242b4856b002a001c1e88aac810f021c079813f002a02b40f885c904de09c40fe8df102ee03542f4836e83fb002400a8e1281e704fc38680ad002a03cc71580c3010e18d40fdc09f0545021e00480150ad60f9404341f5800e2ef461d81fd193d05fe1a2833919d103ce386817f001205b408480f282ff002425985190306005405683e50ad20ba41978e1903c504fe29a8009801202fa09ac09108b2186a07cc43d112503de0038c7b1839031e76186fe8027278407b4009802a001c06380ff03ea13dc6b2801302fe04fc2a0854510ba27543f18d350d163124261800902f2103407c8d93069204d20bfca39002607d46b28015018e03fc003813f10ba30f4261833d06622c5400281f88027031c003817f041607ec0098367027e0df45a6834919e504fe13f81f4802707d46b2820b05ca004c6fd80090d1613c41938aa103f605fc27b8015018e03fc003827f0a8210345a680f90692364c0fc40139bf6004c332825d027d082e0bf81fb0416001c67d833d1699082e51c8007000a33ec1988cf283f705fc0038d0682ff07d46b280c7002a07ec10586651b3e05fa105c1f51aca084c06380770415084e0fd81f51aca031c00a82e5042605fe6fd801300121a2c2788327154207fc27b8665000e15cc0bf8b310a82103407c8d930692327a109c1f51bf6004c6b280c70417005407f817f0985082619c8b5c83f707fc0fd81f50cca005406380ff000e15cc6b2885d040a2cc419e84c283f728e40fa8665002a031c07f8007000a15cc6b2885d040a130c19881f882230ba4130811081ef3b0c07b809e83eb005406380ff03ea07ec00384c302f20cf41a482051c4e07e20fdc1f5002a031c07f84c303e207ec0fc41f183e200120fdc007066211dc10241f9800e33220fac0151b02031c00389791c32383425b84c918f107ce0038c4119be085468341538a3a07aa09fc18309e204fc19385c506c1020e0a9808310c20b2443c41f19c4e11720f3c51d02b9031e00a80ad13d6240406384f71aca3b0c20140c7818e02b44f58901002a078c70c81a5080e0dda063c0ad13d624042488e19018d078e0568d8115e5074600389bd151e085c5014179800e333a0b7cc3919c6070c5a0408385820b3c436401582de020c1b58179002a064e00381d5185d062e16287dc8107020c00a417983a600520b7c3a30029054e16682d3058e249a09fc1eb03d2121c1774129800e2f141008ca68107075405f402b8692337a00ac015017e00ac041811f800e0dac61740f199c62d041a18cdc802b04a404181cf1c323a9c00a802b06d603c408f8007191504a60158015000e04a4003813f162a0d4c620413f800e08545a683531a0d04a666f8353168103c60038cdf16820d2466d4083805602b2027c33b19b900ae00a802b009e073400380bf1c323a9c631836b0106047c1a38c9f03f630ea041c08319bd03461d3823c81070d1c66d404f810600ac0e88e191d4e0054068804f017b001c52781fb1405013e2b4856b014e0244042804f017a03c208fc007188207ec65140d186d6001c66f8cdb01a22a84077c33119b903461918a388107074470c802b002a001c0c985bc80d7001c068402b802a008c0d881d9039a00aa011c007004601ac1098201184d01ae00380ee805738640af8a2d0042001c74a8e6700d60ae41338265023e00ac04180070252084c1a88c4682530d445e24083800e0e4c620402b98722eec6738bf50056055c77f8082823330e43a08cda822f3c0408c4023800e3aba010c007055230e45dd821719c900561508129022e008c7158015011607c200ac129022e008c13c802106d615ac2b4808b0a6a111414e800703ee005409bc68b15590086094874f04f213e408b8023026e0224045813f146e07dc15e81730e3a061401080b0827f197c72d8d9f0ae61e4c06a863d0b4a10ac34583f6826b001c4d94129822e008c0ec80bf02be0dac045853506d20b9414e8a37000e07dc29f868b0f59045e0568ee7053a008c06a81d902be045c083ca2d0a6a07dc0b681510252041a08cc007149e3ac44de4117815a008c48089eb017d)))) (q (q (ReplayFast.packedGroup 6 0x8e63198e90846f0d545b74225844a09f211ac4ad0ce907a648d885f088e2462061c1e90185023e0478c49093e311a119cb4b068233e2118cd0719be080c651422f9662080c5a040bd817a29da0f8c3cf077234320c7c1f1031e2392061c0c31705074668583bd1a25065627b819481f71c3c07d4117822e0742021c14d0085087e28d821e81830614060419b80121df20cac665032904d632e8134802b10a400a819a8457001c66f8bc10402328a113c803115500461198211029a37fa006c5ed001a0042112c519127e399a10fc22b0d11085e6cc83810a9a0cb204ec09d09ce3662109cd090c12340a105c38f0abd08265a38cf706863412102c1d9000906b61c681ac83fb0a8400241d7879e0412050c1d701420d1c1a48b88822b38a408a8cbb08fa2b720dcc1d50a0d06ce0dc81b31639061e0c38c770f122c920f8c1f1020d07be47588e3089a21620f4c1c503822c7a0f3cced19ea0eec67741e583ca1d5a08ace291976045433c822c83cb0a5c78641e1906e310468281c3168d077e6228d0f03862d22050cb7106aa355a04ec09d0141075e5358d6c81db18b40764107820e233a0cdc8990886223a0c7c44f10a9062e0c5894705a621ca0c5c2cf059a22620b8c97902fd05b64d6869880931a24024414b9e06079c4d1411d889a047207bc9f501ed052625b8ef482330b140c5881d0586203a087ce0903c21262086c0090a0d028e2a880a3046904260038c7881f312dc09740f790520fda07ac59f08e61662075c0eb03c903ce25b8c88806f025c34440239816316200ac125089203e2006c48f021d00160118925000e008c00687cb00aa00141b580a5006e278476180f313f6043400a81f281e706fc0f1833b0985008e00687cb000e008a064c0f7190d031606280c881c3095c12c40db89ae0baa06cc8f310460e1c421406980d203846754069868a0d2c68240538a3a146c19b4051890e11fc0794041890e11fc281402380aa014200fc51d1b06036c0f7400d800e003200ac3510045003600f800d1a5e00144928a470236302419d8bbf042e33ea006c00d0baa007c00a89eb0bbe0084130826f049616dc07a8149021236a436e87151de2036461b4015802a014c1874015803e046c52383470211004e31a862b0bc50036006801f00d22494010400d802600f4513800d092e228422b80410545004e761801304de0984138826d003e240408c801507d2105a08cc2a305aa07a204fc5c31201004e00c82a3002600f40344013801a3b0c38785ad0c7a004a034c01f06ed014e02a87ac80732204219889480470ce467c401f803e008c00484b3191200145138ec318ba140c1f28d870bda17ec5454023800e007c14c83e5144e002401180d300a600e425e8d2f07e6063a01ccaf70c061eb2011c01f053e28b41f28a271a3a00242f68069007212f4190856504fa05440fb802280d3177404f4039803e00242f6870d001a289c24187ad00aa180c292832d00d236141af83f50072145c18a83ab021f120429c40538cba066c2f984cb06de1264029401f8012141c003801f1d7e00242f6817305e628b438681df0eaa149466a806881f7125411940e784a20ae431a81d680a73bb40298eeb012e08c200fc0090a0e11ac00f40419a5e1fd200fc2a305ee05c4020801f04a6034c21a87930546347407d80231a3a0a8c07383b5164d039e0eb82ec803f010468e800903fa0a8c00f8793054601044fa80551bfa27d407380fb00120bdc33883a50a7212f424e85ed1a3a2c9c12581d7021e052c0b6845f19660462087c2ed00450106151817105ee0984137810f04a6034c020410f8546007c004867105460bdc1d285390f26120415182f713ea2e3c00a820517c20574157810e840b38f47148d3483fb12ec13e8022835b118c0d6414985ce05220ddc0070375078e003820480231c3c00841bf800e27da021c227008506ae00484ee827f196409f417f800e16f208ac70f0809001622e80048137026c08a41618cc60b62015c1910055056e3e086fe82970024551413f89d60892084cc3b19e6085c5de40f5800e2fa46018217171503ce247841281df009424b82f0819303240ad40db85660a02068c0f507e9030e0df8c70810f37ec5508e5680a305fc079404f86a60822015c52101b500562f7828a801300540b080090a6a0424004800700a20dac55680090212021c027805101863a9c01584e504f239fc26a8c07073a05b404140c38ad612cc70c84d707f500ae043800700a22d04084800906d600ac66d40518012013c2b4856b096604240438e7f012200540688e2b018603bc296808b0106065470984d30f9601440eb82a281df0424004836b010e001c66d8cdf01de00241918108809f0424004836b02c604240438e7f01220024003803702be03441b5804f0116021404187ad0576015423040d18212029c04380091d4e034470c4109815a04fc00480870046146408b8091002a0424259814a821306ac00480870046146473f8015000e28b40af810901060ae45798e1913c2094401e8d8d0f5906ae00480870046146408b8091002a14cc027814b8ad615a41f78e1905da06540f1404f810e001c66f8ce3009e001c0438ce319be00541a38d2f19b5042608486890c4d041e46a8850813f17640a54087813e0a7c0838087013e199471080090a6a) (q (ReplayFast.packedGroup 6 0x12e46e885e700820dda02dc4ad016e15f415340418082074c68e404180c2249402d804104da001c5988b4106d60804583406183261362020c04100c2042203dcc2f07d62ab2020c36b00f60774020826d06aa08aa03dc9250082016c003835519450106020892506d602bc02dc1d5097e09b4131812d00b601ec1128e6702be0ae2057c1d504da04a465b405d9a2e15f466b404183ba09b400385e719c60dac0944011824e0044139804100ba0d540038b0c80bb001c5fd4041800e3002008c011001206e2008c05d03aa09b4131829f000a179c00484b90a96053402085390022227463c405d84e601741028b0f06a6305203ec09902ea033202ec27304da001c5fa805d124a09cc10c800717162fdc07f8c01069e01f202ec27504e6001c15081d503a6276c02e408b8cca36d44ee407d800a2c32039c69b0e2a1a74018857b06b60572017c04b015d002e004800a8057022c4208d871a5e0dda009c35f1b09002e235801304fa002c780802b00e6001408f81cd044e0bac75385c31b0a00ba039c0d705ba399a009c4bd08fa002c1028519006e001403280c702b60734021864900e5002e07d8195028201ec099851904fa00ac0ca812f00263c0400680ed028202140b0807b020e07ac15181ab00fa36140058b390f26035407181a5197603da0a0c02b04fa065409780131e02003428c80371d2a1acc00c8107028202c206ac02b04fa065409780131e020034042807b02c2041c06a400b8016332a097cf010056003413e81ab033a065c0978152833b3c04015800d0a0d065607d831b04f903ee25e810881af00140e680d680d70814056402f81b201aa015c4bb04fa12ec28c81830056169c18b402b89761224309860f005603ec0178267044903ee04b80fa82a717cc1088152831f139c6c2418d83f20d1c0df40d983fa002406c8421121d027e04f837283170a74002414d897205320c0c1b1000905666758155820a310205ec0070179043e677810518890356435841b0821012e04080d5135609dc08782730096001c54981d71511043e13981b1000a088206ac0d502b2051c06640d58c66051c23782a101aa055432083d9021d05c604b80cc80f30f2c1e18bfe80db01e410f806d032d058e1bf821f070105762bd883c81c3018c0b3865909d6071c070415b818e14940b1414d839604ba0a1c1cd000904de0e780f880030f1c09180008017002c096c05b1d29049e0e98004823f074c006410f87ea1e4a083cbdd054503c60f381f103a103960d98dca81bf15f405b80de81c3091418040cf800a02b2066c0050161030609380908157063c08340a9840a31e204ac397028611bc31a8c7c80b7146404a8ccb00161acc05484bf124a347413181630a8e02440ca856b0a0a35ac1db805b1dc60a8a054c0951996002c3598263097e09f44d78d1d1aee02aa04ac4bf0152025413e40a98392075428c85771aea05340af83f0812b072425f827504c6089c008407f99ae2cfc0e18c3680bf2fa460081c3161901263f080a9012e063201fc40911b10036150800d00ba01fc056808504de00fc02480d4807f0244056803f0e9e0024072849700be358a03fc05d001a02b413c81cf04e609bc132807f015a002452b817080ff025c1758a0d15790176056800d00fe09cc1b581db00ba0a5c0ce8dcd01a90176139836b010a00fc0ed80e500ba274203fc0ad04f201fc042800d04de0994139809103b605fc183819f01d60352041c0e10446104203fc00d007e02140ba80b1012a03043a782791b9a09bc139818102fd01b628e81ec801b0a840064025804a02b2024c0090966396c036402586d60422006c0ad001a075401282810122073c084800914ae093404484b70fe235e43a784ff05d60f8c26a81af12f20334262807e8087026474d8022804b0a7415080ad001a00943a78e5b001203543c983e9035e12dc27f4025801a00943a780090f2606bc0038c8d09fd00960068dcd02ea1d3c13c808b05d209840048a5700920a12009c091132a004c2fa8286804701d4744400d815a008c0068261023e1882011c00d04c2008c045812c804702b4150829d08d600940c58023059a3b32012c2a108d60354012836b07d1009614e808305420034130846b010a00243388bed000e0a5c0ed827902fe03c465d81e509c2010c114810f01b90036006808303b6079405682a1010a02240038bfd06d6009443b8e5b02b500960ed81e5015a0a040038bfd041204dc0c882bf053a0a5c1748025053a0a8414b800906ce1fec2b3890f04aa036432a827b035a07a2012c27902ea11a4058862b008607da006c083050202b411781db0d2609e404b829d00120094118800d03ee12f41b48229086100960418281015a076c0cf81a11b9a1d3c13c870f053a0a8414b808501120094067815d05ba21dc74c832b02b50576056822f1b9a1a4c13c800903ee19c4114815d06520a542e9423185ba034c16b8e3c83f708cc19f81fa845f18dc10e8e3c84470e2c1118863058221ba111c2c7059a2472041c0ad023e02b4136829d04c609e411e83070916088c0038231045e1884041835519c508f60e4809705d62af431b83f0836706cc59541818d1211540c6405389821774029845a80bb060402e802482c336ec0b08e66845f08bc5a6423b894608ec6ab84a71aa908ee24f84a11ab1) (ReplayFast.packedGroup 6 0x24079850711da109a027c04f09ea021a027c009096e0a8427f401f8006007c10280e503620dac25b84d71c1a022c07c401f836208146a68367003e03a403b80090d9e03cc2838d85053e09bc01c8255059a013a00fc1b1040a0dac492808700120214367805b003e0d4c0bc40779dce23b428340638776247a030c079078e2fda029c4ab02ae18140b6404d800e34640ff8caa809733b40828c428083341c620821504de337a01ac12117f500ce01a8033187500d601a803117ed006604a862d0c560182007c00f00320104467841d0fcd0106007801908d2199c02040478a7a0e2472a40418fce1084469402b809602c200cc009008e02f400c8047005605ac0b3882c8057011c00c800f000e299c36986d10e36013441687f900820e342a88aaf0a46004c6c2802b10560d640b287d0809b002400c800f000e299c368871b008e018c070841d027e102c0c88905129e258c05180970016014c4b880050099014e05183250706126428f85f305ba02bc09a896e809b13ac2938b871d6603cc095404780120064007800700ee1fe44838167000a299c72786d111fe1c6c09f4041827e207a007c00f01420104003804d0012011c02982eb0fe6000c0ed4053839e30bc2608d790159011e2ef81fb185e045402381db034208a4029404d82860bac74d8ef3040a114a020c0a1017e01340568097016a3a6c11680d90016010408d40b5828602b2026c001001e028405f80970362019403380a702863a6c17580070c922af456280d90a920a941d88c831a12334c67b80b507421a8c02640bf9b9a050c0ba82eb0c5e11ba05ec82f083a25b2057c42110590286150890908421fe2043c009040a00042834019810e006414f813911da107449a4087884204e203bc17502e1006649c8019121101ce1388020801b09bc310400180020032024c0010091014e000805280df0004062406d8002032a030cea3072e10e200ac015148204944b5844d12cd016e0008196805f0004048802f014a029c1d880c500b501760d88005000606d202dc0030501016675985c302c5012e001803a8083000408f403b80020024020803b006e025c0368a56808300ec01b8487000e029404c805903f500ee05284c302f200ec1aa81be807702940bc84c301320514043833d03c5009e00380c8802f0f640a44001800e000c2908a03000206dc0258a8c80030104549827100822a4c5018027002e2a34252803b13b6099c53980b714ee000420c847102462a22000ca77140600ec4ed8031002e2a34381869d0d0a0004544401780822a4c01d89db002e0bd40a3814f05e609c453b8131040a267c07e8119022e0dac11c40278076010454982f5028e053c17980270bbe09c453b813110d5009e0138a8c8083280c01d89db095e0bdc17983cd00822a3402581570d3a1a6c03986850e2a2a1c5198a73016e3bc43a285d5133e0764151404b840a0882020ca030076276c25780310a4206dc381869b00e61c545438f11146629ca01dc04b022d009e1a88a82802f001c013801705ea0be453b8a4f1cce3c0c54782191379009e0ee8017000602f200bc26f002e02041f24017800601ba008c0090fd9000e0938275000600440038b4e802309d40018011000e3422008c275000601841aa80071a2d000e02e8357024e016c02e84a1002e009c1368b5b16d2155c13180110082018401d8b510afa02dc303837706da2dac03b83d30e86037c10187230e4a000c4c5871308ea05f2013c017024e09b401386050c0e2d82013c12704da035c13a804104da011c31083af002e017401d812704c6175c07a8729004e1bec5a98b5508ca1142013c72301660184093804100222acc01388010aae2d1a013c06100820b04492829d017e252a00bc127008209b4013801716ca18245c24017804e0174020826d04ea0d5469e80171acd009e02e805b024e010401382371a9d009e02e803b008e0ebc09380410022098c01380071699009e250802701be0d54694405d80b60184093804104da09d402e8d4115f2365468a820d17ca00346e8405d80c2049c136805d16c6083c5a5405d80c2016c008805d075e0f4c0238d5280bb004401384a700760184136826306a634ec693860701bd016e01d8061024e0044131805b1b521b8434386fd00ba2d5c1a48d2680bb098c008805b007636a437086870dfa010409380af00ba004402d803b1b521b8434386fd0db61c4c36e871507aa018402082750946098c303859d000e11e4080855719a501760308319018d016e13a80610632049c050403b80c2049c13a80d50142038c13a826304da0044020812700c20354066823b07aa36a436e87150076348469586070b3a001c02e403b9b521b7438a86e10d0e1b6405980b700b600ec07e8b6281c709d4131826d0022010409380d5019a038c1a38b5f17022d4c5bf860707aa36a42be823481c703541a780cc80b70f5402d40d581aa0184008826d01c6048c076c00719c5038e0038d0e81ab011c020801104da038c06a8d3d0246359a06ac3af002209b4131827501aa001c66f40d5893e048c6b48d250c0e15f42ce80d50e45038e136812700220d5406b8123000e2d2206bc0071681033606680110246049c5b58011024601846a9812306aa352a06ac0b3058e2aca066c061018f049c1368af0815f0d3c5ac406183aa))) (q (ReplayFast.packedGroup 6 0xca008c007002e00140098011002e00340098299000e000c235800b00520014004805d1686061c6c680350082181423d800b0cba21dc2f14013804216cc2d88d79007d004600f8c78801b11ac00e8023002e004400980d3004a001c001846b0016009c00c82770019009e46788cd10a2110408740238022005c00580d30b72163c6c2826f06ce0fa2008c46b004600240088029071a2392011c46b004e180401180ab005e030400e800b0012011418e89e6804f11ac01640238016001401181730055008e235804302d21804103801700ea0024008864b0c0202042358029004600741c6809901ba009c1af88da80870024008864b0c02005c040846b005200ec003802302d20e3445e8b2d00ae26c420788db116204444db4037800a035c02d8028806700a400480828063268c28d814a805f013c46f811d11b500b600e8099000a370a013c05703322392011c38d10a9007601480090cfd006e0028eb4802f02b4002c00b0006006c0398007002e11ac06c8099003600140328067003a26841b380850702085c1ef82710122034200ec007002e11ac06c8005039a3a6c04c80230006002c031401b803600bc0038003005a00cc1b3800b040a005c00281b1039a0074021846b01b1007604781bf004e01240dd84cd006e13740bd8031003a30dc61f86ed0afa0c3409e401d803a11e40294031995231240188cd8806f35ec2ab8c0319523124018ccff0062055c186851100e2040c34a401b8006002c00d8ded013d006e001800b120200140e68007002e05d406c8e9b028a00cc744801b00b100ce0198003001600bc01b8900805f0014042802e8067002c0038003040a023c00b800503620734019806900a2029c052802d010a06240358695030627ec05983b1054a01b41e0804b020a011c6684051840a001c0058003002e01a4035803780160dc40038017000a073402885c3006e3a6c45080d880d706fc035834719e501ae1a38cc680d3311c1a38c3a805f09bc0174063840a0632030c1c502dd016e1aa80ec806b3acc01a40578a4e239202ac2710001013e2118b11023a110442d404d809a3af2023c0bb011900f60108000804b0d9c6c24021896a177c1388003009e134402a800b004205fc01e89788027034c009400b804a002c1b58205007f001c034400b805200fc05681d300d6002c023846b01b2015c25e83650356361202bc34703e9010606181de807309542548038807f033c1b58007000a002403d4035834e015c01a401980f201846774011802200ec45f401180c6215c00888d105f62b5402d8041054600fc72d801911d223741058da480c70044468819b02a1004602d80110081016e4768ad4807f002401f404d90ce07140e08b22802310640084049809a312a016c02d0009011e0038414808b0d7c08988c309ce02746cb831f0b7e17b41b6404196fa238c0bb800916fa238c02289df008101165be8e5b11c5010647388eb11822164168804111c607bc1c686d68083230447588e705a201f446480070a4e011a015c02b015900ee0018041001605cc14e800500760a740028041001605cc01082d5009101060b9818b0082240401dc03b0161010614e818b000e0024056836b00f500b60c2802c806b1d5c0d48384805b029c042806e8053001c00bc02d1a1209d40168d0904ce01146828035005a342402084c119a60c8401483af000a31040228d05002e2fec5a381e109c500a60228d05006a00a40168d091de6010201ac357168d00a601a8b47008a00a201ac03503a6310201ac1b1008a3414252801717f600c40168d0900820f5c68080b91a060ebc77c87031a361a5401a86e906ce33f4212840b072101160208205168e00b468485df09820d0403b404198f20814034402d805a31e40c0802d002e2fec00183cd02b100b600b8bfb0006310401681b102ae1a743428045168e01043a28cdf016e021a022c003188212bc00b8bfb005a06c40ab869b0e2a00c41e68595040a34142eb808b01ea084c66f402d805a334c1308cdf00b601060018c410b2a0d5c682801f072500b60018c41095e005c5fd83cd016e00b434186850d361ca40ab8ef11e2217546828205096e3834072402d802e2fec3a2805a802f09cc00b8d05012600b42eb80a0805b024c020836b01260254669826b1a12340c00b8c411a0a129402283d91a02018c6208bc1005a005c05187031a0901160498045008102560498041002e028c04a8c411a0a02842528ef10e561a7c78a802d06d62f02049c0170146025404940a3836200140f0409584ee34241e28d0280530d5c6824017802e340401483af07660252014cd03005202a203bc07719ed00a600b8d01188212dc02080091d0e08145a38029026e039468484af037a0624300869506ca1b8c67e827d084a3c1c65140a19d0e342200bc017015102560a48cea812733ac001815481171c0c34d87151de2021e1308cd280ef1354027406f8762029403740639dee018a01ac0351781016e0028b4680ab121c23f804e807b036c027401d9e3a055a00dc01d0036015401e805b06ca002c077405b812600140e680550c92000c04f404f801213fa00fc0870116007c1508077009e022c001836b00b60874261408b811612dc04a404f896e013c045809580120a843fe408b80121b3a027c04f06d6000c00f81f300ef) (q (ReplayFast.packedGroup 3 0x24401d801100060a8c00b821b004a0a340d18013197e04ec04d8007002a008400f8b2901d6381c078800e802b007401d80110546009414680130e7202440d2800504f204ec18b8cbf135e002c001800d08d62fb400a8040802700ec00882a3004a068c00e8003001a005c0158019004e3a64009402b80760044151802505220074001801708d6002c0048671006205fa013c00501ae01840764025812e001413c874f003a00ec00882a3002e039c55e40238022043200ec03b0022000c151800d000e09c4137826105060024283800b000a01340c3804100fe017c2be810b14c5006600485011c96268c21b401388d6) (ReplayFast.packedGroup 2 0x1b0002001402a80028003000c14e8007002e0d9c0448000800f0014001803d007d0006002800300021304048803d08d6002c01480091cca00dc2c785a9031e00e2001c03b00220a8c006846b0006008c02e87570fe9000e0028279003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22699 : (runProg 6 (evenMask 217) (s22699,get4 s22699 0) p22699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h72 h76 h88 h90 h92 h100 h102 h104 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22699 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4964 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1084 22),Z6176,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u44 Z2246 44),(R Z7092 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3177⟩,⟨⟨Z247,Z5169,Z247,Z247⟩,⟨(R u90 Z1339 90),(R Z6370 u88 88),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2527 113),(R Z7311 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3415⟩,⟨⟨Z618,Z5484,Z618,Z618⟩,⟨(R Z1631 u28 28),Z6712,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨Z2695,(R (R Z7546 u88 88) u104 104),Z2695,Z2695⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5859,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2025 u104 104),(R Z6868 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u49 Z2932 49),Z4250⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5032 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1150,(R Z6218 u110 110),Z1150,Z1150⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7181 u104 104),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,(R Z3228 u110 110)⟩,⟨⟨(R u79 Z344 79),Z5215,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z6438,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2543 49),(R Z7402 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3498⟩,⟨⟨Z689,Z5659,Z689,Z689⟩,⟨(R Z1762 u100 100),Z6761,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2750,Z7585,Z2750,Z2750⟩,Z3832⟩,⟨⟨Z950,Z5978,Z950,Z950⟩,⟨Z2122,Z6915,Z2122,Z2122⟩,Z2992,Z4498⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5050 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1195 22),(R Z6268 u104 104),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2352,(R (R Z7208 u88 88) u104 104),Z2352,Z2352⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z440 65),Z5266,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1502 22),(R Z6554 u110 110),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2575 113),Z7451,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3591⟩,⟨⟨(R u79 Z742 79),Z5744,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6795 u88 88),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u127 Z2834 127),Z7730,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3880⟩,⟨⟨Z983,Z6062,Z983,Z983⟩,⟨Z2146,(R (R Z6952 u88 88) u104 104),Z2146,Z2146⟩,(R u127 Z3045 127),Z4714⟩⟩,⟨⟨⟨Z141,Z5127,Z141,Z141⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z6322 u104 104),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7255,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z485 u26 26),Z5307,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1538 90),(R (R Z6640 u104 104) u110 110),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2636 113),(R (R Z7518 u88 88) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨(R u15 Z759 15),Z5838,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1906 102),(R Z6835 u110 110),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2882,Z7785,Z2882,Z2882⟩,Z4122⟩,⟨⟨(R u22 Z1031 22),Z6130,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z7020 u104 104),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,(R u92 Z3115 92),(R Z4925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4995 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1088 22),Z6184,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z7121 u104 104),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3196⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z5177,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1364 u28 28),(R (R Z6386 u88 88) u110 110),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2531 113),Z7321,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3432⟩,⟨⟨(R u79 Z645 79),Z5492,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6720,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2699 u100 100),(R (R Z7551 u88 88) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3769⟩,⟨⟨(R Z888 u26 26),Z5867,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z2036 36),Z6882,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u113 Z2952 113),Z4343⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5036 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1168,Z6226,Z1168,Z1168⟩,⟨Z2318,Z7191,Z2318,Z2318⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z5221,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1471,Z6496,Z1471,Z1471⟩,⟨(R u49 Z2547 49),(R Z7409 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3538⟩,⟨⟨Z695,Z5689,Z695,Z695⟩,⟨(R Z1813 u100 100),Z6768,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2774 u38 38),(R Z7616 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3848⟩,⟨⟨Z965,Z6008,Z965,Z965⟩,⟨Z2133,Z6930,Z2133,Z2133⟩,(R u90 Z3001 90),Z4534⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5054 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1247,Z6286,Z1247,Z1247⟩,⟨Z2360,(R Z7213 u88 88),Z2360,Z2360⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z449 65),Z5290,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1509 22),Z6566,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2594,(R Z7471 u104 104),Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u79 Z746 79),Z5750,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1831 36),(R (R Z6802 u88 88) u110 110),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2846 127),Z7739,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3886⟩,⟨⟨(R u92 Z998 92),Z6092,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u44 Z2150 44),(R Z6958 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3056 127),(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5135,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1320 90),Z6340,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z7270,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u90 Z504 90),Z5311,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1550 u86 86),(R Z6652 u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2665,(R Z7522 u88 88),Z2665,Z2665⟩,Z3697⟩,⟨⟨(R u15 Z765 15),Z5844,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1960 102),(R Z6841 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2886,(R (R Z7829 u104 104) u110 110),Z2886,Z2886⟩,Z4146⟩,⟨⟨(R Z1070 u86 86),(R Z6142 u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7039 u88 88),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,(R u63 Z3128 63),(R Z4931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5004 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1092 22),Z6198,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u44 Z2254 44),Z7143,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3212⟩,⟨⟨(R u15 Z320 15),Z5184,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 Z1376 92),(R Z6396 u88 88),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2535 113),Z7350,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3465⟩,⟨⟨(R u79 Z656 79),Z5505,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6748,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7562 u88 88) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3793⟩,⟨⟨Z917,Z5922,Z917,Z917⟩,⟨Z2105,Z6901,Z2105,Z2105⟩,(R u113 Z2958 113),Z4355⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5040 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1179 u88 88),Z6234,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2339,(R Z7195 u104 104),Z2339,Z2339⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z5254,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1490,(R Z6520 u110 110),Z1490,Z1490⟩,⟨(R u49 Z2551 49),Z7435,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3553⟩,⟨⟨(R Z720 u110 110),Z5729,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u36 Z1819 36),(R Z6779 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2790,Z7694,Z2790,Z2790⟩,Z3866⟩,⟨⟨Z970,Z6030,Z970,Z970⟩,⟨(R u44 Z2137 44),Z6937,(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u90 Z3006 90),Z4550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5066,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1262 90),(R Z6296 u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2374 u38 38),(R Z7241 u104 104),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u63 Z3269 63)⟩,⟨⟨Z459,Z5295,Z459,Z459⟩,⟨Z1516,Z6580,Z1516,Z1516⟩,⟨(R u113 Z2621 113),(R Z7491 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3617⟩,⟨⟨(R u79 Z750 79),Z5823,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6808,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u127 Z2852 127),(R Z7753 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4096 u76 76)⟩,⟨⟨Z1006,Z6102,Z1006,Z1006⟩,⟨Z2154,Z6989,Z2154,Z2154⟩,(R u127 Z3063 127),(R Z4914 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5141,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z6348,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u49 Z2509 49),(R Z7287 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3316⟩,⟨⟨(R u15 Z519 15),Z5447,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6672,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,(R Z7528 u88 88),Z2678,Z2678⟩,Z3733⟩,⟨⟨(R u79 Z788 79),Z5849,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6847,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7852,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z4178⟩,⟨⟨Z1075,(R Z6156 u110 110),Z1075,Z1075⟩,⟨(R Z2236 u108 108),(R Z7075 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3153 127),(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5009 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1096 22),(R Z6206 u104 104),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u44 Z2258 44),Z7170,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R Z3224 u110 110)⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z5189,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z6410,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2539 113),(R Z7381 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3491⟩,⟨⟨(R u79 Z660 79),Z5643,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z6754,Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z7566 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3827⟩,⟨⟨Z937,Z5962,Z937,Z937⟩,⟨Z2112,Z6907,Z2112,Z2112⟩,(R Z2988 u26 26),Z4366⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5045 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1184 22),Z6250,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R Z2344 u110 110),(R Z7204 u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z415 1),Z5262,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,Z6540,Z1496,Z1496⟩,⟨(R u113 Z2571 113),Z7442,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3572⟩,⟨⟨(R u15 Z731 15),Z5736,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6786 u104 104),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R Z2801 u86 86),Z7703,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3875⟩,⟨⟨Z976,Z6040,Z976,Z976⟩,⟨Z2141,(R Z6946 u88 88),Z2141,Z2141⟩,(R u90 Z3010 90),Z4686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5071,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,Z6312,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7247,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z480 u26 26),Z5300,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1530,Z6600,Z1530,Z1530⟩,⟨(R u113 Z2632 113),(R Z7499 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩,⟨⟨(R u79 Z754 79),Z5833,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z6816,Z1871,Z1871⟩,⟨Z2872,Z7768,Z2872,Z2872⟩,(R Z4108 u76 76)⟩,⟨⟨(R u92 Z1016 92),Z6112,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2171,Z6999,Z2171,Z2171⟩,(R u92 Z3101 92),(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5147,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1331 90),(R Z6360 u88 88),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u49 Z2518 49),Z7292,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3327⟩,⟨⟨(R u79 Z556 79),Z5461,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6702,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2686,(R Z7536 u88 88),Z2686,Z2686⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5855,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,Z6854,Z1978,Z1978⟩,Z2912,Z4210⟩,⟨⟨(R u22 Z1080 22),Z6168,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2241,(R Z7086 u88 88),Z2241,Z2241⟩,(R u127 Z3164 127),(R Z4959 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4965 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1085 22),(R Z6178 u88 88),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7093 u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3185⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5173,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1341,(R (R Z6374 u88 88) u104 104),Z1341,Z1341⟩,⟨(R u113 Z2528 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3417⟩,⟨⟨(R u15 Z621 15),Z5485,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u92 Z1644 92),Z6714,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2696 u100 100),(R (R (R Z7548 u88 88) u104 104) u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5863,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2027 u104 104),(R Z6878 u110 110),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2940 113),Z4322⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5033 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1151,(R Z6220 u110 110),Z1151,Z1151⟩,⟨Z2295,Z7185,Z2295,Z2295⟩,(R Z3229 u110 110)⟩,⟨⟨(R u79 Z346 79),Z5218,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z6440,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u49 Z2544 49),(R (R Z7404 u88 88) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3500⟩,⟨⟨Z690,Z5660,Z690,Z690⟩,⟨(R u36 Z1770 36),Z6762,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2753,Z7603,Z2753,Z2753⟩,Z3842⟩,⟨⟨Z960,Z5996,Z960,Z960⟩,⟨Z2125,Z6916,Z2125,Z2125⟩,(R u90 Z2995 90),Z4502⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5051 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1197 22),Z6272,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2354,(R Z7209 u88 88),Z2354,Z2354⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z441 65),Z5267,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,(R Z6556 u110 110),Z1503,Z1503⟩,⟨(R u113 Z2576 113),(R Z7454 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3593⟩,⟨⟨(R u79 Z743 79),Z5747,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1828 36),(R Z6796 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2837 127),Z7731,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3881⟩,⟨⟨Z986,Z6064,Z986,Z986⟩,⟨(R u44 Z2147 44),(R (R Z6955 u88 88) u110 110),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3049 127),Z4716⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5130,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z6334 u110 110),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2454,(R Z7258 u104 104),Z2454,Z2454⟩,(R u127 Z3294 127)⟩,⟨⟨Z492,Z5308,Z492,Z492⟩,⟨(R u90 Z1539 90),(R Z6644 u104 104),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2645,(R Z7519 u88 88),Z2645,Z2645⟩,Z3661⟩,⟨⟨(R u15 Z761 15),Z5839,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,Z6836,Z1923,Z1923⟩,⟨Z2883,Z7794,Z2883,Z2883⟩,Z4130⟩,⟨⟨(R u22 Z1032 22),Z6132,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7031 u110 110),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,(R Z3118 u108 108),(R Z4926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4999 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1089 22),Z6190,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7125,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3197⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z5179,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1366 u28 28),(R (R Z6388 u88 88) u110 110),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2532 113),Z7343,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3452⟩,⟨⟨(R u79 Z646 79),Z5495,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6729,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R (R Z7553 u88 88) u110 110),Z2700,Z2700⟩,Z3771⟩,⟨⟨(R u90 Z904 90),Z5869,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2038,(R Z6887 u88 88),Z2038,Z2038⟩,(R u113 Z2953 113),Z4346⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5037 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1171,Z6228,Z1171,Z1171⟩,⟨Z2319,Z7192,Z2319,Z2319⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z5243,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1478,Z6500,Z1478,Z1478⟩,⟨(R u49 Z2548 49),(R Z7410 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3539⟩,⟨⟨Z705,Z5704,Z705,Z705⟩,⟨(R Z1814 u100 100),(R Z6772 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2781,Z7630,Z2781,Z2781⟩,Z3849⟩,⟨⟨Z966,(R Z6016 u110 110),Z966,Z966⟩,⟨Z2134,(R Z6932 u88 88),Z2134,Z2134⟩,Z3002,Z4538⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5055 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1248,Z6288,Z1248,Z1248⟩,⟨Z2361,(R Z7214 u88 88),Z2361,Z2361⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z450 65),Z5292,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,Z6568,Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R Z7472 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3614⟩,⟨⟨(R u79 Z747 79),Z5751,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6803 u88 88),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u127 Z2847 127),(R (R Z7750 u104 104) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4050 u76 76)⟩,⟨⟨Z1000,Z6094,Z1000,Z1000⟩,⟨(R u44 Z2151 44),Z6982,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3057 127),(R Z4906 u76 76)⟩⟩,⟨⟨⟨Z194,Z5136,Z194,Z194⟩,⟨(R u90 Z1324 90),Z6342,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R Z7274 u104 104) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u90 Z505 90),Z5312,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6662,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2666 36),(R (R Z7524 u88 88) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3701⟩,⟨⟨(R u15 Z768 15),Z5846,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1969 102),(R Z6844 u110 110),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2896,(R Z7830 u104 104),Z2896,Z2896⟩,Z4168⟩,⟨⟨(R Z1071 u86 86),(R Z6144 u104 104),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2191 44),(R Z7046 u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3140 63),(R Z4933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5005 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1093 22),Z6200,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u44 Z2255 44),(R Z7155 u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3214⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z5186,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1393,(R Z6398 u88 88),Z1393,Z1393⟩,⟨(R u113 Z2536 113),Z7351,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3467⟩,⟨⟨(R u79 Z657 79),Z5591,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6749,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7563 u88 88) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3813⟩,⟨⟨Z922,Z5942,Z922,Z922⟩,⟨Z2107,Z6902,Z2107,Z2107⟩,Z2961,Z4356⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5041 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1180 u88 88),(R Z6238 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2340,Z7199,Z2340,Z2340⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z5255,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1491,Z6524,Z1491,Z1491⟩,⟨(R u113 Z2568 113),(R Z7437 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3555⟩,⟨⟨(R Z721 u110 110),Z5733,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6782,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u102 Z2791 102),Z7695,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3868⟩,⟨⟨Z971,Z6034,Z971,Z971⟩,⟨(R u44 Z2138 44),(R Z6939 u104 104),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u90 Z3007 90),Z4652⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5068,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1267 90),Z6298,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2401,(R Z7244 u110 110),Z2401,Z2401⟩,(R u63 Z3270 63)⟩,⟨⟨Z460,Z5296,Z460,Z460⟩,⟨(R u22 Z1520 22),(R Z6588 u110 110),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2622 113),(R (R Z7494 u88 88) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3618⟩,⟨⟨(R u79 Z751 79),Z5824,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6811 u104 104),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2855,(R Z7763 u110 110),Z2855,Z2855⟩,(R Z4098 u76 76)⟩,⟨⟨(R u92 Z1010 92),Z6104,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2155,Z6990,Z2155,Z2155⟩,Z3068,(R Z4915 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5144,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z6350 u88 88),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u49 Z2511 49),(R Z7288 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3317⟩,⟨⟨(R u79 Z550 79),Z5450,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6692 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2680,(R Z7529 u88 88),Z2680,Z2680⟩,Z3735⟩,⟨⟨(R u79 (R u72 Z792 72) 79),Z5851,(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6849 u104 104),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,(R (R Z2909 u88 88) u104 104),Z4182⟩,⟨⟨(R u22 Z1077 22),Z6160,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2237 u108 108),Z7080,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3154 127),(R Z4954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5010 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z6208 u104 104),Z1129,Z1129⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7173,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3225⟩,⟨⟨(R u79 Z340 79),Z5191,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1427 92),Z6416,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2540 113),Z7395,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3493⟩,⟨⟨Z669,Z5649,Z669,Z669⟩,⟨(R Z1737 u38 38),Z6755,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2739 113),Z7578,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3829⟩,⟨⟨Z940,Z5964,Z940,Z940⟩,⟨Z2113,Z6908,Z2113,Z2113⟩,(R Z2989 u26 26),Z4426⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5046 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1186 22),Z6256,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2345 u110 110),(R Z7205 u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z426 1),Z5263,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,(R Z6544 u104 104),Z1497,Z1497⟩,⟨(R u113 Z2572 113),Z7444,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3575⟩,⟨⟨(R u15 Z732 15),Z5739,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1824 36),Z6790,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2806,(R Z7715 u104 104),Z2806,Z2806⟩,Z3877⟩,⟨⟨Z977,Z6042,Z977,Z977⟩,⟨Z2142,(R Z6948 u88 88),Z2142,Z2142⟩,(R u90 Z3011 90),Z4688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5072,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1274,Z6314,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7248,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z482 u26 26),Z5303,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1532 90),(R Z6604 u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2633 113),(R Z7512 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩,⟨⟨(R u79 Z755 79),Z5834,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,Z6829,Z1885,Z1885⟩,⟨Z2875,(R (R Z7778 u104 104) u110 110),Z2875,Z2875⟩,(R Z4114 u76 76)⟩,⟨⟨(R Z1019 u88 88),(R Z6114 u88 88),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2172,Z7006,Z2172,Z2172⟩,(R u92 Z3106 92),(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5165,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1332 90),(R Z6362 u88 88),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u49 Z2524 49),(R Z7293 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375⟩,⟨⟨(R u79 Z557 79),Z5462,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,Z6704,Z1606,Z1606⟩,⟨Z2688,(R Z7537 u88 88),Z2688,Z2688⟩,Z3747⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5856,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1998,(R (R Z6865 u104 104) u110 110),Z1998,Z1998⟩,(R u49 Z2920 49),Z4241⟩,⟨⟨(R u22 Z1081 22),Z6170,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u44 Z2243 44),(R (R Z7088 u88 88) u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3165 127),(R Z4960 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4984 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1086 22),(R Z6180 u88 88),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u44 Z2248 44),(R Z7094 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3194⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z5174,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1356,(R (R Z6376 u88 88) u104 104),Z1356,Z1356⟩,⟨(R u113 Z2529 113),(R Z7317 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3418⟩,⟨⟨(R u15 Z622 15),Z5490,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u92 Z1645 92),Z6716,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R Z2697 u100 100),(R (R Z7549 u88 88) u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5864,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),(R Z6879 u110 110),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u113 Z2943 113),Z4326⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5034 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,Z6222,Z1153,Z1153⟩,⟨Z2300,Z7186,Z2300,Z2300⟩,(R u63 Z3232 63)⟩,⟨⟨(R u72 Z380 72),Z5219,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1447,Z6444,Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R (R Z7407 u88 88) u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3510⟩,⟨⟨Z691,Z5661,Z691,Z691⟩,⟨Z1808,Z6763,Z1808,Z1808⟩,⟨(R u22 Z2762 22),(R (R Z7614 u104 104) u110 110),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3845⟩,⟨⟨Z961,Z6000,Z961,Z961⟩,⟨Z2130,Z6921,Z2130,Z2130⟩,Z2997,Z4506⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5052 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R Z6280 u110 110),Z1200,Z1200⟩,⟨Z2355,(R (R Z7211 u88 88) u110 110),Z2355,Z2355⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z446 65),Z5288,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,Z6560,Z1504,Z1504⟩,⟨(R u113 Z2577 113),Z7458,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3595⟩,⟨⟨(R u79 Z744 79),Z5748,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6797 u88 88),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u127 Z2840 127),(R Z7734 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3883⟩,⟨⟨Z989,Z6068,Z989,Z989⟩,⟨(R u44 Z2148 44),(R Z6956 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u127 Z3050 127),Z4719⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5131,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z6336 u110 110),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u44 Z2465 44),Z7262,(R u44 Z2465 44),(R u44 Z2465 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u90 Z495 90),Z5309,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1542,(R Z6648 u104 104),Z1542,Z1542⟩,⟨Z2647,(R Z7520 u88 88),Z2647,Z2647⟩,Z3665⟩,⟨⟨(R u15 Z762 15),Z5841,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1956 102),Z6837,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2884,Z7796,Z2884,Z2884⟩,Z4138⟩,⟨⟨Z1063,Z6136,Z1063,Z1063⟩,⟨(R Z2186 u108 108),Z7034,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3124,(R Z4929 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5000 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1090 22),Z6194,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u44 Z2252 44),Z7131,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3201⟩,⟨⟨(R u102 Z291 102),Z5182,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u92 Z1369 92),(R Z6390 u88 88),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2533 113),(R Z7346 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3456⟩,⟨⟨(R u79 Z647 79),Z5503,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6734 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R Z7556 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3773⟩,⟨⟨(R u90 Z905 90),Z5870,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z2047 36),Z6898,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u113 Z2955 113),Z4350⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5038 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1176 u88 88),Z6230,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2321,Z7193,Z2321,Z2321⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5245,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1481,Z6504,Z1481,Z1481⟩,⟨(R u49 Z2549 49),Z7421,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3540⟩,⟨⟨Z718,Z5706,Z718,Z718⟩,⟨(R Z1815 u100 100),Z6776,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2782 102),Z7688,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3854⟩,⟨⟨Z967,Z6020,Z967,Z967⟩,⟨Z2135,Z6935,Z2135,Z2135⟩,Z3003,Z4540⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5056 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1259 u26 26),Z6292,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2364,Z7238,Z2364,Z2364⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z452 65),Z5293,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1514 22),Z6572,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2598 49),Z7486,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3615⟩,⟨⟨(R u79 Z748 79),Z5818,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6804 u88 88),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u127 Z2849 127),(R Z7751 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u92 Z1004 92),Z6098,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u44 Z2152 44),Z6983,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3061 127),(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5137,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z6344,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7275 u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z507 u76 76),Z5436,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6664,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2667 36),(R Z7525 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3703⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5847,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6845,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R Z2906 u104 104),(R Z7831 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z4170⟩,⟨⟨(R Z1072 u86 86),Z6148,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2197 44),Z7057,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u127 Z3151 127),(R Z4934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5006 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1094 22),Z6202,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z7156 u104 104),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3218⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5187,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z6400 u88 88),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2537 113),Z7352,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3488⟩,⟨⟨(R u79 Z658 79),Z5604,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6750 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R Z7564 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3823⟩,⟨⟨Z925,Z5956,Z925,Z925⟩,⟨Z2108,(R Z6903 u88 88),Z2108,Z2108⟩,Z2965,Z4358⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5043 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,(R Z6240 u88 88),Z1181,Z1181⟩,⟨(R Z2342 u110 110),Z7200,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3253 127)⟩,⟨⟨Z406,Z5256,Z406,Z406⟩,⟨Z1494,Z6526,Z1494,Z1494⟩,⟨(R u113 Z2569 113),(R Z7440 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3560⟩,⟨⟨(R u15 Z726 15),Z5734,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1821 36),Z6783,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2793 102),Z7696,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3873⟩,⟨⟨Z973,Z6036,Z973,Z973⟩,⟨(R u44 Z2139 44),Z6943,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3008,Z4678⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5069,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1268 90),Z6306,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7245,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨Z470,Z5297,Z470,Z470⟩,⟨(R u90 Z1527 90),Z6592,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2623 113),(R (R Z7497 u88 88) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3619⟩,⟨⟨(R u79 Z752 79),Z5826,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1837 36),(R Z6814 u110 110),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2859,Z7766,Z2859,Z2859⟩,(R Z4100 u76 76)⟩,⟨⟨(R u92 Z1011 92),Z6108,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2156,Z6992,Z2156,Z2156⟩,Z3071,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5145,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z6352 u88 88),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u49 Z2514 49),Z7290,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨(R u79 Z551 79),Z5456,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6696 u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2682,(R Z7530 u88 88),Z2682,Z2682⟩,Z3737⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z5853,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6852 u110 110),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R (R Z2910 u88 88) u104 104),Z4186⟩,⟨⟨(R u22 Z1078 22),Z6164,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R Z2238 u108 108),(R Z7084 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3162 127),(R Z4955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5011 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1130,Z6210,Z1130,Z1130⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7174 u88 88),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,(R Z3226 u110 110)⟩,⟨⟨(R u79 Z341 79),Z5211,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z6422 u104 104),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2541,(R Z7400 u88 88),Z2541,Z2541⟩,Z3495⟩,⟨⟨Z671,Z5655,Z671,Z671⟩,⟨(R u102 Z1755 102),(R Z6757 u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2744 113),(R Z7581 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3830⟩,⟨⟨Z948,Z5968,Z948,Z948⟩,⟨Z2115,(R Z6910 u104 104),Z2115,Z2115⟩,(R Z2990 u26 26),Z4466⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5047 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1187,Z6260,Z1187,Z1187⟩,⟨Z2349,(R Z7206 u88 88),Z2349,Z2349⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z434 65),Z5264,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,Z6546,Z1499,Z1499⟩,⟨(R u113 Z2573 113),(R Z7446 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3577⟩,⟨⟨(R u15 Z735 15),Z5740,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1825 36),Z6791,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2814 63),(R Z7716 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3878⟩,⟨⟨Z980,(R Z6046 u88 88),Z980,Z980⟩,⟨Z2144,(R Z6949 u88 88),Z2144,Z2144⟩,(R u63 Z3024 63),Z4691⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5098,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1280,Z6316,Z1280,Z1280⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7250 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z483 u26 26),Z5304,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1533 90),Z6620,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),(R Z7513 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩,⟨⟨(R u79 Z757 79),Z5835,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z6830,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2878,(R Z7779 u104 104),Z2878,Z2878⟩,(R Z4116 u76 76)⟩,⟨⟨Z1023,(R Z6116 u88 88),Z1023,Z1023⟩,⟨Z2182,Z7007,Z2182,Z2182⟩,(R u92 Z3110 92),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5167,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1333 90),(R Z6364 u88 88),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2525 113),Z7296,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3378⟩,⟨⟨(R u44 Z580 44),Z5463,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1629 u28 28),Z6706,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2691,(R (R Z7539 u88 88) u104 104),Z2691,Z2691⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5857,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,(R Z6866 u104 104),Z2015,Z2015⟩,(R u49 Z2921 49),Z4242⟩,⟨⟨(R u22 Z1082 22),Z6172,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7089 u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R u127 Z3166 127),(R Z4962 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4991 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1087 22),Z6182,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u44 Z2249 44),Z7118,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3195⟩,⟨⟨(R u102 Z282 102),Z5175,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1363 u28 28),(R Z6378 u88 88),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2530 113),(R Z7318 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3420⟩,⟨⟨(R u15 Z634 15),Z5491,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),(R Z6717 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2698 u100 100),(R (R Z7550 u88 88) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3765⟩,⟨⟨Z864,Z5865,Z864,Z864⟩,⟨(R u36 Z2035 36),Z6881,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u113 Z2946 113),Z4342⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5035 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,Z6224,Z1167,Z1167⟩,⟨Z2303,(R Z7188 u88 88),Z2303,Z2303⟩,(R u63 Z3234 63)⟩,⟨⟨(R u72 Z390 72),Z5220,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1452,Z6494,Z1452,Z1452⟩,⟨(R u49 Z2546 49),(R Z7408 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3536⟩,⟨⟨Z692,Z5662,Z692,Z692⟩,⟨(R Z1812 u100 100),(R Z6765 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u22 Z2768 22),(R Z7615 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3847⟩,⟨⟨Z964,(R Z6004 u104 104),Z964,Z964⟩,⟨Z2131,Z6929,Z2131,Z2131⟩,(R u90 Z2998 90),Z4510⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5053 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,Z6284,Z1235,Z1235⟩,⟨Z2358,(R Z7212 u88 88),Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z447 65),Z5289,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1508 22),Z6562,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2593,Z7459,Z2593,Z2593⟩,Z3596⟩,⟨⟨(R u79 Z745 79),Z5749,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1830 36),(R (R Z6799 u88 88) u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2841 127),Z7738,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3885⟩,⟨⟨(R Z995 u28 28),(R Z6088 u110 110),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u44 Z2149 44),(R Z6957 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u127 Z3051 127),Z4730⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5134,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z6338,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2478,Z7263,Z2478,Z2478⟩,(R u127 Z3296 127)⟩,⟨⟨Z503,Z5310,Z503,Z503⟩,⟨(R u90 Z1545 90),(R Z6650 u104 104),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u36 Z2664 36),(R Z7521 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3686⟩,⟨⟨(R u15 Z764 15),Z5843,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1957 102),Z6839,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2885,(R (R Z7828 u104 104) u110 110),Z2885,Z2885⟩,Z4142⟩,⟨⟨Z1064,Z6140,Z1064,Z1064⟩,⟨(R Z2187 u110 110),Z7036,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u63 Z3127 63),(R Z4930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5001 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1091 22),Z6196,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7133 u110 110),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3208⟩,⟨⟨(R u15 Z315 15),Z5183,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 Z1375 92),(R Z6394 u88 88),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2534 113),(R Z7349 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨(R u79 Z648 79),Z5504,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6746,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z7561 u88 88) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3774⟩,⟨⟨(R Z913 u86 86),Z5871,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2083,Z6899,Z2083,Z2083⟩,(R u113 Z2956 113),Z4354⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5039 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1177 u88 88),Z6232,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2338,Z7194,Z2338,Z2338⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z5247,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1482,Z6512,Z1482,Z1482⟩,⟨(R u49 Z2550 49),Z7434,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3543⟩,⟨⟨(R Z719 u110 110),Z5728,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1817,Z6777,Z1817,Z1817⟩,⟨(R u102 Z2787 102),(R Z7690 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3861⟩,⟨⟨Z969,Z6026,Z969,Z969⟩,⟨Z2136,Z6936,Z2136,Z2136⟩,(R u90 Z3004 90),Z4542⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5062,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1260 u26 26),(R Z6294 u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2367,Z7239,Z2367,Z2367⟩,(R u63 Z3268 63)⟩,⟨⟨Z455,Z5294,Z455,Z455⟩,⟨(R u22 Z1515 22),(R Z6576 u104 104),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2610 49),Z7488,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩,⟨⟨(R u79 Z749 79),Z5819,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1834 36),(R Z6805 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2850 127),(R Z7752 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4064 u76 76)⟩,⟨⟨(R u92 Z1005 92),Z6100,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2153,(R Z6985 u104 104),Z2153,Z2153⟩,(R u127 Z3062 127),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5140,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z6346,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7276 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z518 15),Z5439,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6668,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2669,(R (R Z7527 u88 88) u110 110),Z2669,Z2669⟩,Z3704⟩,⟨⟨(R u79 Z787 79),Z5848,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6846,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R Z2907 u88 88),(R Z7832 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z4174⟩,⟨⟨(R Z1074 u86 86),(R Z6154 u110 110),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2203,(R Z7068 u88 88),Z2203,Z2203⟩,(R u127 Z3152 127),(R Z4935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5008 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1095 22),Z6204,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z7159 u110 110),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3221⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z5188,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z6408,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2538 113),(R Z7363 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3489⟩,⟨⟨(R u79 Z659 79),Z5639,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6753,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z7565 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3826⟩,⟨⟨Z926,Z5960,Z926,Z926⟩,⟨Z2110,Z6906,Z2110,Z2110⟩,Z2986,Z4362⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5044 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1183 22),Z6244,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R Z2343 u110 110),(R Z7202 u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z414 1),Z5260,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,Z6536,Z1495,Z1495⟩,⟨(R u113 Z2570 113),Z7441,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3561⟩,⟨⟨(R u15 Z728 15),Z5735,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1822 36),Z6784,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2796 102),Z7702,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3874⟩,⟨⟨Z974,Z6038,Z974,Z974⟩,⟨(R u44 Z2140 44),Z6944,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u90 Z3009 90),Z4680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5070,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1271 90),Z6310,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7246,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨Z472,Z5299,Z472,Z472⟩,⟨Z1529,Z6596,Z1529,Z1529⟩,⟨(R u113 Z2624 113),(R Z7498 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3620⟩,⟨⟨(R u79 Z753 79),Z5828,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6815,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2871,Z7767,Z2871,Z2871⟩,(R Z4106 u76 76)⟩,⟨⟨Z1012,Z6110,Z1012,Z1012⟩,⟨Z2170,Z6998,Z2170,Z2170⟩,(R u44 Z3085 44),(R Z4917 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5146,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z6358 u88 88),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u49 Z2515 49),Z7291,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨(R u79 Z555 79),Z5460,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6698 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2684,(R (R Z7532 u88 88) u104 104),Z2684,Z2684⟩,Z3739⟩,⟨⟨(R u79 Z794 79),Z5854,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6853,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,(R (R Z2911 u88 88) u104 104),Z4194⟩,⟨⟨(R u22 Z1079 22),Z6166,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2240 u108 108),(R Z7085 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3163 127),(R Z4958 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5029 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1142,Z6212,Z1142,Z1142⟩,⟨(R u44 Z2261 44),Z7177,(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R Z3227 u110 110)⟩,⟨⟨(R u79 Z343 79),Z5214,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z6428,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2542 49),(R Z7401 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3496⟩,⟨⟨Z688,Z5656,Z688,Z688⟩,⟨(R u102 Z1756 102),(R Z6760 u110 110),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2745 113),(R Z7584 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3831⟩,⟨⟨Z949,(R Z5974 u88 88),Z949,Z949⟩,⟨Z2116,Z6914,Z2116,Z2116⟩,(R Z2991 u26 26),Z4470⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5049 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1193 22),Z6264,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2351,(R Z7207 u88 88),Z2351,Z2351⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z437 65),Z5265,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,Z6548,Z1500,Z1500⟩,⟨(R u113 Z2574 113),Z7450,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3589⟩,⟨⟨(R u15 Z741 15),Z5743,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6793 u88 88),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u63 Z2815 63),(R Z7717 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3879⟩,⟨⟨Z982,Z6058,Z982,Z982⟩,⟨Z2145,(R Z6950 u88 88),Z2145,Z2145⟩,(R u63 Z3025 63),Z4694⟩⟩,⟨⟨⟨Z139,Z5123,Z139,Z139⟩,⟨Z1287,Z6320,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7254,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z484 u26 26),Z5306,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1536,(R Z6630 u104 104),Z1536,Z1536⟩,⟨(R u113 Z2635 113),(R (R Z7515 u88 88) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨Z758,Z5836,Z758,Z758⟩,⟨(R u102 Z1899 102),(R Z6832 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2881,(R Z7780 u104 104),Z2881,Z2881⟩,(R Z4118 u76 76)⟩,⟨⟨(R u22 Z1025 22),Z6128,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z7018 u104 104) u110 110),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,(R u92 Z3112 92),(R Z4922 u76 76)⟩⟩,⟨⟨⟨Z244,Z5168,Z244,Z244⟩,⟨(R u90 Z1334 90),(R Z6368 u88 88),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2526 113),(R Z7309 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3412⟩,⟨⟨(R Z586 u28 28),Z5481,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1630,Z6708,Z1630,Z1630⟩,⟨(R Z2694 u100 100),(R Z7544 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5858,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2024 u104 104),(R Z6867 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u49 Z2930 49),Z4243⟩,⟨⟨(R u22 Z1083 22),Z6174,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u44 Z2245 44),(R (R Z7091 u88 88) u110 110),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3175,(R Z4963 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22699 ok22699)
