import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s16607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1098953083654496264) (lf 57349) (lf 57349)) (node (lf 7852236851) (lf 7674728321559367811092) (lf 7852236851) (lf 7852236851)) (lf 1621361843598295080) (lf 113262784905294)) (node (node (lf 13892706439) (lf 12818186282) (lf 13892706439) (lf 13892706439)) (node (lf 532543) (lf 1044949469739221040) (lf 532543) (lf 532543)) (lf 70926889361469) (lf 8265105194513416765456)) (node (node (lf 6107144219) (lf 1098986069003329604) (lf 6107144219) (lf 6107144219)) (node (lf 61028331806795) (lf 9003002015344788996178) (lf 61028331806795) (lf 61028331806795)) (lf 3490079) (lf 8264979100320919928860)) (node (node (lf 319523) (lf 9002893888271801679880) (lf 319523) (lf 319523)) (lf 138003407855819) (lf 3424633) (lf 123157785346106))) (node (node (node (lf 4630683653) (lf 122608700391436) (lf 4630683653) (lf 4630683653)) (node (lf 9076653868811560468630) (lf 8560280123490093989908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16443662547) (lf 6198790635077291409424)) (node (node (lf 10403094675) (lf 122608700391472) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231119008) (lf 936849882932019256) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2105567) (lf 8264843990133075312664)) (node (node (lf 85835946946058649289785356) (lf 1044957722653294666) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1712335) (lf 3506487) (lf 136349911810076)) (node (node (lf 1035923583082487942) (lf 107756703318028) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8389369885) (lf 963877532305375248) (lf 963883578277150798))) (node (node (node (lf 22541666230281) (lf 860278798225293332) (lf 22541666230281) (lf 22541666230281)) (node (lf 106115288719529) (lf 101158828245034) (lf 106115288719529) (lf 106115288719529)) (lf 2007282) (lf 8043483056850111528976)) (node (node (lf 83572884127876) (lf 122607895019576) (lf 83572884127876) (lf 83572884127876)) (node (lf 15503843527) (lf 1098989367538040892) (lf 15503843527) (lf 15503843527)) (lf 8658034753) (lf 7084387477402337886232)) (node (node (lf 1319055) (lf 1099005860212703327) (lf 1319055) (lf 1319055)) (lf 8929206034056095482002) (lf 3162443) (lf 11275305000)) (node (node (lf 15637881001) (lf 1098993765584617484) (lf 15637881001) (lf 15637881001)) (lf 12987084341976450695248) (lf 963877533110681628) (lf 136354475212896))) (node (node (node (lf 5033271307) (lf 1099000914557960212) (lf 5033271307) (lf 5033271307)) (node (lf 1531963) (lf 1098979471933243440) (lf 1531963) (lf 1531963)) (lf 13872528070710259515448) (lf 819734305340571664)) (node (node (lf 84626873552489231146975240) (lf 127558314950716) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1044949476048404616) (lf 9002956971651933814852) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 3195149) (lf 1008889887736987672)) (node (node (lf 6509830173) (lf 828737101985349640) (lf 6509830173) (lf 6509830173)) (lf 16577650899) (lf 3375457) (lf 864791192335286326)) (node (node (lf 1369121227842846736) (lf 1098959680723877908) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 1892455) (lf 13087719478) (lf 882810539452432392)))) (node (node (node (node (lf 1106053) (lf 122606686879756) (lf 1106053) (lf 1106053)) (node (lf 7852204053) (lf 9002893894868871446548) (lf 7852204053) (lf 7852204053)) (lf 136355080093864) (lf 1117010368419266646)) (node (node (lf 26939175854089) (lf 122608700391466) (lf 26939175854089) (lf 26939175854089)) (node (lf 1581247) (lf 1044956066809086000) (lf 1581247) (lf 1581247)) (lf 14020088513050675216444) (lf 119856431841296)) (node (node (lf 12550643867) (lf 990900776048754758) (lf 12550643867) (lf 12550643867)) (lf 131405532684431) (lf 3227943) (lf 105563585773596)) (node (node (lf 1376388) (lf 9002956938666584981512) (lf 1376388) (lf 1376388)) (lf 9224371956933029609626) (lf 3187075) (lf 8265105220901695832128))) (node (node (node (lf 1613957) (lf 111063492804620) (lf 1613957) (lf 1613957)) (node (lf 3825655833) (lf 91263492030502) (lf 3825655833) (lf 3825655833)) (lf 16846315731) (lf 7895891089861657165840)) (node (node (lf 14161436819) (lf 122610311200816) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 1098979471933276216) (lf 1614019) (lf 1614019)) (lf 2056415) (lf 6715371531134182948888)) (node (node (lf 990879889489084564) (lf 1004423677142073424) (lf 990879889489084564) (lf 990879889489084564)) (lf 1712273) (lf 3350935) (lf 7084369471799921393704)) (node (node (lf 26940786663433) (lf 936849882931986444) (lf 26940786663433) (lf 26940786663433)) (lf 15101304989) (lf 878287699444989976) (lf 13825441870))) (node (node (node (lf 9740061028098951421956) (lf 1004403881905946644) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 136901614297257) (lf 114354578489386) (lf 136901614297257) (lf 136901614297257)) (lf 7986667575) (lf 702640715028725776)) (node (node (lf 3691192343) (lf 1004411580903374904) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489704943750) (lf 1098992666072973372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 141303889002688) (lf 8265006119719660945432)) (node (node (lf 1269903) (lf 74770817318920) (lf 1269903) (lf 1269903)) (lf 7852417093) (lf 3211601) (lf 102266258800686)) (node (node (lf 10994736874783047434250) (lf 7674593213570546450452) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 12987084341976450596896) (lf 107212853706780) (lf 12818571324))) (node (node (node (lf 9887580933094851559428) (lf 1004403883113906214) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 137451705688242) (lf 114354578489392) (lf 137451705688242) (lf 137451705688242)) (lf 17249018101) (lf 102264245534736)) (node (node (lf 10330428900450345582600) (lf 1004411581708681284) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14698537163) (lf 9002920943954426413126) (lf 14698537163) (lf 14698537163)) (lf 3375385) (lf 6862945485923151052828)) (node (node (lf 4362346513) (lf 990866690986606600) (lf 4362346513) (lf 4362346513)) (lf 15101255833) (lf 3514795) (lf 8265123229802647207990)) (node (node (lf 133603213631667) (lf 828743699323617300) (lf 133603213631667) (lf 133603213631667)) (lf 16040927463) (lf 963877535123947578) (lf 891787499385962504)))) (node (node (node (node (lf 1204359) (lf 6375735308) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 9002920916466635718676) (lf 1499191) (lf 1499191)) (lf 16040911055) (lf 119859854671962)) (node (node (lf 44533509398537) (lf 114362027737130) (lf 44533509398537) (lf 44533509398537)) (node (lf 1581121) (lf 9002839868166017318962) (lf 1581121) (lf 1581121)) (lf 1056863) (lf 1008885489690476560)) (node (node (lf 12550627467) (lf 1098987168514752575) (lf 12550627467) (lf 12550627467)) (lf 8781650092566125265038) (lf 3309867) (lf 8265105201110486532124)) (node (node (lf 100617059377319) (lf 882786895388639244) (lf 100617059377319) (lf 100617059377319)) (lf 68725987057755) (lf 3416479) (lf 981890280205271104))) (node (node (node (lf 4765048839) (lf 122609640030220) (lf 4765048839) (lf 4765048839)) (node (lf 4362543145) (lf 828753594928267302) (lf 4362543145) (lf 4362543145)) (lf 2007157) (lf 9150269686876188377104)) (node (node (lf 1946361877) (lf 1004403883919212594) (lf 1946361877) (lf 1946361877)) (node (lf 1613893) (lf 9002947957855609290808) (lf 1613893) (lf 1613893)) (lf 1958079) (lf 92369177608216)) (node (node (lf 270359) (lf 1004423677276291154) (lf 270359) (lf 270359)) (lf 6107586579) (lf 3547567) (lf 102265856147496)) (node (node (lf 31339370061833) (lf 120952453562380) (lf 31339370061833) (lf 31339370061833)) (lf 778331) (lf 963877532842246168) (lf 123159664394326))) (node (node (node (lf 10268778629) (lf 882786897200971796) (lf 10268778629) (lf 10268778629)) (node (lf 136902151184537) (lf 97860561813552) (lf 136902151184537) (lf 136902151184537)) (lf 16712130743) (lf 92368640737296)) (node (node (lf 10268893319) (lf 1044957721445335096) (lf 10268893319) (lf 10268893319)) (node (lf 1908935) (lf 1099005860212703292) (lf 1908935) (lf 1908935)) (lf 3219847) (lf 8043708241229526974488)) (node (node (lf 1826967) (lf 7231790284410349322248) (lf 1826967) (lf 1826967)) (lf 6241689621) (lf 3359063) (lf 136351119769646)) (node (node (lf 104465350049934) (lf 1098959680723828756) (lf 104465350049934) (lf 104465350049934)) (lf 106994141370981130044981282) (lf 1008913530592428078) (lf 1004384089891045384))) (node (node (node (lf 1206980094371930116) (lf 1004410480183771174) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35738222026781) (lf 936856480001851440) (lf 35738222026781) (lf 35738222026781)) (lf 16712016057) (lf 8043645186436697161744)) (node (node (lf 10805780629) (lf 945863680263340100) (lf 10805780629) (lf 10805780629)) (node (lf 14832722117) (lf 9003002008747719229510) (lf 14832722117) (lf 14832722117)) (lf 3375389) (lf 756690507627036700)) (node (node (lf 10805813393) (lf 8560117987306438590472) (lf 10805813393) (lf 10805813393)) (lf 1843353) (lf 3342691) (lf 136351656640566)) (node (node (lf 133053390700723) (lf 8117396136133673811988) (lf 133053390700723) (lf 133053390700723)) (lf 16040911015) (lf 1116999922454822970) (lf 1004413776705437704)))) (node (node (node (node (lf 873778601320824964) (lf 6375833612) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 101717107957927) (lf 9002947938064399990804) (lf 101717107957927) (lf 101717107957927)) (lf 1990771) (lf 16644595832)) (node (node (lf 114359947894926) (lf 12818284592) (lf 114359947894926) (lf 114359947894926)) (node (lf 106115624272032) (lf 9002947954557074407474) (lf 106115624272032) (lf 106115624272032)) (lf 115457138689183988937637950) (lf 6198808653873847435288)) (node (node (lf 33537050976269) (lf 1004418179181199434) (lf 33537050976269) (lf 33537050976269)) (lf 184724396580942) (lf 3375413) (lf 981870488995971100)) (node (node (lf 127005875314855) (lf 1098959680723648524) (lf 127005875314855) (lf 127005875314855)) (lf 68725718605853) (lf 3383707) (lf 12885917760))) (node (node (node (lf 13355901063) (lf 127550328922124) (lf 13355901063) (lf 13355901063)) (node (lf 8120639529) (lf 9002893904764476096550) (lf 8120639529) (lf 8120639529)) (lf 1024117) (lf 6862891436130552741904)) (node (node (lf 86321931657349) (lf 1004410480989077554) (lf 86321931657349) (lf 86321931657349)) (node (lf 12027736550504854511682) (lf 936856480001851452) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8658067577) (lf 7084369463003828371480)) (node (node (lf 778263) (lf 1099000918718709842) (lf 778263) (lf 778263)) (lf 1089990970954113218) (lf 3293509) (lf 123156577386536)) (node (node (lf 12416524455) (lf 1098986069003108364) (lf 12416524455) (lf 12416524455)) (lf 1827035) (lf 107212585271320) (lf 14362312790))) (node (node (node (lf 11342651529) (lf 1004417076045676564) (lf 11342651529) (lf 11342651529)) (node (lf 1116998273120780440) (lf 891813885987192880) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16577781943) (lf 7084369458605781860368)) (node (node (lf 12282159239) (lf 122609505796156) (lf 12282159239) (lf 12282159239)) (node (lf 1613961) (lf 9002920942854914785348) (lf 1613961) (lf 1613961)) (lf 3227913) (lf 8265123213309972791320)) (node (node (lf 1318945) (lf 8559955857719852957704) (lf 1318945) (lf 1318945)) (lf 1761367) (lf 3539287) (lf 7896071254737473241142)) (node (node (lf 35737416622121) (lf 882786895388868628) (lf 35737416622121) (lf 35737416622121)) (lf 16242229442) (lf 927848737836482614) (lf 105012487651336))) (node (node (node (lf 13892722831) (lf 990896932522786854) (lf 13892722831) (lf 13892722831)) (node (lf 4362575901) (lf 1098987168514752560) (lf 4362575901) (lf 4362575901)) (lf 8255135803) (lf 7896134284241535614992)) (node (node (lf 12416393353) (lf 1044942878508122180) (lf 12416393353) (lf 12416393353)) (node (lf 1810641) (lf 9003002010946742485066) (lf 1810641) (lf 1810641)) (lf 3522845) (lf 8264961085922410414108)) (node (node (lf 12953329817) (lf 990866690986704904) (lf 12953329817) (lf 12953329817)) (lf 67626072694859) (lf 3342697) (lf 9150449853951027707962)) (node (node (lf 4094107699) (lf 990873288056471572) (lf 4094107699) (lf 4094107699)) (lf 1908841) (lf 981897981551394894) (lf 1004423672310235144))))) (node (node (node (node (node (lf 90117) (lf 1099000913752653832) (lf 90117) (lf 90117)) (node (lf 7852154901) (lf 7748515297854340235284) (lf 7852154901) (lf 7852154901)) (lf 16712016103) (lf 981902379597906006)) (node (node (lf 13892968591) (lf 12818284586) (lf 13892968591) (lf 13892968591)) (node (lf 516155) (lf 1098992666072973360) (lf 516155) (lf 516155)) (lf 14020102025499227619420) (lf 117657408552976)) (node (node (lf 6107389979) (lf 1099000917779185732) (lf 6107389979) (lf 6107389979)) (node (lf 61028331806791) (lf 9003056058540317540434) (lf 61028331806791) (lf 61028331806791)) (lf 3522847) (lf 102265050841116)) (node (node (lf 352291) (lf 8117504215927661133832) (lf 352291) (lf 352291)) (lf 9224371956933029675210) (lf 3449251) (lf 1008908579434659898))) (node (node (node (lf 1122437) (lf 108864469516300) (lf 1122437) (lf 1122437)) (node (lf 1515577) (lf 9003001981259928535060) (lf 1515577) (lf 1515577)) (lf 16443662515) (lf 6715299469142098378768)) (node (node (lf 12013707411) (lf 111057050353712) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 945857082320977976) (lf 565315) (lf 565315)) (lf 2105535) (lf 85772107743256)) (node (node (lf 85837127663781805736280084) (lf 1098989367538040895) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 15101206735) (lf 3359035) (lf 10469998620)) (node (node (lf 1035927981128999046) (lf 120952453464076) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 15101305051) (lf 981891930814890000) (lf 8265123242996786741326))) (node (node (node (lf 9739988966106397196292) (lf 1004393986301149204) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 106115288719513) (lf 4026925098) (lf 106115288719513) (lf 106115288719513)) (lf 2031861) (lf 8264843985735028801552)) (node (node (lf 85771907383428) (lf 882810542673657912) (lf 85771907383428) (lf 85771907383428)) (node (lf 13893165191) (lf 945870276460675132) (lf 13893165191) (lf 13893165191)) (lf 8657838145) (lf 837753101896597528)) (node (node (lf 1564833) (lf 1099005867393450088) (lf 1564833) (lf 1564833)) (lf 6241804357) (lf 3195211) (lf 1116985074887098408)) (node (node (lf 15637749897) (lf 1044956066809085964) (lf 15637749897) (lf 15637749897)) (lf 12986944728738600452128) (lf 981891931620196380) (lf 15033401440))) (node (node (node (lf 5033517067) (lf 105014500868134) (lf 5033517067) (lf 5033517067)) (node (lf 33539064487979) (lf 107756703416368) (lf 33539064487979) (lf 33539064487979)) (lf 13872528070710259417144) (lf 7084387473004291375120)) (node (node (lf 10330428900450345598996) (lf 134155384815676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12175256455500754599946) (lf 8560280149878373056580) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3244301) (lf 136349643374616)) (node (node (lf 2214797329) (lf 74770817613832) (lf 2214797329) (lf 2214797329)) (lf 16577650887) (lf 3408225) (lf 8265069186607118663734)) (node (node (lf 1369129474381381648) (lf 801722101559345172) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 7047274567) (lf 1116999922186387510) (lf 882780300131205128)))) (node (node (node (node (lf 1138821) (lf 12818137100) (lf 1138821) (lf 1138821)) (node (lf 7852236821) (lf 7748524305053594992660) (lf 7852236821) (lf 7852236821)) (lf 7181262891) (lf 117660831416406)) (node (node (lf 26939175837705) (lf 108864469516330) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564859) (lf 1098999263142838320) (lf 1564859) (lf 1564859)) (lf 14020102025498824769596) (lf 981863891926204432)) (node (node (lf 14698127515) (lf 1004423676470984774) (lf 14698127515) (lf 14698127515)) (lf 8781650092566125297862) (lf 3162411) (lf 864776898684125212)) (node (node (lf 1368103) (lf 9003001974662858768392) (lf 1368103) (lf 1368103)) (lf 9224371956382669815962) (lf 3219847) (lf 117660629778496))) (node (node (node (lf 1105927) (lf 111057050353676) (lf 1105927) (lf 1105927)) (node (lf 8120639543) (lf 891803990382477350) (lf 8120639543) (lf 8120639543)) (lf 16846315699) (lf 8043465042451602014224)) (node (node (lf 7748434236364146507923) (lf 127556167467056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630403) (lf 7748515317645549535288) (lf 1630403) (lf 1630403)) (lf 2023663) (lf 6862945483724127797272)) (node (node (lf 120957017759898) (lf 1044949475577888848) (lf 120957017759898) (lf 120957017759898)) (lf 15101206673) (lf 3440961) (lf 8264961092519480180776)) (node (node (lf 57727649128487) (lf 1098979471933243404) (lf 57727649128487) (lf 57727649128487)) (lf 123160135155868) (lf 878301993096364056) (lf 8265123247394833252438))) (node (node (node (lf 92919001325703) (lf 81370236289044) (lf 92919001325703) (lf 92919001325703)) (node (lf 136901614297241) (lf 1098986069003108394) (lf 136901614297241) (lf 136901614297241)) (lf 16712130803) (lf 6862945479326081286160)) (node (node (lf 5838675991) (lf 1004418177973239864) (lf 5838675991) (lf 5838675991)) (node (lf 1630405) (lf 1098993765584617532) (lf 1630405) (lf 1630405)) (lf 3162371) (lf 105563317338136)) (node (node (lf 1564827) (lf 990866690986311688) (lf 1564827) (lf 1564827)) (lf 5570600981) (lf 3244369) (lf 105564793733166)) (node (node (lf 10994736881380117200906) (lf 7748380189865518874644) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 15101305041) (lf 13087604776) (lf 105012487356424))) (node (node (node (lf 1206973497100812292) (lf 105014501015590) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1126004372998078618) (lf 120952453562416) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16712114409) (lf 9150422809263519252496)) (node (node (lf 10268893333) (lf 909834883244310596) (lf 10268893333) (lf 10268893333)) (node (lf 13893197963) (lf 9002947965552190685254) (lf 13893197963) (lf 13893197963)) (lf 3424537) (lf 8264898035527627112476)) (node (node (lf 6509830161) (lf 1098953083654111240) (lf 6509830161) (lf 6509830161)) (lf 2040023) (lf 3539297) (lf 981884782647132214)) (node (node (lf 133602945163411) (lf 7231952420594004721684) (lf 133602945163411) (lf 133602945163411)) (lf 16577798375) (lf 981891933633462330) (lf 1004411577682149384)))) (node (node (node (node (lf 1597575) (lf 14965669900) (lf 1597575) (lf 1597575)) (node (lf 31339772796967) (lf 7748569341049868779540) (lf 31339772796967) (lf 31339772796967)) (lf 16040911023) (lf 15033983072)) (node (node (lf 87970662170760) (lf 122610311200810) (lf 87970662170760) (lf 87970662170760)) (node (lf 35738222010417) (lf 936846584397135922) (lf 35738222010417) (lf 35738222010417)) (lf 1007735) (lf 136349106503696)) (node (node (lf 14698111115) (lf 1098987168514957382) (lf 14698111115) (lf 14698111115)) (lf 8781650092016033906830) (lf 3326251) (lf 117658213859356)) (node (node (lf 96218610196615) (lf 945837291111350284) (lf 96218610196615) (lf 96218610196615)) (lf 53332555816989) (lf 3506557) (lf 123158187999296))) (node (node (node (lf 11208302727) (lf 120952655151116) (lf 11208302727) (lf 11208302727)) (node (lf 4362543129) (lf 8560118003799113007142) (lf 4362543129) (lf 4362543129)) (lf 8389599349) (lf 684626316519211024)) (node (node (lf 204821) (lf 97862910705714) (lf 204821) (lf 204821)) (node (lf 1459221259480481796) (lf 9002956965054864048184) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1827007) (lf 9150341748868272947224)) (node (node (lf 778273) (lf 1044950569250971730) (lf 778273) (lf 778273)) (lf 133605361377491) (lf 3178821) (lf 105564391079976)) (node (node (lf 57728186064937) (lf 134148203708428) (lf 57728186064937) (lf 57728186064937)) (lf 778327) (lf 981891931351760920) (lf 9150593984532266614870))) (node (node (node (lf 11342520453) (lf 1004410478975811604) (lf 11342520453) (lf 11342520453)) (node (lf 136901614182553) (lf 936846584397054000) (lf 136901614182553) (lf 136901614182553)) (lf 16577880279) (lf 9150341744470226436112)) (node (node (lf 12282175639) (lf 1099000916973879352) (lf 12282175639) (lf 12282175639)) (node (lf 1630345) (lf 8117459212916736180292) (lf 1630345) (lf 1630345)) (lf 3318163) (lf 8265069170114444247064)) (node (node (lf 1564815) (lf 7674512142180183867400) (lf 1564815) (lf 1564815)) (lf 7852498965) (lf 3408215) (lf 11677958190)) (node (node (lf 130854635823270) (lf 801722100888240148) (lf 130854635823270) (lf 130854635823270)) (lf 1990887) (lf 13087653934) (lf 860278797419986952))) (node (node (node (lf 1171471) (lf 1004411579695415334) (lf 1171471) (lf 1171471)) (node (lf 4094124061) (lf 945863679390810160) (lf 4094124061) (lf 4094124061)) (lf 9445854497302812360888) (lf 105562780467216)) (node (node (lf 10268876937) (lf 1004418178778546244) (lf 10268876937) (lf 10268876937)) (node (lf 1663173) (lf 9002947967751213940810) (lf 1663173) (lf 1663173)) (lf 3391773) (lf 6862972507520915324956)) (node (node (lf 12953329821) (lf 9002839845076273135624) (lf 12953329821) (lf 12953329821)) (lf 2039961) (lf 3178857) (lf 12214829110)) (node (node (lf 133053122240658) (lf 9002839851673342902292) (lf 133053122240658) (lf 133053122240658)) (lf 16577781927) (lf 107214866972730) (lf 936853734980976648)))) (node (node (node (node (lf 872488965) (lf 14965768204) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651925158) (lf 8117513229723985657876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852679251) (lf 1597564)) (node (node (lf 114359947894920) (lf 14965768240) (lf 114359947894920) (lf 114359947894920)) (node (lf 140750441922744) (lf 9003001997752602951730) (lf 140750441922744) (lf 140750441922744)) (lf 2105595) (lf 6862891440528599253016)) (node (node (lf 51129237020685) (lf 1004423676739420234) (lf 51129237020685) (lf 51129237020685)) (lf 1513262256791076880) (lf 3424565) (lf 123155772080156)) (node (node (lf 127004935774343) (lf 91262686642188) (lf 127004935774343) (lf 127004935774343)) (lf 8389402717) (lf 3408255) (lf 8265105228598277226574))) (node (node (node (lf 13356032135) (lf 127558314950668) (lf 13356032135) (lf 13356032135)) (node (lf 8120639513) (lf 7674737338654227218470) (lf 8120639513) (lf 8120639513)) (lf 16645005554) (lf 7084252365015470014480)) (node (node (lf 702645114753925252) (lf 1044940128856637490) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12027736546106338197510) (lf 990899676335603772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8658067553) (lf 8264961083723387158552)) (node (node (lf 86441664369572614215221262) (lf 1044956066809110620) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 981902380672499858) (lf 3342661) (lf 9150593959243499175976)) (node (node (lf 11342766217) (lf 990906273405468684) (lf 11342766217) (lf 11342766217)) (lf 1827031) (lf 878301993364799516) (lf 123159932829786))) (node (node (node (lf 6198790635083801870468) (lf 1004418175557320724) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1116994424628641944) (lf 936849882931986480) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 16577650871) (lf 8264961079325340647440)) (node (node (lf 14429905047) (lf 122609640030268) (lf 14429905047) (lf 14429905047)) (node (lf 1908945) (lf 9002947964452679057476) (lf 1908945) (lf 1908945)) (lf 3293449) (lf 119856968712216)) (node (node (lf 2214830105) (lf 9002677715489687502856) (lf 2214830105) (lf 2214830105)) (lf 12618104422856248672278) (lf 3359067) (lf 8265006136212335362102)) (node (node (lf 26941189333009) (lf 936830091722620948) (lf 26941189333009) (lf 26941189333009)) (lf 7852597349) (lf 963877534855512118) (lf 1004400582565707784))) (node (node (node (lf 11745222795) (lf 1004423674323501094) (lf 11745222795) (lf 11745222795)) (node (lf 8389140541) (lf 1098989367538040880) (lf 8389140541) (lf 8389140541)) (lf 16846315739) (lf 8043708236831480463376)) (node (node (lf 6789122479188201341064) (lf 1044942872669577284) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1810629) (lf 9002956978249003581520) (lf 1810629) (lf 1810629)) (lf 3359007) (lf 100066027552796)) (node (node (lf 12953329809) (lf 1098953083654209544) (lf 12953329809) (lf 12953329809)) (lf 104576584825608357357961242) (lf 3252619) (lf 8043708259921224646714)) (node (node (lf 3825623061) (lf 1044916484390223892) (lf 3825623061) (lf 3825623061)) (lf 1621353597059760168) (lf 1008919579315667022) (lf 1044940126038065160))))) (node (node (node (node (node (lf 286725) (lf 122605478772748) (lf 286725) (lf 286725)) (node (lf 4094107669) (lf 8117450179329202356244) (lf 4094107669) (lf 4094107669)) (lf 15638257833) (lf 1008923977362178134)) (node (node (lf 7600842263877932630150) (lf 14965768234) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516151) (lf 990907372917112880) (lf 516151) (lf 516151)) (lf 114852675792889672658288700) (lf 963849493416689680)) (node (node (lf 10537361555) (lf 909835982755938374) (lf 10537361555) (lf 10537361555)) (node (lf 61028197556295) (lf 9003056064037875679324) (lf 61028197556295) (lf 61028197556295)) (lf 3162407) (lf 9150422815860589019164)) (node (node (lf 417827) (lf 9002947931467330224136) (lf 417827) (lf 417827)) (lf 8191345281055680184474) (lf 3506553) (lf 136351925076026))) (node (node (node (lf 1220741) (lf 108858027065356) (lf 1220741) (lf 1220741)) (node (lf 4362543159) (lf 9003056024455457079316) (lf 4362543159) (lf 4362543159)) (lf 16577880275) (lf 6862873421732043227152)) (node (node (lf 14161191059) (lf 114362027737136) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 990893079265771576) (lf 581699) (lf 581699)) (lf 2056439) (lf 9150287705672744402968)) (node (node (lf 121506572230805) (lf 1099000918181838922) (lf 121506572230805) (lf 121506572230805)) (lf 14027448465) (lf 3506491) (lf 1116978477817331740)) (node (node (lf 1035927981531652230) (lf 127550328537100) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 123709890977949) (lf 13087408144) (lf 9150593980134220103758))) (node (node (node (lf 9740061023700435124228) (lf 122605479002132) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 136902151184567) (lf 134148203610154) (lf 136902151184567) (lf 136902151184567)) (lf 8121147479) (lf 85771570872336)) (node (node (lf 85772108734596) (lf 1004410481391730744) (lf 85772108734596) (lf 85772108734596)) (node (lf 15503909063) (lf 990906273405468732) (lf 15503909063) (lf 15503909063)) (lf 17249018049) (lf 7896071238244798824472)) (node (node (lf 1826977) (lf 666607512983797768) (lf 1826977) (lf 1826977)) (lf 7852499027) (lf 3293515) (lf 6863008546213539004462)) (node (node (lf 1044936279962468488) (lf 1098999263142838284) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 12987084341976450695200) (lf 1008913529384468508) (lf 1117015861212676192))) (node (node (node (lf 13624369291) (lf 105014500917286) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550665754) (lf 108856349261872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16712130805) (lf 8043618164838932889616)) (node (node (lf 10330428896601853558792) (lf 891820491177246788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12175328513094792527882) (lf 9003002007648207601732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3293453) (lf 10201563160)) (node (node (lf 4362346521) (lf 936823494652854280) (lf 4362346521) (lf 4362346521)) (lf 9076798001593970114710) (lf 3440993) (lf 8265105215404137693238)) (node (node (lf 1466419) (lf 7674647256766074994708) (lf 1466419) (lf 1466419)) (lf 7047274535) (lf 107214598537270) (lf 1004410478170505224)))) (node (node (node (node (lf 1204357) (lf 14965620748) (lf 1204357) (lf 1204357)) (node (lf 1387172460931514418) (lf 9002902902068126203924) (lf 1387172460931514418) (lf 1387172460931514418)) (lf 1957999) (lf 1008926176385433690)) (node (node (lf 44531361882121) (lf 111063492804650) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564855) (lf 828760191998033970) (lf 1564855) (lf 1564855)) (lf 1056891) (lf 123154966773776)) (node (node (lf 12550627475) (lf 1044943978019749958) (lf 12550627475) (lf 12550627475)) (lf 8191291231262545068174) (lf 3195179) (lf 8265069172313467502620)) (node (node (lf 88859811084653856798556166) (lf 81367081844748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1810525) (lf 3375485) (lf 8265123235300205346880))) (node (node (node (lf 2617319431) (lf 114362027737100) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558553) (lf 936839987327270950) (lf 35737953558553) (lf 35737953558553)) (lf 16309182643) (lf 8264825971336519286800)) (node (node (lf 1220629) (lf 127558314950704) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 9002893914660080746552) (lf 1663171) (lf 1663171)) (lf 2023647) (lf 7084306412609045069848)) (node (node (lf 120956816408724) (lf 1044957723055947856) (lf 120956816408724) (lf 120956816408724)) (lf 6107619411) (lf 3506497) (lf 9150404808059149271080)) (node (node (lf 31338833174537) (lf 107756703416332) (lf 31338833174537) (lf 31338833174537)) (lf 1826911) (lf 878304192119652376) (lf 9150566962934502342742))) (node (node (node (lf 10268778631) (lf 122605479100436) (lf 10268778631) (lf 10268778631)) (node (lf 106115288604825) (lf 1098999263142838314) (lf 106115288604825) (lf 106115288604825)) (lf 16712130791) (lf 7084306408210998558736)) (node (node (lf 5838921751) (lf 1004423675531460664) (lf 5838921751) (lf 5838921751)) (node (lf 1712327) (lf 1044956066809086012) (lf 1712327) (lf 1712327)) (lf 3187075) (lf 9150449835259330035736)) (node (node (lf 1826971) (lf 666607514862911496) (lf 1826971) (lf 1826971)) (lf 7852417045) (lf 3342673) (lf 117659421818926)) (node (node (lf 1433647) (lf 9002758786880050085908) (lf 1433647) (lf 1433647)) (lf 9445746397716005126304) (lf 107213659013160) (lf 74773166129160))) (node (node (node (lf 1206980094371930122) (lf 122606687060006) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 137451705688218) (lf 127550328635440) (lf 137451705688218) (lf 137451705688218)) (lf 16712114361) (lf 7600923328666862616592)) (node (node (lf 12416393367) (lf 1004413780731969604) (lf 12416393367) (lf 12416393367)) (node (lf 981897982089117834) (lf 8117513257211776352326) (lf 981897982089117834) (lf 981897982089117834)) (lf 3490073) (lf 92369446043676)) (node (node (lf 6510092321) (lf 828737102253850632) (lf 6510092321) (lf 6510092321)) (lf 1761433) (lf 3162467) (lf 123157516910646)) (node (node (lf 133603213598867) (lf 7674674278363839266836) (lf 133603213598867) (lf 133603213598867)) (lf 15638257831) (lf 1008913531397734458) (lf 909832137216704520)))) (node (node (node (node (lf 1204363) (lf 122607492284428) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855638) (lf 8117504222524730900500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16040714415) (lf 1117015865977405536)) (node (node (lf 936836693155233928) (lf 134148203995178) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 96718788228421268288241696) (lf 990889780730888242) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1007711) (lf 9664692240)) (node (node (lf 14698373275) (lf 1099000917913403462) (lf 14698373275) (lf 14698373275)) (lf 1712209) (lf 3211569) (lf 963856090486456348)) (node (node (lf 127005338443943) (lf 990873288056143884) (lf 127005338443943) (lf 127005338443943)) (lf 8389369947) (lf 3539325) (lf 1008911877969543232))) (node (node (node (lf 11208351879) (lf 122610311200780) (lf 11208351879) (lf 11208351879)) (node (lf 8120705081) (lf 891803990382575654) (lf 8120705081) (lf 8120705081)) (lf 8389599349) (lf 6198808649475800924176)) (node (node (lf 237589) (lf 122607492366386) (lf 237589) (lf 237589)) (node (lf 1613957) (lf 9003002001051137835064) (lf 1613957) (lf 1613957)) (lf 9445859000902036996286) (lf 756688308603781144)) (node (node (lf 221207) (lf 1044957723190165586) (lf 221207) (lf 221207)) (lf 133605092909203) (lf 3195205) (lf 9150449844055423057960)) (node (node (lf 57727649128457) (lf 936856480001851404) (lf 57727649128457) (lf 57727649128457)) (lf 778319) (lf 13087473688) (lf 1008923972597448790))) (node (node (node (lf 10268844169) (lf 1004411578487455764) (lf 10268844169) (lf 10268844169)) (node (lf 864792845495894168) (lf 101159096746032) (lf 864792845495894168) (lf 864792845495894168)) (lf 16577880247) (lf 756683910557270032)) (node (node (lf 12282159251) (lf 107764957872188) (lf 12282159251) (lf 12282159251)) (node (lf 1712325) (lf 9002902928456405270596) (lf 1712325) (lf 1712325)) (lf 3178761) (lf 8265105198911463276568)) (node (node (lf 1826959) (lf 7748299118475156291592) (lf 1826959) (lf 1826959)) (lf 7852302357) (lf 3424599) (lf 7084387493895012302902)) (node (node (lf 130854635823246) (lf 828743699055116308) (lf 130854635823246) (lf 130854635823246)) (lf 1892547) (lf 107214061666350) (lf 1004393985495842824))) (node (node (node (lf 5301739535) (lf 909832139229970470) (lf 5301739535) (lf 5301739535)) (node (lf 8389107771) (lf 990899676335603760) (lf 8389107771) (lf 8389107771)) (lf 8389615707) (lf 9150449830861283524624)) (node (node (lf 12416393365) (lf 990899676537126980) (lf 12416393365) (lf 12416393365)) (node (lf 1810635) (lf 8117513259410799607882) (lf 1810635) (lf 1810635)) (lf 3440925) (lf 95667980976156)) (node (node (lf 15100813469) (lf 882780298319200264) (lf 15100813469) (lf 15100813469)) (lf 136354475983000) (lf 3211625) (lf 8265006138411358617658)) (node (node (lf 133053390676114) (lf 882786895388966932) (lf 133053390676114) (lf 133053390676114)) (lf 15503777959) (lf 13087801408) (lf 1004418174752014344)))) (node (node (node (node (lf 4630585349) (lf 107764957872140) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925142) (lf 8560235087493820203028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577896691) (lf 136352529088632)) (node (node (lf 1204243) (lf 107764957872176) (lf 1204243) (lf 1204243)) (node (lf 1153027620231119008) (lf 882806686598266936) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2105591) (lf 7084252369413516525592)) (node (node (lf 51131384569877) (lf 1044946177043005514) (lf 51131384569877) (lf 51131384569877)) (lf 1513262256791076880) (lf 3359031) (lf 9150593952646429409308)) (node (node (lf 819750800968704134) (lf 101158828245004) (lf 819750800968704134) (lf 819750800968704134)) (lf 6510321693) (lf 3506559) (lf 117661569302606))) (node (node (node (lf 7305658333200028598407) (lf 134148203995148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953443865) (lf 9002947947960004640806) (lf 35737953443865) (lf 35737953443865)) (lf 16645005554) (lf 7600761199080276983824)) (node (node (lf 702645114753925252) (lf 1044957721042681906) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12027736550504384708614) (lf 1098986069003108412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8658067521) (lf 100065759117336)) (node (node (lf 1319067) (lf 1044957723861254236) (lf 1319067) (lf 1319067)) (lf 1089988771729391762) (lf 3162439) (lf 1008898683830009896)) (node (node (lf 15637749927) (lf 1044949469739221004) (lf 15637749927) (lf 15637749927)) (lf 1827023) (lf 878304192388087836) (lf 9150593986731289870426))) (node (node (node (lf 1138699) (lf 1004423673115541524) (lf 1138699) (lf 1138699)) (node (lf 9150449853405433495704) (lf 990893079265738800) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 2039929) (lf 100065222246416)) (node (node (lf 1253401) (lf 122610311200828) (lf 1253401) (lf 1253401)) (node (lf 1712265) (lf 8117513256112264724548) (lf 1712265) (lf 1712265)) (lf 3326217) (lf 981868289972715544)) (node (node (lf 2214830097) (lf 6789149491433807593480) (lf 2214830097) (lf 2214830097)) (lf 12618104422856248573974) (lf 3391835) (lf 105565330604086)) (node (node (lf 35737416622097) (lf 945837291111579668) (lf 35737416622097) (lf 35737416622097)) (lf 7047258181) (lf 981891933365026870) (lf 105012487749640))) (node (node (node (lf 13892706443) (lf 1098983323579875366) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311901) (lf 945870276460675120) (lf 68723839311901) (lf 68723839311901)) (lf 16846315707) (lf 8265069165716397735952)) (node (node (lf 1269787) (lf 1044957722250641476) (lf 1269787) (lf 1269787)) (node (lf 120960239354052) (lf 9003002014245277368400) (lf 120960239354052) (lf 120960239354052)) (lf 3408159) (lf 7084387479601361141788)) (node (node (lf 15100813457) (lf 7748515291257270468616) (lf 15100813457) (lf 15100813457)) (lf 121510733439179) (lf 3375481) (lf 113262180548666)) (node (node (lf 7852204083) (lf 1098959680723976212) (lf 7852204083) (lf 7852204083)) (lf 13282196222757368004648) (lf 13826023502) (lf 1044909887320743944))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105014500835340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7852236857) (lf 8560172037099036901396) (lf 7852236857) (lf 7852236857)) (lf 16712016041) (lf 14362894422)) (node (node (lf 26939175854093) (lf 107764957872170) (lf 26939175854093) (lf 26939175854093)) (node (lf 516143) (lf 1098993765584617520) (lf 516143) (lf 516143)) (lf 14020102025499227422780) (lf 8265123208911926280208)) (node (node (lf 10537361547) (lf 1004418178912763974) (lf 10537361547) (lf 10537361547)) (lf 131405532717199) (lf 3211559) (lf 8265006121918684200988)) (node (node (lf 1384581) (lf 8117513223126915891208) (lf 1384581) (lf 1384581)) (lf 9224371956933029675162) (lf 3539321) (lf 1116994970491748410))) (node (node (node (lf 13221666949) (lf 122608834625548) (lf 13221666949) (lf 13221666949)) (node (lf 3825655849) (lf 828753594659766310) (lf 3825655849) (lf 3825655849)) (lf 16577880243) (lf 7084234350616960499728)) (node (node (lf 12013756563) (lf 122609640030256) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 1044936275599523896) (lf 614467) (lf 614467)) (lf 2056431) (lf 702645113075236888)) (node (node (lf 87971467575444) (lf 1004418179583852624) (lf 87971467575444) (lf 87971467575444)) (lf 1843409) (lf 3522875) (lf 95668786282536)) (node (node (lf 1384489) (lf 101159096745996) (lf 1384489) (lf 1384489)) (lf 14832853149) (lf 107212048400400) (lf 136353267253326))) (node (node (node (lf 9740061028098481635332) (lf 1004400583371014164) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101717107875993) (lf 101159096746026) (lf 101717107875993) (lf 101717107875993)) (lf 8121147447) (lf 9150287701274697891856)) (node (node (lf 1237015) (lf 891817741928415288) (lf 1237015) (lf 1237015)) (node (lf 14430036103) (lf 1044949469739221052) (lf 14430036103) (lf 14430036103)) (lf 17248821441) (lf 8043645190834743672856)) (node (node (lf 1269911) (lf 828737101985054728) (lf 1269911) (lf 1269911)) (lf 6241804309) (lf 3178833) (lf 100067235512366)) (node (node (lf 10994520702000933650442) (lf 7231871355800711905300) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 106390194929471084095471648) (lf 13087506460) (lf 16644014200))) (node (node (node (lf 111061010333835) (lf 860285396503117862) (lf 111061010333835) (lf 111061010333835)) (node (lf 104466155454618) (lf 111055640952880) (lf 104466155454618) (lf 104466155454618)) (lf 16712130745) (lf 8264979093723850162192)) (node (node (lf 10330428900450345598984) (lf 891820484734795844) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12175328519691862294538) (lf 9003056050843736145988) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3326221) (lf 6715371533333206204444)) (node (node (lf 6509830169) (lf 945830694041813000) (lf 6509830169) (lf 6509830169)) (lf 1843415) (lf 3490145) (lf 117659958689846)) (node (node (lf 3959873587) (lf 8117369114535909539860) (lf 3959873587) (lf 3959873587)) (lf 6912794663) (lf 927848738104918074) (lf 891817738707189768)))) (node (node (node (node (lf 1597573) (lf 12818186252) (lf 1597573) (lf 1597573)) (node (lf 1387172460931514388) (lf 7748542319452104507412) (lf 1387172460931514388) (lf 1387172460931514388)) (lf 7449731119) (lf 14631329882)) (node (node (lf 44533509398541) (lf 122609103093802) (lf 44533509398541) (lf 44533509398541)) (node (lf 1564847) (lf 7674674294856513683506) (lf 1564847) (lf 1564847)) (lf 1056887) (lf 9150593946049359642640)) (node (node (lf 14698111123) (lf 1044957722384859206) (lf 14698111123) (lf 14698111123)) (lf 8781650092566125297806) (lf 3244331) (lf 113260167282716)) (node (node (lf 88859811120682653817520134) (lf 828743699054886924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 6510321755) (lf 3391869) (lf 119859653066816))) (node (node (node (lf 4764803079) (lf 122609505796108) (lf 4764803079) (lf 4764803079)) (node (lf 66524279136281) (lf 1098969576328527910) (lf 66524279136281) (lf 66524279136281)) (lf 9224480056519836713138) (lf 83572547584016)) (node (node (lf 1946361877) (lf 134148203995184) (lf 1946361877) (lf 1946361877)) (node (lf 1728707) (lf 9002920936257845018680) (lf 1728707) (lf 1728707)) (lf 1958111) (lf 8264898033328603856920)) (node (node (lf 120957017759892) (lf 1099000918584492112) (lf 120957017759892) (lf 120957017759892)) (lf 7718264915) (lf 3522881) (lf 8264979106917989695528)) (node (node (lf 57727112241161) (lf 114354578489356) (lf 57727112241161) (lf 57727112241161)) (lf 794719) (lf 927848735823216664) (lf 981902374833176662))) (node (node (node (lf 11342520455) (lf 882810540257738772) (lf 11342520455) (lf 11342520455)) (node (lf 136902151184553) (lf 828760191729549360) (lf 136902151184553) (lf 136902151184553)) (lf 16712130775) (lf 8264898028930557345808)) (node (node (lf 10268893331) (lf 1044940129259290680) (lf 10268893331) (lf 10268893331)) (node (lf 14027382921) (lf 1098999263142838332) (lf 14027382921) (lf 14027382921)) (lf 3195139) (lf 864774699660869656)) (node (node (lf 1237135) (lf 666607515668217864) (lf 1237135) (lf 1237135)) (lf 7852499013) (lf 3391829) (lf 123156980039726)) (node (node (lf 26941189349415) (lf 936830091722571796) (lf 26941189349415) (lf 26941189349415)) (lf 876645) (lf 981891932828155950) (lf 122604673400840))) (node (node (node (lf 1206980094170578948) (lf 882810541465698342) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362575931) (lf 134148203708464) (lf 4362575931) (lf 4362575931)) (lf 17249018089) (lf 7896071233846752313360)) (node (node (lf 88520954912905) (lf 1004417079266902084) (lf 88520954912905) (lf 88520954912905)) (node (lf 1712331) (lf 9002956972751445442630) (lf 1712331) (lf 1712331)) (lf 3522841) (lf 9150341751067296202780)) (node (node (lf 10805813401) (lf 7674674271766769500168) (lf 10805813401) (lf 10805813401)) (lf 2040033) (lf 3228003) (lf 1008906380411404342)) (node (node (lf 102266796662930) (lf 7748461254658811691028) (lf 102266796662930) (lf 102266796662930)) (lf 16040911047) (lf 13087752250) (lf 909801897895477256)))) (node (node (node (node (lf 1597587) (lf 12818284556) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407757334) (lf 8560226080294565445652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 131407076245678) (lf 123158389555296)) (node (node (lf 114358941237384) (lf 122607492284464) (lf 114358941237384) (lf 114358941237384)) (node (lf 96718788228421268019740704) (lf 1098976173398392882) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 974943) (lf 1116971880747565072)) (node (node (lf 1286173) (lf 1004417079669555274) (lf 1286173) (lf 1286173)) (lf 53331750412305) (lf 3244337) (lf 8265123215508996046876)) (node (node (lf 100616656707719) (lf 1044916484389896204) (lf 100616656707719) (lf 100616656707719)) (lf 6241869853) (lf 3359103) (lf 136352327729216))) (node (node (node (lf 13355835527) (lf 127556167467020) (lf 13355835527) (lf 13355835527)) (node (lf 3825541145) (lf 7748515307749944885286) (lf 3825541145) (lf 3825541145)) (lf 991349) (lf 6715317483540607893520)) (node (node (lf 86321931657363) (lf 882810542271004722) (lf 86321931657363) (lf 86321931657363)) (node (lf 1630279) (lf 9003056044246666379320) (lf 1630279) (lf 1630279)) (lf 2105473) (lf 95667712540696)) (node (node (lf 778267) (lf 1098993765584617535) (lf 778267) (lf 778267)) (lf 133605361344659) (lf 3227973) (lf 113260972589096)) (node (node (lf 57728185999369) (lf 945863679390810124) (lf 57728185999369) (lf 57728185999369)) (lf 1843423) (lf 1116999920173121560) (lf 136353804124246))) (node (node (node (lf 11342585993) (lf 1004413777510744084) (lf 11342585993) (lf 11342585993)) (node (lf 1116998273120780456) (lf 882806686598234160) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16577781975) (lf 95667175669776)) (node (node (lf 14429642899) (lf 122608700391484) (lf 14429642899) (lf 14429642899)) (node (lf 1908933) (lf 8117477227315245695044) (lf 1908933) (lf 1908933)) (lf 3211529) (lf 117657945423896)) (node (node (lf 8191210140627507527822) (lf 8117233999950018412552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1531287651154952212) (lf 3490135) (lf 102266795671606)) (node (node (lf 1071961176664227982) (lf 81367887380500) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990851) (lf 878304194132918326) (lf 105012487602184))) (node (node (node (lf 11745239183) (lf 1004418176765280294) (lf 11745239183) (lf 11745239183)) (node (lf 68723570860061) (lf 1098986069003108400) (lf 68723570860061) (lf 68723570860061)) (lf 8389615675) (lf 864770301614358544)) (node (node (lf 12416458905) (lf 1004423676336767044) (lf 12416458905) (lf 12416458905)) (node (lf 1712325) (lf 9002956974950468698186) (lf 1712325) (lf 1712325)) (lf 3490077) (lf 8043600157037493141532)) (node (node (lf 10805780625) (lf 936823494652952584) (lf 10805780625) (lf 10805780625)) (lf 51133398278219) (lf 3309929) (lf 105565599039546)) (node (node (lf 1089973376620322962) (lf 936830091722719252) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 9076870068535266164902) (lf 963883583041880142) (lf 990866691188293640)))) (node (node (node (node (lf 4630618117) (lf 107758515421196) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651826838) (lf 9002956945263654748180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16846332147) (lf 5756068777307456864272)) (node (node (lf 10134659219) (lf 107758515421232) (lf 10134659219) (lf 10134659219)) (node (lf 140750441922720) (lf 891813885987225656) (lf 140750441922720) (lf 140750441922720)) (lf 2105583) (lf 8043483061248158040088)) (node (node (lf 51131384569869) (lf 1044946171204460618) (lf 51131384569869) (lf 51131384569869)) (lf 184724396580880) (lf 3424567) (lf 1008892086760243228)) (node (node (lf 1035927981531660455) (lf 4026925068) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 68725987057693) (lf 878287698908119056) (lf 9150548944137946316878))) (node (node (node (lf 1122313) (lf 134155384815628) (lf 1122313) (lf 1122313)) (node (lf 66524816023577) (lf 9002956955159259398182) (lf 66524816023577) (lf 66524816023577)) (lf 16645005554) (lf 7895909104260166680592)) (node (node (lf 85772108734610) (lf 1099000916571226162) (lf 85772108734610) (lf 85772108734610)) (node (lf 14430101703) (lf 936859778536783932) (lf 14430101703) (lf 14430101703)) (lf 8658034785) (lf 9150404799263056248856)) (node (node (lf 1319063) (lf 1099000919389798492) (lf 1319063) (lf 1319063)) (lf 1089990970752647314) (lf 3211591) (lf 136350717116456)) (node (node (lf 12416524425) (lf 1098992666072973324) (lf 12416524425) (lf 12416524425)) (lf 1843297) (lf 927848736091652124) (lf 1008926171620704346))) (node (node (node (lf 2885787659) (lf 1044957719029415956) (lf 2885787659) (lf 2885787659)) (node (lf 1116998273120665752) (lf 1044936275599491120) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 13872528070710259515496) (lf 9150404794865009737744)) (node (node (lf 31337759285257) (lf 127556167467068) (lf 31337759285257) (lf 31337759285257)) (node (lf 1908873) (lf 8560235113882099269700) (lf 1908873) (lf 1908873)) (lf 3178765) (lf 123155503644696)) (node (node (lf 4362346525) (lf 801715503818473480) (lf 4362346525) (lf 4362346525)) (lf 14430134471) (lf 3318163) (lf 9150449851752004452406)) (node (node (lf 35737416572945) (lf 990873288056373268) (lf 35737416572945) (lf 35737416572945)) (lf 7852564549) (lf 1008913531129298998) (lf 74773166522376))) (node (node (node (lf 11745222791) (lf 1099000915765919782) (lf 11745222791) (lf 11745222791)) (node (lf 8389107741) (lf 990906273405468720) (lf 8389107741) (lf 8389107741)) (lf 16846119099) (lf 113259361976336)) (node (node (lf 3959660571) (lf 1098986074036666436) (lf 3959660571) (lf 3959660571)) (node (lf 44535523139655) (lf 9003056057440805912656) (lf 44535523139655) (lf 44535523139655)) (lf 3440927) (lf 8043618171436002656284)) (node (node (lf 15101075617) (lf 8117450172732132589576) (lf 15101075617) (lf 15101075617)) (lf 138003542139091) (lf 3408249) (lf 8265105217603160948794)) (node (node (lf 4094058517) (lf 7305793440084505690132) (lf 4094058517) (lf 4094058517)) (lf 1621361843598311464) (lf 1117005970372755534) (lf 1044957718224109576))))))
set_option maxRecDepth 524288 in
private def p16607 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2cc60ba83a90b112c1e08a847f0711167615f830c8b3702c40914599865202622cbc0770ae9008e01181888b2313b4296458f882a15d224cc5710931144e2b885628a03144c28045618ada15822c5c1730541162619383cc8b070d244ec457b86522cc22b4c0a9085a07d22afc0090022030a298c28d166d134e2228b7488270a3c20942a385462d021e2c4bf0789040e1d88102897b018c26943c7850212f215ec2a31679026e205809a818b050c062429785020a5a0e4c18303910ae61d783c6854b0a9415c4217854a0af20c7c285042d06060c0818e831b06040c642e5854e0b92297c281160d0a56140829485670a8c15942bb854a0aea27fc53109fd14a6298852e8a4f14c429344ef8a6213ba09dc569027513de2b484f689db15a427644e78a52139a26ec52909b913962af84e48a37160c28d45558b0615522b8c5910b1d15762c8855c8a9f16442a7456d8b3215b2267c599099d156e2cc855a8aa316642a845238b32148a28ec5990a39152e2bd854a8a2f15ec28b44e38af6138a2a4c58b0a9114562c585148a07162428144cb8b12132a24cc59b093115be2ce84988adb165c24c43d18ade0f42281c56d07a114062b883d08277140409d44ff8a0604ea27dc4ff0275133e27d813a800f133c00344cb8996001a279c161075e0f1c2b1859109e603fc091858f08ee12142b085990a46080c132c28304c90dee1d8837a86b70ecc1ad435d87660d72171c2a705c50b9e15382e6971f0ebc1e243c1875e0f021e1c3af0785272e0b689ca80b706ec02d4b3987ea2ce2596c4c31659072e20581ca868310b41a041d3851e074a189c3bd06250e0e1dc838285db0ab4176430d877a0c32185c3bd06150c461de831084370a3410d421f851a087a110c28d044109a6145826884cf0a2c133433b855e0cea1b2c3bb06c90876146821c80f701ec25142c985560b2219fc2af067d0a6e144829a85330a2414c438b87720e2a1c3c3b9070d0e161dc838487130ee41c443cd876e0f325bfc2ab16fd28de1258a3686730abc19c4b23851a2c8a5c6c0e309d715941f8c58309d507560ce81a307e207525c5c329012d13f627e813a9713102421ec3d308792e1e29085578ad2155a28fc5830a3d2e160848126947306740048188938f271c51c4b8382e60a7a5c0c179053d2dfe01d83f505912df603f807b00312dee1ea8013034128de146845101a608724e5c3af09860f124d1c9df14d604644d1433d855e0cf24e3c9c713960d5451b49c7869a0d244e34b79869a2b725bbc355069a2b7a5bac4bf0766040c196855b0aba16642c885610aa60f14098835a89f315ac09184798a6213e2081c10308f20cb41bd43c9875e0f2222fc3af097e0f1422f8b738aca16062c1858096e30ebc0b0839d07892db63c5832d0f1d252e5b6894b023a047c4a2494b92ae04644a54b6f87da10225b6c94f1292046c4bc4b6b94462b941a58b00867b10b419e4a3f820e049a51cc9cd147e0d2c51c4b6990c224e41a5890296cf27f45658b6586962af2543ca7713c20d2c543433d81520cf2135c28b04d52d8e09e814701f5016e011803300b5144e294851296c305140a880fa96bf0eec1db837496bb00cc0d1433987720eec19c43f387e60fc425a4b5b855e029419e4b59855e0cf21fec3e3005e0ff402384db8aee157c26d4b5794f229ec17f8a8295ab2b5456c82ff15b52d561f6819e84db0a2c1364b53821204aa5a8c4b9086a12120ebc28f03ad2d3e144817305312d361ee83fc838f060c02f81c68827074c20983d8928f251c4b0808d1339251e0478091128d2d2e01280ba89a70a9c20584d30395261e145841f084609a20e5c18300c6072a29cc55f0a7100a6014818892ff261c4c5834912fd2c5e1fa8b16969302d4091429d8512131c0bf829c968f131c0bf829e897b12f414a4b4585560ef41dd82c88137018c0e440978136050404b4b43804a06221a0c0a9068108561428214968300741598043167f135c29a4b2d85022cb259ec01d05652cee155803701060b2259cc219162d2cde00c80d503d6087259ac14302a60252599c59109e50a8614482a0966305ec04d430f877a020c1874b2f8a5a159e2b48566965b05b414b4b2b87720a2c23f84b4965310b405481f2825f10741ec844d087d04b6096813d025d135e2c584d6964f038c592c5510b3213a2591c45b01b608722a0c5410b1214ca590c42b08fe07d258fc4ed0ad21612062c141027e075c255821e817f031400680be8a8b0f6420b841f09691416050809f02ad00061f2800107fa1514282430f882a0c3a2bac28f03a915ce1de8415062514f61de830e899b16242a04005899a14f2000c00500020f940c645458b1215ca285c5890a1514fe288854289a313442ba451189a214fa269c2e509a61442283c58b0a0d074614781d089a7134c2a24b1d8b121412287c57b0a1d2c6e1f283fc9633029406140d581b2035400c40cf81a2033c00c429f85120a7a58bc03b03452c5605181f28947128c24f81d48ebf2c543af823b04561ae23afcb150ebe08a43664b15846a089411986be9627028c21181f2962304fc0a3812a951f2c445898a8f04022ac2589c20703f22a62588ca93154207f45644b0f828205240954b0d8946126c084826a961717d42e981dd0b492c26051801907ae07d2583c16d0529) (q (ReplayFast.packedGroup 6 0x600088291009000641d880f07ba0edc1dd886509ba00743e78b4301e606ec1ba8813101a202422e81cf0001137640785390ff613742bc87f308ba110a29cc80f07ba0edc1dd837508ba1fcc29c857690cb20dc4188349107d20de1dd83b9104520b60518b4a90530d541a5883f1062209e21083389047029419d480f834e204c0da80230f9d202e15783408ff70eec1de80dd01e61f3c5d08047104e00b45bf88088fe70f741dd83bd1806209c5bf8b1b10111fb625d848a8fcf11fc08a826c8fb305e412882a08faf0ebc1cd8433078a1f2e5b984608d3f1a7c5f486a08dfb091c10f43fb976a0fea33fc3e3005e0aea0c0c3e503010196032826c8a2f116c5f545098222099a0f0c18d03c2145c28444e588da110a26dc28b051a2192172c28b051a2f6a0cfc06106ee0b9a0cec04509b60fea0a9c4ff0ab22fca019c0330dfa06740a9819f003a006c40e419f8fc2007c3e541538dfa067442082f705e62cd40a9867f0f95054e37e884100361fb2019c033033e1bf442084b102a6050c0ce88810126221c3eb888b1016022c17b82f306222244433888c833f067c01988cf0dfa21040ce84e511f224343fd883705ee0bcc435805f125624742b782ff0816137c26682e489cb139417982f70dfa06740d387d90fcd139637e819d119e1f8444e887d103a022c2bb84e50add1f9e0a9814301261bf442087e70f961fb6407882d012220a23f3c6fd108219fc435804509b2138c2b747d98dfa06740a98143012621043f382f30fda0bdc3ec47ed8f9600bc41147e78fc200bc47247d98dfa06e40ce8841051a0a2433f802f10d6231c33982250cb919fe0a984b106221f9c3ec87f30fda023c433453f8132023c33f44018a7e0b920cfc6fd051e0a3451c40338dfa067415888cf0dfa21e40cf87fb00660acc29a84d118120fea0cfc6fd051a0a3c5aa88ab0dfa0ac44678879057a14d4268853b09ba302c37e8841051a0a3c14483fb08020f840cf81a5037200ac46388bb008d302e45586fd0562233c43c82bd0a6a13441f183fa91571bf415888cf10f20af429d84dd10822434455802f18160114045883698171bf4604c28d051e2d560d38a38919f1bf4146828f037a2d520e5c40b0a02072a45dc0dd08ba1d7a43ec84111ca0f8c0d383fb10f321e4146828f037228e243cc879119e21f445d81f911bd21e6146828f07ba0f6c51c81b9118623540fc8878833b06ec0ce4c07963e038a5d0c02f008d22962108b5a90fb0a2c146828f03e207bc1e98011034921e6145828d11fe219445b456f80be01aa019c841051a0a3c1f083e3034a00cc3f345578aae15ba43ac1b9168521be5d0852090d7022c04688a4905312c418a81530622208c414886785fe19fa420c28d051e201e1fa803b03490a961f182a48fa7108421d46fd8dfa201c00d801f0fa60b6443746fd8dfa2104435828b051a082c0ff887d10ce219621181f090c7017c03746fd900e218c02f88650dfa01bc035811701161f4c07980be8dfb0a341458bdb10ce050c0a5828909be142c4358863100e098c0e5887505ea21e4095811f0dfa301613d87228a7314e4159421787c600bc10b4c0387c62d32600c35f16b52ffe05280c097fb00340c4419d851a0a3c019819c97f70a0c23b856c97f305040a48126866b0cd41b2466d82da05ac33644278856109a243c477090d16161c884750976058415c827f17ad13b60bc829888c7111406584bf02ce038c27483f109da15442b2858506ba0f2423182b7062a0fe41704bf7822a11fc1c34bd989762f625fac0ff08ee09920c7c449019a063a5f7c24f17dd2fce065844506b52fc6289848a97df13141504bed845e0324223818e8acf11145f285850ace155c1e4813106b51dee23b84750ef52fae06d836497d30e443534be782ce039a5f2c44508c1041608281269737059c5cd4bd1821209b23d3c7c10d260c5c3d34b37882a020c18844fb80fa2cda27ac0cd17a10386112865e8113108c21f408781fe0a0c0ae80890242021c04584fb07e20382044c4f509e20fc4267808901c12f865f0810f03dd0606016818097a710545e94be196522f840f84be3815e056c0914bc99792048a5f0c42b070d2c862528b2104392f7e1cd816717b12f7653789b3011625ea5edc0a303dd2f665c78bd78a2612125eac2af055a0e125e9c08303ad2f46224821497970ba45e54bcf816a27825e6c439016a288a5e5c49b093e0e240a4853c977f0904150849d093e2efa5e4c4f70a492f1e07a80be978b0f741594bc388f21212279c39f09e52f060a48388977b06440e981d109562ef25dfc19103ae2ef60a7821e8b1f020c2c74bbb85662ee603584e70a752ede29d82b2976b134429a4bb3857e0c2a5d8c513171d2ebe161830c874b042c1d2812a975b15542b24b9f83822d0a5cecb9f053e04f40a08b9c9757050414f4ba9837607425d3c105020e00625d2c3c909d603a25d1c1bd1685109e21384b49743159c1e442b9873e12ec15c4b9f8936127c13681490ae92e762ba84a704d9131e2638b928b130ea40ba84c70b112cf60858b3c97370f2427580e69733053c07d4b9781aa087a5cac47f07152e4e0bc824d05412e462248b75819a0d722cac0d3043907b623e810d03da09aa27ecb3309f911e623c85949683034c10f4b3d85d20e2259bc2eb00cd) (ReplayFast.packedGroup 6 0x6ec5ae41cb87760ef43f58b7f0fa90276239837480bb0eec1de88c916fe21a2003cb1d09a9000602e800700020bec410406f8f321d4c0ee869480bb001c02e800110420bdc417405d800e201418a84af0952055425083bb028a05341dc826d106e20d4406881b1062204c2ba8099053e0174368881503962db413181dd0e9101761a2883e800f01a41dc83bd000e0bd417782f305da0174173806f112622245e2809d11090b9e0aa83b7028a05341dc801f11ee23bc4508099011e1a24346812b07261912037c3b9077a0bb402e82f305de0bd4034806f125223bc5e288d9013b14ec273809c80df0ee41de82ed00ba0bcc17782f500d20b9c5e2853b09ce15bc047806f1136047c45442e7828a053447b88d70256047c173808f11410b9e0aa81450132191204ec11f00dd01265da8b4c800f001c04e8049003e20dc17d88f305f222840aa814511de026404781ca83c723cc16c87f483970eec1dc85028093001c04e82fb00d201241ed8837095205540a681e311da23cc45084cb054e106c01288d700ce09b444481830816072c1e882630a1e22e404d80a3161207bc0e78189032e21c20f1c83703c601a4173867b00d20f6c41b8155028a0d2448c87f505f20acc07982d30132249c299805b120e001443b82bb85fe0aea173c06100be223a0f1c349114d0126003806905f6012433e88a08093001c04e806902aa051433f80930f62022c0da82fb071a0eec17382f909c219f447784d109ae14542a484cb07fe01240f1831f0d061a5411f88088f630bec33e87e48cff19fc17d89031686138c46b81bf117207e4462467f80d219f61ee882905cd19ee1ee808b177514fe1f2802d035e0632281c689065a1a0a173c3b707720eac08b806f10c60184447419f82da130c14b8b2f139502760038857013a0be442c82ff10b205540a283bd0a7e211204ec00710aa0bec4298069013a0b4c3e8409d803e0f741de83bb10aa2dfc421809d035e06161fd82b2800f067c173885d10ae2184003834f10a502761dd83bd07ca0f8c4218b7f10a9001e034800710b60ddc16a885902aa05141dc83bd05960b6442a87d1012a1fea003c2a900c20a9c1dd83b90682211c19c833b030a0f4c04e801105b22d1416a87d110aa216400d82ff005e001c288867e85cf067c0aa83b7028a0ee41de82e70a0620dc3d882d505960b6404a87f1124e241c3fa82ff011a19f41c7867a8fe3067c17385030f620b541a2892f02aa051416582d9122a02543e788028f6320dc48c83451249140e173819f0a0620dc3d8834f12711ec6173819f0686140e41b8903068a23ca265c3bb077a0f941f1833190e22dfc474432f87760ef443f8b7f12290b9e0cf893f106e24c448d8155028a0b9c47b82f712520b64165809510750b9e41b834912610b3e43d8b7f1215067e03488270f621fc41538061033e24c447b83dd003e0bf43ff82b30a66133442f82e7065e0cc428184cb07c60b3c485485f8816224a167c3bb077a2dfc43d82cf005a1fe23ffc1831125067e3f8806105fa219c42f834305ba1ffc3f2801b00c201bc1a184df099a067c205888890bf209c47983dd003e1ffc42f486780c2209c1bb839711e60f7400f885f80de20a62738bb68fe3209c48c891b068623b23d8c2d5104e05540a282d9012a20a448c891b122e1fc43d8808d076e0eec196838f0d0120a60aa814505b202541658827105224c4494883b8ff21f3c485482982aa051416c80950596209c1db83bd0f620ddc49387f5120e023417f838f0cf91ec60a2814d0ffe04ac3d847ff876e0ee43dfc39d07421efa3d8c3b707721c5e38b839b0e310ca605181f485e306fc01140698f6201a447e8827126a05540a282d905aa0b2c3ff892d121e0ca449e82f11076025449087cf811a0bfc4144329871a01a447e82d5125a1ec416c87ff11c2209c49a8155077605140a683b9107604ac04a808d023e18fc196864080d31ec41db83bb065203741ba846d11a201a442f80250182028c45e81f911c10aee01883e705751ec63e787b111f921961dd83b906760ce400883d316891ec64a187b1128605540a28837126a0d1449e82d505960b6441d892d012a243c3ff808d10520bfc178892090530eec1dc83bd0cf20cb433d480f8146009406048098196059c25d87f3971a2e3a3e7c94306aa0d243e7885e86530ca43f947fb811a0bfc33d432989b20ca23f9c32912861fcc49e87fb101203d44684809840e23823fdc94310be0d5417d88fc8fe7250c3f987b18f62217a3f9c943106e0d1449a47b184162382368c0a30c57108c0fa4329865205540a283b90fe624d441d87b112421b4448782cd05a624b404a87ff011a0cb431547b185ea1ec236dc32d0db51b4619487f3126a1b443d882ff05f224b2368c3b9077a0cb436847f386720eec41b885f0842250c19e820311791f3e41b89348f631ec449e839b127a0edc1dc83950db11ec649e83b707721b741c786e08d3f0eec1dc880a8af3009c06045778146030229cc69f0a721b641cf86dc8a730e4c1cc86e089c7108c22044d986e6110a034c3550696250c41389348087010c03484e309b10ca61db83bb0f6222b429c892d0aee1e2c2bc83290d0515e61dd84af02aa07742ba874c8aef12840a2829e8a730ef41dd879d02aa051418a831701321a0a26ec3bb0dad))) (q (q (ReplayFast.packedGroup 6 0x9d43bb48c98ae2120a3a3c7470eb91b8e1df87c70e4209fc371480983c21a4a19fc1dd0dea09e405789e8815302a419f4675901219d411d8626901308cc11a863081c30384404867481c308d407048c784f609e432448c5898219ca3a3c1dd0e8d1d363a686828f172314346474d8e9a07743c548c58f2607743a748bd8d261e5c0ee8750852b19cc14a86448d6f1b2c31781dd0d6d22ee161803c91732ac44f6820b154121de0f3887683c3015c5c54031806207821e5c0af131e047c1e54487873e121a446c71b0f8622343b643ef87de0b22450c4b1117101e603c830c8e071c0c45048ab897e13043c946e38f821b8c390887b0f8d1ffe3ff823511551d9e22284470ecd1a760b6816102ce1a7245cc799115b09fc38448ab84661b8a450c7990e1209dc3bb4531955227a41018a8c87ff0ffc29847078d92056c38346a584f61a92381c27904de1c0a258c27918090cae25884a7095e127c45040978656025a453c2e106da0b22450c3f30349146621b89fc84fb08bc446423f847e09f223cc4750732040423c420d8a320832249c435097e124a448c2af17ee1842098c0c9088e059c21a851f012204c2447c0cb088a08ec435488d8972056c058888b8866222224cc4750931206e24f8b308a370324223851a852b057c13c829490270ccc21746fd87361bf2296c23510350f1e1e9841684fb02c40b2827d07420f1c295852d07e213dc4094479824611e45a848898192111c42c44f9898608cc27c40d9843a086c06c81a0910b03243f9c4bb0fe521ee25d80af073e21ea27cc27909f1021e139808690bf0e8442f4879897221e2440c2db012d21e60b088788fe7059c059839b0fe513ae2758b8e90fb059c33d486f819221ba43cc27f10f121ee0ad8b8f0aca158c1f88b331027204c0714879873e10d4249c493171d0fa61f4840890ef145413b80ff17910f2e4f883cb13d913e60b380af10ce0e745b8813509f1104620883d890e702cc438c43713e505fe0bf8bee90df111c435c0b3086e2162434c19300790646157842d07b103161208bbf03220312433c16701622e345b84865886a12fc1e084938aca158c2c0857108c2124c5a843c382ce03241e1486388ea040442fc48508f2048a243cbb1090d1bf613d86fc8c7b059c33d8433092618f242ccc0708c1215e25f83c887872e341e140db81b608823f6cbb10fd9215625f843510850d6e066835a90870e7c15c827f17e104860b383c90ac62ccc05787b10cfa04d40458120863f0374057831e907f12ec1cd8b8e90772c94073482f897e059c4174831886e1182417c86f17d9208628e857d17c9206e13c86fc821b0454086833e826312fc0738b1f08c103a61a8895881cb03a409880e4902704d409144f3897613ca406cb7f16760742404c22b0cb11ca611487288cbf197c11d822b0c45197e32f82290c612016402823b04561af2402c77104521b8a3ffc6cb04761e5a3fdc7fb12e206ac4ae47fb836a06a451947f5807606823f8c0b310111fae06580c90ecd1f2e21a87cb07911f96223867a8fb3147c37d47d78e3616c43e1451f82ce111c06484bf0792159428dc3f10a3e160410a80e304061182107c51b041d1f560f382148fa3281c1fe8a24841f02cc10747cf81660c543d847b3897210d4230420f886e083a3d8cb8d07911d26593835c8dfb272c597832280e302cc071406d80e2000c03646db803a0114368cb3f05791a9621a82351551001e00e802d0a7e001c022468981962e6a33fc01f030919f60b38ba48a630f5c298467b89721f5a31ec4bb17bd16c61d08bcc89e709d427943c5875e0f121ffc0d907fd06060d781808a5f034c37e433588a60cd228ac27717e90e960ba83a48573058415c450f874e2cf204dc18301350c8e261852e85cf0c8c17343e387c60f9451d450387ba0af2270c50501851376175807d06190856223821489af042c1c344d188f6042c19983a7070d106e01b815687ff065c10f43fd869e0d5451043cd8386008a1a0c42703e90ce60b280e2866316c41ec432f875e0ecc3d9431f81661a92173c3a305d22f2c1e6813d02820e24253853c83c713143ec41cb897e2f920dbc56b0a522cb204ec5510af901761fc800103960fe40f1805d015a0eec1dc809d05ce0d545b481b710fd0b9e1dd83b910e223cc0dbc1b917fa0cea04ec0ad02a20eec25683b9036e21c404e88f2836f02b40a883bb095a0ee41aa8b6910fe027615783410672027410e83d305cd01760f181cb00ba209c479887707ba008427283ff119602b43fa8b61036d078e0e5805d06960d1c43888f707fe0adc1fc82f905c106de5af81b701be11741fe41cb85b201740e580ad07f2078c17d887b07a2027625083b7077612b404e41e3815a12841db83bb095a0d4c43f83d1013b2d8404e41cb904e072c17d8155028a1fe449882f305ee20d448d8929012a1f3a0e5c827056202b40aa8145029a0ef41c6834703c60b541798927012a20c4094891905fe023408d863c80bb0fe4000841b09a20174197833080bb000443980ad039612841db83bb095a0ee41e8805d16c2037c1ba84dd08e6209c36d831e89a30fe40008865063e0d2c165833187760ef4198441b85a6106a265c0ad0001106e43983ff8376008a1e8c1b900510cbe1aa834b065e209c18fc3bb077a21dc5bf890685cf) (ReplayFast.packedGroup 6 0xdc18a831d054a0c2a18ec003038e0b4416582d311f61ff41ef834f06fa24ea152c2e3042e071c1d983af054a10e43da42a5855e0a9218dc30b061a129c5e04319822a2e52171c217038e0ecc1d783b50f360dac21b87a4854b0ccc208421786de0d9c0e383b10766085c21b87ac842f0d9c0e382e7076a0ecc10b417d88f60f6201bc3b507660ebc01b82e9054a1e6c0be836f0f3d05f601b82e9054a071c1d983b502f90a96171803705d20ed41d7836706d61e9201bc03705490b8e21b81c6854b0ecc1d881c7054a1eb41d883b308661eba152c3b1075e0ecc1b787aa842f1e7c0bec4330f41025616582d111f60d244994037838e0ec41d78367000b0dac21b87bc8007085c0028037038e000c18e81c6806f207c475854b0a8614442a482e30fc60b4c2c84005842e071c17a831911ea0d14478835310a2029440f83b507660ebc18a854d0636151c00282a511ce0d7c600833b07a60ba416986790f3605f404a803705910c661ed834f1066007c15985330a6a00142a482a50a820b4c484421785e613042a38005099a0c642a5821686330b641d983190fdd130616c84c10a86144410b82e305960a943f4421785b20ecc3e6821705962092260c2d90981150641982e30fed130626082e30a961fba260c3b5075e1f3418d809110210c6610b82cb12090b8e1da83af011a0c6a001c3db09820ed41d8831905660af400182e30a861ccc28882a48983007c2a5854105650c761ed882b003e0c7426082b2863b0c744514733904a0b4c3e6431d876a0ebc047831c8b230a9447343198a6a152418c454b876a0ec42a5437d876a0ec41be891f057a14cc26682e300c220e22a6c08f113d0a961da83b30549152e03082e286330ed41d78318838f071c48083b507660ebc16b894105b20b2c18c88011226151c0028216838f20f4457808f003e0ed41d7831b0a9a139c2b788948307098c0e781c6808b006c022409b8306026a29bc439086e1872212c429084a12d2260c54b0a6d107620f841d0969113623a83950905112e25d839b087211dc5eb83c08673113422583d8847b08f419c424b84962d0219cc04103be2f9c2c88b2c852f032c22284c1052e14ac1f885550b020ce45f9834d08c11c9e19b838a83bb1c9c32881dd0e651e3e21b878e8f330d0c1a78b028f1f10e43a1404b809621a23acc439072a2b3a398c439072a0cb458045838b062b9a350c6a114ea2a2c1aa89de80d3034c12f405d80ba01a2384c11b023e275a383c4bb0f31134e1c784d2866b0fd43fa40d781ae0cd2371c607065a183a36fc34d136d160e581834b144908562c18215150d1a8635089e1069e2762350c35306a229da34ec0c901961d62280c0c901961d9204dc40b0a02026a138c2710e651a0e4b08a5f035e289a33ac34f06862622003c1cf000d197e4f589f3069227ba151c3df0545001e0d780068c7b18f41aa834b156518f6556834d155516562ca895112aa0d244ad45958b2a0d541a589888b2b26041a6897c8b072a1c1a6835514e514b619680b1142509c639882710dd910b6017802d145502a621680a882bf057c296452f845e2222296c69d0e0d08fe50d8349140908562c189dc841f0ba4186415f8d3a05940af86a083c30294217403187ce00c2090c12106e2127c0908b9303c212ac107852d048e165411f878b02d622f446b843500b2022432f8235042914b60f0849f02422e4c3a388bd047e14b43c5423f83c2083c31e8694841f078424f812117262c2c255823f048e14bc2ca81e9041d08fe09081e1093e2e4c3c58747117a08fc296c22b02d61f9446b423f83c2127c0908b93047e14b434a409d813a1eca32fc973011626aa258c4bf0f95033e0a3814f00ce033a132c8d7096222b210ac77704ea197a09ac215026a099232fc47708f118f60f0849f02422e4c334878b117a09d423b863d0cd212fc1d7840d17f611141b686828c7b16341cd8b508b3711dc13a816d08f114b645e878b0c8a19cc1cf852c88f310cc1cd8bd8867f26a4045896e852b09fc33b41218242206c0f0849f02422e0c35b8295117a1e2c46b87ff067e18f41e5c27b11950cfe11f8120852b04840f0849f170619d414a8b310f150a5624f8b830d2a1bf4339423f894e2f42107c19907b1048624f8121041e090414d420f83c21adc1078163117a235c450823f0e1202bc09884790f1e1e2a11fc1dd047e1bd213cc3a10b35083e0f086b7117a231433a82950ce619142958279041d04c611d887a824307840908b47117a1adc3a3825902622d1c35b822f017e02cc19f89e9131e1c2404783ca826307845a388d9117a1d1c1178447019223144354121893e0484111829b0ebd048637186df0dc6197c0f0849f02421adc14d81bf10aa023c04889490d4609fc37241218cbe1b8c24f8131053606fc090808f012202fc05989448243127c14f813d097e129c136851f0fb21d5c139812082631b8c32f81e10e8e04c446b46e383c2127c45e87c10536088c371465f83c21a3440481e10c5e127c32f888d053e056425f886f0cb9223625f86b70d3a1d1c28d852b05291b7e44686de90ab1a8c42a86e48e8f1d1c32e477984f609d43bc48e184fe1e0a46cc16502b618ea3c7c78f074602fc22185b091af1e640ee875290ef02bc43b48d1859a145a467c16d079120c622388309197)) (q (ReplayFast.packedGroup 6 0x17cc1da808681fb05741c680fd0bce0ed403a827f045204cc08085eb074621ec2f6413381920a1427e8be281fb05741c6887680272e742d28083002601d430085e70b5e078c07e81c70bfd004e5ce85a5071a004c07e85ab018b031424840fd82ba0f5c00b81e303ea03f406985e30bca175c25c847704ee1052069c1790486034c197821c81fb005c15682af01fa040407f85eb0bae0e2c12180d31641004e0418133173a0ab4157801301fa040407f85eb0b5a0e2c24d8b8082670ebc1d983b50bf616bc1b485f680272e740ae8083002615ac2c381a303c604ec06684c709ce078c5a382770266185410785fe898f17cc2f881e78456111c3d9413b850a133c09d84f10a4214940f385f304fe2d220f3c1e70c3a08ac3ea41a3850a05742dc85ad04ee068c09d852503cd068e1eb83d505560abc06380cd06620d9422781330b6d004e1428211173a057404183d700260f5415582af09fe031c06684c70346139c281833106ca141e25581d28a07078c1b685e9038e1822273c5b906da182a263c5270a0e140c26381e70b59131e15582af098e2e4c27386048a0f0aac15785b90c16139c5c945038a0616bc2d6831709e5140e15582af1726128c24e836509e617a2273c49d06c9137e2d983190b59136e2ef85170c091306062818888c702bc23140bb8bea130405d44cd838e177a260c017001e130412680c1025913065c1849f02e60a6400b801307aa003c587812d03ae068c12180c0817702ec2fa417f82fe185a0f3c1e70a29128e18b85fc892f08bc28f44958b76145c2e040bb8176124600781888727126c14f417f8726184205dc0c505520ab45ce82fd062a17842e385ef0c36071c279861902fe184a043c1e70b92005c00785b9017603240578229010e274a23fc47f07320e7c306447f8b8a0e442e1445b87420e6c2e2443f938a262c0458a8a882b02d421c885e82d30aa415582e106e605a2041c41505560ab404183128843042c5ea43cf864e0bf21dec0830ae50eb65868b82848b091414d437d85ea14f2088c11100cd0d5e37486f1038e1b9a199c2330e5104c613f8130865310e4194432f893a0a82194c39b02690c7605980b50d45077e0ef86b086131cdc18b8738860f1124065883b16e90ba60a084a285cf005406041df8c5e077c36542e58d9e09d436041d983b208a411286ca85c71f043b687c3038e1e02159c73f0d26077c3cb41d98d7a08cc3ae41c98392076c0ec86728393195c0ef874a80db0f74047806c80d7007c02f806b09be139c285853b03920f3c15942cf82d6215a06dc45b01b50126024850285732b3c1aa8aba84971144125424d849a13b2152c421088109e602e841c842f2e3c1ab854f0ac5083e18b82b8841b0f4c22041c784ea04ca0e1c63d0cbd060e054851682ef0bb417e406d905201b20b4c3d50811052e228821c82872e9c093413791aa22744438137028622dc26d82e511fe082c4274143903a00cc145814302960a34147826303061d1428682130a0e230c0b48b43109e049c08c86f282d300cc0df81c10fc214fc47c41378066073c443412982ca05a4316411d8e12263408e899e813304dc265800102ee0c540aa8145029a22a404c88350252237404781190c8904de454820d026e05dc41a808f05ae23dc00f81c30a76139c0e341c385ae23dc15e83df127e209c5a1820e826f05540bb8315028a026441a808f05ae23dc0a884a1095a069c0de81c10386087c46682a10ff204dc36d83df127e11ac070420d879a1fe20bbc92905b6000417b88f702ee0d2c106893e841f21741a58930841b209c49841c78ade224a0bbc3550692217441b893082732ee415e413787760ef4016802f059d04d625d87ec826708ac0f38477086a083428e8523026904561cf816117b1044e1ca810281df15742a94003800603bc1da83b306ce1e72001c3b3075e0ed4077879b06d60ecc1d783b501de1e6c08a870d0006125c099813909221e9421f843108460db4369813702ed0016089800482ef02c442c4137844608bc5918762822b03bc1da83b1075e1e8c1d3800301de0ed41d883af0f460ecc3cd811506d610fa077c0ef000611a42214115883e108426b40ef81de1174221800281df083c1d981c7075e085c38880b5026e1b5419783b10f56000c1d682790f92212c4528115054a05dc07786810fbe023440c411587620ebc1d987ab0eca2c4c45981e70efe045423f826a854b114451b80d308460ca408a831916560c1c0ab427984fe1ed210bc0030882107c1d783b3041e071c1d8850f0f5504de1d9820f075e071c00181370e220ec43d58441083e143a09bc3b3075e125409b81330922085c3da420f838e083a10bc43104fe09e2107c3b107660dbc17387ac838f083c0e3836707620ebc1b587bc838f083c1b382bf06da000c24b83b1026604e424883af0db2071c22e87d30a2d083e107831505d22eca107c36b0956083c0a7830906ca1f4c001420f862a085c15f820e84f30e845e18278842f0c542ce8217062a0ab415f84110621085e0018497076204cc09c8491075e10841b3836d06d60afc36c87bd0a2e071e3b4822f10d5025615683d8800b043c00c4003838e0ec41d983af042e000c00287aa806f0c2c18684ab029e0d92001c0370006071c18a82e3054a0254185830d094e05241c542a585c6) (ReplayFast.packedGroup 6 0xc6402a40bb85560aa41578b6b01e60ab4041830b02d2048405d413387ae10ec00b82a9001e0abc099813b068605ec5b5413b802e003c1578b0106a205ec50f4133802e003c157834f06920d540bd8a1a81f30aac15780f9069e0d2457640f985560abc577834315e101860098b530bcd010e021828280ab0c6c19685f8808714dc1d481f702260c541eb843b0c320aac15682af05022bbc17f813b00860dd41ac8037064a18042fd80550b5d010e01080ad055e045c15480dd0086262407c81c3042a04cc565404385560abc577802f138201840468042827707dc15583d708760abc1408aef126e045c1d383a9071a044c50f89c100c2007c09d80dd01e62624046802f00850a061d383a902260f5c21d861905020c4c196830285030ea41c682ab05fe2444307830100060de419683690502185c30584bf0ac213021b4c00305560abc25c844d0b1a15b422386070a2e17820fbc1f705060e9c29b83d708760aa41578ae103ee0a0c156831505562b54189832d07520c0e30c83030637180419285f70bf601541b685ae86070c5415582ad055e0c0a189c31505560ab415785f9060700dc3714283862a0aa415682fc83ef044c18a83d70876186415482ab055a0abc0fb828306060c4c21985c911220e5c56e8ad3065a0bfc30580370c010c4e15482af15ca2b841bb85c307422242181c3d70876004c30c82a90be617ac219839515c90a0e1eb843b0026186415482ab055a0abc18c831b0be6179c2198ad483ef0f5c21d80130c32005c154800f055a0abc0fb8ae1086617cc2e4831907560dc405e85b90162280a0fbc013055a0abc0fb826387560c642f741f785520f5c21d81f7055a0c541558ad50026186400b800f07460984141832d0b860dc405e8263065d0a0e15483d7002e0f5400785c106e202f4198826381622822130c2ab055a0abc1ac803706d20c9430085bf04fa16ba0fbc113062a0f5c21d80130c32005c00782ab055a0abc219834d0be60c6430883ab065a182c01b83690c0202f4227411387ae10ec15482ad022614dc56c411387ae10ec15682af022614dc57b834301a60e9c1eb843b055e0ab429b8af70686034c08983a907ae10ec1568537055e2bdc1a1834b14222b041558ae9124604ec07a8aaf026629ea09dc003062a186415582ad055e0dd428b8037027612e413083b30c1a07dc2fd42618c3212e413085ab0bba059c22685130789098630c84b90006004c22380550b5e0cbc0fbc3030932113202ac44700a904ee30b85b90bca12fc08ac1670a5d044e1eb843b002e003c15682af022604ec1a7834906aa034c08a8a0e8277044c1eb843b002e003c15682af15ee0d0c1a580d3142204560bd83aa82270c541eb843b0026186400b82a9001e0aac15682af063217cc2de843307422be457b83a3069617b45088161017a03cc1b682e10bd20fe4222845e81a70aa415682af15ae2bd41a48af8818b12fc1e040bb85520abc5458a85069229d2009c013018e186c30c843307ae10ec00b82a9001e0abc061827516cd004e30d84770276098430c83d7002e004c2e2845b0866166c2fa81f504ea02ec06981148027186c0098421018a18341ca8112818b004c21086190c360f5c21d8261002e10cc1cd80c503ee2a6c5268263159d0156117887c80270e341d38055018a186430d81130026111c2f04013871a004c1d78433097211dc141856d0b1a120a009c59b0bea004c1c684b905560ab4157840d076200dc1898315029e0f041b28565093a16043d982230b150ec624a85fc8227186c30c80c509990156062861b0c32015430283b30c1a177c1ad80ef0225031630982ab055e145c02ac0c50c3611dc30c837504ea11e40b5816d0b4217d402a857a818b0ec430d861904ea134c2228433097211dc23c848502d605b42c685a300262fec06285cf081e17e2260c3c502ce0db42dc413b8c360f5c21d861904ee10cc15482af16ce045c09d435b865a0d6a03ac2a9055601d224ac40f0ba5113e17f844e88ff28641a48a00889f0aa41558a0d069227fa20ac2ab055a0abc5078a1305fe282a0dbc1b7119d058e0b387b082b7056c0b1859e85030aac157844505010f3e12184ec864709ec11a832282ff0ab4157856d17f611d40bf43b385560abc222844709b50ec61d983b10c050cbe15682af09bd0c9615582af0bb2145c2fb40fd863217ca064c2ab055e032c06480fc850b12fc15582af08c2072c140c44701f9084615582af088a111c24a420f9192158a08ac11517b2059c2d441a385020a1c00985d082ff183418c85ec82f70dc405e41098212099a09dc017001e030a099c29309da17d2091c083161503fe262829a808f1b4402340fd8bca145c30540c585560ab406240c785520ab41d483ce818b0c9403c4013802617d40bd829f093e165a05dc5bd0b92071c2dd408788fe05fc2e4407580ae0b82009c5f5002601d42e38b9d1706131430d8619038e17ba03ac0130bea02ec5ce8083071a169406285bb0bca175c0b98589170609d414c85df098a128c11188650bc5004e2fa80bb0b4a0e3404182ab055e05745ce8013010e03f406285d90bae0ed403a8275015e0a0c07f8477024613c427b84cf0b26031c0658b510bb6178c227836481fb003c26085e4810f004c5ce85a50106005c1eb821103ee037408b80fd0c02)))) (q (q (q (ReplayFast.packedGroup 6 0xa0c1e68151095a024c07d8013043a11ac3af4013850612cc25784a902aa12840098185037a062400485750341004e0d68423028a0a0c1e6809302a2088c07d84a1054212b410f875f03e6003400940938942051411182a1035a0a0c1e68245095205540a883bb029a12b41dc80251746087c108826b03ae07e414987db0126205404586590cc619c403c866e83af00945d1821102aa12bc0eb8223095a054410f83cd10da22d410984a1028a088c150815501261d1a0d6c285031606b414381fd040e088c2568151043e12a40a6828111690a1e11181ad095a0544142818b043e12a40a688e303f222fc140c26d17b506b611184ad02a20a140c5821f05060f34250814501f60a1c1548803050206b4354822505421ab2154c28700520eec1dc820903fa214c423880b05230d2442d4287828a054414183cd044603ec25682850316087c25082a1080e1d7a142c283050a0824103884d174621b2142c28310fe2e8c1428860850700041048283050b08144714283800207ec10284e311690a06469886101be200a13cc2290eb5098e046813884c310140a94245848a0edc1dc807304c20e3c1ca871e84c30ee41db80730e2d09460a8814508d62d7c16f80fa809b013400c424b973e132a122c38d028a0534095423d87361a2a0b1c0cb02c5084604480a31626092c060406980d208820fbc0db04b1077623d833709ad00e601c841a836f100c0a941a382de2d8c093418583160fcc1f6805c82ff020400c417d8956127c23940bd804e2ffa03cc0bd00f1000e001817c800b000c00241438006050a0bdc003174d05c6001833882db000c5cb40cf8006033a0b4c003082105760018412825f000c097415b8006151206ac00301a90066001801882a7000c1ec413b870e05da081c161020504ce0198278809701fc0254129898a0912091c16d0251043e0878726823b130c383411380062df2081c4bb090d0406115851a81fb11541ff40f984fe21ea079c4bb108503be25f856681cf020445d40d38b1e2032064ca9503f627e2063c49f175503161d48b0e817b03bc08140bb84ce04f41c98268810f0944221408389161234244407788ca11a425a407587ba0612039c3970f7d018608e89a2808707240ee4013880e0622007c2dd00a9000e001837306de018400780130bc2181c30985b5019a1fcc30d400f8006003c1248490806f130c0db400f85560abc28b860700e616d406580430b96003c009800306de184c261823d10ce16942e381710b32000c0a7807716f600da021c00f00e60aac15785170026000c2da860702ca032c04180430c26130c20387cf00e9020e03985b505560abc28b86070196003c0b282910006004c2d28083007e039c1b783f10c2614ac2618b9b165a048c251408380e616d415582af0a2e181c065800f02ca004c00182a90086184c26184070f9e0b8203cc44906b5004e0018373002616d2039c373000501861b5800280ab101c0e240138466004a021c36f000500de228821e802f12ec5c740138446003e00180ff0be9000e00b8003001e185a001c00f0c3210cc25c8017006e0ed400183d70876004c15582ad055e17b40d183b3063218341ca844d008616340bf830501a60be4579400f86ce0dc4193800e80872bc417c8aea802f18640018043073603142b585290aca160429b801307ae005c15682af064617d402a81f303ce175c18c85dd0b0a0eb42dd4055877e0aac157851706ea18640018043073603142b5852906460f3c2fa40438a6e000c0098619055a0abc2f983190c220e3c06285650b020a1411a8239047617d42e6824d0b7100de2fe83210086000c1eb843b0026186415482ad055e14dc56d8afb0686015425c80370bce17ec18c80c50bf2158c2b8844c806f0aac15682af061a0c2c01b8149094e0e2c371405585560ab415785f30c020c6401b8611065a182a021c3270c320aac15682af008600dc130817507520182021c371001f000c0098619002e003c15682af008610cc2f9860b0b720c640638611017a14b42e4404380060f5c21d80170552003c1578adb15f60d2c1a1847f15fa0ea405e4003862a0f5c21d8619022607dc0218055071a020c001834b00e60e8c04382ff04c20dc403c84b90c3501e6009861905560ab405d85f90c060cbc03c815b111d02ee1eb83d505560ab4196860b0bee1704198807902b609fc43140878696005c00782ab02f62832039c0550086004c15682af04c5000e02a804300260ab415782630c3201cc155808307ae10ec1578aef02260bfc0218055062a09841b882af002e003c05e8a1f0c3212e41558aef05fe24dc1c680130746021c23a800306f6156c2c6844c810f170c058832e800712e4001831505560ab408084750b7e16a410885c106162fcc206855680e70aac04183d708760abc577811305fe015402180130c320ab42f985c906320eac308810100e5020e02186190866172415782ad002617cc18c8611020201541d581f706aa0d2418a8017001e01cc0bd841480e71724001831505560ab413086010c16020c03c830d0baa169c039828702ba0dc42dc80c902a5015629b804303ee0f5c21d8133010e0abc02a8b00810f004c15682af010e116c07e4055862a07dc021811307ae10ec07c82ff0266004c30c80170552003c15682af06862dac05e80bb0bce) (ReplayFast.packedGroup 6 0x5fe03e817e87272dbc1c9403784de00dc3c0406980d2095a208c7670ee211243db42a981ea0aa2207c10f03dd06062ca83490302271a173c0410d11002e00582e681b70dd406d837f0a2d06160c28416881b13ec00c436386ea0d8c1d5440b97b62c542158bd088031e4c36583c30eb9035606a82208233288408c89c282b7017c0ad40d18e161c9435380d10e290d8e1b182c5060a054a1ffc79915be0d1457343c78cea25f41a28980821b0f1c13d826f0f0502a63f380a904d2099c214810c85730ae44fc40798d721b0436380790d890e160858384854f0a9c12e437f81521f9c2b4418386fe060a1fec7e717c10fee38f82750e010e2e0c18b228693160c5bb8a1d0692281a181c00307150c0618083030dbe26e2009c0b7017204940898012807b00f409543f989a2054a1f9c7dd1132022c40b43ef94aa25b404589a683fb0fbc10481fd13c50fbe4fe81fb152d0fb64ba808b13590086010801d129d0a161428091811e02444a443d9933e29a4046896287070abc5a0403d961e00f2107cbad107d005e25d820f002d0a5632a864f01f218d2081c64f0c6a1954081864a8473231c14a863a8463053c1c14227844e08e2112c23104490cfe4a3833f14b50f3e157821e86670f94024423984721acc11586a8847308ec1e7422586660892053c0a704d9089e11b8239044d0f5e139827f0f0d05a60b4830a857701cc1cd82ba878f1dd413a8794812b0b0404a4127828e049a187c30f16fd07d60ff8a4e8307060c1ba415183ea0f1c0a8432f876e09fc13bc6950f860c5c3d4406394f228bc522806314f5055613b815506a60cba1eac3d50d5d089635482250d590f5634c86ab09e61ad2199c2370665022604480c0844f089c35f43cf846e08a43964231846e08c411386b8878b08ec11c86b087671f441e283b2828b0f1c0a243cd867608520f5c1eb04410dde194842e81cb03940b384ea846b0ddc11a823304761cd21e2c7d107fa0d445824337851a0cda1dfc3d308110eee217815287030e0439f43b98d2a076c3a943b78e1e191418b871a876b1fac5f343818ea2076c3494309861219420d5c169062100c654f8a31148e06ac018437f87020dfc17e43b395ce0d4c5714335867a0852153c0db06e905b6157816c852f0cd4117c3f501a5049e09f812680e3059c0384165897208ba068c165052d01b600f806c80970344025410f88f6043a029c053009e00620c2c18b030904e600e8138845f08bc445409b854e026a1d8c27508950d565648ab906aa27da1d7c02516110cbe1a3832f15c10eb64bc8a6b036a2b3213cc2790466089435d43a3954e29540da896c872f1fec34141ab946229540d58aa6865b1cac39e873b038e1cba13bcb6b065a2de40aa4031839e00c2081c27702050e4e19a82e08163032c0b388670162123c3a44185806606120cec3db0339037e4ba8a9d01be27d21c3ca4314d228a4532806314cd0e0e0a3806701a9077617a81dd05d90dee3ca87890e621e321bcc39d07361bc21bbc237046208e4366436988ae0fda192c45706490bfe54189db0406294a000c00106610aee1c78718833b06bc0ce40638816018c17f8401057500be017802d146908d635682350d6500f601e817a86b70abc10e435985be07e20d4c1a9138d0d3625f84b90f8505360a68b5886970bac29e434196460dd219cc73f0dda21e43a04085802a021219bc2af00b90cc6170836b07dd0cbe1a88154865b05541aa8b6a84f309e4364432988fa054a192c2c507ed0c8e0b3832886370e3c1cd8790847b0e3c11e431383da054a182c00310250c0e1a5835513810c064c889990692264a15ec72507361c72157c45908aa054a002c003000a0e22156c0ab02250aae34b868f01f2191a154c16f024d0a863ee8883000e237a148c17108e5004e07580f100250a1e32286690d1a040c34a4285850a26ba116c65d045a19ca142c08f011625da141c36b01a50a060c580330132054a135c4a5093611ca0abc1570579098e5c38b9084a30f7433f424b8432201a0cec02d07ca0672122c0b3016a187a11fc0030705084e0018388842315a4583880a83f305045cc41d792f60234564408388660e84041415b803a098a0abc1b507ca0fea0aac15502ae287c1a78a0282af0d0c1a28a0882ab08fc511403982e62e12000c001007101de000807682a300041a0414d800210920a2c001083903ee00084e08133000421340938002056a044c0010a09017600084b48027055c000c0930002004c413869f117d004e009824b012612a42508145029a017445a826b024e0a7c381405d895205341368001048a026417d801304962da400984230c5607c4006818904920222000c3b90776004c12581511016017407d800082a3024c45a820b108d017602e80fb84160d3446d405d8026070412580290522214a009c093002612a40a8814d095a22c402e88d31182082c42480011746087c140405d8026024c4588423095a054407d805d0316087c0f884a9029a09b207dc2510026024c07d88b08127024c0ff801304020554000846b0885055643081550995024e00980930406230427288e2835b02cc35b4155973e234a049c84d002623045cf84cb1099004e0d682830026024c44b80fb108a081444d40fb804a2e8c1084093802607e444d40138942051411182a1035a)) (q (ReplayFast.packedGroup 6 0xa22003c001000e13145c1824f02520234111802f05f211b41b5807f0042032c4a58061036a0eca065c0cb173a072c35040cb8fae032c020831d039e1c8c0ce8481129d032e34d83b10d4d008612280cb1296018408c81b50042265a065c6370c86192430f839b078501fe03f831d0e720de40ce40b38dce1bc434c88850dd501fe14a8620805f0b8458b846d02ad008608d811f13f5001e003808d00fe04b4221802104ca095c3c7843f0ca50086046807f025a001c221825b00020dd4010821906fe23440ab4021817600840fb824b04e610dc5ee402184ce091421b89e112b606d4512400780020904046807f025a088c22183750372061c0ab82cd03b6032c096844302ae0b340d3800704fa0a0c128813913f20fb45668979005e0c7c01083dd008d001e096844306ea0d340038155086e2ca421f812d0d42055421b812106c20c940a983050a720aec059827313f9001e221824503ca084c21b86a1076619f44e68a09000e27420abc20302ae09120edc15d01ae044a0d7ca1503b60912089c11303a101fe046800105f20bd4170844306ea0b1416381530516096c0cf807f03d2080c0ab8267035e082c1aa41af947a2bfc0d7898485170b84120818705160eac3f38288851705cc0a1428988860d8c20783aa85070aac318415783aa082c51e8a8302ae26120f2c1e50c59080e50b8a01139e254c4e489db02ae001a0cfc19f13ee2b241018a92811b02340008289004a02fc0b98b0f011109f61eb872504ea1c12139c3fb04e62382080c39b071e05ac16786dd0ed604042b2408d80020be417080bf1706127424d84c508860dd41af82c502a602342174157811626f44da89bf07b6055a133c64b0caa0ec4327426584a204643904263971e15941f8855504c601041da42638dae2e4435e41cf8e36073c351419d833a277a08cc3ad129601840da811884af1d0c39d839f0ddd095634883950d0d094615e839d07421f12125c39d07361c8a0fbc1f7087e27e410089e6848f1a3c117c6910cb6071c33342138c4618c431281c70c6507de21f820b04062a520f2c6910c8609f432d41db94fe26ec045898283ab0a1402f41cf8dda0b9c38941cb8dea076c37641c98c462e44314409783b61d3a000c00106e2025a07dc1d503a102162af80fb010a030a0cec95701162652077c59501160c0204bc4e5012e00041b7825e812f000404b8187000206740ba83a901de04b20cec19d00020c9c1b780bf031a017c38180a904290676000836f03d5063605f8181035a146445e418184ca08e20b1c3a90259052606b8152821329cc53b834514e903de18782e081df0304050812a80032e2c2728000819b1e2c35b88bd105e1d1a052c28305c101165ad882307a6084a01bc80705c100b614b816280370d7c5bf4003804a21d41ef4001800600dc1bf808d014a0b84066807f0002072418085950692271c00d808b005a0f9402284d5163a06340e7819d04a2292a03fc1b91671000614782e102ba07440e983d30292050403f8001114e07aa066c2b703ca088c2c782bf049607243a683010b2a271c045802d008a135458e818104c613d2052c08d06fe0be40aa408d81ea203a01bc223014a023417081f7019a09dc01b878b08721bf4077832f04ea04243bb40cd856e088c2c782bf00861e2c3a681b901ee1d1c0668b910ab21544277857d00e21adc1b988bd086e072a0fbc08d014a0d540cfc19f13ca082c54c419f83fe080450c4037806e0dac0698b7f07a6057201bc03703d606e41b6816382ba0f4c06940f7848e09240fb40ef93fa2b4455e89b3016a01b2046c0a5062a0b3417c82ef025a0234076c703019702a40aa408d8446032c1b5837301da061c0dc82b901de1e2c3a686b7035a0232077c15d03a20f4c03f800500e503b60ef82b9016627f41a789f4819703b40c381b9019607dc025815d07a6001403982b881db0acc15c843713fa0d4455e40cb8f16088c0fb88bd06da10dc3a689fd16ca03ba052c223015a03d45a1802510ea0f7c0fb878b0d6e0dac12481670e9a1d1c065844901c613a42a8835d056e0b8418a808d823a058a001c003011a0dfc10a408d8006088c350838d05f20b8402f82ff014a04241d382a1021a067c076845d08ce0dac1b9812701ee069c0dc808d0c4e19dc3f8866e81ef095414b822081db00dc0dc81f701ee0db408283cc814b0eac3f38702806f097c12b80ed06da0abc110822f0725000e11180ad178e03d45a1802510ea069c06080a10146029413381f708ba119c1b582490272043408e803705c20ab400182c1079609da001c10d02a610bc00183f3047a0a2c046c08d1336269419989a087e704340cf826f02ce2e3c2b283f10d3a01c2156ca71150225941998a2c806f043418a82f905de0e1401b831b080107de0fb837480bf0f6402f40d58a12035209cca6d12c6298c1998a2880bf267c53689631486298c02f83dd02710a864a6895f040625aa145c95f040225aa09bc28b006604dc44c83f30541053e0e88149029e0ab20f5c25f04b2061c0dc850703d50f7e0e9815d03a212ac253811301460782039c07305cb0aec38d406b887e29344e2806b15c907ae0ae81d1029e07ac089428b85120a2c381426f85ca09bc13d86c281cf039c2064399873e0e643dd415b87be056a0c2c277086a1e9a02ec18500b9) (ReplayFast.packedGroup 6 0x1743af8065175201045fc8703023600c655089a7011e00c2032c00100a101765de8064803713240c3802100020714170805d0ebe201c2c7801b0385017600081c505c20fd40a9803b10820abc5de80fd00fa01745bf842b164501f600a82eb09f601f404b8111020e0484381805e80cb0a340b682af010e087c10d801509ba054c118815107ee129c0324087851a05b41578087002a13740a8821a8043000418a82f905ba0b34177812d031a0a6c14c84b7093a126c09e813f071209b41ba836507160dfc01081f7100a09441f7810104e5063600082f9025a0b74076811b031a05cc4f483ef048906760c58199032a033209cc231043904d612f813481b30f4c22a80d8820b1f1c3bc84391551014609c811a809b05bc0d18a3f020a01440264173846a2ef43af416194ba29841a78a568273058409c4135846a04d20aecb6f077e057208dc1730235063e45e8747086e08ac55489f3038607fc5948a9083070f1c4bf40a98e0602a40e1418183fa14c20bfc06903022aa20bcca5514c20804527417382e627841028a6e82e7081c10489d682c322f411d86b6827322f40d68870826b02fc08d81df10e60aca08dca5514c2082c4ea40d5958a2b241a28ac281a3041c033406383ae26ca001c0d106de000c09c812d00020bdc17980d104460ad401483d1037e092412981350166018406a82cb00c610e408d871e826b0574089810f026a055e03981ae82730bec00040d1800200a400081b901a2000c17d812d05ee0bcc02c82b506e20b2c09c814980c2035403184370e4104e60968083026204d43c5818100de0e6c567413582ba2f4c0898277065e043c2d8875901621902098c13106fe067a098c083023d0346068825e81ab276c541835314fd00d6185830d006a0caa068c00105f60bdc179800304460ad40dc81eb025a09640c682af04620184110837f0596145c06880d50872018a094c06f117a1d343a384b9086620840c7411f94322bec1a38afc82170ddc0a940459046042c02240f992d625a41a2896681eb01bc35b83230f15000e000800301ea02f2001c00300020bdc17982fb01ea009c05f80c1161e0284095817505960c34071c0d504ee10e45378a4514f62d5c13a84bc8007000401382fb0562000c07a806f087202b405f80c1014204ac0ac81750f1604741cd821681b708f412a40d5950629fc1a28a7c8197115c0a940c784e609d413f83910dfd02d6192814881671e2c35b806f110a1d1a04bc01902fe0d2a000c2f10001015e02b8022811b0ee43a04069917a10d4037404182ba07b40894007817609b423e81f280030004238800703822d1c1b8825e8073074406381d2800f2e2c003402f850608bc06586490c6e071c31c4021805e0104347400780d20004111800708e20b6c1688b6f08120fa41df843d173e0624006808d04860db40f98b590176025c01080390612067a04bc039012d02c614283d8812f0ce4196408d81b6096a034c001110201a2043c1e901a901a6000847109920b6c168800716de0fa4046836d01ea102421e83eb010e0cd4034409192c6298c1ec8a6f085a0a8a046c37504ba0a9c28b8183066d021e0008471000e2dbc1df815d0085020e21c84370f8d001e0e0800180022d1c003407f86ae1bba020c6470d2e13cc335402f842608bc24b863702621982003cb8b000d00865fc837d0259001e00080071702127c0bc824d0486008404380f506da0aa40178bf9025a0414085831505ea0cec170853d162e0c2401cc21503521652017c001000e00840178b81096e090c0f1822300720b8c0b580410f8e0ec43c24041879215942c0843708c2111c3b983b10ead00e612380390d2e0ec433540398d2a0e6c1e085650b02079c32e402f81ea00e2010c001000e2e0424f824d0486078c1118021062a0b8407a8087056e2c5c1b6802f0d1a07543e1827f0e3500be18a802f02d6104419c81d503a601043e3827f0e41010633d83b90e4610dc5e7402f805e191c34b825102c209fc21c8134805f1a5443c807e80430004003802103c61f0411182430f861db438d844704fe1ecc2bf85710105008600080070486088c5c084b703c600bc0b58041011a0084390408d90f212c422386fa808305ac1e485650b021f1c4188772805f1a543228021887203ca003c00104460234003831505c20adc0108129098a093c236836b17060a7c0ac80970162010401780af0a02038c2748551016609fc04889d681671dbc5c887b4805f1b8405a802e808302cc37c86a30e22010418340b18236047c07c80b10f71047e37286b1074212ec131411b8df61a8c4428722812f091404b86430d2200be21c802e812f025c08d80f901621a1208dc633041e072204bc6370c92221430f4021800e0c54170808d0002088c010809d17062fe40968039074e127c1c682f508860dd429e835f06121e9c13b81850aea046c0ea8275023e025c10a411f862e1df208dc62f0d1a04660b38493002e09d423a8664819721e434284630c65027618a82e108860dd415f835f04ee06141db827f16cd0086003831505c20234000824100422e0c0b98039093a126c221810506ea07bc162835f077500860008241000e0c54170808d004101fe31b86490c7e111c04e8b908043110c1ba835f00420552017c27f13f900861ba82c502a60d7c17a83ab0632))) (q (q (ReplayFast.packedGroup 6 0x3d42c7808f06a900b616a812d011205540c082ef04210066013800d01fe101c1b9826b02fa0dbc016812d0522010417982d905960c2c02a804900320f4c047837f047e055a00cc15303320062024c19f065e0602020c12d01120bf408d80f5177a163c03d82ed07fa0602016c36f004e0dcc00680ff05aa003c0968089023603d40ca815503220602013cb43001a03fc203826b02fa0dcc1b780bf001600b402482f3059602f40138b11161e01040368bd10aea01740714049805a0dcc00580bf080e05f4135800d02e22c44587818701822ffc03685750142028c01b813b085e0b4c0d5402d86e602fc1b7840702fa09ac0d3800d01fe117416a82dd001e061c0608bff17a22c4458780110146052c2ba805d034a0f840c181090092021a006c02d080e03fc17d817106de06dc02d8189001a008c201836b06e611bc08d804303be017c253806706fe070c077823704661932033c269030210bc38183a70675017e147814d013215d40e180ef02162fe411b810280b700b42038b42805b0bec17c80ff06d6016c02f802305c200b4021811a80bf016c1b9836b02fa09ac1b782fb05ea0be407f818700ce0eac3f3870300be0b4c0dd838703a603d202fc0ff00aa017c07b80f480cf019c5fc812717a215d4036811b00bb02cc07a807900dd016e5a1837306d605f41358171017e0bec17c83a71046061c00580c1013e028c036842f02a6016c02e409585de08fc039406797f2034201dc18b00660b5416b844308820bcc23482b5084604cc0a2806700760caa044c0bf01d9005e00b8317010308b431740178ef619b400b405380a605ec055407984de09d413d82290ea901d608e821702ce048c03c4035877a00d2033c081175d015e02b8b8a809b0f9c03a4047802a0772015c089019e09340018b6303f2019c08d806d031d007602c81c50316061c12681a701ba05bc0268045004200ac0258197003a22f43a3822b0251007608480f9003a011c1ee808787fe2a22009c00706e20934001805906da0bd417c82fb00260eac0438bbd00ba054c0878187022606f40174087800e0dc400983ab05f60be417a824d0992000c02c836d030e00bc3f382d104c206f4381808701620e1c031c0e102fd004e17d82f9000e0dc412684c9000601641b6804d002603ac05c8125016e00bc20282d104c206f4032808701ce2f6c54787a704ee1a9421a86730796018a047c3b70b6209da044c0f10109004e1478013009901f60b5821680db0f3c07e819902a501a65878089025901961948bd080b70b4c02d83f680bb10140e28195006d014614d82e90531010617e82cb061500ee157813880732ad44d589730116036a010c17b025500660f980a703e1001e00c802900320b6417b82fb000e2d1c0108579017e02840ba812a8043000c096801b02e6014200dc33f048a08e44f4400780320b2c1ba80070af202f404f80d701960d92003c01906ea0bcc16b82cb05b20bdc17d801b00420904111812d037200e40a4812106160da405a815308a600ec0c282770f4e001c05d83050082036c317811903c9010614280c703ed001e1bf81ef06ca051c003403b833e06bc1bf8251086e047a010c01b00320bec096837505e60b2c16c82f705360a6424d813d07120e2c402833f048a21c4141401b80320b5c16c8003038a0bec096815f05e60ad416582f700a205cc5de8b37032a064c45c833f000a0cbc13b87a7048a18bc2d8875902ca1bda00cc01b1686006c00c832706ce02fc0058175018a0ea41d28b3102ee0bf45a98823093a126c24f8311012a0b0c1d7842e8033006c0008019169e02fa00cc01b0002006401d802500422ef42c783df00b606f40ca833f005e02fc060840b07f20c4c54780db0426041413b8185023208ba010c01b00760004020801b0076009405680010042102c0bc878b0d6e01a445e8747023a045201dc01b0ebe0094010c0010aee0d0200cc4c90036000418a832105f20b7416d82ef038a0094010803b177a06540c98153017e2c3c20580d10aea006425584a703c100ee012800100760106416817f02f100ee0c58001161e0584068819d019a03f40a940218ebe05cc15781990272105c140401b8002006c010829d02c604d2010c01b00460004010829b05322d3c24d849f027a05042ba826d02360e040468435078a2aa44b989ab04fe09d404586388043006c0118001046a06340328043117205742c7809d030a045c55b8aad00da26aa00dc00100360c9c14e802105be061c0de803b0ebe0cfc02881d100822fe4381824513d10086000801b053a0d9c1938187005e013c169805b00761d7c01080a90062295201dc00100360a745de8050805f0714170803b07ea0b24069815300fa03f40d2402182ea050a00dc0010042006c14d8299169e127424f813f028200bc16f82d1037a0c4410f8805067e22e40c2824513e500be000801b0536127c14c81410aea0084017803705a60c4408d8805117209dc0c28aa9156e26ac556827f00d900de01b81c4805f000414d8299028204fc09e849d030e087c10e81990322054c07e806705ea055200dc18700420004264801b080a0b7c16881bd02a601743af833f00ca023c0e881db00822fe4017408f8ebe02ca032ca57133a29044b08a6102b6296a02ecbbd010d006e26481870042000400d82d300b6) (ReplayFast.packedGroup 5 0x2b405f80c10142011c1b5830301a6006402a81d1007e2c3c0078015071a006c018801d04ee005c13c401d95722b1c55f8a4907c60f7404d401b821a047413780e5052601e4114876080330a942208987080e03fc0dd80f7062a0be409581590026076454e8aa306862a92009c10d023a0f242b283f103b2043413787eb00e10046003800d01fe0004001800b030e11044c38407054a108c0a781bb03260044381820d06de029417c809501922a92008c58f17f204b42ba82f90661002e00180070002004c005400d88860002005c001001a000c003802508861104106800b018203fc4c3836f01fa004402e81a5002b110c02a840701fe069c16981d914b2297c52b899d144e007c026400d8002001c001800d00270b64221803b00a90036000844308d2000c003812f06de1104211840701fe08341528187130e0034146835b01fa024c0a384fa801b0174006812717f204b417c82f5006e03440278052801b1c0c52a89d703f62942004c12d0035000e003800103122d0c00484d900260a3c220812f0846000c0938bf9043a03ea001c0070002008c5a184d9002601442208987083e0a94014844303120024106858f051e0dbc03b846b06620bbc17c823f012a00140068002802700040c4800900522d0c0118007041a06840a9842301b2261c0098043044a29540fa89d4802710c407f8b4f053a2e241138397013a0cb41ea807f01e602bc04689d4801b008c38181df01be0e8c1d681b1036603a2003c4e50001001609680610e060b945354003820609c4535802712f100060008003005100060018023002a000400680070346004c1b8836d09da00141d587e70e0602c4143401580062d0a009c00d000e0db400182dd05f200042768b430346001600080ed02aa0cf40c04003801a001c00982fb06e2061c17982f705620934001805906da0b5c16581c5000a07e40d1830d011e04c2002c0cf049a000c078801d07a600842af80c31632001400a81ed00da1c0c01a80b101aa03840c280390031008605680cf00062c3c03280d1016e01141c2830d00da07bc54782770f4e061435288ab06f619cc18d807c803b062c019815302d206540cd80210109004e0c3800d000e0934001805906da004c00e802f04c206f4168838300560d640e8818f023500ae06e80f101d60f7c01e80c303da1c0c0588063012100760068013000e0dc41b68187049a000c02c82cd05b60bbc19081c5003a04dc01581cd00960654002808300e601aa013c08b13610036013800d00520002013c00d049e000a00cc277076e1c0c1cc8a6a801b0064013800d01fe0dac1b9836f005a00a409680890236)) (q (ReplayFast.packedGroup 2 0x163c17d8441041a0bdc2118987047e0dbc00280ad017e2c3c034836b1752056400480b101b602045524009821a004c13b839b00e900162c78187029e04b400281bb0e06055c0048285076e09e431784f90ce5003e001800d080e001c07f800b177a07340008431030e163c1b782a50882083420c89870022) (ReplayFast.packedGroup 1 0xae000426c8001001e0a9417982b10006003400380ff00162ef41478431030e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16607 : (runProg 6 (evenMask 217) (s16607,get4 s16607 0) p16607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h42 h56 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s16607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6027,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z1295 26),Z7130,(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R (R Z2673 u36 36) u56 56),(R Z4648 u126 126)⟩,⟨⟨(R u79 Z344 79),(R (R Z6294 u85 85) u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7549 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z3193,Z4890⟩,⟨⟨(R u15 Z622 15),Z6567,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1980,Z7839,Z1980,Z1980⟩,Z3465,Z5134⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6847,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2338,Z3860,(R (R Z5702 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6064 u70 70),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1393,Z7167,Z1393,Z1393⟩,(R u113 Z2946 113),Z4734⟩,⟨⟨(R u65 Z437 65),(R Z6364 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1657 u88 88),(R Z7636 u94 94),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u127 Z3251 127),Z4917⟩,⟨⟨Z692,Z6620,Z692,Z692⟩,(R u102 (R u100 Z2057 100) 102),Z3578,(R (R Z5190 u56 56) u120 120)⟩,⟨⟨(R Z966 u81 81),(R (R Z6949 u70 70) u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u42 Z2367 42),Z4028,(R Z5827 u126 126)⟩⟩,⟨⟨⟨Z158,Z6106,Z158,Z158⟩,⟨Z1425,(R (R Z7399 u85 85) u88 88),Z1425,Z1425⟩,(R (R (R (R Z3016 u90 90) u106 106) u114 114) u126 126),Z4763⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z6452 u94 94),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u100 Z1797 100),(R Z7711 u94 94),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u63 Z3271 63),Z4991⟩,⟨⟨(R u79 Z744 79),Z6707,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2135,Z3661,(R (R (R Z5311 u56 56) u120 120) u126 126)⟩,⟨⟨(R u82 Z1011 82),(R Z7026 u70 70),(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R Z2475 u44 44),Z4168,(R (R Z5869 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6168,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1447,(R Z7511 u88 88),Z1447,Z1447⟩,(R Z3094 u44 44),(R Z4837 u126 126)⟩,⟨⟨Z586,(R Z6524 u94 94),Z586,Z586⟩,⟨(R u100 Z1867 100),Z7758,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z3373,(R Z5053 u126 126)⟩,⟨⟨(R u15 Z762 15),(R Z6794 u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u108 Z2218 108),Z3758,(R Z5607 u126 126)⟩,⟨⟨(R (R Z1205 u22 22) u56 56),(R Z7094 u88 88),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,Z2594,(R (R Z4460 u56 56) u120 120),Z5990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6040 u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1304 26),Z7136,(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R (R Z2695 u114 114) u120 120),Z4688⟩,⟨⟨Z359,(R Z6312 u85 85),Z359,Z359⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7561 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z3202 u54 54),(R (R Z4895 u56 56) u120 120)⟩,⟨⟨(R u79 Z647 79),Z6587,(R u79 Z647 79),(R u79 Z647 79)⟩,Z2022,Z3501,(R (R Z5145 u56 56) u120 120)⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),Z6873,(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,Z2345,Z3866,Z5739⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6070 u70 70),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u26 Z1397 26),(R (R Z7309 u88 88) u94 94),(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u113 Z2955 113),Z4745⟩,⟨⟨(R u65 Z452 65),(R Z6388 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7642 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3255 127),Z4924⟩,⟨⟨(R Z719 u70 70),Z6640,(R Z719 u70 70),(R Z719 u70 70)⟩,(R u102 (R u100 Z2069 100) 102),Z3613,Z5236⟩,⟨⟨Z976,(R Z6975 u70 70),Z976,Z976⟩,(R u102 Z2389 102),Z4052,(R (R (R Z5836 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z6124,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1429,(R (R Z7437 u85 85) u94 94),Z1429,Z1429⟩,(R u63 Z3037 63),(R Z4767 u126 126)⟩,⟨⟨(R u15 Z518 15),Z6460,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1817,(R Z7717 u94 94),Z1817,Z1817⟩,(R (R Z3316 u120 120) u126 126),Z5008⟩,⟨⟨(R u79 Z748 79),(R (R Z6720 u70 70) u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u42 Z2144 42),Z3690,(R (R Z5451 u56 56) u120 120)⟩,⟨⟨(R Z1046 u22 22),Z7061,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R Z2479 u44 44),(R Z4188 u126 126),(R Z5911 u94 94)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z6248,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z7515 u88 88) u94 94),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u108 Z3109 108),(R (R Z4846 u56 56) u120 120)⟩,⟨⟨(R Z591 u44 44),Z6536,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u102 Z1899 102),Z7775,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3432,Z5061⟩,⟨⟨(R u15 Z766 15),(R Z6802 u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u108 Z2275 108),Z3763,Z5643⟩,⟨⟨Z1274,(R Z7107 u94 94),Z1274,Z1274⟩,(R u113 Z2621 113),Z4492,Z5995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6047 u70 70) u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,Z7151,Z1341,Z1341⟩,(R u127 Z2849 127),(R Z4708 u126 126)⟩,⟨⟨Z372,(R Z6322 u85 85),Z372,Z372⟩,⟨Z1606,Z7577,Z1606,Z1606⟩,(R u63 Z3235 63),(R Z4900 u126 126)⟩,⟨⟨(R u79 Z658 79),Z6597,(R u79 Z658 79),(R u79 Z658 79)⟩,Z2028,Z3524,Z5179⟩,⟨⟨Z948,(R Z6891 u70 70),Z948,Z948⟩,Z2351,Z3875,(R Z5746 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6080 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1405 26),(R Z7332 u94 94),(R u26 Z1405 26),(R u26 Z1405 26)⟩,Z2965,Z4749⟩,⟨⟨(R u42 Z472 42),Z6404,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1712,Z7672,Z1712,Z1712⟩,(R u127 Z3261 127),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u15 Z727 15),Z6660,(R u15 Z727 15),(R u15 Z727 15)⟩,(R u42 Z2090 42),Z3620,(R (R Z5255 u56 56) u120 120)⟩,⟨⟨Z987,(R (R Z6988 u70 70) u94 94),Z987,Z987⟩,(R u63 (R u15 Z2417 15) 63),Z4100,(R (R Z5857 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z6131,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1439,(R (R Z7490 u88 88) u94 94),Z1439,Z1439⟩,(R u127 Z3051 127),(R (R Z4781 u56 56) u120 120)⟩,⟨⟨(R u79 Z543 79),Z6484,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z7731 u94 94),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z3320,Z5031⟩,⟨⟨(R u79 Z753 79),Z6738,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u42 Z2154 42),Z3716,(R (R Z5506 u56 56) u120 120)⟩,⟨⟨(R (R Z1176 u85 85) u88 88),(R Z7081 u85 85),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,(R u49 Z2524 49),Z4356,Z5960⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z6256,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1503,(R Z7524 u88 88),Z1503,Z1503⟩,(R u108 Z3117 108),Z4854⟩,⟨⟨(R u108 Z604 108),Z6547,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u102 Z1955 102),Z7793,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3451,(R Z5072 u126 126)⟩,⟨⟨(R u79 Z786 79),Z6826,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u108 (R u100 Z2286 100) 108),Z3774,(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z7114,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2633 113),Z4508,Z6000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z6059 u70 70) u94 94),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1369,Z7157,Z1369,Z1369⟩,Z2912,(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z6358 u88 88) u94 94),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R (R Z1653 u88 88) u94 94),Z7617,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R u63 Z3247 63),Z4904⟩,⟨⟨Z688,Z6608,Z688,Z688⟩,(R (R (R Z2051 u36 36) u38 38) u56 56),Z3563,(R Z5186 u126 126)⟩,⟨⟨Z952,(R Z6900 u70 70),Z952,Z952⟩,Z2358,Z3881,(R (R (R Z5751 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6091 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1409 26),Z7361,(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u42 (R u26 Z2984 26) 42),Z4756⟩,⟨⟨Z496,Z6412,Z496,Z496⟩,⟨(R Z1786 u36 36),(R Z7690 u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u63 Z3265 63),Z4980⟩,⟨⟨(R u15 Z737 15),Z6672,(R u15 Z737 15),(R u15 Z737 15)⟩,(R Z2130 u106 106),Z3639,(R (R Z5307 u56 56) u120 120)⟩,⟨⟨(R u82 Z998 82),(R Z7000 u70 70),(R u82 Z998 82),(R u82 Z998 82)⟩,(R u127 (R u79 Z2443 79) 127),(R Z4120 u126 126),(R (R (R Z5861 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z6144,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1443 u90 90),(R Z7503 u88 88),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u127 Z3062 127),Z4827⟩,⟨⟨(R u79 Z555 79),(R Z6508 u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7747,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z3353,Z5047⟩,⟨⟨Z758,Z6745,Z758,Z758⟩,Z2189,Z3724,Z5602⟩,⟨⟨Z1187,(R Z7085 u88 88),Z1187,Z1187⟩,(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117),Z4440,(R Z5974 u88 88)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z6278,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1512 26),(R Z7538 u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u63 Z3140 63),Z4877⟩,⟨⟨(R u108 Z611 108),Z6558,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u118 (R u102 Z1964 102) 118),Z7814,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,Z3458,Z5123⟩,⟨⟨(R u79 Z790 79),(R Z6835 u94 94),(R u79 Z790 79),(R u79 Z790 79)⟩,Z2312,Z3800,Z5661⟩,⟨⟨(R u26 Z1289 26),(R Z7124 u94 94),(R u26 Z1289 26),(R u26 Z1289 26)⟩,Z2647,Z4632,Z6016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6028,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z1298 26),Z7131,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u100 Z2681 100),Z4676⟩,⟨⟨(R u79 Z346 79),(R (R Z6306 u85 85) u94 94),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7551 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z3198 u54 54),(R (R Z4891 u56 56) u120 120)⟩,⟨⟨(R u15 Z634 15),Z6568,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1983,Z7841,Z1983,Z1983⟩,Z3467,(R (R Z5135 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6865,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2342,Z3861,(R Z5704 u126 126)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z6066 u70 70),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1394,Z7169,Z1394,Z1394⟩,(R u113 Z2947 113),Z4738⟩,⟨⟨(R u65 Z440 65),(R Z6371 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7637 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3252 127),(R (R Z4918 u56 56) u120 120)⟩,⟨⟨Z694,Z6625,Z694,Z694⟩,(R u102 Z2058 102),Z3589,(R (R (R Z5191 u56 56) u120 120) u126 126)⟩,⟨⟨(R Z967 u81 81),(R (R Z6955 u70 70) u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u102 Z2376 102),Z4032,Z5828⟩⟩,⟨⟨⟨(R Z163 u36 36),Z6108,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1426,(R (R (R Z7400 u85 85) u88 88) u94 94),Z1426,Z1426⟩,(R (R (R (R Z3017 u90 90) u106 106) u114 114) u126 126),Z4764⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6454,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u100 Z1798 100),(R Z7712 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z3274 63),(R Z5001 u126 126)⟩,⟨⟨(R u79 Z745 79),Z6708,(R u79 Z745 79),(R u79 Z745 79)⟩,(R u42 Z2141 42),Z3663,(R Z5312 u126 126)⟩,⟨⟨(R u82 Z1012 82),(R Z7031 u70 70),(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R Z2476 u44 44),Z4172,(R (R (R Z5870 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6234 u85 85),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1452,(R (R Z7512 u88 88) u94 94),Z1452,Z1452⟩,(R Z3096 u44 44),Z4838⟩,⟨⟨(R Z588 u44 44),(R Z6532 u94 94),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1893 u38 38),Z7763,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3375,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u15 Z763 15),(R (R Z6795 u88 88) u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u108 Z2223 108),Z3759,Z5628⟩,⟨⟨(R (R Z1208 u22 22) u56 56),(R Z7096 u94 94),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,(R u49 Z2597 49),Z4464,Z5991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6042 u70 70) u85 85),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1307 26),Z7139,(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u49 Z2719 49),(R Z4692 u126 126)⟩,⟨⟨Z365,(R Z6314 u85 85),Z365,Z365⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7563 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z3203 u54 54),(R Z4897 u126 126)⟩,⟨⟨(R u79 Z648 79),Z6588,(R u79 Z648 79),(R u79 Z648 79)⟩,Z2024,Z3517,(R Z5147 u126 126)⟩,⟨⟨Z917,Z6880,Z917,Z917⟩,Z2347,Z3868,(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z6071 u70 70),Z88,Z88⟩,⟨(R u26 Z1398 26),(R Z7311 u88 88),(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u113 Z2956 113),Z4746⟩,⟨⟨Z455,(R Z6390 u88 88),Z455,Z455⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7646,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3257 127),Z4925⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z6642,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,(R u102 Z2071 102),Z3616,Z5243⟩,⟨⟨Z977,(R Z6981 u70 70),Z977,Z977⟩,(R (R Z2397 u106 106) u126 126),Z4072,Z5853⟩⟩,⟨⟨⟨Z175,(R Z6127 u94 94),Z175,Z175⟩,⟨Z1430,(R Z7452 u85 85),Z1430,Z1430⟩,(R u127 Z3045 127),Z4772⟩,⟨⟨(R u15 Z519 15),Z6472,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7722 u94 94),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z3317,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u79 Z749 79),(R Z6727 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u42 Z2145 42),Z3691,(R (R Z5461 u56 56) u120 120)⟩,⟨⟨(R Z1048 u22 22),Z7062,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u108 Z2491 108),(R (R Z4244 u56 56) u120 120),(R Z5954 u70 70)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z6250 u94 94),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1496 u94 94),(R (R Z7518 u88 88) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u108 Z3111 108),Z4847⟩,⟨⟨(R u108 Z595 108),Z6539,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u102 Z1901 102),Z7781,(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3434,Z5069⟩,⟨⟨(R u15 Z767 15),(R Z6805 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u108 (R u100 Z2276 100) 108),Z3764,(R Z5646 u126 126)⟩,⟨⟨Z1277,Z7108,Z1277,Z1277⟩,(R u113 Z2622 113),Z4496,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6048 u70 70) u88 88),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1343,Z7152,Z1343,Z1343⟩,(R u127 Z2850 127),(R (R Z4712 u56 56) u120 120)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z6336 u85 85),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1617,(R Z7581 u94 94),Z1617,Z1617⟩,(R u63 Z3237 63),(R (R Z4901 u56 56) u120 120)⟩,⟨⟨(R u79 Z659 79),Z6599,(R u79 Z659 79),(R u79 Z659 79)⟩,Z2029,Z3525,(R (R Z5180 u56 56) u120 120)⟩,⟨⟨Z949,(R Z6895 u70 70),Z949,Z949⟩,Z2352,Z3878,(R (R Z5747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6087 u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1406 26),Z7340,(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u42 Z2977 42),(R Z4750 u126 126)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R Z6407 u94 94),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7677,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z3262 127),Z4935⟩,⟨⟨(R u15 Z730 15),Z6663,(R u15 Z730 15),(R u15 Z730 15)⟩,Z2121,Z3632,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨Z988,(R (R Z6991 u70 70) u94 94),Z988,Z988⟩,(R u63 (R u15 Z2420 15) 63),Z4104,Z5858⟩⟩,⟨⟨⟨(R u100 Z183 100),Z6132,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1440,(R Z7494 u88 88),Z1440,Z1440⟩,(R u127 Z3056 127),Z4782⟩,⟨⟨(R u79 Z544 79),Z6492,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7737,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z3326,Z5032⟩,⟨⟨(R u79 Z754 79),Z6741,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u42 Z2155 42),Z3718,(R (R (R Z5507 u56 56) u120 120) u126 126)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),(R Z7082 u88 88),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,(R u113 Z2531 113),(R (R Z4360 u56 56) u120 120),Z5966⟩⟩,⟨⟨⟨Z300,Z6260,Z300,Z300⟩,⟨(R u26 Z1506 26),(R Z7525 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,Z3119,(R (R Z4856 u56 56) u120 120)⟩,⟨⟨(R u108 Z606 108),Z6548,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z7802,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,Z3452,Z5090⟩,⟨⟨(R u79 Z787 79),Z6828,(R u79 Z787 79),(R u79 Z787 79)⟩,(R u108 (R u100 Z2288 100) 108),Z3793,(R (R (R Z5651 u56 56) u120 120) u126 126)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),Z7117,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 Z2635 113),(R Z4512 u126 126),Z6002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6060 u70 70) u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1389,Z7159,Z1389,Z1389⟩,(R u49 Z2920 49),(R (R (R Z4728 u56 56) u120 120) u126 126)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z6360 u88 88) u94 94),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1654 u88 88) u94 94),Z7629,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u127 Z3248 127),Z4909⟩,⟨⟨Z689,Z6616,Z689,Z689⟩,(R (R Z2052 u36 36) u38 38),Z3566,(R (R Z5187 u56 56) u120 120)⟩,⟨⟨Z953,(R (R Z6918 u70 70) u88 88),Z953,Z953⟩,(R u42 Z2360 42),Z3882,Z5824⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6092 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1410 26),Z7363,(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R (R (R Z3012 u106 106) u114 114) u126 126),Z4757⟩,⟨⟨(R Z506 u90 90),Z6438,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1788 u36 36),(R Z7693 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3267 63),Z4987⟩,⟨⟨(R u15 Z741 15),Z6691,(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2131 u106 106),Z3641,Z5308⟩,⟨⟨(R u82 Z999 82),(R Z7018 u70 70),(R u82 Z999 82),(R u82 Z999 82)⟩,(R u127 (R u79 Z2446 79) 127),Z4140,(R (R Z5863 u56 56) u120 120)⟩⟩,⟨⟨⟨Z188,Z6148,Z188,Z188⟩,⟨(R Z1444 u90 90),(R Z7505 u88 88),(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u127 Z3063 127),Z4834⟩,⟨⟨(R u79 Z557 79),(R Z6512 u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7753,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,Z3357,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u15 Z759 15),Z6747,(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2212 u44 44),Z3733,Z5604⟩,⟨⟨Z1188,(R Z7088 u88 88),Z1188,Z1188⟩,(R u49 Z2543 49),Z4448,Z5980⟩⟩,⟨⟨⟨(R u79 Z340 79),Z6280,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1513 26),(R Z7545 u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u127 Z3162 127),Z4878⟩,⟨⟨Z612,Z6559,Z612,Z612⟩,⟨(R u118 (R u102 Z1967 102) 118),Z7822,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,Z3460,(R (R Z5124 u56 56) u120 120)⟩,⟨⟨(R u79 Z792 79),(R Z6838 u94 94),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2318,Z3854,Z5682⟩,⟨⟨(R u26 Z1291 26),(R Z7125 u94 94),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R (R Z2670 u36 36) u56 56),Z4636,Z6018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6032 u70 70),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z1300 26),Z7133,(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u100 Z2683 100),Z4680⟩,⟨⟨Z349,(R (R Z6308 u85 85) u94 94),Z349,Z349⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7553 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z3200,(R Z4893 u126 126)⟩,⟨⟨(R u79 Z645 79),Z6571,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1989,Z7850,Z1989,Z1989⟩,Z3498,Z5136⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6868,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2343,Z3863,(R (R Z5705 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z6067 u70 70),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u26 Z1395 26),Z7171,(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u113 Z2952 113),Z4739⟩,⟨⟨(R u65 Z441 65),(R Z6374 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7639 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3253 127),Z4919⟩,⟨⟨Z704,Z6628,Z704,Z704⟩,(R u102 Z2060 102),Z3595,(R Z5192 u126 126)⟩,⟨⟨(R Z969 u81 81),(R (R Z6956 u70 70) u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2378,(R (R Z4040 u56 56) u120 120),Z5833⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6116 u88 88),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1427,(R (R Z7410 u85 85) u88 88),Z1427,Z1427⟩,(R u63 Z3024 63),(R (R Z4765 u56 56) u120 120)⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z6456,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u100 Z1799 100),(R Z7714 u94 94),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z3297 127),Z5006⟩,⟨⟨(R u79 Z746 79),(R Z6713 u70 70),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u42 Z2142 42),Z3668,Z5431⟩,⟨⟨(R Z1021 u88 88),(R Z7033 u70 70),(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R Z2477 u44 44),Z4176,(R Z5871 u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6238 u88 88),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1470,(R (R Z7513 u88 88) u94 94),Z1470,Z1470⟩,(R u108 Z3100 108),Z4844⟩,⟨⟨(R Z589 u44 44),Z6534,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1894 u38 38),Z7765,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3378,(R (R (R Z5055 u56 56) u120 120) u126 126)⟩,⟨⟨(R u15 Z764 15),(R Z6799 u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2241,Z3760,Z5639⟩,⟨⟨Z1235,Z7100,Z1235,Z1235⟩,(R u49 Z2598 49),(R Z4468 u126 126),Z5992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6044 u70 70) u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z7144,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,Z2806,Z4696⟩,⟨⟨Z366,(R Z6318 u85 85),Z366,Z366⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7567 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3232 63),(R (R Z4898 u56 56) u120 120)⟩,⟨⟨(R u79 Z656 79),Z6590,(R u79 Z656 79),(R u79 Z656 79)⟩,Z2025,Z3519,Z5168⟩,⟨⟨Z940,(R (R Z6887 u70 70) u88 88),Z940,Z940⟩,Z2348,Z3873,Z5743⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6074 u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1400,(R Z7313 u88 88),Z1400,Z1400⟩,(R u113 Z2958 113),Z4747⟩,⟨⟨Z459,(R Z6392 u88 88),Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7651,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3258 127),Z4926⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z6644,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,(R u42 Z2084 42),Z3618,Z5245⟩,⟨⟨Z978,(R (R Z6982 u70 70) u94 94),Z978,Z978⟩,Z2401,Z4076,Z5855⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z6128 u94 94),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1437,(R Z7485 u85 85),Z1437,Z1437⟩,(R u127 Z3049 127),Z4773⟩,⟨⟨(R u15 Z531 15),Z6480,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z7727 u94 94),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z3318,Z5010⟩,⟨⟨(R u79 Z750 79),(R Z6734 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u42 Z2146 42),Z3696,(R (R Z5496 u56 56) u120 120)⟩,⟨⟨Z1129,Z7067,Z1129,Z1129⟩,Z2504,(R Z4252 u126 126),(R Z5955 u70 70)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z6252 u94 94),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z7519 u88 88) u94 94),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u108 Z3113 108),Z4851⟩,⟨⟨(R u108 Z601 108),Z6540,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1923 u117 117),Z7783,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3437,(R (R Z5070 u56 56) u120 120)⟩,⟨⟨(R u15 Z768 15),(R Z6818 u94 94),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u108 (R u100 Z2277 100) 108),Z3765,(R (R Z5647 u56 56) u120 120)⟩,⟨⟨Z1280,Z7111,Z1280,Z1280⟩,(R u113 Z2624 113),Z4500,Z5998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6052 u70 70),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1364,Z7154,Z1364,Z1364⟩,(R u127 Z2852 127),Z4716⟩,⟨⟨(R Z401 u70 70),(R Z6347 u85 85),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1629,(R Z7584 u94 94),Z1629,Z1629⟩,(R u63 Z3239 63),(R (R (R Z4902 u56 56) u120 120) u126 126)⟩,⟨⟨(R u79 Z660 79),Z6600,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2030,Z3546,(R Z5182 u126 126)⟩,⟨⟨Z950,(R Z6897 u70 70),Z950,Z950⟩,(R u42 Z2354 42),Z3879,(R Z5749 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6088 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1407 26),(R Z7344 u94 94),(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R u26 Z2978 26),Z4751⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z6408 u94 94),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z7684,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u127 Z3263 127),(R Z4936 u126 126)⟩,⟨⟨(R u15 Z731 15),Z6664,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2125,Z3633,Z5266⟩,⟨⟨Z989,(R Z6994 u70 70),Z989,Z989⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z4112 u56 56) u120 120),(R Z5859 u126 126)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z6136,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1441 u90 90),(R (R Z7501 u88 88) u94 94),(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R u127 Z3057 127),(R Z4783 u126 126)⟩,⟨⟨(R u79 Z550 79),(R Z6494 u94 94),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7740,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z3351,Z5043⟩,⟨⟨(R u79 Z755 79),Z6742,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u42 Z2156 42),Z3719,Z5587⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R Z7083 u88 88),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,(R u113 Z2532 113),(R Z4368 u126 126),Z5968⟩⟩,⟨⟨⟨(R u15 Z309 15),Z6262,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1507 26),(R Z7527 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u63 Z3127 63),Z4857⟩,⟨⟨(R u108 Z607 108),Z6555,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z7804,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,Z3454,(R (R Z5099 u56 56) u120 120)⟩,⟨⟨(R u79 Z788 79),(R Z6829 u94 94),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u108 (R Z2291 u106 106) 108),Z3794,Z5659⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R Z7118 u94 94),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2636 113),(R (R Z4544 u56 56) u120 120),Z6008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6062 u70 70),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1390,Z7160,Z1390,Z1390⟩,(R u113 Z2940 113),(R Z4732 u126 126)⟩,⟨⟨Z406,(R Z6362 u88 88),Z406,Z406⟩,⟨(R Z1655 u94 94),(R Z7633 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u127 Z3249 127),Z4910⟩,⟨⟨Z690,Z6618,Z690,Z690⟩,(R (R Z2055 u36 36) u56 56),Z3572,Z5188⟩,⟨⟨(R Z964 u81 81),(R (R Z6947 u70 70) u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u42 Z2361 42),Z3885,(R (R Z5825 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z6099 u70 70),Z139,Z139⟩,⟨Z1411,Z7382,Z1411,Z1411⟩,(R (R (R Z3013 u90 90) u114 114) u126 126),Z4760⟩,⟨⟨(R Z507 u106 106),Z6440,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1789 u36 36),(R Z7696 u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3268 63),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u79 Z742 79),Z6692,(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2133 u106 106),Z3642,(R Z5309 u126 126)⟩,⟨⟨(R u82 Z1000 82),(R Z7019 u70 70),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u127 (R u79 Z2447 79) 127),Z4144,Z5864⟩⟩,⟨⟨⟨Z194,Z6156,Z194,Z194⟩,⟨Z1445,(R Z7508 u88 88),Z1445,Z1445⟩,Z3071,(R (R Z4835 u56 56) u120 120)⟩,⟨⟨Z565,(R Z6520 u94 94),Z565,Z565⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7755,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z3359,(R Z5050 u126 126)⟩,⟨⟨(R u15 Z760 15),Z6767,(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2214 u44 44),Z3735,(R (R Z5605 u56 56) u120 120)⟩,⟨⟨Z1190,(R Z7089 u88 88),Z1190,Z1190⟩,(R u49 Z2544 49),Z4452,(R Z5986 u94 94)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z6290,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1516,(R Z7546 u88 88),Z1516,Z1516⟩,(R u127 Z3163 127),Z4879⟩,⟨⟨Z618,Z6560,Z618,Z618⟩,⟨(R u102 (R Z1972 u70 70) 102),Z7829,(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,Z3462,Z5127⟩,⟨⟨(R u79 Z793 79),Z6842,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2326,Z3858,(R (R Z5684 u56 56) u120 120)⟩,⟨⟨(R u26 Z1292 26),(R Z7127 u94 94),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R Z2671 u36 36),(R (R Z4640 u56 56) u120 120),Z6019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6038 u70 70),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1301 26),Z7134,(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u100 Z2693 100),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨Z356,(R Z6310 u85 85),Z356,Z356⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7556 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z3201 u54 54),Z4894⟩,⟨⟨(R u79 Z646 79),Z6580,(R u79 Z646 79),(R u79 Z646 79)⟩,Z2019,Z3500,Z5144⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z6870,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,Z2344,Z3864,(R Z5707 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6068 u70 70),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1396 26),(R Z7308 u88 88),(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u113 Z2953 113),Z4740⟩,⟨⟨(R u65 Z449 65),(R Z6380 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7640 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3254 127),(R Z4920 u126 126)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z6632,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,(R u102 (R u100 Z2067 100) 102),Z3596,(R (R Z5219 u56 56) u120 120)⟩,⟨⟨Z970,(R (R Z6971 u70 70) u94 94),Z970,Z970⟩,(R u102 Z2383 102),(R Z4048 u126 126),(R (R Z5835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z6120,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1428,(R (R Z7423 u85 85) u94 94),Z1428,Z1428⟩,(R u63 Z3025 63),Z4766⟩,⟨⟨Z512,Z6458,Z512,Z512⟩,⟨(R u100 Z1800 100),(R Z7715 u94 94),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z3300 127),Z5007⟩,⟨⟨(R u79 Z747 79),(R Z6719 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u42 Z2143 42),Z3689,(R (R Z5440 u56 56) u120 120)⟩,⟨⟨(R Z1044 u22 22),Z7058,(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z2478,(R (R Z4180 u56 56) u120 120),(R (R (R Z5872 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z6242,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z7514 u88 88) u94 94),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u108 Z3107 108),Z4845⟩,⟨⟨(R Z590 u44 44),Z6535,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1896 u38 38),Z7767,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3380,Z5060⟩,⟨⟨(R u15 Z765 15),(R Z6800 u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u108 (R u100 Z2273 100) 108),Z3762,(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u26 Z1236 26),Z7103,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u49 Z2610 49),Z4484,Z5994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6046 u70 70) u88 88),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z7146,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,(R u63 Z2826 63),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨Z369,(R Z6320 u85 85),Z369,Z369⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7571,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3233 63),Z4899⟩,⟨⟨(R u79 Z657 79),Z6592,(R u79 Z657 79),(R u79 Z657 79)⟩,Z2027,Z3521,(R (R Z5169 u56 56) u120 120)⟩,⟨⟨Z941,(R Z6889 u70 70),Z941,Z941⟩,(R u42 Z2349 42),Z3874,(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6076 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1404,(R Z7319 u88 88),Z1404,Z1404⟩,Z2961,(R (R Z4748 u56 56) u120 120)⟩,⟨⟨(R u26 Z471 26),(R Z6399 u88 88),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7666,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3260 127),Z4933⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z6652,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,(R u42 Z2089 42),Z3619,Z5254⟩,⟨⟨Z980,(R (R Z6985 u70 70) u94 94),Z980,Z980⟩,(R u63 (R u15 Z2411 15) 63),Z4092,(R Z5856 u126 126)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z6130,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1438,(R Z7489 u88 88),Z1438,Z1438⟩,(R u127 Z3050 127),Z4780⟩,⟨⟨(R u79 Z539 79),Z6482,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u100 Z1851 100),(R Z7729 u94 94),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z3319,(R Z5011 u126 126)⟩,⟨⟨(R u79 Z751 79),(R Z6737 u94 94),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u42 Z2153 42),Z3708,(R (R Z5503 u56 56) u120 120)⟩,⟨⟨Z1130,(R Z7075 u85 85),Z1130,Z1130⟩,(R u49 Z2510 49),Z4352,(R Z5956 u70 70)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z6254,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1501 26),(R (R Z7521 u88 88) u94 94),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u108 Z3114 108),Z4853⟩,⟨⟨Z602,Z6544,Z602,Z602⟩,⟨(R u118 (R u102 Z1953 102) 118),Z7786,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,Z3439,Z5071⟩,⟨⟨(R u79 Z785 79),Z6822,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u108 (R u100 Z2285 100) 108),Z3769,(R Z5649 u126 126)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z7112,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2632 113),(R (R Z4504 u56 56) u120 120),Z5999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6058 u70 70) u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1366,Z7155,Z1366,Z1366⟩,(R (R Z2855 u117 117) u120 120),(R Z4720 u126 126)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z6352 u88 88),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1631,(R Z7587 u94 94),Z1631,Z1631⟩,(R u63 Z3242 63),(R Z4903 u126 126)⟩,⟨⟨Z671,Z6604,Z671,Z671⟩,Z2039,Z3547,Z5183⟩,⟨⟨Z951,(R Z6898 u70 70),Z951,Z951⟩,(R u42 Z2355 42),Z3880,(R (R Z5750 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6090 u70 70),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1408 26),Z7356,(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u42 (R u26 Z2981 26) 42),Z4755⟩,⟨⟨Z486,Z6410,Z486,Z486⟩,⟨Z1765,Z7686,Z1765,Z1765⟩,Z3264,(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R u15 Z734 15),Z6669,(R u15 Z734 15),(R u15 Z734 15)⟩,Z2128,Z3635,(R (R Z5289 u56 56) u120 120)⟩,⟨⟨Z990,(R Z6995 u70 70),Z990,Z990⟩,(R u127 (R u79 Z2437 79) 127),Z4116,(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z6140,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1442 u90 90),(R Z7502 u88 88),(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u127 Z3061 127),(R (R Z4810 u56 56) u120 120)⟩,⟨⟨(R u79 Z551 79),(R Z6496 u94 94),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7744,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,Z3352,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u79 Z757 79),Z6744,(R u79 Z757 79),(R u79 Z757 79)⟩,(R (R u42 Z2162 42) u44 44),Z3722,(R (R Z5595 u56 56) u120 120)⟩,⟨⟨(R Z1180 u88 88),(R (R Z7084 u88 88) u94 94),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2537 113),Z4424,(R Z5970 u85 85)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z6272,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1510,(R Z7530 u88 88),Z1510,Z1510⟩,(R u63 Z3128 63),(R Z4858 u126 126)⟩,⟨⟨(R u108 Z610 108),Z6556,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z7807,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,Z3456,Z5122⟩,⟨⟨(R u79 Z789 79),(R Z6832 u94 94),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2300,Z3799,(R (R Z5660 u56 56) u120 120)⟩,⟨⟨(R Z1287 u81 81),(R Z7121 u94 94),(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2645,Z4628,Z6015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6063 u70 70),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1392,Z7162,Z1392,Z1392⟩,(R u113 Z2943 113),Z4733⟩,⟨⟨(R u65 Z434 65),(R Z6363 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z7634 u94 94),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u127 Z3250 127),Z4916⟩,⟨⟨Z691,Z6619,Z691,Z691⟩,(R (R (R Z2056 u36 36) u38 38) u56 56),Z3575,(R Z5189 u126 126)⟩,⟨⟨(R Z965 u81 81),(R (R (R Z6948 u70 70) u88 88) u94 94),(R Z965 u81 81),(R Z965 u81 81)⟩,Z2364,Z3980,Z5826⟩⟩,⟨⟨⟨Z141,(R Z6100 u70 70),Z141,Z141⟩,⟨Z1413,Z7387,Z1413,Z1413⟩,(R (R (R Z3015 u90 90) u106 106) u114 114),Z4762⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z6448,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u100 Z1796 100),(R Z7705 u94 94),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u63 Z3270 63),Z4989⟩,⟨⟨(R u79 Z743 79),Z6700,(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2134 u106 106),Z3644,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u82 Z1010 82),(R Z7021 u70 70),(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z2454,Z4160,(R Z5865 u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6160,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1446 u90 90),(R Z7509 u88 88),(R Z1446 u90 90),(R Z1446 u90 90)⟩,(R Z3092 u44 44),Z4836⟩,⟨⟨Z579,(R Z6522 u94 94),Z579,Z579⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7756,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z3372,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R u15 Z761 15),(R Z6793 u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u108 Z2217 108),Z3756,Z5606⟩,⟨⟨Z1199,(R Z7091 u88 88),Z1199,Z1199⟩,(R u49 Z2549 49),Z4456,(R Z5987 u94 94)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z6292,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1519 26),(R Z7548 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u127 Z3166 127),(R (R Z4880 u56 56) u120 120)⟩,⟨⟨(R u15 Z621 15),Z6566,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1978,Z7831,Z1978,Z1978⟩,Z3463,Z5133⟩,⟨⟨(R u79 Z794 79),Z6844,(R u79 Z794 79),(R u79 Z794 79)⟩,Z2327,Z3859,Z5694⟩,⟨⟨(R u26 Z1294 26),Z7128,(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R (R Z2672 u36 36) u56 56),Z4644,Z6020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16607 ok16607)
