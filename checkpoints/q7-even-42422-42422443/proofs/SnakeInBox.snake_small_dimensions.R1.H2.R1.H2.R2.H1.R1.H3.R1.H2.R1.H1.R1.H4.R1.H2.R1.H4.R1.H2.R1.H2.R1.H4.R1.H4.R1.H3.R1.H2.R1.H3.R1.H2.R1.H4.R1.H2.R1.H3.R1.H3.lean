import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s34094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 8707836070477622345764) (lf 57349)) (node (lf 1351717) (lf 702640710196887568) (lf 1351717) (lf 1351717)) (node (lf 1080987069697327248) (lf 1117004865827602476) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1974511) (lf 972892974609006674) (lf 1974511) (lf 1974511))) (node (node (lf 84122371432583) (lf 878297595049787416) (lf 945863679390810168) (lf 84122371432583)) (node (lf 11745419407) (lf 1080947480969150488) (lf 11745419407) (lf 11745419407)) (node (lf 136904298930391) (lf 8855446073854818779212) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955257345633878072) (lf 972852292208754696) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731940489) (lf 131954482479144) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957843482) (lf 1080949679992406044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892515) (lf 972854491702034444) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 8707745985290935238668) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507029) (lf 1135014320695902262) (lf 119307280507029) (lf 119307280507029)) (node (lf 58829174300683) (lf 927837185984806952) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742763) (lf 1004410480452206634) (lf 7315742763) (lf 7315742763)) (node (lf 3473717) (lf 9002902902068126203924) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3375485) (lf 7748515307749944885286) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 927820693310373904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852466259) (lf 1008901980485484590) (lf 7852466259) (lf 7852466259)) (node (lf 16443662515) (lf 1099005867393450088) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 1080971123154092056) (lf 1099005860212703288) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 9150368770466037219352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126021967331868874) (lf 9298167937122211463254) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8255135803) (lf 6272559594774731063308) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 136350381572140) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 837755296490618908) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 122605479067668) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 6125057704176870785044) (lf 3408145) (lf 3408145))) (node (node (lf 14698127515) (lf 1008918477656555596) (lf 14698127515) (lf 14698127515)) (node (lf 8634004080183119200394) (lf 1008906378532012072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 59930564993069) (lf 1004421476105519154) (lf 59930564993069) (lf 59930564993069)) (node (lf 3195205) (lf 6567788577942053109796) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 123156241842243) (lf 1062942977796014122) (lf 10000343173)) (node (lf 57728185999397) (lf 8265069165716397735952) (lf 57728185999397) (lf 57728185999397)) (node (lf 958485) (lf 1008923970718318644) (lf 958485) (lf 958485)) (node (lf 1135043461982863588) (lf 666607515399782408) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 112710479126669) (lf 918820090991108124) (lf 8560199086184591867974) (lf 112710479126669)) (node (lf 64324987297813) (lf 9150404799263056248856) (lf 64324987297813) (lf 64324987297813)) (node (lf 794653) (lf 74773166489608) (lf 794653) (lf 794653)) (node (lf 16980599021) (lf 7748371178268217606156) (lf 16980599021) (lf 16980599021))) (node (node (lf 85771907383428) (lf 1080959579020197934) (lf 85771907383428) (lf 85771907383428)) (node (lf 56630687948871) (lf 9150503880653881835548) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 1098959680724262932) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 9002758786880050085908) (lf 3490079) (lf 3490079))) (node (node (lf 270359) (lf 1008923977362178134) (lf 270359) (lf 270359)) (node (lf 13758980237) (lf 1008919572671741992) (lf 13758980237) (lf 13758980237)) (node (lf 1135039063399366860) (lf 891820484734795844) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3539279) (lf 9002776810074652622884) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10134560903) (lf 963859940119330832) (lf 1098976173398360114) (lf 10134560903)) (node (lf 1053944578863022218) (lf 7600761203478323494936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798002144061571222) (lf 9150593966940080570422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 747672308692598792) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 107214061027368) (lf 13892706443) (lf 13892706443)) (node (lf 1107986125593821334) (lf 8855419023669752184856) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827023) (lf 1004384090159480844) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 7231925394598193938444) (lf 2056415) (lf 2056415))) (node (node (lf 7896026202252887867526) (lf 138549404860468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15637995657) (lf 9298239962830412316700) (lf 15637995657) (lf 15637995657)) (node (lf 66528037642341) (lf 1062972118612672548) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326251) (lf 9002812830075578630164) (lf 3326251) (lf 3326251))) (node (node (lf 122056126677134) (lf 1135030264486920288) (lf 122056126677134) (lf 122056126677134)) (node (lf 8781650092016033906830) (lf 1008901980485435436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 1004418178912763974) (lf 16040911023) (lf 16040911023)) (node (lf 3162467) (lf 1062939679261130788) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 9003074047650059616292) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 8855139796094808195088) (lf 29140078338053) (lf 29140078338053)) (node (lf 5839151123) (lf 1008919572671741996) (lf 5839151123) (lf 5839151123)) (node (lf 1974505) (lf 1062964968028889170) (lf 1974505) (lf 1974505))) (node (node (lf 684626317392527492) (lf 878301993096364056) (lf 1098986069003108408) (lf 684626317392527492)) (node (lf 131403384938639) (lf 83566373732376) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903762043033) (lf 9298239989218691383372) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 7453367386077380771848) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1204243) (lf 10939170860) (lf 1204243) (lf 1204243)) (node (lf 12550758555) (lf 819740897712635932) (lf 12550758555) (lf 12550758555)) (node (lf 1990851) (lf 1062926485121654796) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 7969903243938975268876) (lf 3350935) (lf 3350935))) (node (node (lf 972861642219094152) (lf 981891933633462330) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99740291233316286277107722) (lf 100059182432296) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040960235) (lf 1004421475568648234) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 9002920916466635718676) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3473789) (lf 8560235097389424853030) (lf 1089541)) (node (lf 819750800901554310) (lf 819734300642934800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 679957) (lf 963870381587218484) (lf 679957) (lf 679957)) (node (lf 16846315699) (lf 6051162634893771505672) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 89620666974236) (lf 8707773037675025088580) (lf 13624500363)) (node (lf 1089971177395601554) (lf 918817891967991832) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 9298239996915272777818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 7453151215494289850380) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004497941) (lf 819750800632234030) (lf 29139004497941) (lf 29139004497941)) (node (lf 614467) (lf 1008892084880834588) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1004411578487455764) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 7231862348601457147924) (lf 3522833) (lf 3522833))) (node (node (lf 14698111115) (lf 1117004868713644108) (lf 14698111115) (lf 14698111115)) (node (lf 5167996997) (lf 918836583665713192) (lf 5167996997) (lf 5167996997)) (node (lf 68726792233005) (lf 107756703440952) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162439) (lf 7748380198661611896868) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 89619861667856) (lf 8707755008982864412714) (lf 11074117765)) (node (lf 10920940896786378440740) (lf 8265123208911926280208) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 65426915254343) (lf 1135026961187029044) (lf 65426915254343) (lf 65426915254343)) (node (lf 138554908754148) (lf 8707529810309797806088) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 918813498284261508) (lf 963877533110681628) (lf 8707908148962381332554) (lf 918813498284261508)) (node (lf 31339772796967) (lf 7896125281440327368728) (lf 31339772796967) (lf 31339772796967)) (node (lf 1024077) (lf 1004411577682149384) (lf 1024077) (lf 1024077)) (node (lf 1056887) (lf 9002749775282748817420) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 100066497314868) (lf 5838675991) (lf 5838675991)) (node (lf 12027736550504384708614) (lf 8855364982673246896156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 90166329278500) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 7748398204264028389396) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 1117010368419266646) (lf 221199) (lf 221199)) (node (lf 13758931085) (lf 1117010363385823272) (lf 13758931085) (lf 13758931085)) (node (lf 7584211023) (lf 945863680263340100) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 7453286336677250744356) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 1008913528579162128) (lf 9002893911361545863218) (lf 11208417415)) (node (lf 59926403915789) (lf 9150287705672744402968) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510288983) (lf 8265069188806141919290) (lf 6510288983) (lf 6510288983)) (node (lf 9150697582724241866934) (lf 8560036922513145774088) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 102265520603176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772715033) (lf 9298167903037351002136) (lf 31339772715033) (lf 31339772715033)) (node (lf 843877) (lf 1004396184787566604) (lf 843877) (lf 843877)) (node (lf 137455464202462) (lf 8707664920497642422284) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 31337759285257) (lf 918841538581725238) (lf 31337759285257) (lf 31337759285257)) (node (lf 15638143173) (lf 100059182366760) (lf 15638143173) (lf 15638143173)) (node (lf 13282196226605860044900) (lf 122606687027238) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522861) (lf 945837291111645204) (lf 3522861) (lf 3522861))) (node (node (lf 2214797329) (lf 1135043456478969976) (lf 2214797329) (lf 2214797329)) (node (lf 1843407) (lf 123151745187884) (lf 1843407) (lf 1843407)) (node (lf 62129856946281) (lf 1062958370959122502) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309923) (lf 7969876235535350530084) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 801731996895559718) (lf 1335429)) (node (lf 11074289796) (lf 79168327188496) (lf 11074289796) (lf 11074289796)) (node (lf 133605361344659) (lf 1135026961187029036) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896979) (lf 1044953867785855064) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033271307) (lf 918841536568459288) (lf 1044946171204288568) (lf 5033271307)) (node (lf 16174669969) (lf 963853888912719896) (lf 16174669969) (lf 16174669969)) (node (lf 1117015867454570648) (lf 8265123242996786741326) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905708339416) (lf 8560199052099731406856) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 5570256915) (lf 112163272884268) (lf 5570256915) (lf 5570256915)) (node (lf 1126002723126591642) (lf 963856087935975452) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 1099000914021089292) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 8560235083095773691916) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 129207314784459) (lf 117653515960360) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 1098971775352168490) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 9002956945263654748180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 8707908129171172032550) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1008885487811067920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 729157) (lf 1008908577555300404) (lf 729157) (lf 729157)) (node (lf 66528306159669) (lf 7231754255613330292744) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 42333143965709) (lf 85766403620892) (lf 8707809066472044118084) (lf 42333143965709)) (node (lf 31339638579221) (lf 1008889885857579032) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510305309) (lf 9298276037806919712880) (lf 6510305309) (lf 6510305309)) (node (lf 16846250171) (lf 8707529812508821061644) (lf 16846250171) (lf 16846250171))) (node (node (lf 3557007381) (lf 927837191689322542) (lf 3557007381) (lf 3557007381)) (node (lf 1663171) (lf 7527091322972686172188) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1004418175557320724) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 8560027921910960783380) (lf 3424537) (lf 3424537))) (node (node (lf 1946329101) (lf 963883583041880142) (lf 1946329101) (lf 1946329101)) (node (lf 5167996941) (lf 1135009369000722472) (lf 5167996941) (lf 5167996941)) (node (lf 139104127639757) (lf 122608834625592) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342663) (lf 9002758795676143108132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 878297594512916496) (lf 8707908131370195288106) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 9298167898639304491024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804250415315) (lf 1135039055815114804) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 6567779555349635563528) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 1008913529384468508) (lf 9002984000946279481426) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 9298077831044803428376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 1004418174752014344) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 8707610877302113878028) (lf 1007727) (lf 1007727))) (node (node (lf 10268893319) (lf 112163272884276) (lf 10268893319) (lf 10268893319)) (node (lf 8486466157489704943750) (lf 8265123215508996046876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 909817291058266148) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 9002776801278559600660) (lf 3162407) (lf 3162407))) (node (node (lf 778255) (lf 1080983770423492698) (lf 778255) (lf 778255)) (node (lf 1695823) (lf 1135026961187029032) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1044942872669577284) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 8707664933691781955620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 1134996725959720976) (lf 9002956961756329164850) (lf 13745036271623)) (node (lf 25841409253391) (lf 83566373699608) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287348761) (lf 7896134317226884448332) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077753) (lf 8560054936911655288840) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035172900632860393480) (lf 113260637044776) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279119913) (lf 85764860084252) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 882782499154460684) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 909804095509299212) (lf 8658034801) (lf 8658034801))) (node (node (lf 48932092846089) (lf 981884785264377910) (lf 48932092846089) (lf 48932092846089)) (node (lf 1777801) (lf 117653515894824) (lf 1777801) (lf 1777801)) (node (lf 16712016103) (lf 1004413778718703654) (lf 16712016103) (lf 16712016103)) (node (lf 3457327) (lf 1098959680723943444) (lf 3457327) (lf 3457327))) (node (node (lf 303139) (lf 684626311150501904) (lf 303139) (lf 303139)) (node (lf 16174932113) (lf 1008906378532012076) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723052) (lf 945866978798223434) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3228009) (lf 8707755005684329529380) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 972868784883171366) (lf 1335431)) (node (lf 1368103) (lf 1116971880478474256) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 1117024657037197356) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 1098997064119607384) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 981891931351760920) (lf 1044953867785797688) (lf 9597722763)) (node (lf 63225610018867) (lf 1116976278525018136) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003407855819) (lf 9298167932724164952142) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 8707836055084459556872) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 123156241842220) (lf 12013707411) (lf 12013707411)) (node (lf 2072733) (lf 1116978477548273692) (lf 2072733) (lf 2072733)) (node (lf 7047258149) (lf 765693306889125908) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 9002983962463372509196) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957988797898440714) (lf 963882481382768716) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 120410416439435) (lf 138546787024936) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 891810589130145842) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 8707908119275567382548) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 909820588183715882) (lf 2483200005)) (node (lf 31338833174537) (lf 8265060158517142978576) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973254165) (lf 1117004865827602484) (lf 5973254165) (lf 5973254165)) (node (lf 8121131061) (lf 8707493781512778776584) (lf 8121131061) (lf 8121131061))) (node (node (lf 81000834017453136196747268) (lf 107212853116956) (lf 9002983993249698086980) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 7896026202248525037592) (lf 64324987412501) (lf 64324987412501)) (node (lf 6107537437) (lf 666607518017028104) (lf 6107537437) (lf 6107537437)) (node (lf 8389566573) (lf 738667308461096972) (lf 8389566573) (lf 8389566573))) (node (node (lf 702645114753925252) (lf 981880387217866798) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11953940561512599404548) (lf 7896125283639350624284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 1044957719029415956) (lf 15369543845) (lf 15369543845)) (node (lf 3391773) (lf 747678905762365460) (lf 3391773) (lf 3391773))) (node (node (lf 10537361549) (lf 1080977171206242382) (lf 10537361549) (lf 10537361549)) (node (lf 59928551661581) (lf 1008918473160097832) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 127550328922168) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342667) (lf 7305676355290286866468) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764803079) (lf 837759150552727568) (lf 891810587452309554) (lf 4764803079)) (node (lf 129204361715851) (lf 702645107706527768) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804116164759) (lf 8855355989767643299894) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130791) (lf 8560027915313891016712) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956875) (lf 1134996726765027356) (lf 9003056061838852423768) (lf 9731956875)) (node (lf 100617260679318) (lf 8265105198911463276568) (lf 100617260679318) (lf 100617260679318)) (node (lf 778319) (lf 1062924286098661384) (lf 778319) (lf 778319)) (node (lf 909375) (lf 7969759128750899150860) (lf 909375) (lf 909375))) (node (node (lf 14429642899) (lf 123156241842228) (lf 14429642899) (lf 14429642899)) (node (lf 1908935) (lf 8855446047466539712540) (lf 1908935) (lf 1908935)) (node (lf 1908841) (lf 972867685841567780) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 7748434233061047418900) (lf 3326247) (lf 3326247))) (node (node (lf 1826971) (lf 1080987068958376032) (lf 1826971) (lf 1826971)) (node (lf 16040714443) (lf 1117024657037197352) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 1098986069003329604) (lf 16175194287) (lf 16175194287)) (node (lf 3473761) (lf 909817289648832548) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740061023700435124228) (lf 107212584583192) (lf 9003056040948131495986) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 927825091356852248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120901657) (lf 8265105227498765598796) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950943288) (lf 9002812823478508863496) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971768328) (lf 119859854393384) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1531963) (lf 927827290380107804) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 909804096918732812) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 1098955282677432332) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252196339615170568) (lf 1080963977066709046) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1663051) (lf 136347495268392) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 1098969576328912934) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277107) (lf 8560172037099036901396) (lf 3277107) (lf 3277107))) (node (node (lf 1351843) (lf 9150269686876188377104) (lf 1351843) (lf 1351843)) (node (lf 16174915729) (lf 963882476215304236) (lf 16174915729) (lf 16174915729)) (node (lf 16175194349) (lf 1044946171204460618) (lf 16175194349) (lf 16175194349)) (node (lf 3244397) (lf 7969939285930133831716) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 9002983975657512042532) (lf 90117)) (node (lf 29140078370853) (lf 7526974222785304559632) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728595) (lf 1135019264605519916) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 1004421478253002834) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268778631) (lf 89620398637080) (lf 972885277557686328) (lf 10268778631)) (node (lf 16040452263) (lf 1116976278524985368) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509721) (lf 9150593979034708475980) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775554793) (lf 1044909887320424456) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731940489) (lf 138549404860456) (lf 9731940489) (lf 9731940489)) (node (lf 12550824107) (lf 1116978477548240924) (lf 12550824107) (lf 12550824107)) (node (lf 1990891) (lf 1004421473555382284) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 9002893890470824935436) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507017) (lf 918836589504331834) (lf 119307280507017) (lf 119307280507017)) (node (lf 99740291233317385855918146) (lf 1008901980485435432) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449960491) (lf 1004411579963850794) (lf 7449960491) (lf 7449960491)) (node (lf 3506485) (lf 7748542319452104507412) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3391869) (lf 7969876236634862157862) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1008885487811002384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973368853) (lf 8265060175009817395246) (lf 5973368853) (lf 5973368853)) (node (lf 16577880275) (lf 1099008059235991647) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 1116982327987077144) (lf 1099008059235991608) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 9297942723055982067736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999919527894007962) (lf 8855446081551400173658) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599027) (lf 6567707499954620760076) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 136352529055788) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 918820090991247388) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 882786897200971796) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 6272631656766815633428) (lf 3440913) (lf 3440913))) (node (node (lf 12550627475) (lf 1008918479804039244) (lf 12550627475) (lf 12550627475)) (node (lf 8634058123378647646346) (lf 1080963973643681832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 1062972119552196658) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227973) (lf 747687701855387684) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 878285499884830736) (lf 1098971775351849002) (lf 11074084997)) (node (lf 57727112224777) (lf 8265105194513416765456) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852302357) (lf 1080981565829988404) (lf 7852302357) (lf 7852302357)) (node (lf 1135043461982863588) (lf 7231790284410349322248) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 112710479093893) (lf 918823944650850332) (lf 8560262138778398425162) (lf 112710479093893)) (node (lf 11363716797751741530132) (lf 9297978751853001097240) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389402701) (lf 882780300131205128) (lf 8389402701) (lf 8389402701)) (node (lf 16980549869) (lf 7969732107153134878732) (lf 16980549869) (lf 16980549869))) (node (node (lf 85772108734596) (lf 1080971124630487086) (lf 85772108734596) (lf 85772108734596)) (node (lf 12027736550504854511682) (lf 9298077833243826683932) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986798663) (lf 1099000914557960212) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 6567806583544469602324) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 1080981569252753494) (lf 270351) (lf 270351)) (node (lf 112713566560397) (lf 1117005965339246632) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1004411581708681284) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 801730897383931940) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208302727) (lf 963877532305375248) (lf 7453367409167124955186) (lf 11208302727)) (node (lf 24741897609229) (lf 8043483061248158040088) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061472918) (lf 9150666024534118629430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 7231871349203642138632) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 10939170856) (lf 11745222791) (lf 11745222791)) (node (lf 31339772813353) (lf 9298140881439586730008) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843297) (lf 738667311078342668) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 7453286323483111211020) (lf 2023663) (lf 2023663))) (node (node (lf 1253401) (lf 138551552344116) (lf 1253401) (lf 1253401)) (node (lf 1777861) (lf 9298275991627431346204) (lf 1777861) (lf 1777861)) (node (lf 62129454227497) (lf 1098968476817285156) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375405) (lf 882786895388934164) (lf 3375405) (lf 3375405))) (node (node (lf 2214830105) (lf 1117024659922944112) (lf 2214830105) (lf 2214830105)) (node (lf 1695949) (lf 100059182432300) (lf 1695949) (lf 1695949)) (node (lf 16040714415) (lf 972886377539240006) (lf 16040714415) (lf 16040714415)) (node (lf 3195235) (lf 1098968476816965668) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 765703199876530214) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 9150287701274697891856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 63228026216531) (lf 1008923970718318636) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 1062972121699680338) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 837759151089598488) (lf 972886377069330488) (lf 1138699)) (node (lf 1071952929991475342) (lf 819738698689380376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16711950553) (lf 9298276018015710412876) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521933528) (lf 7748515291257270468616) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1812111379) (lf 100066497314860) (lf 1812111379) (lf 1812111379)) (node (lf 16845856939) (lf 837755296490553372) (lf 16845856939) (lf 16845856939)) (node (lf 1990819) (lf 1062926485121916940) (lf 1990819) (lf 1990819)) (node (lf 3416479) (lf 8560199054298754662412) (lf 3416479) (lf 3416479))) (node (node (lf 118757524684948) (lf 1008908582051905594) (lf 118757524684948) (lf 118757524684948)) (node (lf 99740291233317385788735498) (lf 102258474123304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 1044928579018416170) (lf 16846266603) (lf 16846266603)) (node (lf 3473719) (lf 7969939277134040809492) (lf 3473719) (lf 3473719)))) (node (node (node (lf 872488965) (lf 3506557) (lf 9002956955159259398182) (lf 872488965)) (node (lf 1035927981531652258) (lf 918813493921480720) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7852417093) (lf 1008906378532012084) (lf 7852417093) (lf 7852417093)) (node (lf 16309182643) (lf 6124949611188743929864) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 107212853018652) (lf 9002920942854914785348) (lf 7453250302387237781643)) (node (lf 1089973376418857106) (lf 927825091356950552) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 794715) (lf 9150666047623862812768) (lf 794715) (lf 794715)) (node (lf 16846315739) (lf 7748299120674179547148) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946361877) (lf 878301994572759086) (lf 1946361877) (lf 1946361877)) (node (lf 680003) (lf 1080949679992504348) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 909808494965243924) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 7305649324896429572116) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 1117004870861127756) (lf 14698373275) (lf 14698373275)) (node (lf 59928551710789) (lf 963872580610506792) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 107758515421240) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3211591) (lf 7969741127546529169444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 89619861700624) (lf 8707809052178392956970) (lf 13221601413)) (node (lf 1400875) (lf 9298140877041540218896) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 1080987063388209204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138555110105316) (lf 9002677715489687502856) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 918820095555379338) (lf 981874339434151964) (lf 9003056054142271029322) (lf 918820095555379338)) (node (lf 65424767508519) (lf 8265060162915189489688) (lf 65424767508519) (lf 65424767508519)) (node (lf 630813) (lf 909801897895477256) (lf 630813) (lf 630813)) (node (lf 1056879) (lf 6272640659568023879692) (lf 1056879) (lf 1056879))) (node (node (lf 5838659603) (lf 107214597963828) (lf 5838659603) (lf 5838659603)) (node (lf 14430101703) (lf 9150512887853136592924) (lf 14430101703) (lf 14430101703)) (node (lf 15638257863) (lf 882795693293994020) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 7969759133148945661972) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 1008926174237950042) (lf 188431) (lf 188431)) (node (lf 15906480269) (lf 1135024762163740712) (lf 15906480269) (lf 15906480269)) (node (lf 7584210991) (lf 1004418178778546244) (lf 7584210991) (lf 7584210991)) (node (lf 3490135) (lf 7748434241857140441124) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355901063) (lf 1080953530431176720) (lf 9002902918560800620594) (lf 13355901063)) (node (lf 1351104630041640972) (lf 9297861658262689251352) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8120901719) (lf 8855446063959214129210) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 8707610875103090622472) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 107214866432040) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 9150666008041444212760) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 1004400582834143244) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 9002812825677532119052) (lf 8658067577) (lf 8658067577))) (node (node (lf 48929945329673) (lf 927841589735833654) (lf 48929945329673) (lf 48929945329673)) (node (lf 14564237449) (lf 102258474057768) (lf 14564237449) (lf 14564237449)) (node (lf 13282160193960349040680) (lf 882796792805621798) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359023) (lf 972858889278521364) (lf 3359023) (lf 3359023))) (node (node (lf 6509830169) (lf 1135043458626453624) (lf 6509830169) (lf 6509830169)) (node (lf 1974479) (lf 131948911951916) (lf 1974479) (lf 1974479)) (node (lf 70926084186217) (lf 1062972120894373958) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342691) (lf 8560172045895129923620) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 8560090982201348735014) (lf 1597573)) (node (lf 15302172834) (lf 819734300642836496) (lf 15302172834) (lf 15302172834)) (node (lf 1089990970954113218) (lf 1080987063388209196) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896947) (lf 1044957723592818776) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885902347) (lf 927848735823216664) (lf 1062960569982206008) (lf 2885902347)) (node (lf 1974417) (lf 981868287690637336) (lf 1974417) (lf 1974417)) (node (lf 1794139) (lf 8855419053356566134862) (lf 1794139) (lf 1794139)) (node (lf 136905574121688) (lf 8707773004689676255240) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 5570453523) (lf 113262784528428) (lf 5570453523) (lf 5570453523)) (node (lf 1532061) (lf 981870486713892892) (lf 1532061) (lf 1532061)) (node (lf 7315726437) (lf 738671709124853780) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 9002956940865608237068) (lf 3293449) (lf 3293449))) (node (node (lf 3959660571) (lf 1135014320964337722) (lf 3959660571) (lf 3959660571)) (node (lf 120410282221707) (lf 119852807651368) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 1099000916034355242) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 8560262109091584475156) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 8560090984400371990570) (lf 1409392645)) (node (lf 31338833174565) (lf 1080943082922737680) (lf 31338833174565) (lf 31338833174565)) (node (lf 958553) (lf 927853678659469364) (lf 958553) (lf 958553)) (node (lf 68727329415221) (lf 7453115184498247565320) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42334217707533) (lf 107212853051420) (lf 9002956971651933814852) (lf 42334217707533)) (node (lf 64325255864371) (lf 1080947480969248792) (lf 64325255864371) (lf 64325255864371)) (node (lf 745549) (lf 122605479125012) (lf 745549) (lf 745549)) (node (lf 16846119099) (lf 9002677717688710758412) (lf 16846119099) (lf 16846119099))) (node (node (lf 83417800140907063963435012) (lf 927848737299611694) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1728707) (lf 8855256896282189807644) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 972858889748545556) (lf 15906676901) (lf 15906676901)) (node (lf 3473689) (lf 8707601874500905631764) (lf 3473689) (lf 3473689))) (node (node (lf 10477894764999764770828) (lf 981897981551394894) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 59928551710733) (lf 927853678659469352) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091597) (lf 122609640030264) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162443) (lf 6567806592340562624548) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7231862348606289805445) (lf 89619861766160) (lf 9003056036550084984874) (lf 7231862348606289805445)) (node (lf 90068884532266470469812234) (lf 9298239956233342550032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311441748119) (lf 1135043453861691444) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896983) (lf 738665109437841416) (lf 7986896983) (lf 7986896983))) (node (node (lf 3154255887) (lf 1080953531236483100) (lf 9003056058540317540434) (lf 3154255887)) (node (lf 100617327796375) (lf 8265069170114444247064) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 972852292678778888) (lf 794719) (lf 794719)) (node (lf 974959) (lf 765688906225369100) (lf 974959) (lf 974959))) (node (node (lf 12282175639) (lf 113260637044788) (lf 12282175639) (lf 12282175639)) (node (lf 1630405) (lf 8855419025868775440412) (lf 1630405) (lf 1630405)) (node (lf 16577781959) (lf 1004413778584485924) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 801722101290909716) (lf 3211559) (lf 3211559))) (node (node (lf 86441664369572614215221262) (lf 1117012567442522202) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 1080987063388209192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 1044957722250641476) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 9002812838871671652388) (lf 3375457) (lf 3375457)))) (node (node (node (lf 22541129293831) (lf 1135014318145765392) (lf 8707836078174203740210) (lf 22541129293831)) (node (lf 61026049810471) (lf 819738698689347608) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526426882073) (lf 8043708269816829296716) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 8707628889501600137224) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224988445433233416) (lf 113262784528424) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279119897) (lf 85765396955164) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 1004410478438940684) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 972854491232010252) (lf 8658034785) (lf 8658034785))) (node (node (lf 84626873552489231146975240) (lf 981891933365026870) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1908873) (lf 119852807585832) (lf 1908873) (lf 1908873)) (node (lf 136905372803301) (lf 1004418176765280294) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506479) (lf 7453367392674450538516) (lf 3506479) (lf 3506479))) (node (node (lf 319523) (lf 684626311687372816) (lf 319523) (lf 319523)) (node (lf 1843405) (lf 1116992771199516716) (lf 1843405) (lf 1843405)) (node (lf 1657395039200723048) (lf 1004418179181199434) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3309929) (lf 7969903257133114802212) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1044926379994841126) (lf 1597575)) (node (lf 30239724216359) (lf 1134986279256391696) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056095482002) (lf 1135039055815114796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1099000919121363032) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 1008895936929988632) (lf 1062968266563715128) (lf 10403029131)) (node (lf 32439150206995) (lf 1134990677302935576) (lf 32439150206995) (lf 32439150206995)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 8707908112678497615880) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 123158389325868) (lf 14161191059) (lf 14161191059)) (node (lf 16912957596) (lf 1134992876326191132) (lf 16912957596) (lf 16912957596)) (node (lf 7852630117) (lf 1004396185324437524) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 8707908114877520871436) (lf 3293453) (lf 3293453))) (node (node (lf 10537361555) (lf 963882483530252364) (lf 10537361555) (lf 10537361555)) (node (lf 129206509461643) (lf 918834384642424872) (lf 129206509461643) (lf 129206509461643)) (node (lf 9224444023324234301610) (lf 1004411580500721714) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 9003056024455457079316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 10939293740) (lf 945849385739550762) (lf 4630683653)) (node (lf 57728185999399) (lf 9150503874056812068880) (lf 57728185999399) (lf 57728185999399)) (node (lf 7852466197) (lf 1135019264605519924) (lf 7852466197) (lf 7852466197)) (node (lf 8389566517) (lf 6051198663690790535176) (lf 8389566517) (lf 8389566517))) (node (node (lf 112709673787531) (lf 819744752848519196) (lf 8707908145663846449220) (lf 112709673787531)) (node (lf 31339638464533) (lf 8043600154838469885976) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389353501) (lf 1004384089891045384) (lf 8389353501) (lf 8389353501)) (node (lf 14020102025499227619436) (lf 7231862344203410636812) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 702645114753925252) (lf 981891932828155950) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 13758931077) (lf 8043699236229295472668) (lf 13758931077) (lf 13758931077)) (node (lf 9003074085041038983332) (lf 1062930883168428052) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490077) (lf 7231871355800711905300) (lf 3490077) (lf 3490077))) (node (node (lf 10537312397) (lf 1135020366734786638) (lf 10537312397) (lf 10537312397)) (node (lf 7315496973) (lf 1080976068271767592) (lf 7315496973) (lf 7315496973)) (node (lf 1080994218402152652) (lf 129757338239032) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359055) (lf 7748398213060121411620) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764852231) (lf 918823943845543952) (lf 972875381952938034) (lf 4764852231)) (node (lf 837765199679471754) (lf 702645108243398680) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804116066455) (lf 9150503894947532996662) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 8707601867903835865096) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 1135014318951071772) (lf 9003074076237361938520) (lf 11745239183)) (node (lf 135252212596902) (lf 8855401009271242670104) (lf 135252212596902) (lf 135252212596902)) (node (lf 1843423) (lf 1062972116733624328) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 8560054939110678544396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 123158389325876) (lf 12282159239) (lf 12282159239)) (node (lf 1630345) (lf 9150593952646429409308) (lf 1630345) (lf 1630345)) (node (lf 66528037642343) (lf 1004421475165995044) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424553) (lf 7969795161945964691476) (lf 3424553) (lf 3424553))) (node (node (lf 1237135) (lf 1117015863829921888) (lf 1237135) (lf 1237135)) (node (lf 13893197967) (lf 1135039055815114792) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 1099000917779185732) (lf 16040943823) (lf 16040943823)) (node (lf 3490145) (lf 945846087204667428) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740061028098481635332) (lf 89620398571544) (lf 9003074055346641010738) (lf 9740061028098481635332)) (node (lf 11745452199) (lf 963853888912687128) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769369) (lf 8265123241897275113548) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 882780298319167496) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956877) (lf 123156241842216) (lf 9731956877) (lf 9731956877)) (node (lf 11584834533905444192282) (lf 963856087935942684) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925351) (lf 1004413776973873164) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210760) (lf 1080971125167358006) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 50033081294923) (lf 138546786959400) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 1099000915765919782) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 8707745989688981749780) (lf 3375413) (lf 3375413))) (node (node (lf 1368227) (lf 9297843639466133225488) (lf 1368227) (lf 1368227)) (node (lf 1974497) (lf 981896874993221676) (lf 1974497) (lf 1974497)) (node (lf 16175194349) (lf 1062960569982378058) (lf 16175194349) (lf 16175194349)) (node (lf 3309933) (lf 8707809048879858073636) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 90119) (lf 3441009) (lf 8707908128071660404772) (lf 90119)) (node (lf 29139809902597) (lf 7600761199080276983824) (lf 29139809902597) (lf 29139809902597)) (node (lf 6107619411) (lf 963883575726948396) (lf 6107619411) (lf 6107619411)) (node (lf 16175177961) (lf 1044950569250971730) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268778629) (lf 107212584681496) (lf 1044942872669356088) (lf 10268778629)) (node (lf 96218744414351) (lf 1134990677302902808) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711885015) (lf 9298167931624653324364) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 1062924286098341896) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1187981) (lf 138551552344104) (lf 1187981) (lf 1187981)) (node (lf 12550824091) (lf 1134992876326158364) (lf 12550824091) (lf 12550824091)) (node (lf 1925315) (lf 1044912086343999500) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 8560181039900245147660) (lf 3318163) (lf 3318163))) (node (node (lf 119307280490633) (lf 918841538850160698) (lf 119307280490633) (lf 119307280490633)) (node (lf 99739700883462732043010058) (lf 1116988373152940072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255266859) (lf 1004418177033715754) (lf 8255266859) (lf 8255266859)) (node (lf 3522869) (lf 8560199058696801173524) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3416479) (lf 8560172046994641551398) (lf 1597587)) (node (lf 100617059360903) (lf 1116971880478507024) (lf 100617059360903) (lf 100617059360903)) (node (lf 680005) (lf 9150503890549486485550) (lf 680005) (lf 680005)) (node (lf 16577880243) (lf 1099008066416705644) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 1116999920173121560) (lf 7969903274725300846660) (lf 11476885643)) (node (lf 837769598262853778) (lf 819738698689445912) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1126021967331868826) (lf 9150593986731289870426) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980599019) (lf 666609714423037964) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 138549404860460) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 927827290380206108) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1004410478975811604) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 6567779561946705330196) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 1080976071694614604) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478159274122) (lf 1116992771199516712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 1098976173398417458) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 7231871364596804927524) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 734172510832263184) (lf 8560172049193664806954) (lf 13221568645)) (node (lf 57728185999369) (lf 8855401004873196158992) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761367) (lf 1135024762163740724) (lf 1761367) (lf 1761367)) (node (lf 138555110105330) (lf 7748299118475156291592) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 702640716170477700) (lf 918841536836894748) (lf 8707836091368343273546) (lf 702640716170477700)) (node (lf 11363716797751741415444) (lf 7527109335172172431384) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6510190621) (lf 1004410478170505224) (lf 6510190621) (lf 6510190621)) (node (lf 139105000128748) (lf 8560027917512914272268) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 1237015) (lf 1237015)) (node (lf 12027664488512300269574) (lf 7896134290838605381660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 1004393987374891044) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 765693304271880212) (lf 3178789) (lf 3178789))) (node (node (lf 778273) (lf 1080981571400237142) (lf 778273) (lf 778273)) (node (lf 130305886871693) (lf 1135020364117164072) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211051) (lf 909834883244310596) (lf 7584211051) (lf 7584211051)) (node (lf 3227987) (lf 7231925407792333471780) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208351879) (lf 981891930814890000) (lf 7969876243231931924530) (lf 11208351879)) (node (lf 59926403964965) (lf 8264843990133075312664) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798001593970114710) (lf 9298276005921082507318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 7748380183268449107976) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 13086654504) (lf 13892706439) (lf 13892706439)) (node (lf 31339772813337) (lf 8855446045267516456984) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450662432) (lf 1004392886252634124) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023647) (lf 7748434228663000907788) (lf 2023647) (lf 2023647))) (node (node (lf 48929945346069) (lf 837769597188259894) (lf 48929945346069) (lf 48929945346069)) (node (lf 1908933) (lf 95660598984744) (lf 1908933) (lf 1908933)) (node (lf 66527500738601) (lf 1099000915631702052) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391789) (lf 891794094777892884) (lf 3391789) (lf 3391789))) (node (node (lf 2214830097) (lf 1117024662070427760) (lf 2214830097) (lf 2214830097)) (node (lf 16174932173) (lf 112155286732844) (lf 16174932173) (lf 16174932173)) (node (lf 8855513644349823500462) (lf 1004421477447696454) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3228003) (lf 7453367401470543560740) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 8560054953404329705510) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 9297861653864642740240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 63228026183699) (lf 1117010363385823276) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 1098993765584724050) (lf 7852679251) (lf 7852679251))) (node (node (lf 1812045835) (lf 878304192119652376) (lf 1098987168514752568) (lf 1812045835)) (node (lf 1433745) (lf 918817891967926296) (lf 1433745) (lf 1433745)) (node (lf 15101272217) (lf 8043744299713359953998) (lf 15101272217) (lf 15101272217)) (node (lf 136905708437736) (lf 8707745983091911983112) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3422724115) (lf 102265520603180) (lf 3422724115) (lf 3422724115)) (node (lf 16845856923) (lf 918820090991181852) (lf 16845856923) (lf 16845856923)) (node (lf 1597603) (lf 1062972117002059788) (lf 1597603) (lf 1597603)) (node (lf 3178761) (lf 8707773006888699510796) (lf 3178761) (lf 3178761))) (node (node (lf 118757524684936) (lf 1008913531397734458) (lf 118757524684936) (lf 118757524684936)) (node (lf 120410416455883) (lf 112155286732840) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726091) (lf 1062942977796333610) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 8560235087493820203028) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 8560262118987189125158) (lf 1409359877)) (node (lf 1035923583015338118) (lf 927820693310439440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5570600981) (lf 1080963973643681844) (lf 5570600981) (lf 5570600981)) (node (lf 2007157) (lf 6272523563778688778248) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 85764860043292) (lf 7969939303522319876164) (lf 1155085)) (node (lf 8929061901273685835922) (lf 963853888912785432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510305357) (lf 9298240000213807661152) (lf 6510305357) (lf 6510305357)) (node (lf 16846315707) (lf 7969660049559096819724) (lf 16846315707) (lf 16846315707))) (node (node (lf 29138736029701) (lf 837765199141748782) (lf 29138736029701) (lf 29138736029701)) (node (lf 1614019) (lf 1116978477548339228) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1004413777510744084) (lf 15638241445) (lf 15638241445)) (node (lf 3375385) (lf 7748371182666264117268) (lf 3375385) (lf 3375385))) (node (node (lf 8043618171440365453450) (lf 1135019267223158860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 42336231399437) (lf 1008908577555300392) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 122608700391480) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227975) (lf 8560036937906308562980) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 107212047745040) (lf 8707836073776157229098) (lf 11074183301)) (node (lf 32438747504683) (lf 8855446040869469945872) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038939215052822) (lf 1117015860944044084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 6125057697579801018376) (lf 2023543) (lf 2023543))) (node (node (lf 918820095354028164) (lf 981891931620196380) (lf 9003074068540780544074) (lf 918820095354028164)) (node (lf 93694038668630720082395158) (lf 8855355973274968883224) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1024029) (lf 1004413776705437704) (lf 1024029) (lf 1024029)) (node (lf 1056863) (lf 747674507715854348) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 102265520603188) (lf 5838921751) (lf 5838921751)) (node (lf 15503909063) (lf 9298086840443081441308) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 1004410480049553444) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 8560054943508725055508) (lf 3309861) (lf 3309861))) (node (node (lf 516119) (lf 1008926169741606979) (lf 516119) (lf 516119)) (node (lf 130305886822541) (lf 1008926169741606952) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 972885278027612228) (lf 7449960527) (lf 7449960527)) (node (lf 3178841) (lf 7969795170742057713700) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13356032135) (lf 1080971122617221136) (lf 9002920932959310135346) (lf 13356032135)) (node (lf 1351139264859242508) (lf 83565836828696) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5973401625) (lf 9150593969139103825978) (lf 5973401625) (lf 5973401625)) (node (lf 66528440295481) (lf 765686707202113544) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9346855575561) (lf 112161125400616) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136281) (lf 9298239960631389061144) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 76972189745164) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 882782497342423052) (lf 8658067569) (lf 8658067569))) (node (node (lf 48932092846101) (lf 927848737836482614) (lf 48932092846101) (lf 48932092846101)) (node (lf 15637979273) (lf 112155286667304) (lf 15637979273) (lf 15637979273)) (node (lf 13282196222757368004648) (lf 1004410480183771174) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408175) (lf 1044916484390191124) (lf 3408175) (lf 3408175))) (node (node (lf 6509830161) (lf 5756068777307456864272) (lf 6509830161) (lf 6509830161)) (node (lf 1695889) (lf 138546787024940) (lf 1695889) (lf 1695889)) (node (lf 13577380161132323242088) (lf 1098987168514957382) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178857) (lf 8707745998485074772004) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 9002812839971183280166) (lf 1138823)) (node (lf 125355399856260) (lf 918813493921382416) (lf 125355399856260) (lf 125355399856260)) (node (lf 981902380672499858) (lf 1117015860944044076) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332435) (lf 1062968266563772504) (lf 8255332435) (lf 8255332435))) (node (node (lf 5033385995) (lf 963859940656201752) (lf 972892974139195448) (lf 5033385995)) (node (lf 16107552912) (lf 1008889885857513496) (lf 16107552912) (lf 16107552912)) (node (lf 6107586635) (lf 9298140911126400680014) (lf 6107586635) (lf 6107586635)) (node (lf 2056315) (lf 9002956938666584981512) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 117658683621420) (lf 10134659219) (lf 10134659219)) (node (lf 2072763) (lf 1008892084880769052) (lf 2072763) (lf 2072763)) (node (lf 7852597349) (lf 1004392886789505044) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 8560262104693537964044) (lf 3326217) (lf 3326217))) (node (node (lf 3959644179) (lf 927853684363739212) (lf 3959644179) (lf 3959644179)) (node (lf 129206375243915) (lf 123151745187880) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846250187) (lf 882803389875388466) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 8707836061681529323540) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 9002812842170206535722) (lf 2483134469)) (node (lf 22542605918217) (lf 1134986279256490000) (lf 22542605918217) (lf 22542605918217)) (node (lf 729109) (lf 1008918473160097844) (lf 729109) (lf 729109)) (node (lf 8389599349) (lf 7969624018563054534664) (lf 8389599349) (lf 8389599349))) (node (node (lf 42334217805837) (lf 783715955829489692) (lf 8560262135479863541828) (lf 42334217805837)) (node (lf 29140480991253) (lf 1134990677303001112) (lf 29140480991253) (lf 29140480991253)) (node (lf 1024091) (lf 630578720997998600) (lf 1024091) (lf 1024091)) (node (lf 9298289549712696230074) (lf 6125057699778824273932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86321931657363) (lf 963865988708352046) (lf 86321931657363) (lf 86321931657363)) (node (lf 1613893) (lf 9150404801462079504412) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1004421474092253204) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 9002749779680795328532) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 1008919577168183374) (lf 86322065875085) (lf 86322065875085)) (node (lf 7315497029) (lf 963882476215304232) (lf 7315497029) (lf 7315497029)) (node (lf 139104127590605) (lf 118753631862840) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195211) (lf 765702100364902436) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 819744752043212816) (lf 9003074050948594499626) (lf 1105927)) (node (lf 102816082649227) (lf 9298275985030361579536) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804250415255) (lf 7600977392753112088630) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 7231862342004387381256) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 1116982328255512604) (lf 9003074072938827055186) (lf 5301739535)) (node (lf 135801968418983) (lf 9150512885654113337368) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1004421473286946824) (lf 778331) (lf 778331)) (node (lf 974943) (lf 7231889365801174908940) (lf 974943) (lf 974943))) (node (node (lf 14429659287) (lf 113262784528436) (lf 14429659287) (lf 14429659287)) (node (lf 14564253893) (lf 9150566931048665137180) (lf 14564253893) (lf 14564253893)) (node (lf 16577781927) (lf 945846088077295652) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 7231925398996240449556) (lf 3260711) (lf 3260711))) (node (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339913230) (lf 1117015860944044072) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 1062957271447494724) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 882795691481956388) (lf 3408225) (lf 3408225)))) (node (node (node (lf 22541666230281) (lf 878287699444989976) (lf 9002983983354093436978) (lf 22541666230281)) (node (lf 11142328850567594852390) (lf 837753097467265048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120967257) (lf 8265069198701746569292) (lf 8120967257) (lf 8120967257)) (node (lf 66527500640313) (lf 801715504221143048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224996691971784716) (lf 117658683621416) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279021593) (lf 819740897712603164) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 891789698409218060) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 1044912086343680012) (lf 8657969249) (lf 8657969249))) (node (node (lf 84628054144109948558278664) (lf 1008906383028650038) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 15638143113) (lf 123151745122344) (lf 15638143113) (lf 15638143113)) (node (lf 16712016101) (lf 1004421475300212774) (lf 16712016101) (lf 16712016101)) (node (lf 3522863) (lf 7748515297854340235284) (lf 3522863) (lf 3522863))) (node (node (lf 352291) (lf 7526956208386795044880) (lf 352291) (lf 352291)) (node (lf 1974477) (lf 1135007169977434156) (lf 1974477) (lf 1974477)) (node (lf 1657395039200706664) (lf 972888576562495562) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342697) (lf 8560199067492894195748) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1062940778772758566) (lf 1204363)) (node (lf 56628003282983) (lf 79168327221264) (lf 56628003282983) (lf 56628003282983)) (node (lf 729171) (lf 1135043453861691436) (lf 729171) (lf 729171)) (node (lf 16846332147) (lf 1062977062656868447) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 1008913529116033048) (lf 1098997064119550008) (lf 11476770955)) (node (lf 63225878454323) (lf 783709901536215064) (lf 63225878454323) (lf 63225878454323)) (node (lf 138003407855771) (lf 9298140915524447191126) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255332411) (lf 9003074032256896827400) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 131952334995500) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 7527055294175667142684) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1004400583371014164) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 9003056020057410568204) (lf 3326221) (lf 3326221))) (node (node (lf 10537361547) (lf 981896879892283468) (lf 10537361547) (lf 10537361547)) (node (lf 8634058124478226456770) (lf 927841584031383592) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1941613) (lf 1004418177570586674) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 9003074038853966594068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 119859854393379) (lf 972870983906426922) (lf 4630814725)) (node (lf 57727112241161) (lf 9298077826646756917264) (lf 57727112241161) (lf 57727112241161)) (node (lf 958533) (lf 1008919572671742004) (lf 958533) (lf 958533)) (node (lf 139104933028083) (lf 6124985639985762959368) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112710479093899) (lf 878301993364799516) (lf 9003056050843736145988) (lf 112710479093899)) (node (lf 64325255864357) (lf 8264961083723387158552) (lf 64325255864357) (lf 64325255864357)) (node (lf 794701) (lf 738665112055087112) (lf 794701) (lf 794701)) (node (lf 139105067245805) (lf 7305649320498383061004) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85772108734610) (lf 1008901984982138926) (lf 85772108734610) (lf 85772108734610)) (node (lf 1026932878448541828) (lf 8265060165114212745244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 1062972117538930708) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 7748380189865518874644) (lf 3359007) (lf 3359007))) (node (node (lf 86321998758028) (lf 981902379597906006) (lf 86321998758028) (lf 86321998758028)) (node (lf 13758980293) (lf 1117004865827602472) (lf 13758980293) (lf 13758980293)) (node (lf 1135039063399416012) (lf 134148203995192) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3457359) (lf 7969759141945038684196) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 918841536031588368) (lf 1044932977064607794) (lf 4765048839)) (node (lf 1053944579064422562) (lf 6715317487938654404632) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798002144061571270) (lf 8265069186607118663734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 9002749773083725561864) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 10939105320) (lf 9003074085033454960744) (lf 13892722831)) (node (lf 135252212596886) (lf 9150548914451132366872) (lf 135252212596886) (lf 135252212596886)) (node (lf 1827035) (lf 1098953083654496264) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 9002776796880513089548) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 131952334995508) (lf 14429642887) (lf 14429642887)) (node (lf 15638143175) (lf 9298167905236374257692) (lf 15638143175) (lf 15638143175)) (node (lf 62129454243881) (lf 1044925280483532836) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162411) (lf 8560090972305744085012) (lf 3162411) (lf 3162411))) (node (node (lf 1826967) (lf 1117015865977405536) (lf 1826967) (lf 1826967)) (node (lf 16040714439) (lf 1135043453861691432) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 1004413780866187334) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 972867685371543588) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061028098951421958) (lf 107212584615960) (lf 891820483057057848) (lf 9740061028098951421958)) (node (lf 11745452175) (lf 981868287690604568) (lf 11745452175) (lf 11745452175)) (node (lf 12691900407449987498008) (lf 9150566957436944203852) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 113643491687329514818043960) (lf 891787497708126216) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956873) (lf 123158389325864) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957909034) (lf 981870486713860124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990887) (lf 945832893937762316) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 7969876222341210996748) (lf 3227907) (lf 3227907))) (node (node (lf 84628054252200188107194376) (lf 1116992774085738550) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 58829174317131) (lf 95661001654312) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255283307) (lf 122606955462698) (lf 8255283307) (lf 8255283307)) (node (lf 3391797) (lf 9002893894868871446548) (lf 3391797) (lf 3391797))) (node (node (lf 1400995) (lf 702640709391581200) (lf 1400995) (lf 1400995)) (node (lf 1843345) (lf 1008918473160097836) (lf 1843345) (lf 1843345)) (node (lf 16175194345) (lf 1062972121162809418) (lf 16175194345) (lf 16175194345)) (node (lf 3342701) (lf 9002956954059747770404) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 9003056033251550101540) (lf 155655)) (node (lf 55528894308389) (lf 8264843985735028801552) (lf 55528894308389) (lf 55528894308389)) (node (lf 7718232147) (lf 981897974504865836) (lf 7718232147) (lf 7718232147)) (node (lf 1974509) (lf 1044957723190165586) (lf 1974509) (lf 1974509))) (node (node (lf 10268844169) (lf 819744752580083736) (lf 1062957271447273528) (lf 10268844169)) (node (lf 131403384971407) (lf 783709901133545496) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564384921) (lf 9150666036628746534988) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456473) (lf 1098953083654176776) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187977) (lf 95668450738220) (lf 1187977) (lf 1187977)) (node (lf 16845856947) (lf 85765396987932) (lf 16845856947) (lf 16845856947)) (node (lf 1925283) (lf 1044957718492545036) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 8707754992490189996044) (lf 3326211) (lf 3326211))) (node (node (lf 84122707067016) (lf 927843788759089210) (lf 84122707067016) (lf 84122707067016)) (node (lf 99740291179273090748661770) (lf 1135002771930857512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 972870984376451114) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 8707773011286746021908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 9002893904764476096550) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1134986279256424464) (lf 127005875364007) (lf 127005875364007)) (node (lf 958547) (lf 918834384642424884) (lf 958547) (lf 958547)) (node (lf 16846315731) (lf 5460866824533992112136) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 1135014318682636312) (lf 8560199085085080240196) (lf 13624369291)) (node (lf 1089973376620322978) (lf 837753097467363352) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1126021967331803290) (lf 9298167939321234718810) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980599003) (lf 7231790286609372577804) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 95668450787374) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 981870486713958428) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 891794096455729172) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 738671706507608084) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 1080976073842098252) (lf 12550627467) (lf 12550627467)) (node (lf 1679437) (lf 1135007169977434152) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1098976173398679602) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342661) (lf 7305658340891777351716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 878287698908119056) (lf 8707746001783609655338) (lf 10000375941)) (node (lf 10920724715757726105608) (lf 9298122862643030704144) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48934106587207) (lf 1008926169741606964) (lf 48934106587207) (lf 48934106587207)) (node (lf 136355885498596) (lf 7969660047360073564168) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7526974222789667537028) (lf 927831143905607708) (lf 9002983996548232970314) (lf 7526974222789667537028)) (node (lf 1499191) (lf 7600977376260437671960) (lf 1499191) (lf 1499191)) (node (lf 8389402653) (lf 891787499385962504) (lf 8389402653) (lf 8389402653)) (node (lf 1056891) (lf 8707601870102859120652) (lf 1056891) (lf 1056891))) (node (node (lf 3691192343) (lf 1135002774548742190) (lf 3691192343) (lf 3691192343)) (node (lf 12027736546106338197510) (lf 8265069172313467502620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 1004396186398179364) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 7231889370199221420052) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 1117010366271782998) (lf 221207) (lf 221207)) (node (lf 15906480325) (lf 1008923970718318632) (lf 15906480325) (lf 15906480325)) (node (lf 7584211047) (lf 1004413780731969604) (lf 7584211047) (lf 7584211047)) (node (lf 3359063) (lf 7305712384087305895972) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 1008895936393117712) (lf 8560172053591711318066) (lf 13355835527)) (node (lf 59926403964941) (lf 8855139800492854706200) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777753) (lf 9150503897146556252218) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7969741112153366380552) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 107214597963816) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136309) (lf 9150593950447406153752) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101313240) (lf 1004393985764278284) (lf 15101313240) (lf 15101313240)) (node (lf 1958111) (lf 8560090967907697573900) (lf 1958111) (lf 1958111))) (node (node (lf 31337759301641) (lf 918834390481076278) (lf 31337759301641) (lf 31337759301641)) (node (lf 1613961) (lf 3490021416) (lf 1613961) (lf 1613961)) (node (lf 66528037642281) (lf 1004400584578973734) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 909808493555810324) (lf 3457325) (lf 3457325))) (node (node (lf 6509830173) (lf 1135039058432458864) (lf 6509830173) (lf 6509830173)) (node (lf 13893214353) (lf 113254932578348) (lf 13893214353) (lf 13893214353)) (node (lf 1974385) (lf 1044943972181205062) (lf 1974385) (lf 1974385)) (node (lf 3260771) (lf 7748515306650433257508) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8707628905994274553894) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 79167790317584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 102158438020456222074355730) (lf 1008926169741606956) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 1099000918718709842) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 918823944382414872) (lf 972888576092618808) (lf 2885787659)) (node (lf 1974447) (lf 927825091356885016) (lf 1974447) (lf 1974447)) (node (lf 16711884953) (lf 8265105228598277226574) (lf 16711884953) (lf 16711884953)) (node (lf 136905708437720) (lf 9002893888271801679880) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5570207763) (lf 112161125400620) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 927827290380140572) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 1098955282677751820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 9002920912068589207564) (lf 3211529) (lf 3211529))) (node (node (lf 118757524668552) (lf 1080966176089964602) (lf 118757524668552) (lf 118757524668552)) (node (lf 129206509478091) (lf 113254932578344) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726059) (lf 1062972119015325738) (lf 15906726059) (lf 15906726059)) (node (lf 3326265) (lf 8707809040083765051412) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 8707836071577133973542) (lf 2483101701)) (node (lf 1035927981061849222) (lf 963849490866274320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852417045) (lf 1135007169977434164) (lf 7852417045) (lf 7852417045)) (node (lf 68727597867123) (lf 630578718380752904) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 24740957921293) (lf 89620667007004) (lf 8560235113882099269700) (lf 24740957921293)) (node (lf 31339638579237) (lf 981868287690702872) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389402715) (lf 9298276029010826690656) (lf 8389402715) (lf 8389402715)) (node (lf 16846250203) (lf 8559955859918876213260) (lf 16846250203) (lf 16846250203))) (node (node (lf 3556974613) (lf 918841538044854318) (lf 3556974613) (lf 3556974613)) (node (lf 1630403) (lf 1134992876326256668) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 945837291984273428) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 7969732111551181389844) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 1135019269370642508) (lf 1286173) (lf 1286173)) (node (lf 7315497035) (lf 1116994970222805032) (lf 7315497035) (lf 7315497035)) (node (lf 110016824868412175078228012) (lf 108858027065400) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3293511) (lf 8707610890496253411364) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 783715955024183312) (lf 9002983978956046925866) (lf 13221666949)) (node (lf 58827831894059) (lf 9150593946049359642640) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441748167) (lf 1135030259721961524) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095555379332) (lf 1008895937198424092) (lf 8707836095766389784658) (lf 918820095555379332)) (node (lf 93696104730989123407855638) (lf 9150503878454858579992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389238813) (lf 945830694914506760) (lf 8389238813) (lf 8389238813)) (node (lf 1007735) (lf 8560036924712169029644) (lf 1007735) (lf 1007735))) (node (node (lf 10268893331) (lf 112161125400628) (lf 10268893331) (lf 10268893331)) (node (lf 14430036103) (lf 8265105201110486532124) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 1004411579561197604) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 8707628896098669903892) (lf 3326245) (lf 3326245))) (node (node (lf 778263) (lf 1008926176385433690) (lf 778263) (lf 778263)) (node (lf 1062962225558880396) (lf 1080983764853276712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449960495) (lf 1004421477313478724) (lf 7449960495) (lf 7449960495)) (node (lf 3342681) (lf 8560090981101837107236) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122313) (lf 1116982327450206224) (lf 7969939293626715226162) (lf 1122313)) (node (lf 1433647) (lf 783709901133512728) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 9298167921729048674362) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 7969759126551875895304) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 18143082815497) (lf 112163272884264) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638497305) (lf 9298275989428408090648) (lf 31339638497305) (lf 31339638497305)) (node (lf 106994141370981130044981282) (lf 122604942196748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 891789696731381772) (lf 8658067553) (lf 8658067553))) (node (node (lf 31338296188937) (lf 963877534855512118) (lf 31338296188937) (lf 31338296188937)) (node (lf 1908953) (lf 113254932512808) (lf 1908953) (lf 1908953)) (node (lf 136905372803303) (lf 1004411579695415334) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440943) (lf 1062930883168108564) (lf 3440943) (lf 3440943))) (node (node (lf 1335331) (lf 684626310882066448) (lf 1335331) (lf 1335331)) (node (lf 16175079631) (lf 918834384642424876) (lf 16175079631) (lf 16175079631)) (node (lf 1657386792662171752) (lf 1099000917913403462) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3211625) (lf 9002893903664964468772) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 882796790993584166) (lf 1204359)) (node (lf 125355399856260) (lf 1008885487810969616) (lf 125355399856260) (lf 125355399856260)) (node (lf 1089988771729391762) (lf 1135030259721961516) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332403) (lf 1062972122102333528) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 963877532842246168) (lf 1098993765584617528) (lf 5033517067)) (node (lf 32439284441139) (lf 1080947480969183256) (lf 32439284441139) (lf 32439284441139)) (node (lf 8255135771) (lf 9150593980134220103758) (lf 8255135771) (lf 8255135771)) (node (lf 8389615731) (lf 8560262102494514708488) (lf 8389615731) (lf 8389615731))) (node (node (lf 10403094675) (lf 119859854393388) (lf 10403094675) (lf 10403094675)) (node (lf 16980074653) (lf 1080949679992438812) (lf 16980074653) (lf 16980074653)) (node (lf 7047258181) (lf 1004393986301149204) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 8707836057283482812428) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 927853686511222860) (lf 6107389979) (lf 6107389979)) (node (lf 129207314800843) (lf 131948911951912) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 1004410480989077554) (lf 16846250155) (lf 16846250155)) (node (lf 3473723) (lf 9002983966861419020308) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 882798990016839722) (lf 4630618117)) (node (lf 57727112241189) (lf 9150404794865009737744) (lf 57727112241189) (lf 57727112241189)) (node (lf 7852466245) (lf 1080976068271767604) (lf 7852466245) (lf 7852466245)) (node (lf 68727597867061) (lf 8559919828922833928200) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000834017446539126980612) (lf 89620667072540) (lf 8707836088069808390212) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 7527091320773662916632) (lf 64324987412517) (lf 64324987412517)) (node (lf 745501) (lf 1004379691844468744) (lf 745501) (lf 745501)) (node (lf 2072701) (lf 6567779557548658819084) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657349) (lf 963877534318641198) (lf 86321931657349) (lf 86321931657349)) (node (lf 6778626117) (lf 7600977378459460927516) (lf 6778626117) (lf 6778626117)) (node (lf 16443547813) (lf 1044916484390510612) (lf 16443547813) (lf 16443547813)) (node (lf 3244315) (lf 6567788569145960087572) (lf 3244315) (lf 3244315))) (node (node (lf 10537361557) (lf 1008919579315667022) (lf 10537361557) (lf 10537361557)) (node (lf 5167947789) (lf 981896874993221672) (lf 5167947789) (lf 5167947789)) (node (lf 9298240007368016167116) (lf 122610042732600) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3244363) (lf 7231889378995314442276) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 878301992559493136) (lf 882803388063350834) (lf 2617319431)) (node (lf 129205167055019) (lf 702645107438092312) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116164807) (lf 8265060179407863906358) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 7969732104954111623176) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 1116999920441557020) (lf 8707908156658962727000) (lf 5301985295)) (node (lf 135801968320663) (lf 9298086838244058185752) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 1044909887320743944) (lf 778327) (lf 778327)) (node (lf 909407) (lf 7305676342096147333132) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 119859854393396) (lf 12282159251) (lf 12282159251)) (node (lf 1777863) (lf 9298140883638609985564) (lf 1777863) (lf 1777863)) (node (lf 15503777959) (lf 1004418176631062564) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 7305712375291212873748) (lf 3309863) (lf 3309863))) (node (node (lf 1269903) (lf 1080987066810892384) (lf 1269903) (lf 1269903)) (node (lf 13893198023) (lf 1135030259721961512) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 1062972120760156228) (lf 16175194319) (lf 16175194319)) (node (lf 3440993) (lf 891802890870915108) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9739988966106397196292) (lf 89620398538776) (lf 8707908135768241799218) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 918817891967893528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510288921) (lf 9150512914241415659596) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445950943320) (lf 8707664918298619166728) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1224996691971784712) (lf 117660831105064) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11511308765289750265880) (lf 918820090991149084) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876163) (lf 1004411577950584844) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1062926485121597452) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107210772) (lf 1008913531129298998) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1044953874094915720) (lf 131948911886376) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712081641) (lf 1062972118746890278) (lf 16712081641) (lf 16712081641)) (node (lf 3162419) (lf 7969876226739257507860) (lf 3162419) (lf 3162419))) (node (node (lf 417827) (lf 8264825971336519286800) (lf 417827) (lf 417827)) (node (lf 1679505) (lf 927853678659469356) (lf 1679505) (lf 1679505)) (node (lf 132507192107241) (lf 1004421477716131914) (lf 132507192107241) (lf 132507192107241)) (node (lf 3178861) (lf 8707773020082839044132) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1098969576328593446) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 918813493921415184) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5973368901) (lf 918829986595897390) (lf 5973368901) (lf 5973368901)) (node (lf 16443662547) (lf 1099005860212703327) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 1080953530968047640) (lf 1062977062656868408) (lf 13624254603)) (node (lf 92487031319406406334308386) (lf 7527055291976643887128) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003407790235) (lf 9150593984532266614870) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255266875) (lf 6051198665889813790732) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161207443) (lf 131954482479148) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 9297942725255005323292) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 81370236256276) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 9003074034455920082956) (lf 3375377) (lf 3375377))) (node (node (lf 12550643867) (lf 981896882039767116) (lf 12550643867) (lf 12550643867)) (node (lf 8043708269824413548682) (lf 963870381587218472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722712109) (lf 972875382422962226) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178821) (lf 6272640672762163413028) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 123158389325859) (lf 1044928579018096682) (lf 9463472261)) (node (lf 31338833158153) (lf 7896134284241535614992) (lf 31338833158153) (lf 31338833158153)) (node (lf 565269) (lf 1135020364117164084) (lf 565269) (lf 565269)) (node (lf 139104933028069) (lf 6567707497755597504520) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112709673787525) (lf 837759151358033948) (lf 9003074065242245660740) (lf 112709673787525)) (node (lf 64325255864341) (lf 8855256894083166552088) (lf 64325255864341) (lf 64325255864341)) (node (lf 1024097) (lf 1004393985495842824) (lf 1024097) (lf 1024097)) (node (lf 16980599029) (lf 7453223273088327909388) (lf 16980599029) (lf 16980599029))) (node (node (lf 83572884127876) (lf 1008913530592428078) (lf 83572884127876) (lf 83572884127876)) (node (lf 1630279) (lf 8855355975473992138780) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1098959680724000788) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 8560036929110215540756) (lf 3473695) (lf 3473695))) (node (node (lf 270363) (lf 1008923975214694486) (lf 270363) (lf 270363)) (node (lf 15906480331) (lf 1135019264605519912) (lf 15906480331) (lf 15906480331)) (node (lf 1135037413930598604) (lf 134155384815672) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3490127) (lf 8560054952304818077732) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 927831143100301328) (lf 1062947375842525234) (lf 9597689991)) (node (lf 1053937981793255562) (lf 7526974227183351070744) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191327264458147414166) (lf 8265123229802647207990) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 6272640657369000624136) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 95668450738216) (lf 11745222795) (lf 11745222795)) (node (lf 135252212498582) (lf 8265123213309972791320) (lf 135252212498582) (lf 135252212498582)) (node (lf 1827031) (lf 666609717040283660) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 801717703244398604) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 131954482479156) (lf 14429905047) (lf 14429905047)) (node (lf 14564253833) (lf 9150666010240467468316) (lf 14564253833) (lf 14564253833)) (node (lf 66527500754985) (lf 1062939679261450276) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309867) (lf 8707664924895688933396) (lf 3309867) (lf 3309867))) (node (node (lf 1826959) (lf 1135030262339436640) (lf 1826959) (lf 1826959)) (node (lf 13893165199) (lf 918829986595848236) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 945864779774967878) (lf 16040911055) (lf 16040911055)) (node (lf 3539297) (lf 1044925280483213348) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740061028098951421956) (lf 783715955561054232) (lf 909834881834975288) (lf 9740061028098951421956)) (node (lf 16040452267) (lf 1008889885857480728) (lf 16040452267) (lf 16040452267)) (node (lf 15101272279) (lf 9298140910026889052236) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445145505848) (lf 945830694041878536) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1187983) (lf 131952334995496) (lf 1187983) (lf 1187983)) (node (lf 11585104751532957909018) (lf 1008892084880736284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892547) (lf 1004418175020449804) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 8560172032700990390284) (lf 3252619) (lf 3252619))) (node (node (lf 84122774184073) (lf 1135007172595253302) (lf 84122774184073) (lf 84122774184073)) (node (lf 43435877294091) (lf 918829986595848232) (lf 43435877294091) (lf 43435877294091)) (node (lf 7315742795) (lf 882798991828877354) (lf 7315742795) (lf 7315742795)) (node (lf 3424565) (lf 7748524305053594992660) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 702640709660016656) (lf 1466531) (lf 1466531)) (node (lf 1974417) (lf 1080976068271767596) (lf 1974417) (lf 1974417)) (node (lf 16175194345) (lf 1098989367538212938) (lf 16175194345) (lf 16175194345)) (node (lf 3285391) (lf 8560262117887677497380) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p34094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f743ed51538092085a89cc04722c9446e350819705fd207e26e86b30dd11fe6315812505511fbe30d850f0cb2191a3d4c4ef22f616ba3aec51904191d462a2805d06911c3e1b7818c8e0b439437fc0790df71d1c2d5c81f0e1d14ae2d590990a56420c294915c8df30464317c047037605022d5c51109f213d488d909d23023a048a985ab1fba07c412186ff2032150402b875d0df21d4411182c70c5e083416082b71ed6192c82d462f8e8e1bec38787ef0c5d1bfe8c08e810b563f7412191530a221c14298909b227243943a486ff0ff21ea4847911b213a1ae48a05151820a032289cc4f909e609948a8913920791c168c08e810b563f7412181f122a6446c84e851109f213d484191570e0a083416082b71ed6416c08c82ab05520c0c0af903d04163bcc02381bb22e51c168c08e812106454c3d4908f065214443a687050f4a0ea419c5173831a04ea8abd0832236427427b84f5088610ac7b5909522e6105a3aec1f10e8a1fb410686390ad918be0f98541047a015c110807922c615aa2d5d1811d0214e484191530f52423c19485110a66426c1d583390f461bfc3fc87a10df61c3c3cf86f90eba1d442bf862f0b56179c8ab901903e6150411e8057044201e48bcc26f22b303ac14a515789f2084400591568c5f460474085392106454c3d4908f06521444299909b07560ce43d086fb0fde1e7c37c87e10ab2446c84e862f203245648afc06d06ed4566288911b213a460474091530f52423c299909b0a72420c19483ab06721e7c37c87e10f421bec3f7862f20321d748ab462f83e6150411e91790c5e15b28abc533213615fc27c84f1042208b4007804904de09ec8ac8ef3207a02448ab8250a2a700c4017915321051ea68c284f709e61ea419283272106422c1de83d707411ea68c291811d02446c84e851109ee13cc8bf90830a7214c47ee909b04860ef41d0915f1de6012c3d481f1041a0b0406681bb1ed5457e121826921ca1ea63a286f90f52457a8c4d1670e91461688d909d230a10f48415187848643928c2d1811d02027c779802b015240f48ab911b213a144429c85311fba426c121858121ca1d2437f87f923071ae41dd85aea30345fc1b39082a2ff446c8ae517da24e1e7a8acc1f503ee456481e517b8fee20743f05179865215fc277517783e200d4134820ea2eb15fc2d65173a23645cc84e516d807e45b28b9c42b023642528b8c58104ce16b28b7c0c5036a07828acd15920b545b608180c8a2d70ce42d791698f46459e40787f8a2c709bc07591618bce0a528a9c5391fb9446e297909b22c2446c29b8fdd0a6a420c01e81f10a5e426c28884f909ee13c46db9163041e439411b824320323a040319153045a40f414091671ed60ad482d9169004e04942169094a2d31604192851109f213d4007803f05563bcc17c83b9011e094c19c9155a2aa1d728b3c4f909ee01048b2c115004d458e88d85371fba14d4841803d03e214bc84d851109f213dc2798db704d20994779903d04be098413d827d0606406482d8237041a0ad47b58047037644dc06290f9020206328a9c4f909e208dc8a9511b8a6e3f7429a9083007a0c94297909b0a22458c19c85371fba14bc84d91510116005429a9083007a07c428884f909e21e7c3d286f90e0a1d743a690e5046e4064116827b04de446c81e516387560ee4847809f1de545863a687050f4a14dc7ee8535210600f41928511076a0ce28afc3d107ae422c29f8059068d457621e909ca2b7199c0af82dca2b313e427a83030555455e1338263213614cc7ee5155903a1e7a8a9d01904f608b28a8c26504d240f404e8ef2841700dc0fa82630a4a082a8a7c17f03c11ffe31486b305551d2e29182c1041d1186333815f08c11cae3a587ff0e55453634186e8a2970524327817b0cfe452639a87dd1035451e35384a4828714b4109413d8286003c09e5145813a03128a1c1f903fa393a343c6870dd144fe198913ea28315fc1d785aea27f166405483a0a27b143c2f2861d0dd144ee04e913984f6097a89bc139022b045c08a81e0a26b116c33451338ada448e8918750a26313842f183e0a1df07fc87747598a5a14dc85e47098e121d62897c7570f5f1f443d7512d8376033a895c83110011ece40e87b2a2530cb419e51278df21ea2892c7a9224720743f6510b865a442a890c81d0eb9447e00e8140a23b1eac3da511b8b02094288cc15503c11e3e384878ea22f14fc1a347798df61fba380c7010ef11eae37d87aa8f8b1edc40787c4a22b14b410b5113865a0f2419e51118b5e1ecc40e87f68ea7207c3a9510f8a5a14e429990baa21b0cb41e4910b8a6a0cf2385c70b0e7206ca884c1f90421441e08c8140a20b1bc433d5103903a1d4210bc1f9042d44062a0856ca1ff046c0a050fd8fb21c9640487248b8305640ae80268b7b170427985bca1f7056c0ab8026a1f305440a78026a1ef01b4117464b82320aa2078c0af01e1191632584f50c890a160fd828504b543d623b847515bb11a456e50f3a1e610742189080a1e7420c2129094a1e30f8c1a850ef8232188415450ed87620edc83f50eb82a60632874d0e921260ee483f50e987660eb484350e7887a109484b50e583e2082a871c67502e22b3a870c0470281437e86f90e1005600bc74f50e1a1be38ec01a8e26a1bf00b401980391c51) (ReplayFast.packedGroup 6 0xe1e1948386859b0c7c16642fd863a0bf213ac32104e908360f8820c841f07c410742a383ee0a8a14fc1f7053d0ce61928338868b0c9c1a24347864e0d1a207c32b081d0f4e26c83d28e6f1e7439b47858f3a1e123bac79d0ee91da63ce87688e531e7439441d38fba074a39dc7dd0e751e6e3ee87be8e4f1f7439347358fba1cd2004c79b00111d3e3cd874e8e3b1e6c38e47158f361c52381c7d10e051c6e3e8871a900f202440347bd90121ef23b8c8090ee11d9e40487668eff205c3bf47c9902e1f22407c82510451e4e41287928efb20943be4765904a1d923f2c8310fc91c1e41887068f8f20c43e347bb90621eea3c8c8310f211e1e41887868333203c0cc47b7901e1eda38cc80f0e311d0e40e87428def207437b46db906a1b6a3f5c8390db51fa641986da8fcf20dc36d47e5905e1b6a277c7e709dd1f8e3f284ee8fc31f8c27747438fc213ba3a0c7eb09dd1cfe3f484ee83a71d040e9473d8e7e074a39bc74303a51c1e39e81d283331cdc0cc40098e0e0022381c70300111bf637e80088def1bdc004523b809e44a217dc31d05f50bfe18e82fe86030c74180444b89ae112a226c4d708990f5626c83d4870b0ca41c2438986520e221c1c3290705489e0fe9226a4471374911514789ba451a8f0c1fb23c101461968050a3f707f48fd51ef866647ba108c1f9042146ee2c391baa3230cc48c851938662464a8cbc62b232d4576198915ca2ef147c8bb47ff83fe1ffa88dc31d2235050e0fc8142a2ff0cc48bf4751864e1d423acc5390eb148e60269108842707e410943e189c20f8212dc1fd04b5097e0fe825e84bb07f412e44a189ba12821d2c33107490e7e198839e873b0cc41ce464b83fe192a209c333082508be0fd822e845707ec115423183f608c2130c1fd04c10a160508284854b07fc15242a983fe0aa220dc333083510561998414845307ec114446589be1192231c4df08c50ab60ff82ac854f07fc15342ab83fe0aaa1a8c32f06a10e8619883a087470cc41d144198666106222ec4df08b9117e26f845e89cf136c27344a989ba12a2252c4dd0949128e26e84a2894f13742535221865e4882901c487240547d62999152a3bf0ccc8ef51cd83fa4732286c50d23e948de29b821488c3137c23047f983fe1fe291ac04f221548ce3eb8731902e1cc2078c1e5015e03c40e481b2a46312fc626522fa1ee08bc2a68376a45b06dc0f0522b8a5215e4914c4fd0c851d6e40b875aa057055481581888f971f743e54789902e1e22813c06503c13cee79d9026a44f09f4050825ea44b15542a6868ca44706a48a3515f80c6457a144c6e905120782910c06d0aae0d42071c0e301be009a90fc01309ee085a90ec4ff003608b290dc65d2043054c16e4f3d9e7a108421d84371ee93cf679e842f08563dda79ecf8b088642b220bc333082d3cee79d8f3d0886408279dc42f08563cea901c155240548660fc804323c213c410b5217888610bc85751d9a3b23f9c2148f2889cb134c272521588ea11ac5e34ad988f211d42358ad8a42717542e9850ea423054c16c520f8fae205640b8814a41b15342bc520b84f60972904c533042d3c3e1d583b91e1d46de29c91b6a40f3df485c84232165481636e86c4882f18ac20b520389be198c1a68462a057137c87b91e10cc6118a813cf41205610b481352019a86383c2168dda882f049420b51ffa3fe2d6c25e8b40a3ff13042658c82a3fb0ddc1eb8350a3f70cc42cc850ea3f3011c8a251f795ce2f5403a8a4ea3eb13fc00d822ea3e3136c8f851f383aa061a8f8c48d09cd1d863cd8760867b07740c3405180a20cf28f7c11b083147b6009801b011147ae8ee91e0a3d3005c04451e7a3ce109420e8fe8a3cf3fe42188fe6a3cb137c26d8490a3c7355c20e8d5aa3c3018c11751df89ba137c20951dd8aaa154437442a183ee0a828edc3330236105a8ecc43f084a3cb28ebc333082d475629f80590ada01ec8e9c7f30e271f4438951d183f61534115512b81a60c7c2e586f522ca17cc3b5d12b0ed5473e0698278a39b16640548260a397145c2b651c98bc2177428751c783ea023c12951c586ee0f741a850f1a1e20dda8e1ca4f015e2d6a8e0ca6913f202bc54c4f0d9e1a05c40b58ea49e1b3bcc0b48eac9df73bec78683a91e013c361d78efb9e1a0ed477d51bf9cda3d140b5903ca37b1b7434851bb83ea025c12947a58fa21e928dcc1d5031908460248210a36f014410b51b5876a0edc71c51b389f613f435a50f78aae43da8d8c5270a9a46028d7c5cb0642034c13b51ad9046209440151ab8b9616942f851a98a3e16040fa808f22ee09448d3d1210e8946968c086e8a3470cbc27084df06a1468604b82508eef20743bb519fa33e16942d38c84a33f2ff42d18c16842b07e40268214a33b467411f82391f49467680b82351fa9466e8cd85230a3e42fa8cdcfed0a363fba8cccfab04723f728cbc12508350b3e18f82ce80ef00c419c80770b5716ac3d0519580620ce28c9c09f073d46460d0819d073d463e418876a8e73209439c518d82aa06328c5c6f509a617241ea91858be644ac3dd51818d4a1a8c28740cf8b221792065c0cb001a033a116c1fb045945fe04f83a0a1ef07ec87b517b8b2a0e841ce801f0d56143a8b9c5cb0be545962e5821b04f1457604f83a2a2af149c2c685ba8fb7)) (q (ReplayFast.packedGroup 6 0x4e7e1d5857f0b5d4e760b5807aa733011c9cc539b89e64daa9ccc1bb21fd4e5e38487a6a72b440c11053938b0216b29c8c01501914e3e007801d018d4e3613490e4905f1604417538b892a0e228c4d1890b594e2605c9141897645029c3c07923a615aa9c2c53922a54e0e29f856aa703187c8eb535fa6be08329bfc1bb01994df63d7873ea6f7091401887a70f421c543bc807b05da472a9bcd15506714dde27d85bea6ab09749aa825aa6eb05249799373a29205da9b8c58d22fd4d9601e936504194dbe02c807aa6db19c45965317807205a411f9316a6d7140c32153698016005c09f53678d8619229b2c7470ef24cc29b1c05902d201ea9b0c08f016d4d7e3a687a506714a0e018874d0f4a20241dc83ab0a7e01643a2874d0e8e449c38987790fa201ec03c856b03d203542f49282a6bb4a1c2b5535b8b021d0a9acc587070d4a2600791288ebb1464944875ca6af1bec872535589f60054118535381221d3438d80b8a6a30f5c89f534f8a7e0d0a9a6c0970b0e0e229a5c6050b794d261dc8338a68f1e3439a8176879b0f3489453458c3e19022dbc58d0b6d4d0e0259128a6831dd43f5533f8c420a9a99ec08f01714cee35b8648a6731c643a453378d86191299ac09d04b54cce29f805906914cc629f91caa65f113c8ed532d823604fa995c4f5001e085a994c3c724694c9e30f91eea64b010c991c537042d4c860318228a61311cc984531f863a1a6c3f2531da4e64392947c629251d4c6e06b9290a63305540c452d783da035496b84e4a62f01ec37d820ca62b07ac989c1770e621f5c272531183561acc252530f83da4a9a986c1ed09c94c2e32a814d05a14c260a4864f08954c1e1e585bc8fd31e4c3f45305950a169454053038b9217c289cc09d03fa44e297fce8502d63dba8cfd2ff233e304a980c6d10bd94bfe8cf8cad0b52320297ec567213d4bee97d909f0ce6437297dc66f0cea428a923c567248d4be60af8464a4ef07ac93b52f7895e29aa97ac1eb02f54bce327867a8247048c08f81e0a18b431478b83ad216d4bc62d385a318394bbe2608a58a5db1bcc0f5847b24ed4bae0cf81e0a5d306841c884a6a597053496552e7809e04fa95ed2bd06714b963108646a5331f9494c52a58dea07b4952473d8e7a03d20b2c1ed09a603dc38f87250e0e1f640b284e4a5c700fc06251cf89a611c40a491cf09c94b862978642a5bf015c11152dd8b2e098296dc7350f194b6696c8b5b099e320a96cc4c709862d02921c15705b120c6069924310614b5e1e987bd0fb14b5616c8661055520b614b911a8f0b1e1441652d382320a92968c15f08c54b3e0aa8462a59b0ccc19884a2a597195416752c9872606a425352c7802e04e2926d24d03654b1637681e50b4a02bc8d447c18e6e1f02961d24101ed1e6639d8798a5831e4c3b652bf808e031295ec56d25771de43d052b98082018401352b780c2022295ac15303154ace27985030c8d4ac629b8212a55f4424109800d09e6097a941d28307a54ab62948646a55743f494052a983d201d407b52a781aa03d2952c5c901aa46a2951c7c70fa61392950c5cb22ca1dac2f8419b83360674013529f8c3e476a94ec1e105a60a2a39ec7250e794a6e3dd9299900217c294bc17b24eb49d407b523389ca48cc0be528b8a6a191a8d7c5cb01a61f4c3ec918f0e4a201c8d7928b01e94a5638e87fca527197c37452918ba20f4a947c6250dd14a362e88276a517099c2f852898ada4a1e3bc8746a50b034c2e591a8a507490407a528181a603d293fc6e3051549f62c7825ca233137c88c527b826e04d40134301849a0c02241c483231949e692485f0a4ef1394919817aa4eb1cc439152738e9e1e9a938d0fd09c949be8c7871ea4db076c0c3526ba1f60b7a934c0d707a9499e35984a8a4cb19540a6844ca4a317249285263808e031a76cced904d24132930c15305bd497e2a6925d80c608b292dc54d045949662998212a4ab06842534c538b920f4a626d1890b5d1b2e92a83d283931a6c41885cb049a20048c78791039209da2fac1ab0d66129a2f7c5f50d9617ba61cc24d04ed2cb66298319165a30e42608c4ca4af010c10b525586f20f3a929c7db0ee5494606a83d2a49f1a9c2534c39965a0fcc2658c38a49b1ce4397524b839605d2924d24509c907260e48300a48f17242f952458fb6202a921c72901ed49063dd871ea47f174413c523d8a9a4782918c0f7245f1ca42f9520b8f92112a903c1db03191d8687e80f68e831d843a051fd809a44528f5d1f30379473e38387d298a7314c8e7923080c3017c03081e0a39f0fcc2648c388e071c0c39f51b18a4e15e28d5c1d30fcd46a607a85f10e531ca440651a1807e03148cac0150111460e06a80f6a2f7010c884516f824a18ac155516b8016005c0a0514b808e45ba89dc33123f9445e192916aa05707ec917483983f640aa41bc1fb23d501de19280768e1f021c387483588e6452a419cf3d240d20c637691aa905f146c8c1482583f6482a411c321239d20760fd91b0902f09a48d44809864a46523eec58723411f4619391168e9700e43a5475d83e21d723dfc33122f51e760fe913a84ef0c8413b425383ea094a128c1f504a10e2e194838a86870c9c1a14349864e0d22168c31f05a1088e0f98222843f07cc10f422183e6088213cc32104f1) (q (ReplayFast.packedGroup 6 0x1e5491d8dad0b5a179c200833901d61e9c38e93608fe3160426d84e10e9a1d2438d916726c21fc42d647fb877248ec01a851903e2370c9c58dcb064e1fec3a2942727191fee2c091210e864ecc30c860d05f2365ca028dda8f2b023c3fb912104a209bc1168d688c670e9c6be8711280e50eca1e80351a721464319933d0e3a1c6c3d3874d271a090419c83bd1b5918ce388943b1afa0e9c2c09407287a00d469c851903e2136c26e83bd0ff616b42d786330e8a1d3489087a527660be419c938b105e12ec2638ddb139a50143a18c47053a365a319c581006a14640f8938d22ee09042ae8dad064a0ce43cf91210e864ecc34b829d0c66064c17f82c30efe1e523fdc0350a321fec3fe87a50e9e4e3412083391b59360e65484b1195935f638894072876346ca038d8f1a7250f41dd851903e21374270944328160e7c1ce8d85002a15ec27d84f30a060cac8d18d830a7e35f43a287490e86459c3068d930b5d510ea0383bd2883360421293e51b0935f601a8519271a09046be4d938d6e19246c9543f80c64faaa1ec26904c6363aa1dd4010e214fee29793faa873046409c54378a82015c11e8220a30f14648c354358a324392a19c675165950c602093eaa85f37ac9108d76a82f163c1304d4f8a8214fc6a292211a9d103637b840d0e851c463889417285b350ca14d429087a3492a15c4df09c2150429f8d17244234a2a14cd4306c610cc69a5425968212c464154178e22505c1b193e5284a10742198e0ea84b386c2138e02a843137c27085410a7e35c49108ddca82f1c44a0b93e5284210f470754218e221094a0b47c18f820f4aa0ec517048615b2a0dc0d503da49c693880f6a82f4f946ed84271b954e2e26f84e10a8214fc6b692211b85379626f84e11aea48846f24def89be13846bd92211bdd1fc607585e708011c4669c94170e221fc2709c6c30b7133563d9879f06711fc666a8e13271610943f853a989b6137425b93a88fe34f8401b85170762024426d84dd06721e9c3d1871d0fe2382ca0e942501724ea62608c7aa7170ec49f084db09ba372c24a8c7b097e31fc3618dd717f648dc1348d4c9c2733541d88091015a0f3ca129421084a10746e7938b06e2506c662802b084a4e2c1d880911c2602e29c5c52f246e353413193a91b01384e29787170f664e2c2bd8e12a84f09046d65421a7c2372ca0e8517006e506ca105425876202449f08495096e372ca0e8517284700dca10c0b90e3a1e9c19c541d8a5e48dc6ab82631b0a4ea636186072713163c2dc4cd5a7c237cc2128dc68e234f8469c9235074e0f1c1b1836706a61c446f9841d1bed1c469f0832901221c4420e8e1719aa3794289857f0056016429f938b0fe21ee43d683490812507400447119c16380c6688de10a2600ac02c853f27521fc43d6871106911fc63db93888e231c443f8807b283f11cc2b653898e324e229d4c243275150760f8923723c5506e26d84dd0982303aa0cc27b0461505e9f08d31281f109420e8d2506c634d29c4d1672711502608c82aaa71302442bf938b07124e2413493a9a46e355a9c4c0912711384e36186070b71381e29293a89ba7137427094089a73503c6e98e131a724f8420e8e06a81f34e49f084251c0d4fee31093669c4301742a28346879b012c29883cc9a734fec6e98e21281e34e421d8e12a81f38849f2940f1c0d5056907867ea827099c99e483585ea20d29dbc62102324edaa08c4f304c14fee710844308564fec69c540f8842384e1b18e12a6ef13c49bb540d8a6248ea417c267105d502e26f84dd09c20e7c1ce801d0a06106aa04c3c12325501e26e84e1015216641d254058232500e31082aaa8030efc9ee53ff877a4fe29fec01501894fee9f28e06a7f31374270839f073a00342799128a7ef14dc8a953f589be13749eb53f3823204fa97bd2f727e62b7c2638ae2a7e712c425d8ae8a7e31884324528d81ae4a3264ec4df09ba12ac64e53efa48a17ca9f4c6a10fd220b2683cd071a064fa49f6c41f27ca33fa9f5c10701114fa66708d070872340a904c4731881341e9048d06a7cf137c26e8109021e043467f8ceb0c56106a9f2c4df09ba4f629f0c61f23bd4f6608d8414a7af0ccc8cb5209a7ae33bc120824519ca32dc021c04324114f5e9eb93e10a2e0ce43d387a10e9e1de49ec866b27ca338499b8d1124b23394160820ca7cb4f8428b83390f421de49ec866b0f4e1c5426d84df27ca12429f1d3e319ed4f9626f84e102c6061465b936f00f633dc02b93e3a442339a9f0c03d0076339467093df8a6608529ebc3a727ae4f7626e84e127b716341ce53d98a2e137c270933119ee48848808ce6a7af0ea41db8cfaa7ab483c33d52f794c64bdc53253d3a57615aa9e8c5170cea08ec2b653cf8246475a9e6c05d04414e2e04883b1271539ce1318e72a7974f2c15b82b91c754f2e71f82c11ca14f2618191cca78f1a9c25053c58b1e16ea9e1c58d07414f0627d822ca77f16641d153bda50e43929ddc16309214ee613d822c822302441d980b6811b0cac088808d0ded4ede18182aaa75b02442bf93aca76b14fc02c8346a767160413391c6a763150496f53af8a7e15b29d6c3b3070d4be633392f8a75700541d053a9807a083a888c0910afe0ecc8888386a74f00d40178e30a74b007406453a3820a032a9d0c52f0c91) (ReplayFast.packedGroup 6 0x449c37b874307024ed2690cd07085234846968d4d08863592696c12709be137469a84431a5a480269ac4df09ba372c696c4152656477a690c4291a0e0d549f08dcb1aae145c01d84391c064c9419ecdb3024e334419e91e5048a05a433591d49a0f0d8c68393e11a3b110421a8e1a9a0f10d42148e02999300b49b146338af615fc3f48d7086ab33242ac821f09be13849f2863306aa488468384251b85341e2ac805b1a3a087c9f28633197e109c6f743558ab2087c9f2863306aa10946b643559ade0d5420e8de499933324214863299934f842208dee94f729fc2348a7a86d706ec95f435f86d614fc2a0835f03ba137c37284e10ab234846648def1a6a1df410f8d07055e34b491082df1a7b43bc6b34d358a7e1504690853f0a8233246f78de506c64e2c9f0842d0c6534b61af853f0a82156402d877d043e347468382af0df2366a664c35f0ab20af415f8cc89a53090c1064cc98efa341a65fc3c924690dae29f8541197e0dac6f74cbf8a7e15042ac842108762b74319436b8a7e15049f08cbe86bf14fc2a0835f1bca0dac65fc41d0c650dae2ac836b15bb4f9410f436b83ba0d7c093818b0a7e15046f28d2102da1b942ac86910cea136c57384df15b90d7e2a0853f06be4fd41b58cbf0c67137c2708d73244237821b5c5410a7e0d7c2ac8d2886bf0daca15835f0c661b942ac91e50d1a14fc9f08de1197f10b469e46338a8214f426f84dd09c248848d18355002e4e2c21684151ae50d7e0ee86e505ba14fc2a0853d067a0d7c8f08d6e86d7077437282dd0a8214fc69084e90a7a1564093877d1a0e09041b58163030a18cc017820d0e9a1c4c65f8d6f00f601541174cbfa346015403d463389be13846649221197d0dae2a0853f1a421564093877d1a0e090402d8d1d1a5a1c443198d35007a00bc9c5835506d6332269ac4e9041a1d343d28d351a7b0d8c9c54d3589d213742708339074e0eac8c994209a5b156426d84df0dca1a342484d29843e046402d862f1a39348626f84e11b6248846b44d1d89be13849f14d1ba2061c3268bc1191a2b011c09f4d0789be13846a74ce18c0e0a5265dc09d04bd32ce2979366980b4f946d982af0df23672268c27309a120be08080888fe31c543d84711843e016c3f8827319e61c4491a47f180b609cc683473f8c2a4824558461588de11ec55644d19a0e33ca10fc05b19c2087c69e82738796136c27086071399087e02d8ce109a21df468a81f10c2a087c6a1882f1a7250ac28c83290e7e1e943f0877900b6338408282731a4a00f41d5833884e734e43be8d150a3250ac02d8ce109b613841b183c91a6a100433785e70ad1087e30a8d390efa345428c81f12856016c670827309e213cc29a8d25064a00f43f48d2d07560ce43cf87a72242440c3a1874f0fe2346c3ce8d17046e083404e826104be09bc1818d1d0532087a3f8c51903e209943ee90e5230e09bc11b8cbb24ba345a3f4c4dd09c2027c1d246158afe160469694071a3509ce3f8877d1a2a016c6708d3904e63494308c04b222509ce13984d19ba634b2139c03d065614640f8942b196613441d583390f3e1e9c3d191210f661d0c3a791670c16185430886191a3a30141398c071a36025c13291bb0fba0e1c1c485ad032e0bfc2e885eb0fd1301e04e9150980b003c01f82ab1976461c13283031a3509ce28c942b007a0eac19c879f0f421de43d3874f0f66137424a8389011609cc872856b0b4a0fdc5e88319018927360828400905f137c26e860d0c1e34c49eb8d1c8ffb33a4a038cfa8ff707d4289935a8efb48e43be47e385520c423cacdfd092a382a3bec05b0422338238ccd8316c11c4668383c719e5016e38894010f2a1c4402d8d43087a1f8a02dcd390efa1e5438894071a36016c68a87190fc74ffc69247198a6e0eec2c082672856144c01b87e30e311fc69f08d308fc7445c305933a8f2b016c38887950fc64ffc6a647e3a7ca10946ab47958efa1e5438847bda576472a3cad3ff280e51049ff8d3927ca1e543de92371bb51ef669c93ff27ca1e5491b84251c1d1c661dc8037064a160413381f50fc61ea438c84cd26791e5621e858104ce07d42898dcb27160cac1dd86b90c1a1ea23bec05b1ac246dc69e8d611bae4f94705923708563892138c77d0589016e3888d39287635f402d8d3d0c6609c49f28e0a8c67137c27085410a7e50ba138c4dd09c207c428c9407287a1e54138857b073a0e9c01a863321ca1d343d28339077a375a3cad407287a00d428c874521ca18ce1208dba8817007409c4271865644843a191c70c32183417c8da3280a389202dcd7d0e22501ca1d943d1a7218cc3ca84e109be0de4659942b1a6209c468b92211a52023c01a84d100b609ce1208d2080b70cac2c0851903e243943a287472242449c3a1877904a21854308856b0bd217ac36d87710f7a09e498d805b068d09c61958581011e00d428c81f109be134426e84e1046e43943a2874722421d0c3bc82510c2a18442b5827104e617ac36d87bd2522301c2058c048f2b18cc6be87111a720cc426f84dd232e502c68e83a70f2a0ef46924795a85600d428c8325067216040f8879f0f4e44843a1874f27660a748bb46339afa16043889407287650f401a8d390a32136c26e84e10c66502c1cf839d002a13ec27991a30ff61fc49c68241046e)))) (q (q (ReplayFast.packedGroup 6 0x505609081e0a29345240bd540ba1d23bdc77683ab1de11e3e27c84f70f1d468e1e091a28dff00bc6d880590dfd50060bd91490cf54ffe0af82dea7fb14d41e75395a72a1d129ead41f0ea14c7601e931ca79b15149e653a9a7524e9a365c7db0f3613940e186caa79704849f6531da63a362299cc03526c24ce487241c184024f2c72582b51cf105f69fa84a682f305f40e08178a73f01a4117531f81364e7a7fbcfed1d8e0eb47fb4cab86264b8a096c12d15d611dc65552a383560c42891d2a31fee0ea47f6406d80da08b22d5c5ab00fd1cd62d285a7177d1bf602b929087a71504a1b91230ad506669e58e5c825b11e423a8ae4821718dc9ea84e4812b18dc37580d509b207a433d881b10221cd43cd81d3263e1f940bb817b07a6042c04a8699025204b403881990df94fd60d581a106354fb618282aaa7c707ac23d8651028e1bcc27287d70e621e2440a82cf02ee0ae433d53d79ef210f47cd53d3825e18e416253d18dd618dc33d53cf88f6304a9dcc6f303d611ec27253b780164ff29d9ca9508de2a429d8c2f316cd4ea623d847318154e9e54c8c1508e230329cfc1b901894c5e0239316a71b1d5c3d78750a7170c24130537597da168c5f253679e3a3abc15c8ee6a6cb05dc0e381b2a6c7482440c535ba3a601e299dc67121b54c5e0dd813925a3007406252bd8246106a95dd41509c94a8e1da83af1fc94a460188079251316ac4045283a41e1392919c7d92413201c2f652018f4a36128f2d1e51fca0ecc75d51e587720eac75f51cf813a03228e5c63b0c723072866d0bf219a0eb478f4d1b8062015ca1b8d1b00f1471e01f80c8a34f2ddc5dd85a917b5468e1ec917ea32f4f4c19c5187802a097a8b2c5172579445e9f093cea21b11cc9ba50f583d648ca813c1eb239d389628e91169c2700dc9a44d6d85764c5a6adc5471ad92b6656c8d5a9a5314646944def82024b8a1aac46f06a9379601a938c99cf00e46734de18a5e384a6e9c54127a1327625f8c9c9b8714749cf4dbb864245926c4c5251b11360e1338d829b6300bc8c34da389964ea26cdc23d2761364e01e93a68fbb07d43ee4d8f824e1df26c4c03d0671361628b88089b07023c2c082509b0304540a04d7d8cce4b426bdc5470a921ba26bbc54d27710b3e32882ce9aeb06842524d7385760afc72e4d7183aa06f26b7c591074935b62c485270a1d019e03381e09ad347741178151204d359e94782aa912f07ec19785572301225644a88970a1d18ce2378632938f271c23889da993f134c26b8c9e9ab743d457390f508da327a161c2970585176e2ed850e9a5b169437685f0980b03542e483d4905f027413047e98dbe1b123c7d0f9030d18ce37992f2882b105427a928880a314e402844efa24e1d0c1be93b48543183c15043558de607ac951930885ef13bc9f082f706aa340c70185590852016a1aac41d1a5a0bde17b833d8096443217bc4ef06aa0c9c1af84dd09c215646028517067a016c3be821f0e224f9417b86331a06356c70b8e031b4207c401e86190f1e1d0c3cf8339074e0eac8c98df68f1f15ec2bf87e91bed18ce2188c0485ef156419e821f09de0d54388877d00b63014319833f280a0ddc6b393ed105e13bc6028559067a016c3be8711043e50149f28d6705ee107c6d942f78ab213bc602833d00b61df410f871127ca43bca028d67058e0bdc20f8d5685ef19d41af824123961fd43c782f69acf145c6818d5b1c2e36dc6e9803d048237dc1d583390f4e1d3c872826506063622084c1090835301619e84ef1b9e0d542ac877d043e35349f28dcb088e373c26f86e50ab21a446d6867504822f22277c55909de0d8c6028dd7067a1c426a7c6210c85301627792b106c635341aa833d180934d615d8b66980b14640f893e11b96156402d821f19e6374c1b88dc7198a00bc0828c05230e09946c08ce9837647e2602c0590afe0c9c1af8745224e1d0c203834889df353c6028d671a6a33a41b884ee99d30d5428b855900620cf402d821f0e2233946869283041a4394157826519d64edc67444ef8ab213bc65b4d358ab234d26b3d2b11a9e0904602855909de33926b2c6190ff5353e602855909de33ba6a2c52f1a7b163c7094d35867a1df2696d3e10ab213bc67f4d218f8e2042602c355084a0cf46024ce785760832602c51709b6137c2ac877d043e1c449f28e0b1aae36cc01e8c05048208349b292830cd633440c28490905f058c3a5c03f00c620ba319c355064e0d7c0ee86e50ab20cf402d877d043e339c6a293e503e214646b98d2d1a6a35a416f824121de359c30c874b1ada3484388820d1aee1d1431987429a6b109c6bd4d2d9a5a35ec15e8d689a5b07743728d6905be0abc69e474b8e960d8c6ba4d21807600f43be8d448e971d2c2188d6c8e971d2c673804b079244a427a853523be35ec2108d728e971564277c33d00b50e060f8874b234e1f7219ec38127c23484683835509de0cf42148dca867b4f8401c8519087210b419e8e0289df0e049f084ef087210b41b88e0289df0e049f08d071b96108c1b88dce8703348401c851903e2341c1aa832706be137c26e84e1087e35b46ed82c1085e372c1999197082a477c6cb8109003a005c27e860b0a060e946e38381198a4784163822d05421c04277827b0b0e36021c0c51903e20c9c02c8d290e8a) (ReplayFast.packedGroup 6 0xb82865d0cb092a434a3b5c5cb0be21dac13c54f38ba24c6ca798278a683136419085d1268209e2a13d4270d751cae0a98186826700e4106872b026554563d28d88aa2710a4857536b8a5e4dac2dc55118c3e104a826d04d2179543e27884fb0b7115ce2c585b88adf15cc2b79180aa1b4a3498d94f38f361dca17bc2f71a7132b66518cad09762d62a75cbcd17ae12ec57f4afd89822bf2709c51d1c2553662fc94eaa9a71494a7954c38b3a5362a17c2ed285d49a62e892689a5300bc6944de58a3e37929ffc6a724a9155e33393fe80db155c03651a38b22468a974c6af25d11036195840c8f8313643e052a186424a82878d4c321e14716a6191c4a84b534ca1053b3a1323f7411b9018a7534ea4120823b1f554ea67ff823320594e9e9d393a9276531f61348fb4938f509463e48a39f6e271c4514fb79f6e226c23989be9f6f11ec2378894952311a423b8a909dab3b5413482671f6d3b5676a82651d75542e4e2840513a154262c8839ca0a340148288f1aaa0f0d2c6be550590663cf421c841f1f21540e03194eea6bf149401e935ea09b434c2168f9a819b027c1e280cc9db33b6482654f9a9f2393aa80c011225153fe378910c9f070dec2028f82a5b7154411552cb828e05dc96d92ca8e83161c3a087dca9fb0fb42f254fb88da2f1a81cc57f0b0240e2a7ccfb504ce3ae2738ce710476397a820ce37047638aa74dc0371c4939ae8208e9b047639aa820c245047240c27ded0411fc23ef472d5041a0823ef41198e6aa0833a1411a901c9f7b08fc11c8fae9c9f3f8477b8263208138b67278e2c9db33b647de82671d85393e13382691c9d41368268f1704c6400213ac21b04e952b6a5685dea9ef079c0f58a56a9d70f1ca755359812e4d62a7ad22327853a5621e84251d292bf62558afca9d714c42ef470380ba1c0a47ac521200d21de43b88f508e223ea7d3c05700b23e9a734cf631ee210ac7b44e079c0e39669398d889c9b3eb47348e591c9a08ec7294e69a9d609041198e68a9d753ac7414fada9ea091411c823f1f5953d6a7a8fa3047a3f7aa7ac243046a406aa79c51d0a2e4012a78c5190a3e149485d54ef8aa208b2a76c551050608b2a75c2371cc11d7611b875c9a3708f468d54e9a9d2110c2169096a9d342242179080a9cf4074132900a9c87539c7218e450856392aa73d4e7088610b474a54e79d1e10bc74554e59d023f7411a9018a9c7406484c823d1d0138b671682651c51414613190509ce738e47398e5a9db3099476c54e19e5e05a47ee54dfa1f20632a6ec41f086e3a522d5c809006216aaa5cd4b9216e42fc21090b0a97352e420f843721a952e686d842b219d31361348c4c8c5718aca5c54db8a3e0832a6cc51d2335535e73682651ca5535681b82651fa952261f69488a9a71bd49f754d1890e4632a2bc2ed28ad5336a668c82a9931bd4a6454cf980211ec54647978f2e1dc494654cd88f22b2aa65c47714bd53262d39278a98f0934946531d8a4a4c72a62d2450bdd09d616894bb04e902fe37a9278817702ec05f90faa673098c99c54c3865e0cb41bb410b8de6042a941c6f308de4a0c31950a983aa076c05590f885ff0b3c0e382fe9df73bec1d883bb076e42a204ac2f308e6193c0a48094a98345bc97c54bf80ba088a8a4c14922924bcaa5ec64f235552ee3b8878aa5771bcc327846f257552e60928418a6cb078c0949364a6af4d5c03d54158022007c06353ed8dce1b8c17081e127da1b9c08e9414a96f427c77a83b9210952d608d813a859b051c16654b38c8e1b12a58c3ad1ef552be31082a88e0b00bc38254ad89e252b2a36d47528d947168e2854f06ed52b627985e4a91313fca4454ab8b220e82a54c09b01320782a53c00b001a03a2a52c121060a0a92a51c59304bd528614b92caa93f02940f0549d890e4b3a905c4a90fae100c9054337866e1c0a3ccd0db057a400217dc79905f5526e532813115615266006825ea92f164c12e54958292193ca3cc47905e651e29b9c64f02924dcc33f549388f251e2a48c5a50b4e30eaa47d30b25b64bd2a46c4fd0a061792a2bc1470ca2515a3f4c5b30fd1522e16e82db02b608b2a35d46b153211dc60a53638de218dc2d193630cf1522628285e4a90f16242dc548583f607fc16d54838a8e15e22efc5890b75176e2ef85daa9031bac31a867aa8ff3e3c20f8f7aa8fb004c01080cca8f7426c84183b91de551e6097863928ad51de023813aa8eb0ccc197845ca8e707fc199862b0a1d248e49089230a1d246e48c891b0a1d51c615c8fcca8df4fa4544813114b151b62e08462a8d711e423a8a948d03187c323467d8d021b2433e5469834206f2a33c0e903c1519625e9463897e300aa30c3bb1df95106231944108b9517e050825ea8bb322c31c8c3aa8b718ec59642fd8d360bf2a2cc6ef24ed515e9b9867aa8ab0c0c12e54538de61392a28c01d002e03a2a27c15f05c151360a6844aa8970fcc2de54438dc6510a9f4c12b025e2c1a3f8c31f27d1070602c93330fe201e20ccc1c10331512637a9276a88f0c541555445a71a4f32a21c48b0d1548ce0f59232a883056420c543b828e49daa17c147059d50ae25384a1034a475a926c12924991136327844ca84f203c40954218dea1392926c1e3249a05daa0fc78905a14d6e02c935b270548ce37a923309c9)) (q (ReplayFast.packedGroup 6 0xccc1e78efb2afa432a2d9c021002603142d948ab917a4be446445b3851e16cc4a884f70a0a16e22d9d5fd12a257cc2d948358de2159c41a45b3a43e58042d9859d0a1200941988333288e255445988ab119a22e410188d71fb612547ec48d785e20bbc17188d710ea486c45e4955a43e580c057960512be255495283f312b5581605783310666581448089d104063b0424a8ebeac0b02bc0f283f32c0a035495280f511fa1c843b2951cac0b26dc25889b2ac0712dc48b560186620ccc9e355ff8b9202faafec95109ee141414785ba92a30cb41988333079e3bec47788c5243e2444057895104063b042128ebaabf7133425f88d0abf3055422f55f7890a51d632d9474abeb1f64392930e82971bdc0a58409089557ce2f1832f0662039c1f055f1849a53b2966c1a1259957be26484b313a953b6987926f251944c60739130a3cb500c8b78121228d056e32e82dd05b607740ad94ed0dd1189e31384129fef47947fb55ed899a2cf2af5cb6305ea29aaaf4c52f0b7553ae7f7908905763df257ecafd29d5579e37484992b5957961eb93c2861b4fd418691b2a6ef1b049bb55e3a29e06f2af0cbbf099a2bdaaefc5890b161ba2a33d4a928cd57767cb8f2f056e3d6aaedd5d51501533ea678bfc824b04942304ff99fd23fe42168f2ea9e3187c20c54d38dc61a427f6d4f129a63fb42898feaabb318f431f850eabaf3ffc3389002a6774cec86b55d597b20bcc5cb53cfa79e2a5aae9c19d031557465dc8a7708f62ef25e4c47508d22f22ae7d08108424222ae6c4331ef9572e2a9865b06a1572691b8692ab8f0f149b840b7812202daae2c03b0671570e28b8541232d57060af8350ab7f45bc8ad55bd8a9a56daaddd17d1b1156e629585792131514e0f69452ab6f054c9cf544f8cce513a3dec7bd1b09565e85195971df156d60b8936eab6709ecad755b184de360aad7c0a90b32097aad6c623083156ae05183db073d56a629a8648ab4f11ac33f54c1a982456a2b7c5fd0add569627985030c911bfe12186feab47140c20c554b85ee54ba949c4df25254f0694782ac8e171c2c390522d850208b222dc45b06a11e7608a813f0282060491641c38082552a07cc27b27821e72079c0f3038603e239bc31f028e1cda961c0d525863012ad0c3f50195567e1c8942aa31703548c5559daa1e46c2acdc25b04ba0074ac6559989e213f43245187845608a427d9186ab2f099c82155958c0e16f2a4fc25b0142527aac9d26f01ed564632e8690ab1f172ca74c6f527de54928d7c6f5235e5492734d4e91cd1563627d85030556522aac5c63517315176a2e8b2d05ea2e32a2ec2ef05e62ef2448d45b28b9223e448888f004d4c262029308ab1316341d155878a0e13e42df50cb89ee142447789ab134e26bc4cf85670c6a190486555858a4a146484255838a3a145c29090dc91eb145c47a5581883e10dc78952f1a10642542168f6a99634bc460c85a9196155fe27d84f30af155f627f84f70af155ee28084f90af1546e0fe951aaaf335f40368556aaef197416e4f018cba498276aced5208e3fb41318f00a8ff147c8c48de4a19f15042b550b1a1623e5485b842d219d42c6a3f8439084642c2abac5810b5d55ce04f916caae34a5499e53d183ea023c37b470383e61c0a9cac447266541c629386050b7110ae8388f6108563d62838c443085a41c2943c519048636c494393ae8ef74e5487242ff85ce0a5c328869b0c6e0bfc3bd8811058610d49e842ff8f0e1e4417f5301a6021aeaab7cbb90632130457b556d8916139aab5c65b08b917862f086e8aad30efc9a84d1f89b2134c5a3816302562f0461e813d05de347aab2c1a92ac9554e01f9552aacf187430f8d74aacb0694013456f8ade1ba2933c6a709511abe0d592668d571aac357850e88170034205556384f601b2001c4d909aa000aa22c26f2889558621984411a65557e3d5934eaabb00dc66a954c8b0f17ec374438b89b2135404b85870715556e27d85baaab3196c34555578fba55561378294819b011c06640038f5a449c3db879f070a000c19c554d89b21354aa65553813e009aaa8c4d909aa15fc1c1534f89b2135c9a7554f8482339aaa6c0910709552e08d8026aa93449c999554780b20d12066c1bb0199024e890809304a6065437b4081810206321c4c57f07114dee0158078a5bf150402b879f26f6440c96f5545891201faa79c0d729e51d060fa8740aa8719743745541840616947f0483583d201d441a53bf81524efaa9fc65b0d194e9600793a4aa7b004400f80c8aa77198c23152dd86164b72a9cd28f054d54de2239444aa6b3dec1d48f86a8b718d4a2d46238c4e188c3745533884e3f9aa98c54d045d54be30e861b0dd154b629b8648a47f035c91f4db79b6e0782a95c5d10436208aa94c6590cae143aa93c64f08e619faa91c5770d2111360a48473089951062b89522869b1a9c35186dd090a1a2c31f9441069a4602a92c6f526190e661cc83e0aa4715d48c055218de24c343eb87d9102a201c33b86d30be5547e31e868aaa3b080c13654b384360b4203fc65b08c501f603f800100f94f5e2a986e88d4b13cc28186a4a42f18e4a8e50d3884a10f4869419d826e04d407181e1033a49ea352c6a529654136826921727ad5476596863b17b9546e0fd828aaa3347341455517a4fe) (q (ReplayFast.packedGroup 6 0x1a7447548738e6e0f9c1988333096a584c25a83f30d3d1cde25f87368fe3194417394808e6f0f9c198833313261abc39b469f8d3a0f9c1988333130a1abc4cf469d8d3a0fec34f469d93d6580434e469f8d3e1a761d3869d09921fc234fc3a709ee14142dd869f074e0cb41988efb062e51f234fd60107ce12cc4c443e78d3e13241f3483da19a3c3c85583b31e051a7e1f3869f259a20f425a899e90cb07a4a2b483d87e620f234fc83d0d3e0fcc462483d907a57ec1f34847885641a241ec3e7259a20f425a89ce907b12fc1f347f191b64b34af743e787ce1a7c46d92cd07ce27543f889e1096623aa3f8c3e70e6f12ac4ea469f8e6e0f9c34f84c107e6278239bc69f035e0fccafd469f87ce1a7626584cd135d156e269832f0666409c39b88aa87cf58041f343f989a60cbc199902711650f9e34e83f90d420f9c18e83f31356139c1fd84d5004a006c0108013134e156c8f8847f0f96223c984899a8d3b12cc1fc455b8de20cbc19989970fce193c328887313350fe61f383f307f2274417c80210a0a267c2ad891704c2169c34f824d0d391a7e1968333208e1094825455b87f213dc28285ba87f30fec1f3c9ab07ce156c4e789170de61a7c4cf83e513661fc41fc88648fe3225498687d3231e0b2ca63893a8d3f225414988650ac21a76165893a8ab712ac2ad456183da514c05992aa8ab7156c25989a28ab70fd41f3d60b13ba0e9c3f886b7063a26ac44a832311a220f44e788a509a6211c4d995f307ce24ec43285cb03da54948d7958f0fa602fc2ad85610fca1a7434f87a8908f211c8c785c9059624ec06b8c39122d211e2e488950fa620042609525119a219442380c091a312ac25b831911a15856202944c926f17242e589372be624aab05c9d9095627424eec9dd13d712cc25e89ce914b0cbc199864f0ca222924eec9a30956267a4e9d125275d26ae4d589dd13d612ac4e949eb93562774b0084bf13d526ae1f989ab0966274cb0089ab099227aaae7c3a7112a13dc0108505065a0cc42dd916d1df954162e585c9110257cc44951af83da46ba4dec2ef05ea2cb23b0c1ed0ec126c644a921f276525ce4498149136124fe06a80d3127d24de197833312da4be44d845b3865e0ccc2d9492b865e0ccc49592f9126d22964de92f912e52256a828467112a582ca3a88a4aafb0b2c440550588ce2254273960b28ea227423c89dc93930a4c4344895912a272423384e72a0a57ec4f055059392119c273889511a2580425b89ce939311a42339615112a1304464489588ce272444a84e72a0a270496684ab1379541623384e708d2256cabe95051e0155f647e897705c6119cabe49c9912a2724234846b23e227724e4c895139247c44e0489588ce2254ae7961589ce2702b08c41d1ee9573e23384e72c21425eae78437083e425a452c4771149272623a89c8912b138c28484f70a0a13fcb0884771129584e4e786af131924fe4db95f3127d229623a88a4ac2311a4236889cac1f1974347560d9fc6410c1318ef8ac170cbc19995f8ac0f076437450c5a18a55f2b02c2691de555f6196833321e5431690f90c5055e5812862c8e5243e541486293a8aa0b0b2c90e50c586e62132852c65d05b5244690f89109e1357d4a92440f89ae13542074911909a008448883a722da2444196833112c53bf6862957d214a0ecc77e49639e1242941d88efc9223258c48850cb9eee10947c54963ac0a432c18c850909ee19241f9950512c612fc4ad50cb8a12009427b80130282581c32490caac0f004c012814121962134010832d06621b0c6f783ceaa0b1424012832d0662581c15e82af20ea431c85c82ab1b120be4181879f2a0a413ab03c509004a0cb4198960921060aac6c482f906061e7c8909606ac13416c15b909cac0f423c8dd903cac0b0ccc19691e6aafb0eacabe5603820e2132afec02f0a3e46248724f0987520edc784557d87723c22a82d12123754a269bc8d82a22b149487249978b96172449795f3132d247e28e82670b5a45a4404491ba51201ea489c6dd0d1d2136197832d06ee156430491150a1213dc28284ff123e54141f983f707c6246c42689130dea55f4a925505922213dc28285bb065a0cc4a8281051df5541648884f70a0a16ec010832d00260cc40648efaa22b0cbc19683770c1213dc010850500264454a8285bb0596097c8a88ed8aafb17249f75505865e0cb41bb860907ee52fe1658294a4cf12549a652318a8a52fa865c32d06663cf485c8fd99f2e10b486849e586620ccc933496988ce54124afc1ed01e90b2e14682ca81830cb419880c1079d255637880d50b92159c9184951840601d41778e5291d70fcc4d748d7865e0ccc0a3814912ee4be44e048b393361cdc439d2f912d1211e2ce85f08b67215c97c886285970b2c2d9886907e6217426484b310e6580443245b3898212ac42392cd10c90b2e16585b28fe31fc44ee86f513c91fc637886f313b10b2e96695f30a12009427b8505065a0ccc90f828f06320c4c35a8649055622cc0ad850d11ae47647348f3b046623cc48088e5120a23e447388eb09b2172437682cb0fe1235e27b85050b7200941968013066206ec09f83cf1df647c44d184bf135d22ce284831909ee192428285b9243e4b34abe88b303760cb419991d91cd241341208905096a23e2459c32d0662) (ReplayFast.packedGroup 6 0x4294494892705ca0a5c0948f5283570c4c45a802112720c5425d8946804306ac010429f8bba0a2a148c1eb08ee139212fc0130add05be095812f1645059e30785450a4200c4192805703e60acc16492310eae1d543a987af0e261e9438087e11c424dbc03c833905420a7c2e6837d01aa05bc0b381950f8108c6a938d210899085e55985a51569073634286e88323150428c82370ad905ee79e883312d23f620bbc0c724c600fc98c40c1847a3cea043c433086210748594025896e13342608ca6804307fc0fe86b30621004e00988e5059648740108025243e0dbc7d6402585964874012808711560c8a043c02100260f9c245895a804b00841f3848f00262212010c0870bce1a7ca5f401b9fba426c132903c8027021c2f38231112a142401284f7004214140098191042e0b2c12f801b1fba40f4862826520b60304a2385b880370f9c247801a818308c444a909a80370a440bb889d0036079c43a92cd0956226200dc177010e0a4444e889503220b2c44091af10861bd4a828025003600840099279299216742d2888f114e0304b008875096222620bbc191010e08c444a82cb02ee07aca1087d70fa61f543ef8731231e1ce437a817b0396071c0e68147029224dc49591af04ee49e4a6485b304ce16741fc93650182156a0bdc1eb112a08c4097931282ef05ec14881768647021c11883e7112a1bd4a1d9277028a0524215896e82f71a7c1488191010e22540bd8843113a46bcabe417b912a213403783e728ea021c118817b0396071c0e6814911ae218c37a816521e905ee0438231112a05eca24886882f7021c118889503d205ec39987310e4a1f5c07b9421127d0a461f3889509160ff48f6884c8323225448883e709162254488819102ef08c41f388951156123c4e0889d029204bc1488869127e07a40bb87330e4a4aa447e429187ce004c2478025027e227409784ff115627041b78371107e1424191832d065e0cc419983ed07ee26dc4d18291139e1abc155898d06fa0dfc1a08f591f1a39147bf8f75053a0a6c29f8059066d0d0627f837f06fa20fc1188323065a0cbc20484071c823d947b1805906820cde018833689ff08c41988f6685230cc41998f8283232254488819100de0dbc00983e7091e22ac27b82cb042e487472680870dea08c444a887911ee052409793148323225448884f70026085c11883e7004a0b2c90e848f06e20dbc09f8e4d1c8204bc43c40878522064442e801b0a1a13fc1178231112a021c45582cb0e5a0a4c42b87c710c62144421814d0436523a396c3fb1391021e148886d0a1a25ec0c8885d04622254455808707fa1cb2148c01b0a1a13fc117819101d60a448f683e7091e0dcc11889b08f8f0f9c24782310aee26c2148c19110ba0a443e3829107ce2254426848f091622ac0c8885d04621cb64e289d9114219540a692f505961cb44a1878729651f1e1f38895109a123c24588ab04620fd41f587c7127e270444e814d03d24a5a3e3c231112a07b416587c7126625cc44980d324ea4bd23e3c2cb03da460c38f918f2a5612f4497429187ce2254426848f091622ac42e850d046225ec4b78977111205240f692f50e660fac392918312d90646286885d1202239c0c883e7112a0084196801306620a4424783f5019223bc3038efc8523143442e890111ce06448f6887c83230c7c118889507e20a4447988e109b2035c455808707fa23dc43c88fd0292195497a81eb0e5a1f1c3839615032212fc47c89e5120921761f3889500de2134247889500de21341f3848b10fa21741ff89d907ee12f44d3485d90ba228403a886c90bb2254037884d07ce122c012801b0042004c1fa88b3111e01d442e48b3916601d425e8868916712f444e487d912a21341f3848b120223f41fa84bd11dd14361f382cb0a1a1974284802509ee13fc43e948b288e22cc30486490d1922ce90f921d120222961b78e4c911b535c742487d8a1a0f9c165865d0a12009427b84ff29160dd434694470c91143644a8231218a416c284802505561434197833325f22254118909506621abca85450d87ce1974a91423187ce2254118848b109a487c1fd95cf07e60dcc34888ef27521974286423190fa08c41f380250036008400994bf111a123c44e83f5097a223a446c3e70aee225400d8021065a13fc0098331243e548c32e83f5045e03249d4896311dd21f6118887d010e21e444482e31109021e1f38895010e123c426487d84620f9c28480250596229490e82931e0210ac450944710fa22040ee88a72912550c18381c9111922961f3865d09fe22ca118c23107ce142401284ff0556229432e88b38596522a455d5f707cd229645288e505ca239a452c2ef05d2252a39bc0d524e11a767168e728857197416f4231862600940b1801302760c5419983310d5e142427b832f0c9208c497c842b025e0bbc34e88db119a232431d84051f211a762668904885722e425b89568463142418a84f70c9200940b1801302760b2c00d832d09fe0ccc15482311e761a7417282c9117210ac0958f548d3b142401282a9062a13dc3248163002604ec4c088bd129618ec0958f61055e085c79a43e78e6e580434e83e7114a26342558988914b0c5439b48738062246a34fc8952c051a7639b869d07ce0fcc4c2869f062e231234fc4b70d3d1cde39b887313c2))))) (q (q (q (ReplayFast.packedGroup 6 0x41442b81ff03f213e40fd850103fa0a4c2bc90a510b621b41ba8ed890b707ec0ff84f910ae14042bc90a50356008c283801120e2378418c8315027221d410d885b10de0da480c4875835607e40fe8949110e259410182ef049a3ed2437c1ab03f6086c42d8f39203e110c80b486d835607e40fd88631f7a21b410d885b1f4521b60d581f903fa25244bc88870b4a0bbc4bf8fb5062a09344b24849835609bc0ff81fb0a0207f4424486983f207f47da82392285218e0fc81fb03fa3ef41328863046a08fca73486383f607f473682331cbd218680782631da1217642d888705de252242dc2e905c6220a428c1f903f607f4428485783f600640fc801127d63932428cf9f109f08ec7df484d83f207f4a7c484985b2522c0ea86dd0621210e2bb883f8cb612143484833a01608dc81f482b9d9a08dc77a4821875a55723efc23925bd1f1e01e911488b7154c22d47af8a4a23d23aac5192a9d02060a880808ea7195ca8f4737813a4b72071c01304de06ac071472d8b9248ca380c2f327a51abe30f91168d430bcc9f1469f84ca39ba2e6c1ab129a09344844205840e081414e829b0e050dee1bd950c8b6702cc2d391a88ab716cc263855a8b67232c25788ce8ab712ec4e54505806e4cf2226c1ff03f642921a0c1ff03f64842170c1ab054309bc8b041ab854206ac1708341136a0a3443380d5123223ec26c81ff03f6113418c8315119e25644c580af0326079418e82cb0e7a25d40a282d8889b0d0415081ab05c226d4146886701aa246447d828f13ae17240ff801903f213e428381fb0022277c2dc85a5258a3ef44678089062648444c58959059625d21a0c1ab051a11341a081f903f614141b8837327524eca282c1f903f614141b7855b1cce395c11994e48ab707ec0fc855b233115be11c8faa8ab707ec0fc823f29c914362b385f28a0b07e40fd8e4c89ff07b403a873689ef513c248440783fe07eca27850b09f2141c2809211214a228a1bec1552a890d060d5828f09ee13fc0d5828f09ee247447f840708ce142c0ff84f903f642944bc850506820df41b986490d250df6233918d06f9141648e88ff003207e427c850703fa0044044889f00ea0ba444683410b7113fe23a89e289ef13dc27f8319098222ba27fc4f7097e249227bc44d03560a84147840708ce07e427c850703f607f427f85b90a0a02b405784f70a1607fc27c850703f6140446c831313222584165897f289e48448528fb713d1141627c850703560a3c2dc82e10a1a07fc00c81f903f6004426385a51f7a4a9404488c724220c4c282450d89f2141c0d5828f0b720b841508401003207e400f81fb03fa00444dd80d5261e142438f85590ace1eec72689e918a602241b394d306f20a2c1e781db018a06ec0c545098dea1724917930e89ff0c6422682a1062a130427f4505930e254c165896a89ff142c0ff84f90a0e07ec28088bf116e0b2c45d944f242242947db88d4889b113418c84c11151113625f8902880f06ac147886b109621240fc84f90a0e07ec0fe8407089a21c42dc84f78b4a3ef4727837320a208ec1208fae889b0a84424884b0a1607fc27c850703f6140418a885910a60b2c42a944f242242947db886e880f212c0d58849003e0044a9e80c5079607fc0fc8319037621c44298203051e21ac2d2954107f33ccc1588fd087cf1124430437d88d2270a1a0c31512ba0b2c4c74337a03a427c11b8fe08667406411b909885430fcc150432383f207f434e42a183560a841fd8322866307e40fd832d9d9a3ae411a8e2e86470ff4170850709f216eca9e801f074213e400891291df50a861fe885b03560a84a0a88c3004607e4008890f015e253c0a088ed040604c474f42a185c20a841fd89a485c3039c2f1951a8543216c0ff80230032007c28381fb03fa00441d0899509b2172406a82a1289e2664170951b2a2e1b7c0a281d502a6139c92a8311111e122c4ce898303d226a418e86a1032e1bc4a5e42e183fe07eca2789990046006400f81fd0022075c0ed82e10c9a1b7432e91f124aa0c444d4888f133a260c378814903d20c74350819723550a864b384e710b6008c00c801f002211fc245848d133226a44478655029a1bc417681e92926253a0bcc12900ea05e20d5c90711be0a8449481ab065a24b2150c32310fe07fc0fd944f126a05240d5892d004607e40fe8011214a0b6c4a2864d08e60a844a38319116a04e44938907032604a41798f27249a098c7a242a1864621fc4a2847302920a840d5892d0d361bac198894106660cbc4834333864621fc26b81ab125a0c7441588210fb61f942e4893127720fa449e4331864621fc1508293109e237c0f4807505ea5002191c1ff03f60c8c908892886470c8c493432f8dda169435d432383560c8c496432d924e0b2e14b82ca82e707a403a81728543249c15089470c6e25140d5892d03fe07ec852892906470a5c48388df059707fc0fc82e304063f0a150c2a1063222d2150c927059621fc1508945035e008c00882f3025204e40ff81f91ea60adc79342cb854225140d5892d03fe07e40fd8927242224a448382e7052e3f0c10188de854307fc0fc892705420b0415c82bf1f850a8649381af035624b40ff802303f207ec008814105423c0449482971e4a0af47a942a1835624b40d78023002221fc09c81ff03f6) (ReplayFast.packedGroup 6 0x13be1d783a91bae0d4c6f5836719b60d8c70b86090bce34e427780511ac113be1af851909de15ac30587ed224e4e548ef8e0a89df0ca40f885190ad613bc3f647eb97ae18dc5ea46e78c0e1b9a3cbc00b27211b9e37386e10eea166c3c987970f7237f41d48dd68f730ed41d78dc68f2f012c1ff91ce8f271e4c68683b11bf91e4e1dd83af19f51dd626e84e123264fe43ba8dd7077633ca3bac3b5076e34323b8c4db09ba368c59e84b316a11db632a944c8e13402436dcf1f04c641522adc5b10b6a20722a1c03f256d142e285847508ee2a0a285ca7f08f22f52224c47908ee325a1f8d2e5023243bc780813e86034ccc12289d282b30fc40ac845e85fb09dc36883008043008417e43e79d723be415b8ede86830b047a943218d4e1b1217ed55503550b8632d868e83df3ecc1338fd0837f099c804402187d600820cac6f50be502568a383a480430b840ca8095111606fc4c58021062a156c4ef41bf812a065426088bf00420c5446584af11b106560ca8095111621142608866832b025444581ab032a26d448c88cf049a0794057928d24de4a020cac09510d6223c0ca801911b906560d5824d29da02bc05983f511850256435888b03560c4c18c809510e224944c889bb13be0934a7680b307ea26b204ac31310d6222c0d5832103fe07bc0fd81bf032a26d44208919131625642e8824d251a1db43c982fd052e25d4a278341089a26fc44d809513b5065618981af032a00644744195832a130c1fa8994832b1a6c37784d303560c840ff81fb0ba206543b987e7251a09341f38915289e242ca9588dc87cf142c27c85070a02193c32a8923089a242a0cac1ab0ba21a6c37781ed09a6034c19087db0e4e1e6c257930d261e460c98d9269098600ac02c819507ce11243f587750e110f9e3a883490a864d020cac329012206ac0f787b10f5a1c7400487b7017206549a68797060106fe0d5832103fe07ec42f88671096216442984d90ba21bbc34d824d251a1dcc3b687710fb61e6c3c986db24d20bf41808297037e2154272944f07cd1c2644981ab263649a4946923f269a1ee438480192461224e98d9269251a48fca95934d0f721ed438a87ab26de11c43a8486b911621ac46989d7063212fc4f3486b90d6222c4eb89b9098e279c0d58315123a263c05795f09117222c1fd889311a613344f3489387f621ac44588d303ca26e40d5891d015e4a0438f918f251a093418a898e911f0064478488b87e6007c28383a12a7a0c64ac3888b111b006477d88ec911713e4a80488986f25432443c5290c91221629385b891032a4454a846d1815019e035806690ff15d42b8819890fb123ca91487b866206f232fc3cb239d0396072802687e311746be865f05510f0e04f804b07860324298858d07e216ea43cd37d068d21d6371868c90df013c9964869a71a48c2431c02d2739153e2a793d690b744bc9e640138026574a42bc0132bb1070e00981c290a3004caa946ab80261aaa424c0132ac9066e009819a9077004ca20434d80260d3240ec0132a510676009819c8fdf004c935473f8026537a05dc01301751c0e00990a88bb7004c2ed45cd8026356a2e0c01324f5143e009913886eb004c8e4433180264ae2191c01324250b2e009881c8537004c8d2429380261fba127c013230108c6009913c843b004c87d4207802643e2102c0130b81009e00980268333004c28740238e7e2cb200cc0190046242417181990a1607fc27c81fb10ae404414b82b7121a407c18a86488033066401181ff003207ec008890b12124844852887b05de0814149884b011201d47304205804624840cc81fb123a55ec2b3901a833306640d5821b043a008c0ff801903f207ec0fe80111076242c484944f122a4844852884910f624844de890d08e6081414980891096393419894e500ea0da41ae8e6d1cea394c73e824f011e0a7414d8d93040d08160d5821b1216212448681fb03fe4294490921110f6513c48a883b043a07e40fe891d2af6159c378903f20ba3bd47ef8231049e023c1024207840e1c0a0ccc1ab0436008c4858023121207ec0ff850b003207e427c801f00224844852887b0596022442580c5262e01d418c864303310b2e0fc84f903f614040808e4d052615e209cc26504d23b2a011c139035609bc0ff81f9003e07ec0fe801100464844191829510a2086c1658375062603142e68853116e02bc75a8ecb04ca3b422e6c20310ad0dd64a6820306e90b2e0d5821b03f607f417c824d0596173480582eb0aee2cb2428c1ab03f207f44a4820310b625941268fb510a20bc42bb897c90b70084189831512e222ec25d897e8647008c083832290af06ac0fc81fb04360b8c7d1484d9d6a216c7d74023835609bc0118ce08b9b06ac0fd81fd04360dd410185cd201a090480543758356086c0fc81fb03fa3e8c7cf82e30b99008e0838139004607e427c850703f614040088e4d0c0a41c42bc8319091e05040c74139835607fc01184f90a0e07ec280801110ae21341ba88630c0a41c42bc8319062a429409c887510ba086c21a8f3890c72134083884d06470414191484d90ae06ac137801903f2007c0088089052a18144318323018a0c4c426824d0b9a21644a8888a909b07e40fd81fd10d23e7a191c1f903f63ef443181fd0646213411c886d9d6a216e1338f9e86eb)) (q (ReplayFast.packedGroup 6 0x6d40f048db8752499a462c0411189236646c8f91087a3dd246cc425084e3df246bc0a503c1235632e868c91a70e841cf859509490b2e29382cb0ae5161e29793a12b4a186c30e85870b71234629786c30c0a41c42b9948710e255fa467c35b06e2118a466c3151861019e03388cb919605c40b58f269197394c0b68e3a80cf538472b405b80b6019a464c05b256d150e02d85428a9f016c2a7487b80b621ea2c3c05b0b0d097e02d825e839b016c0e648c780b654e2462c05b226d22fe02d9466917b016caf148bb80b6577a45cc05b2bcd22de02d95ac8027016c009479d80b61e72343c05b0d0d22d602d949e9167016c9e045e180b61782455c05b1acd067602d819c9153016ca54462380b6188a453c05b2a5d228e02d95429143016c6c0489f80b6453a44ec05b1ad1226e02d8d7a9133016c947489580b64baa287c05b0a1d048e02d81228663016c198489380b64a72030c05b00c10a2602d8288911f016c8a5488b80b6477241bc05b106d0a6e02d829a90e3016c8a6423180b608c208ac05b02291ba602d86e883c3016c0f0486b88f2515a433cd710315218e02d86232579217e53d847729f5216640e868e90ab016c0fd86bd0b6247740cc4853ab5e17d2425c21b29e5211623b8c4090830dcc34847fd8e8e1de49c142a38c320a8a3dcc47508d631023cac4f50af11e4e1b7868e8efb2ac43bac46915591dc627e86468ebb09a41dc931c8e1f00bc02b823500f51b96181831a8dc3099498e46cb80164b1a270d21517922f5226fc00b04591376020814089b7457c117449585da0bac9b743178a960d4217bc27b0529087e30291b083bb13ec92e41d9888e1d420c4c1050529016e0ec836503b20c5c20e84290312016c1b183c91a05076618b8425083a10a410f81d903ba1b946928dcf027a36b40c28cc506de34e417b877d047a08646a682df21de365c16482af17110c5e10f93e103b206241d383171b9610fc2188d311c0604f46d9818519a20dbc69c82f7080b1f7c6c24317843e4f840c48d0706ca0f2402d8cfe843f1b8418b821f0d890c5e0ec84db09ba009418b84ab096a2d7218bc4dd09b600945ab84bf16a1087e202821f27ca0c5c2209428862f06246a1843f062d10160c48427084a0c5e1e38dda843f0624707843d078e372a0efc5c90dea4a6c92841d9880a0c5c0ec81df037a10a410f93e127ee355a10fc317043e3472202c77109b6137420284bf096a311c1018bcc880b1dc426d84050632313c1018bd6880b12ac3b884dd080a080c26e831917a1101618c8c4887e303542e485a523510c5e0ef84df09ba503c698951128590a4601c875c843f07640ef81bd0312087c220843f0792376a10fc21f1a8610f41b48d24842b020c01341df842a077c0dd829127ca049c02d8cff19ca34e426e84ab084e10946888cf305ee14d40278219046e33bc1f88b93055e33aa148c1df0376101430484bf09563274234831709c2137464a85590312077465486f50b92065440587db0d960a441b4836d031a2b8a18bc4e109ba32542ac81dd0b3a181465485c90e5a02fc57181ed0e1e292a0efd3e50376049c3b884db09ba077c18b84051b1e016c67f84271a221b0c24a8cef0f26311a202d3e503761dc4202841d084e0dbc6818e1b0d8648dc70b826923c510169f281bb0ee233fc1b78e030866383c36192371c1609a46ab41dfa7ca06ec09384db03be10146278cff00b636cc3ba8e0f086610f470183691b951dd69f29237110e355c31082af1b39077e9f281bb024e136c26e84b5188e18ec189879503be1dd23cad3e50f261e54707841d084a386c1b48dda8f2b4f9491b8645280a1a248f182af1b3a10746d04793824e363c02d8ce51a220abca028cea83bf077c0ee81d91b6633bc6df841d00b61a246db477186321e4c25a877109b6305a3c9c77109b6137460747758c8a36fa3b8c4dd097e12ac18c8c108e23446c960923e8def12fc2558c10880b136c26f84dd194210146534215842a14b46c74495892a1bdca03943d1ac2099c6a346f78f2a09a437b44959a1a339467f8265092a1ff237bcd53092a355a1bfcbbf095e2eda0c4c18906fd1b9e23484771591062626d81890dce137463d8319096a3212373c18909ba0c6425f84ab18fd13be0a4931489a307ac179928286ff062426e877106bf13042558b3a84e7140c27a85ba831309cc3ba81890f2509ce1d483af076206246eb827319e506261b287750dce0ec427784d109de1dd437383b103120d4c1398cf6831313bc3ba86e7076206241b38273196d062627787750dce0ec469c835f03120bdc388802d047a07cc02c832909b6138420080eb00f21c3489393b506fe1bdc13993e6831313bc0c4940d043d062627787750dce0ec40c4836304e6340a0c4c12700de077426d84df0dca119c345818915b113be2778775a7ba1dd2373c6e70f271ee46e38dfd076e09cc67d46e789de077426d81d909ba0d9c1b18ccd1bee09cc67d805b0362049c0b58189037a29942568a6289df0d7c26d84e1139a1e4a1afc4dd09c2179c373839d09de182469c86070f2637f43dc851306c60d4c1b38df71bba33341af8243270a354a1afc0591a720d7c2b587ed0fe6449c389939510c62b746f944ef8c0e138426e86e7073a182469c83a9075e1e4c6eb836719b613bc12193851ac1) (q (ReplayFast.packedGroup 6 0x21562da885489df11c4277491f8772247a68ed49126e9154e2a99134869b20ec1a6445b8c523472156c629055901ae035845a9b471554374491f8b02247a049c1f50125368637892469b3b26f4aea4d9784d251fa3a0c3290e810f4e11e83d2852315041484d8f89922d72113d15b044e51ca6c0c00d232935ee6bd84352b9935ee85c84411eed35a66b48f6308464202488c3ff004224426b4c41f08723da26b3cb8d14ee0b945cd49d593aa07ec16c498588522614859439f873a0e7c27d8d61802a08b26add1db0951355e16c82df03fe25a23f7d4850fdd1f8e8458e8100b2426c7408fdd0a3e1c120d3c01d034e1f8a6a9cb8d177e2e6c5d482ff1779353673d83b91d09351e5d08bd7172a2f5417f8bac9a871bac31b867892230c8c4884d399a7238cc69ec3ab1c7134e61dc83ad1d2534c632795a686fb12f41be4489824622da1bec4bf09822d0a1b0c37d02aa12241b0818c9a4b196c34846638cc61ba2690c04726fd347618382a697e3239c1164be197e2086c5f04d11914e4ab2606c6a70dd1302e6068c1508d6302a606c47508d23032686c8ef27964842683d19d1cf5340e7ee909904863a0267fc3bb1df133ee11f82331ccd33de98884170d651a2e445822a84bf197412f868b0ea61afc31f8323114533ce8c88efa99df12d4607421da02e08f473d40ab83aa02ac10e4ca9898632a2675c41702f50ab618781210559339600e93c299b7035c9a04cd197962a142388bd6999b0d7c63d84b716790d7e25e835e996f331465b8bb8998b130425e8af6996f2f3425c8afe9953133c57f4ca7a07e3bd41318fde994300ec74f4c9da02e3f5411b908498ff08ec1208fa4905720ac75c44118822451a63ed0371dda098c7ea4c3986220c6a608c04711412d5e2558b5690c321847d74bd189c23b625c9c03d0a822e4a5e4c26504d23b6a5c9c237124d249611e892489bf084c88484f109bd2d4e27892289397272c39f46fd8a4a08d437e46418d7e1902571c207004e04540c54adda10e3bb41339036959355e456c4a9193ba1a7411f823910da3ef253dce99047e4002531ce2f1ca609a47424a4b84d2421a4f5c245047e41444f4cec504ce3efa4f3c25b12ae22d24f2c2132212278e279800d074127865cc8a8505e62f724efcfff048a395a4eece4f13ba099c63e49dd9d72099476949dba13658147ee49d982aa19a22a4c5490cd1275e0f48a068817102c1b549d592d20b724bec969204125d64be8974814b02949c549d3a39a12a2488c59b03311ac6488959c8d5b1ac4356887e93a3149c4dc49cf8a4e16ea488c911236127365d6869b17ad272e023818e93931bc433f49c58a421494a6190089387229c32348598b1e34f442c48ff91fe1ba24e0c09f0b351c6638c84c7095e2d4a4dfc6e30d1d0496092915a92a3254445a49bb8d8614bc4dcc8bb0b7126ae2cb89aa936f047448446b38d664a8a4d9c09d0626096a4d8c03f263e150a4d7c995114526b650982e513dd255e00a89568d6b128c35a48bf837222a445f800b019126ae185825c9353188c8eb49a7898a2c024d2d5bf08c1268e0a39346933f3c543388f18933b0074074499b914e191c27886689333239c1144997a856104a1aac3551461265636e830705b9264e032822e93233f8c7e182b91e4d263e18a898da212084c006941092bb3f844ae8f6e92874424109800b1285262e445822e9313079c0f28a16930f1ba44458969045d05663fc8158930b10fc46c4663a526198c0cc410b85ce042a47ed5dd11fa51c4801498390ae21d2180c67106012606130895b89f6256a0b6c9411c9205b474c497fa5f64cea4becf0d1c4e05b471a497b92da18ec7b849798c4625de09191d692eb3c3471749739de619bc77a4971a9623e1a4b7cea71d620eac754496d887e1104844496b96c612fc5ad49698cca19840cc496784de06ac12a8309040e07824b2c849094d05869d280c902c222a24b0c5950dd1257615a905e92b7140c33449598b1e06624abc01d02c1254e761816d1d3d254618481e0929f1b04374494d997613cc8a946a38062145c9ad45bf8b7e1a8c0cc494b903a1a324a4c18103c1251e05393c2928b026c062494389e208ba497c92f0b7125060b881691f290f0e1e195c6927f1c5403e493da14611047b7493b845e066c10e81e092731b7434649379f4a10947d449358bce4e0a499c04b0792473a498c53f124d24be40e829a925b0f84200492b8a620f1c2dd4929914e0662493c517232d249602b8541270d060e0c181e09247066c0f049218232009a48ec91d13e604c44f6491d825604bc5004919840e062a48bc5d125ad245642484a492231b0444d490f85760afc80148f991f22bca102c20508bd24362c79454816f00d405b490b814e028c44f490991320aa2483c49f120923ce47989071e0e098c824490784ca09a476b49058b2a0e9224ec49d2c0d240e35584a692031a9c0d648ff8d56218a47ed5dd05820ad483a48f99732131c5ca48f79f9a0ac479748f5856a0aec82d48f39d7a3fc41338fb88347069c0d1802691d7011c0bf88a911d6031c0da806091e3029c1d148ef82a60782476c30322dd23ae01088a9008e170406348e981c60a2a473c06900ca078229cc5392225238602c824511c1239628a910091c305a4016807a91bf007409f48dd9142) (ReplayFast.packedGroup 6 0x11dc977427581b21df413a40dd81b609d42b8814301b22a5444080dd0eea0c649f4813d00ce3ce411a8e408f170dd414a46ab8ae215d435584af152509d606c82748efb22043bac8870c3e0d64ab542758d1e196c44040db81b209d444040d981b6036434994d3237a0064ac886912562229c32c8e4d21ee262c1158377001609ec29a881d0c9244a42d883bd0b3511364f5869c81b30364226877d108a2ac43c5844d01b2050c2ba857111061a0c3be8845156226e410b8fbd01ba1dd2422c2e908ee30aa3bec44d110604943be8883024a1134422483b846638f2400c5710aea3eda226c8830d0615c42ba814301b20b8c177844d10ba2af4400831909822972400cabf040626e456185a51f7a43dc8e880dd05023fc41418ab911fe111c7fd444d81b20bbc44186830ae215d422688010c7a20ec42b88a306ea056c18a9447110a055c2154801889a1a0c2ba814313722a9436f815b0c4221fc1ba85db0b2620045768295089a4f2c551842b1f7a2a442d480bb15992a8e473925a9003050c2ac8aad15d22a8c56b86f522e620048c7923f043206245484aad8b4a3ef492d93cb11cd2a962ba844d0ae23eda442d25b002e5632441c0d9122626fc34788a30cb6220c3be82e9185611c461448839146196c17182ef1bee2af22b1c2e311460bbc56184af09862aec55b839102f9101e1fb85bc84eb0d6476b40d984ea4ac406c85771f59036606c84071562158c3c5c3190982296a2b1c0d9080e2ac413a92b1156a158ca6991bd1c9a20fc70b8017098e4e0452d8d75095e2aba2b1c0d9080e085c13a92b10aea1a0c2b889b91f7a1df409280dc880f11dc13a92b101b2101c18c8b29027a21140958067107e0494720857101ba08d479c44079896313c2d28407107e2112203d2b10aea1a0c2b889b91d0a3ef403a8a31051a4744113d25b2916239c31093ca824b15d420385572af2456c0928461044e500c2ee86ad10e109d606c8913137e1a4c2ac81430aea15dc34788a30c9a196c73785631562220c5528aad103a0534442831914b609d44f980af0a122aac3c582d104320cb4553c3e301951e2e3c588070bde16743624275851a0c5454e8275154d221655a84c714b612bc2618aaf25d22aa213ac24d04e9158e347865b1089037687b939f00fd036606c80db8aee1a4c9588fac81b3080c06c80dd2562394c00c80db052a2214a6991bd1c9a3f7cac8883f0d22229c13d8e1721ee3ed400b915f1fae07d49c082a90a6a0c9c29f8fdb1f8620749ca84470c3215ec3d58adb0ac61f82442c203003215d42b88fb704fe17741ba8857110a187c4ee8fdb08464c5c79340db81ba036c10180dd256200642ba86830ae20a344dd8fb7201e10d4793500f827a0c4c0dd949713b93ede3418fb681bb080c06e4fe5836e239a06cc20301b20376349814308663f8a06cc2032562232c06c94d3237a39349b48e1681b74ac47d540d984064ac400c8e5300ea232c2ba86830ae211dc06c829501b618f41ba829a81b729344dc954114a103662b8857525623f9434180fb01b6036406e823111762774a5189ab10e13f9608a813f009e10c47ea4fd99d0605ac7b64a7594ea0c4c52b4899a13a582445182c111320aa408c8f6a9fa30c0c76c4fb988c243dc22e845f0aaa4e7a3f9cfdd1f72426a110c02f0322015c2a087ed0fe6440c3898221235e01e27dfc65b10bd3ee613482651de61cdc81e4fb78536229c4434fad9c9a46f4ac8828f0d153eae72691bd2b220a343454a6f8b4a17ba0e4c3ff1502131c52b8313051a29d40e48a6e9f530b9445183191f4b130457a47d58faa02fc40786d1065d3e1e2d2832f235a17ba7c1d59117410576abc822900da08ac0ae953a9eff14ac1098d029c5b38b44de8a9905e22a227bbc8a31e7a2a2e7bb82ef05c62a2a7bbca6d05ca2da22b7c56f1cad3dd67a982e526093d4e5d185a5174d3cf65448b671e1f0ba45f14f0d82420aaa722c735234d2d5e4de82f11c89043e01284bf16ad0436086810f20dd3c0e7bb8fe9056a419277ec431086a5842778c4311af5375e2818dd68843108421d8f2c9daf12146be4aa195aa48fc55042758b9609d2769c41711b124be2938571125d3b2e098812f14bd1b9e7f78fe908423f9a236c6e718f211b456542919eee408c14890b49d7f21242544ebd83720782754cb2d1c162cb45c482ed14e12616155948d1155236646c844113093a9e445925c9d27517453b4e03a1da380c1d48ef09c170bd47054e7d9eda3f7c15a905c92e30e84a05496f92de25c41d983b91ee539ce29788bb0d7a16e2737cc4b156611c46214e618b220e7272fc6bf0c91122624e84889c9f52bc090c121023a0782724c83f10bd39161718ac09c7326f41728ba49c6b159c5674e2d96f24ec45364961a91a229a2c8c59112c1389ead183a49adf24146b788a29c37064428c93bc9c2f228c4c5484588da2112707cbe516da0bbc5464e0b85d62a92701d0ed1dd937ce01e8df29bfb199492e4c6195ce0ba46304df788d22ae2650c037194137ce01a80391d4d37ae4ad86e88f2b13f43ca4ddd884a43426edd1310801375e27a85b89b9f44949984dcb967e159c5a04dc7a366222a6dfc4f12ab51fbe4b487ee9b6f003c8f44db3a79e306230ac615165936b66d683a907623aea6d6cebf076e3f9238cc4e30e31)))) (q (q (ReplayFast.packedGroup 6 0x1ab484c82210f3218dc15b82c1174e268ca1742218a56084c7ee8bdd0442169480c909b1f724dac3fc96088e5b1bd40f5852b04263f7439683190faa1fac31687f311ea200618a933e8fe74434a2b8b9e8fd73f7484e960905820c549698f6a8fab1304581472d8dea07ac29582131fba1aac3968799a13a4dac6a7909b11ea515c7a9472d8c6e0adc1608ba725962f2a356c52b042615e4ace87f311351aae25f8bdc85372e5453f829b06322bfc0948563827a3daa14dcbd3172a1fac5eb909d0b4a4dac84d422780ce142a0e4c31914ad064618c8b02824b2f541798a7e81b3036454182e714e503661798e3881772cb45ca847b14e1019e33580670d26534c8de92b1017603647bb90991d023f746d892870e8e422c3bc81912032564487b40d981b204941ff83f503922e345ca8a71142202cc25f8b99063204f406589748393019ca6981252a460fd432e83ff017646f406c81c9135a0a6c1138fa9063229dc09e80cb14ae02cc0988eac844f089c4408a84844f0b945d384c317350726a91865d0cae1a4c9588fdd29a61a4c113852b0c91049606c8125172a12fc42f8b98824b019c8de94d301b204940e4831905363ea442241c9824a02ec03386930c5a534c06c9591114e3dd414d856315022a140e489ad2a4a07b43ea4563a5624e84355429b94fe0b947c141258176019c34992b1237a534c7ee81251146089e18c813d1ed623d418a88c682db46f4a6986911146196440e939f04ae0a7a092c6930a56534c453864881bb375c9d040bb80ce0364724406781b215642ba85770ae2158c09280dd00ce2e544718a71172e07ac113868301760a6c2e19424817715d41138a710aee2e5c5cc85a50aea1a0c4dc816d11c615c435680bb10011ab60a18b8921de41cc164902f2a6247449cf827b05020054146888f1db1089e48988e30d1e207406d831915e61b142d884c51719036e25f8b9880cf037409285630286036411380db063204f444286830ae215dc03382bb055e391c7ad89bb128207fc400826510ae164c7a540db81b2158c09280dd044e18b42bb855911061a0c2ba8577137215c40a186ab290a3edc05dc683290a15d42bb89b90ae2050c36f815b0c4221fc1ba85931db20a5407d80db27da345c05d8e4502d91aae7ba900102da0abc87790728b9b41cca028d171fa1089e2bb85750286156448989bf1146089c18c8315118e04f447e42279eea1e642dc85bd0b1a089c53f8a85095e05f453e422785ca2e845d1872d07c62e7206ec1250ac615c42bb8575028603647408fdd005e03745ca8a71028603744718fdd0ab21ab434186ab044e26e431e85cc8d5b238c84e868f0a46207410687450f661ab442fc3190efb130457946ad972e2e642d2909b0e5a4e242de858d207a0e9c9ac908e81bb3f7406e86830d561b0c4dc46ab9fba1fcc84d887104d20994779903d013a1a7e13f94a2824b036435686ab01b21df418c869f10be049443b8885908a29fa43bc2e508ee2e823bec6ab0ac615dc2ba81430ab203643be862d0d0626e443b888394fe2a045428f87098e1a6c53a48778aee05c443b8f7502da396c87782af1ced21de092885e8efb244c4df868f1146196c43b8cd1103a1df453f84c7095e295c53e92e91103130c53b477d85ca2e842388b9e8d57036435586ad972a11dc53846ab8d560364356877d10bb0c64422c4c114ad1df606c86ad0d561dd625f8a848d5b11dc355c0d911f629fc35586830ac615c42ba81430d5a0c6442b829b027a22ec2c9812f00ce46fc1328f6e8d5b03642bb8bd314fe1aac34185630aea26e45eb85a51d0a05ac7b7885f024a43bc5d0905f052e2eb4189813c8d57036434fcfbf0d1d158e06c8b75044a0c6413ac4c115e1089625f8b7a81bb244c4df889881b3036406e869329a646f49588d031c9a3ddc00c82192b2243dc1bb8fab1f5a14d4348954b13160a5440e800b04f6192489485b107923b6206ec0d90ab2050c2ba85770ae2037413a856f03f60894a9891d1273e005400b8065050609ec14689090ac61a0c438829b1ce61aac53d8ed90d3e085c44788f68ac703640a180dd04ea15bc112953123a20a0c146827b00ca43dc0fd85770aea244c347881d0ac60c649db8ed90b1a16c449645638aee15643558563156227cc5598217298a54922b1c2e30ac62af2355c2ef05d228a46158c2d185e54949228a6e844b03640a180dd04ea15bc0fd85710aee15d432e868f01b60a54112828304f60a0470b829b114e1ab47398a7b1db21a7c72b93171e1a3cbca708fcd0562085a34fc23f0d3d09d62b885770aea050ca728fdd04ea54c48e8939f00ca09ec81e82631de63af414693b684eb07ec0a1865d2c1e089c14180db0529089e14d887113721fca06ec0dd04ea03742b885750286036474094e503f654c48e88283002e3edc7ee828d121258245448075143903762b885770aea050c06c865d290a037434782270ade036c355863d0f160a6a2b7ccfb0add1aae0a1865d0aea15dc4dc8a7b0ab21dd454d89f1152e563c54386ab10e2056c31083748eeb0bbc5f58d1d143a1bd403a941b07c62f9a113cbe905de2a5206ec65d290a15c42bb857502865394b0780db052a0a0c7db40db8cba0a3411340d981b2036c692888081b7036406e80db04eb2a2c7878a8881bb036406e82750632) (ReplayFast.packedGroup 6 0x39023ccc5f50c551df67b78f4504ce3a922bcc5290af11ab62d28aee8c2b164c2cb88708a9740fc736823d2015102e77a8e2f047a3b32142c3cb274508864d59355292e0a1437482d712a1085e0dd813b808e102c09d80fb81f604520e4c5bd2a1e43c20c8c6c326d5049603a81e912a902ee1758abc8047019c09280231c5a02ec0c886091efd0646011812516ea0fd4096c4bd16d902ee033946b004704941ff812d0046088405d8f7f07ea0644178828f13e62ac4554856115390646092806707ea04b457384bd159d02ee011812d024a019c5418a7f0de60ffc4f781ed07ea0fac2728a77042e29e2011c12500ce06440e4828f01760bc47059579004502ee56c80bb2af203620e4c067025a06445968a8305c62b04092828f15910646096812500ce0fd41f5819108ea019c09283ff025a0fd41f581910392182455889f7159602cc2a58211256217364b98ef88a970ffc4fb8acb0166080c75c860701963f842d4822786322ba20e4ca7f2ba2130c54284c5039106461ff8a8315ce27e45678ad501664c3c38f918f0c1206448db91090422084c00684f30a6625c20c8ce4d051e0864550412d824a0ffc033812d137a0fd41f5945d03220bcc5ca8a11171e4ee410bc0b32be906465ea84c3098a06444f0412d825a088409283ff0bce173484c83f507d6181c84d826904ca3bcc81e913f1266423c1bb9083075e558c5c99018825b0494033821708f204940338b2d044e080c09691b722120844109800d09e614cc1fa83eb0742502c356412d824a0ffc033812c844318240924217937a2b6405d80d9051e55e2096ce5308ee47da092c067024a38b4096820128d61732096c067024a38b40968a6d15322a5c2b382170a561e6484c412d80ce0494716812d044236cc6818b76844304b403381251c5a085c74085cd2132340c6d88b7916ce2dd43a2912704424ccc8458353210612f498e422183d61bc4a4a412d80ce0494716812d0fd6085e033812528d505ee7de8365020a341c1dc832c825b15645bc8b6716ea07ac23d852b2b7248342a5901921161a8495d8868824b019c092812d165a08845598ab10ace085c8db91092562084c91c800f09ea1854754817b0ff2475a30ad23902864ac48db877c842f019c0968b2d024a0884559856715621fcc75482170ff218547ff8845847e3a5a3fcd5792a0e35f41468aab067e462c4f9421795621fe42b7920d0a4e14a453d821706320c8452d84b1155d1fe6754802306b235f23f9c067025a2cb409282211566159c55887f308ea42623f9c12500ce1fac033812d04422ac423a8b2c8443019c0968b2d024a26f41108c4b08f614ac10987991a0508860928067137a04b45968567044208040a192391fb21732110c067025a2cb40928567137a088484c8e4d1d06008c23d8fb900ea05ac5188f6d10de0ddcab18105194d08860928067137a08843f5c52b0f334834a72422180ce04b423c8b2c825b04940338221025a26f41788aea825b0884092820300ce04b42e6429b862a5022110c067024a088417889bd15ce0a6c18c82f1098229a2321d22106ed0a6e0338125044226f41788ae7137a0bc425f8aee8443049410180670b9a0a6c11091b7221208449588213028648e4006800f09e614cc3be86430f320fdc1f68971159d1e6627a831923823a9477c82b9288e3b7a3bec5670e5b421485084431ed9190e8db82130a664ac410185cd00ce2bbc2d29087086e428a110c1250406173414d82210c8617342b18f2708ea0c640988a648c87049410182210ace3f7c033922b0c723f8a110c1250406173414d80670442190c18c8a69040604c479346438ac608861018aef2a824dac11045cd8a56084c7ee429b88f20a6c2e686428d5b11dc6414643824a080c46591b7042614cc279821112ea442400680670c860a341fb83ed255e0e8418a91bf21d2319c1268c248c870c640928203119608444ba806708ee470a2e6c29b0ac70c6409e44d1aafe273a14dc0670c8a11e423b81250406019c65785a50536084c91c853325fd0a6e0338caf044318ec7f1412580ce0884aed8125172a0a6c18c877d172904960338221024a089c2688a830b9a0c6452b856325621ab415d82b11f9a0c5432146ad94ae04f47978315055e3d6c321c4b123ca29f22b1c31914ae2a0c09886430ac63e5c91c90028ac719c42b19109028601347c94643857a190a2e6c9e10b4a18dc35692b126d6400415d82af0b9a3e52356d0db1bae1ab47cb9259121d1ab69ef9003055e41d4a048d1706063c64131904e89a3019c110812505e6134418c87d48c8704f47cb4563857a04f479744d1824a0a6e25f89e08443089c033829b044229c4268831915e604ac2b144d1972e2cb45cc85a521364dac31a909c8443088442e8a8115062a142d2863721364dac84e42218442134418c84c1160113465ec852b17b6131c31b8b01213a12bc3219567179d0886110852b04261ab426886672af2155c6be8283112e1ba2268c3190faa1cb431685630252134457d472d86323f7484e82c10ac51ab629582131fba1ab484e960905823dac68b8ef304c609a481e938921351ab637a852b2736353c4ea88f5028a4c52110c22117b21bcc5d1865103d6051ca3c42218a56084c7ee8e810e5a088418c87eb100223d42b142218dea07ac29582131fba)) (q (ReplayFast.packedGroup 6 0x974a4b8dea8a1f013c87f406b80d600641188023231a063c1fa850e8a8f13145b6450fa472138476c8437998a2dd218bc81f063501ae1478601004606344d586e900d6063c9038115019e0ddc02781408463008c0c781bb034f0ffcad0412d82aa35f4a9d822e819f033c30481a70046063c00c91b9025a06340aa88d107ee244c2de915704e6356c18c8cb6825b149c9038021052a43ac0c688d110b205444df95310515033e11886090046033c1f69207052a178c0c695bd0515033e18b801907ee033c0968b74819f10dc18b802307ee069c2ba8571031e08c40c6850f06ca151c3df814f02aa182400c828d0632033c72289a910e252e22a3c137111a1c0a21bc3170a1e069c2b8857507ee0d94011818d02aa053c0d382310c12063c8fe8019051a151c06787bf10e226a413a8ed91daa10dc0df94b904d25602290c521037d151e13a8ed906ff3bec1bf450f820a0c5e1188609034e008c0c791fd240e00648dc8021052a43ac8c6826f031a0544a988317053e0a2c36f89bf0a8e43bc94f885710fe1854188831b026e1c0cab39509074e1a3c1b2850e8d1f1bdc5ba450f9db2277434e88f31daa00c4ada870d0e2a440c3d393cd1b1224da1bfcbb908d22ed212bc00d028108c612b8023240e063c0d386b10c1200648dc85710aea0fb41fb8365227e0204287824b03fa0a344d582310d1e195c6ad837b0ff20c6477d837e86f72e0c5dc8bc106f62f323fcd13f0d8a3bec373cbbf098e2bda12bc0230c1206340a881a7052a09fc13d81fd240e063c2ba86e712261a3c40e825904ae1704362831a8fc72bfc25b8bcc8dcf15d42b881fd1f6d1ac68c680228d0716046cb41a78c1255fc3418547034e0a34a7e454996f21b9c5b441a78c121a0c01185c30a921ac48c6818f23fa156400c81a709c23b645ba8b79141e2ddca2986f127dd069e3048683052a520c011818d02a214a42a490eb2a621ac4abd8795031e481c0dd81a713951a0e2a4802321d606340a895310c121ac40c79207231a47f400c828b052a03ac1ac810509c23b645bc8b690dce1f8a2a4c6092afe15242a3827f29fa0a522a4c0230c121e54875918d0a921a0c14687f393561ba2341c60906b20d94011818f031a0544903850f21d61e548c685490d621a0a373c2e716cd1a0e37492dd01520f841e784008adf0064270441b97222cb42378b94865b46e4875889c82f7250471740779f763b041338ffa8033008c0c790eb031a054400c8077108a223c8db902a80ef47f4a98856e8033008c0c68151031e23ec00c869329a646f491b8e171c9900661b288fb004606342bb818f0032053c8c691b90836008c47d818d02a243aca98818f23fa01dc0c6814f231a063c19689bf135205eca6e86e70466398a196d29f065a479c1198e63084a3992196c23f23cd01de011818d02a243aca98818f23fa3ef447d857700ee0064683851d0d060cb41dc803706721e9c38e87f3052a03ac1f683f702222fbc5fb884b17bd1fce28e83b9006e0ce43cf91210aea06340a881db031e09bc6c187f3137e1a3c145881d04ae15ec12c8e250b821adc18d47f3831e15c42ba918d253e3edc13f841f20751a0e011818d031e18560dd814f21c101de47d8023031e01dcae4890e80ef0d9447d8023031a15dc0c78019029e46348dc80770837234448989bf0d1e24bc32b858d1ab6106c043417b847e1fe203bc8fb0aee008c2b8857500ee25c414a818d02a243aca98818f23fa00640a7918d1f7a18bc54883ed0fe608c44df817a84631a0c30a823092e306340a890eb2a6200640a781db231a063c4b888d110b226fc1454971aa6247f400c8fbd0c5e2a443f9827f1f6e05ee4d487f929ba395203bc8fb004606342bb8019029e46340c791b900ee234448989bf0d1e24bc32b858d1ab6106c84b4077831e47f40c6815121d654c4683857702c63ef428e8971052a03ac1ac810502f60cb41348e531f4e01da4b8c5750ae200640c6814f231a063c3178a9104fe26a47db909684b3096414548fb8046463447d8c0a92833bd41218eb8834f0a2c36f86c5034d24b617882e317e523ee011818f11f648e4487c023031e43ac0c68151121e00648dc8e4d10d240ac87b939f1332013c27d828d0e7e24ac22683c9013e376a487c28f045223fe91c8e4c91f7008c0c68151231a43ac0c788fb07fe1e542a4953123fa0ffc358957f051a0ffc1f68105152226ac374889b0bc923ee011818d02a243aca98818f23fa1824358918d0f2a152414a957f029e46e48ed862f152209fc37492dd0616003405486b5063205020d3c1a7063523de2f1913101ce5462471c8e713150876a5b840b043a35341dc823d203909d613a8b74891312240f0456f8ade539244bc0b5016627f23abd4371a361d5c05992008fbf435c74c90b71e2e40bc28b87df0166346a3efc7df1011223ea718897111e399a465d5d704d2267a443c5e3110d22665df84bf1771225e11d82391d2d223e12282392059211668189df04822112443c0e70515102e2059041048a08e4767444d889a2772442c53507ea44a2441ca7f14ae131c542488186ee0fac1a8487787820322434c27b230d217e374854f0cd1217600a81ad11cd0b6e4b482da8ff308e48ce84371f611fce119823f04d238aa0dfcec9037e3f023f5c5170a3a427a01dc0310076) (q (ReplayFast.packedGroup 6 0x44489890f122e24be902868c922f1afc0e64913922618247268023051e245ca0595af13ba08961128b74922f0e9c1ff80cb274a15c40dc8601013e0fac46988431351244e3048e4d07ea2262487c3ff0042174c2ea89829113093444448fb85922e820b0c0c9002a058244bc89715ee02bc50a489d935a28422a3c5810a8d216e42d8e20910325b47b1843d1ee1217e6a68e2e8adf15bc77a42b98572415a42cd169067102ae0ed80aa8f7339c41228239201915be7178eed00623b342a08ef5124e3bb2011c607004508762b783b7076a3bda01dc3eb227d008e304885900761ee4147885f043a008c42e80d8843b0ffca05821d07d60de43f189dd15ba4ac491c893d12da0ee475247e396f22d945ba8a0f0fc62dba42fc28f00762164ad78efa8dcf428480f823d1d0d00ee42c86090f720ffc2f3802307d60fd41ab889d11f6234401d454b8dce2ee201dc9dd15ba48e43f5803b06721e843bc890f0a962204133885e8a971854133854a921f102c77a93831ddd23ee147824b021639345d98bbd14ee2ee45bf928d24a64ee2468d45d1d262aa41788ace919725bc0b48e331a7a38c244ecb6d151a2ff46008bf7143e223e03a888d8de6506a42ec557092115c642e83b50ae1217e81f903710be402a440d09f210e407442fc03b2b85217684383a92125216600884910aae036430483ff051e216418c95a090b3155c05683ff07d60fd40658313037619141088e4d1a8e21645bd897b16cd21663df84c31131207e1ff9335062656823fcc1e513ed1fc60f681e713d9036606c8b571d511f8e37989168fbf535484347bf970e2ec450d8bc52be22f5a3dcc46700211ac6a66847708ea2b3a355c09f01911a3e8428e7b04863f52334d38f28ed1856742901d047a427a2b8c3af20fd031e45480c68adf421c1dd8eec8a8f147c8c4820e89533a1c1608e4088b3188c2094407880e0af41598e50880f39e41578e5c81b30364754437f8f722cb2196cb2d08ea11e455842fba1064c747ee4257802e2172118cb7716f6168c5b641c9961a12dc5fd416d98022db41758bee82a32ffc0928bf682170a3c95740cf91162fc2035c45912ed00462738011019e042c18c806b0b0e1a4a035c06b0046042c18c918d031a05448758011019e375ca878669039214c44dc410b804643ac00880cf031e46e408583ff02da1a4c8de86c321de351461c416d8046063c00880cf240e05b436088a1009e0ffc0c68151231a43ac1fb8273238a1a3a0b6c3ff080e0042085c023031a05448c690eb0022033c903818f00d6042c360831513160a54450800d009e505c8e2828a821701ac011818d02a2463400880cf240e063c0e48081809e2282035c607002100665d08bd505ce2e52008c023002206340a8818f247204dc90391b9223243ac0678019063201ac0dd828d0626020434886930cae1964ad2864904ba13e429a913b0e0501ae00883190046063c91c920723724464875806b019e00640dd831301021a4ca6991bd065a229c14a828b0c92473429a8efb079e2262040c64509c2351c11286150d5500460b68023031e033c0858693031a05540a790eb21de02048de94d323720a34348865904620c4418d81410022013c42b913b0b3508c6118831504ae096a118d5a5293205020b6c0cf021646f4a69869300d6008c9038019031e46e414a90eb231a063444e929f0d22229c0a8828b0cb205b45ba8af109622dcc25491fb0a6a44ea0b6c0230042033c08594d3240e46e487591bd113a0a2c1188693114e063c08a918d003205b418a91cd1ab605043f1804f079e33120b6c0230042033c08594d3240e46e487591bd113a0a2c11886910cb206340a8869304de46340358019063605b429a82fb06fe1f7c8788e4486ff43c489d837e85f70bec5e98a1717ae169477b80af15fd0bee8788cc4821701ac00c802321d6463417d8b7516f22ddc5788b6916e2042c50783f70a8d042e23795250fae1e240858b7b062a2d9c5b582e72941042e32881e702162d9a17dc2fb004646340c7923900322f44011818f240e304217dc023031a05148c690eb003246e417d8b7516f22bc45b48b710de6079c328846f0ade0a34ad789ab096213949058b728adf11bc3288af1141e514c25887d716e61f2440a844b080615bc18a86a713a515be5bd87f116cd0bee01181fd046206340a2918d21d601ac0678019031e0bec146856f062a15c22b7c023031e0064067806b21d646340c6814503fa08c417d83ed004607f4118818f0032033c03590eb231a06340a282fb051a1efc358802303fa08c40c79239019e15bc30a47bfa73625845a985e50cd21fca347c85f06ed0bee1259239024e0a5413f868f0f7e0c548e691310ff2207c5ea8b03174a28645968baf03da02bc0c9829705f606ca40fc4e10c291fe635f88a710bd1efe91c864509c21854358cbd51606131c5ee468f8d1e2f545818ba5193e28645e181e7015e131c18f80d517ba1cf418a8193175d1a3e91c84e10c2a191435f899b0dd118564ed88cb12fd15d60828aa6846302744e5406b87d601ac06786910cb61964011818f0d2606340a883f5246a2202035c23107fe008c9038019031e46e403590eb2232138491c85751db22dd45bc8a0f16d22dc45b381ed05ce18e494145758046481c8dc911921d60a3c18985719356) (ReplayFast.packedGroup 6 0x3b724b3c27d12cd2e1e5f08b74942b3a3474483b31c6105666be8158917727e450a454f9176153a5c0c3fb28952dae5fe8bf7143e223460040c19c8603048264b69988a11c46274b57885242022f2c8bb0bc92d5626984d709b2323a5a8d25d11f64c8255fd2d9157e322a57dc5d929dd178642b881d0bc12b6e32e80aa95af123c3224ac9883e3cb2560c22b25b646cc6d14abfa5b22d8c2628cae95732ae462784c918692ae625e84bf18752ade1b9818e93071c4c003807a896b260c62784b5188d2aae1d38aaa87e31bb41f848e584762392557c4671de110460d2841084b3037c12c4593877e5792143c593050d241e0538906924307fc490495983fa256249dc1fb12752ab61938878955706e467948dd808e23724b9c4732291043e0878972954f17d435392c9282d25a64b480aa954b02bc594469f8d3e1ba2551d0e72111263e8ad8490815702ac16e42ed97aa2e841768a7e921f25c4487898e954302c45b64a9d86ae44c23f8c1eb0fe12a4e0578be4951302cc5004287850e517a44ac047274a04fa325d4090c96054c44a48e58ce22392540c4fd0cc2522a10ac08504291a3e34783b702f512e65ad84b9194929f62f18400895b13142568b5494f71c0c0c64a79809a228252ec12105491e663cc916e937f00841a98a5d0801081608d82048f5f06dc0304489937e1ebc7f785151fd511462298451091128be12b822c933b3b841d8906286ab28bc1aa89f292d725ac26084cd195d19ee37885f08cd31bcc33d44b3a2d622844ce814081f751dc07d866886bf0d7c2594a7584523f948b54a7381464f0a321c3e90c85297607283e094732a1453e84af14fd17962f286e881cb03840724a2983da57fa50ad4f527b527e620991d719ca50aa4f8c5cb0b922e024f7d06d075a3baa4f5ce43209a366c79d48df801a237a4efc1e929fd179644585e493a715043bd49cb913646c2187c1e1061e3c32313c6a70c4d26fe3d785230a3242f24d1cdc7045925c64b889a2921f090c48749b98c46476a4c7d0d3131d26b64d68431086642f24d6d0d9087a42d24d1d5331fdd263e85784272179243e74a8e8b084e3a3a3ffc7ff1ae9021e043898f087a243a4c7c0871bba42e24c1c4ab097e31224bdc5670bdd12ce66684b309962d424bac1a1094525ce5ae84b516a10ab61158999055a222a4b8c43d084a3ff24b0c37109cd250636e86e30cc523c62c688f0927b0484154491b910e43dc898490f884e42b22a7c54f0331240671482451d8923fe1d683b92191234e0af866709124be242cc59522fd16b642c85ac8d5308ac44586a911a523ee27884fb09fa50244be48d3845608a44cc888b002a005c48048cba36a3a341dd8e30821706dc8f940238216148401146e7891e063a290c48f0021058690b958b1659042e0b083190215058630386e702c2191446583eb0216008c09a83f529a2058c14783130c02004491c81b7115606041ab921111a622d42a48efb0a41232e0b0810b004604dc1fa83ff036a23ec06446e78216008c0b081370c12058c1ff83f50dce087435585708dcf191444886e721464224850901f1d0e144c2b7c03100ae246a0b0c023030e47cc0a7926d2232191430089a911b1042e2b7810b034e182401183f502c20a6c1fd8cc500310a6e90892610cc20a6c39541619c9a263c91c925902c21cac465456f834e182447f83f50c0e08741ff85e70add23fe0118e4d24724424958821323e649b400784f52232244a085c60702151f8e50c8a1305ce2842339ca2301622c522b0cf0b07563bfa085c3fb0215152e51c80af167905b633986751e39042e008846700460a3c1fa890f034e18241ff83eb021605b477d83790fc6102c1dd8e6a82db05b45b688ff0e55042e1ff810b0a9632a45ee8a1b170e15845eb410b9c9a042c0b0493786fa24b6af68c84921f069c30483ff0bce08741fa890f0adf2db444b856e921f08743048e4d2562224437348fb8132252400848d383c226a405188d291af028446b48f9801e4b422a4c549119724b459682eb17c5148634e8ed511e62a44018936f0e2a1e9c6c485210671227606180bd040d220e0c0881f91524afa3dfc11911551ee627d93aa80470fec011415788a222e2033ce691c8608e479d402380ce18240ab80228d6b005c074812080cf181c033453b97422e541728a7e80cf243c14786b50c02008c30489391eee0fd41ff83eb00ce084c108910924724abc279800d0742058444e8d67016620f44b788cb02cf0afc53841619cd6102c13387b880cf008c35a860912721b14487828f0c02008c30486b512723ddc1ff8e4d113a0fd46b380b32a7e1a3432b865900ce14ec0b0835707d6207c76a869d11e6220c18988c70f7e16a478f8ee91da234240b348839106152c65488f905ca2e9a40fd5af13ce0c4c77d854a82c30fac1ff881f02c2032c9d28911001a06e44d488d28d6b243c14786010046019c304891725621a140e68e4d0fe6116c35a83f5126e0ffc44e83eb2b4a24f4189889901661efc2d484c31dd223ec768493d8636152c359839d1df51ad6033891707fe0fd406593a5062606e445381cd10860fac4d495a522fe1ad249bca8b16cd055e852842b0cba055c3469403060e1804451490f921e4ac491c80230c1254fc10984f52212003c489d1d71cd1243e30386090046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ae58d8477163205d452c893f13fe2bc42b38c672a4111de0ba8a59127e27fc0f694210fa61e4423b8b090fae1e240a585ab062a2c1c585882d1626303432d8b1129420b8c578447782ea29640a5815308ee228c4ca831a88ef052c45186a709562c4a1eac47b00ea0bd4a2c417595e213bc4ff807507aa2c5423b81eb0be22c5ca9287d70fb21cc439292a903964fa40ba45f187aa2c542e9c4bd07ea2c32277c3d5162a0ffc58b86f508ee174c58c8af1160e4fa4177828d262a13bc0a38b1116121214abc45d387da2c3c57883d5162a0ffc58b86f508ee07ac38b43d5993e0f54ab68b1887ab0fa41fd8ca1161d052e37185d30be22c5c0a5887d1631052e2e983d5127e17c458b83fb162a052c58745f18ba617c4377d1f1162917c62f385f10ba60f54587893f029727fc06a81ed0dde052c07a45d394b2174c3a98c9f87fa27fa3a9ca590ba60fa45878753193e328658b812515e1327e52c83fb0ba51d4e52c85d307f617c658c8c9f16321b8c2f8848f0d2117c658b8b19115e29642e9848b07fa510c4ff83e9161e03543a98b1b0be20fcc58647538ea618fc3c545f18b861bb42d185f110161c9c9548af0993f323c52c956d0ba5323e24787e986e600422e9c5d316291f2637a8717a49236821eac5d70bc60fa458a915913fe24fc2e98a58829711d40f686ef2306035437985c328a64b5c3e987bb07aa0cfc02c814b193e29620a5d4530fae1f24048802b0dc622c4456949d1622193c25e80b902961c5a377c0d50b861b8c38f87250f761f641ea945327720cfc2378a59293a2c422e9c47709c61fa458b83ff0bae174c4ff8b0f16361bbc65047e988ee1bd45788b0727d20bbc87a84ef00de323c00845d3962a11dc45785d70ba617545878ca71632215c25e87e91619329e1ff89ff0de63286a0d8c9f80ea2bc2647c47703d62c442e186f528421f6440385f3090a2c642b38af098cf18dc5834c4d8b1a57a2525cfd514963bb234fd2dd0d3d094e2c08252853f351414f8de098933ee493f845c9397156c4e54c459d423ac41328e9e987337cc6504c2d85de4bd2614d24f183317d418d4c119822518485b4c11876e0ed478b411fa3ae476c08f818a97f700d48724bf3805e4d5a5f1c27b255d03a602f80e897c308ac9bb868a846339141184bd18e1a090c7fb4bcf837603ea5dbc6f3176d2f2649f813a933b26741db83a91dc52ede37a8c188cc71b042d8866290a7214c3594ba39962322c2d28c868973132c58b44ad895a12e25bbd24f2a1e240a229c45312ed2dc62a08222920b0c8448286c4942b17040c549eb86de004249fc107127d04360868132938b0c0c52e49c386c6004249fc011127e03fc06081370f3924fe08291eb0181243e367867891cb35a4978484d85b237f481047f58a3e31346f240c1820e03021cdc39b07c1030606080108e1b34e450a449fa41e2722053c0a7093e581a384c09107111abe79f9029085a4092351c9dd13d208ec120884c8183041c060467ba8b6472c5f6437b86f613042d5c4bf163510de152932b054d030608280c0881327148cd437b982e133458a40c186de12340604191862a49f2060c0c1032209d61ff828d24fa0fdc18a85bc81830a3406092af03210306146819101fe09d40c895af01820fdc12580ff0e56061c8f9886902aa0d8c1f68e4d0d5e128c1bd8efb15ee12c45db40c1851a064407f827507da0d8c0c895af07ee03fc39588691c9a030477d95e084eb06044a84191891a06420d6c5330b7506461b781ad07fe09d40c88685137509d60d692b1035a03fc24383f7091e0d5c1b18467081210dc56b82750e12393221bcfed091e0fb40b180eb089a1a7476a85ab11423bec00683a1295613cc4e144098c5a058c075872b030e051420484371c9a1dc4adb443796ea2bc45bc8b7103ce15249414409a1be3fb4226869d1daa27a4479893f086e01f419285ab0d460164327870d0b4e449c9da85c90cf620143e4844b085a102475893d11e9d10de22688e4835b2e8c91c83ff08ce0fb41fb8ba301fe25241b1836f06ae121c0d680eb02c616f421b89eb022a0a343fa890e93d72dec5b68b6f16ea2bc45bb85c903ce168c05f41ad835a1c260fd828d062a2f2447d86a8886f1134384869d00623b520d6c0ff022a058c1ff80eb24722284726800d005210dc38482732786476c5da831503591c2624489dd0d3a3b544f489eb11e64d6c2d586710b4e1c2224fc49f07452f26146916b045924fe226893e97470d8c1f6818702aa053c07f83ff051a1fd446c40c1830e05540a7872b02c60ffc0758315054a03043fac977291a26a2060c0c10fe927ae4ee89e90d3a09145d1477189e21dc2472c9e90d3a475447948478d4e50aa3facf3b1cd2390c826807d0e1a1c5488187f513d623941648846974727a434e88f317462f249d7493f93d21a74479893f2665189690892610c4a34325e6d583179a42f428d90ba979b144c28a90be9793474c03e4bc5846640925dac4a10d824fd22b0cbb50ac223fe47f83b3214d2efe5df8eff076a3c6a5dfc3bb076e42ea5dad10f11fe3c6a5d8c6dd1ce5077690881dd13a92ebe5d190050a36401a5d1c5190a2a144c804493f927e1ec24f4d051174627a25d2c53127892e8e5e49050895b138c25689c697372dec2638b748ff3078c3fc4b9184ca) (ReplayFast.packedGroup 6 0x26747e9836d1dd6379483d85270c120fdc1b293c520d2082c81a444b843e41e44ce8fd308961f1c4e7444b8042087c83c899d1fa60db47758de520f6149c3048263206a4f149c486c1113625643ca89cb0f250db610f9079133a3f4c082836520d214943e3836d20f6099481a809d06d63d84673906086db0f2c14283192695087e062821f059641a42258eeb020a15f473c836d074e0ed401180cb20f6160e18c93068afb041401f899d1fa641843aa931f1ec24c5c1b5856b8132227a225c21f059641a44ce8fd3076e00f406290150a320ce43d0877906da39e4478906086db031480a840520c10b2e4ce8fd305963bac1318269206a41ec1e3860717490b2e4ce8fd3020a24cc81a8265079a41ea10fc99d1fa61f1c6d8906906ce39e20c4c03f0cbd03be02c937a816f3bac4ce8fd320da27bc05b40ed86e641e2062c0c520f215340c4827b206a0a0c13780ed1dd603bc73c801106da41ec302821f05961a1a1b6c99d1fa6418411f802f0a3e09942c090e50e8a44843ee825120da022c1e08d211a6a3d82077c0ed1dd6031483c818904f640d44ce8fd3089600fc077907b04ca0db483488af1c0d03b60629079031209ec81a826f133a3f4c0768e7906da41a4225907b1b060eeca8a875e8897031483c923d0a9a181410f82cb02b503b60629079019b01bc4f540c5a0c226747e980ed1cf214640c4827b206a09bc10c80cd04ca16046d88745224224a41288eeb000a03146b68f60819b062413d9035133a3f4c0768e790022418483d80cd04c63bac3888f6102d20aec4c181af050907760dd81dc819b26747e980ed1cf2090c5b380ed1cf2062413d903504de26747e98db10e8a44843ee906d0e8e1de483d9061048614646d38da505763d840668eeb13fe094427685850b0615b42be856a81df41840c48281133a3f4c15d844b1ec103b64ce8fd30a32062413d9035050209bc830824101da03bc15d8f6108963bac4ff826317f61d143a391210ef20944276856d0cd619d44588e2c8afb1bc4336929888971d2c080931f113d03be0c4827b206a26747e99061048203b42ac828116ce098c775874b02024c7c0c190750d2650ca076d061133a3f4c01f80411dd63d841318d34811b36c43a29127048600bc28c81f1064e14fc02c86ff250e06449da933301de03b437885c90c9e11cc0a4808d10161f9c981857d07761d0c34b87f4811b1f2c0e9808d08951ff628c82430ffa36c20c8c519048601645f94189831207ec49a8e7924ba4c8427884fb12f906260c489351cf24c840c888d51c5a418249ac18920f226747e9806d20d606446d886ff0e8e03ac49a419183223bac4ce8fd304c6296481a83090616033a49ac779126929664ce8fd304d2098c83d927d206924d60c49079133a3f4c121851900da41ac49a8294930726747e980390a32090c694813313061d32441c93f026a23e20c8d061031241e44ce8fd3032239e428c806d002241ac02c8d6d1ec21c460dd813b8276077649f8882832349743a5932109e2054c0ee40c5808e06ec4ce8fd31b621d1489087b3032203148fc80cb013e40d41d3906d269a4d643ee8711237506460dd8bc88313064477586090311064692d806924be39e42a6822b03220eec83d9577043d06464ce8fd3005e064483d8a5900da41ac830823f1bca1d3438995b506de41d252cc99d1fa6064483d89290ebe1e946c489ce925309bc13d892893ff0244047906d2b6640d20c8c99d1fa61814293819113fe08fc83049ff933a3f4c98e89cf86ca41a20c8c99d1fa6098c81a938904f606424cec99d04223baa4cec143133a46dc834906120f245ec73c8245247236147b087a70e2a332483589c786ae00424ced1b7076e41a2494cd83206923c66e9837120e922c60c29074915f0e9c1d5916d013e41b2149c6e9039a4acc14948ad8aae01b4a60482d86e2008a3d4c3d706ed1d4e02b823517e51c5e3b88537125118c641786308ddf54d41da83af1ee518c605281bc8be30d8c27345d388a607822e3c03526a62fea143d2dd050e1ba227cd33d252a55d220cc041031501ae27385d30c0e146c20c85b50802149c29884f109f20ddc035913101ce4efc4789589110e003400a822f11de4faa035c5d30c0e146c20c85b50802178c297894f01ce14c427a85c7010e126c03581e08b8f100489884f986b60042277d3a90a55106600885c70c0e146c29784f509f214c427785bd077e17c46db8c190832021a2f8c15500220d6c0418085119e57e436e896523de062a2e3c5f10c0e16f4298852f09ea00440418085010e171c20945f18a5e146c298801109ea36dc2d545d38c0e146c14a45c7877e13bc27c8849185117166d68e03055e26722d5d1d7010d12b625689c689df13bc28dc107002113be30382950a4e14bc299860709ce0c6498380110d2613e427a84f309de219c0de8db703ae068405293cb06b610646248ad911fa12d2277c7af033b0104044817f033912ae7b58f971f261a4c9b6447788ee10e456444779fce108c79444699e1a0aac00e80e8869b4c9400841758c06273a0a5c17514b21bbc271847708ea11a458c8b1106f6196c0a588af069a1ba223bc4770ba62c5a23bc4ab0d6e11dc58c817514b224fc4ff81ed28421f6440388b1115a2bc44bd8567284a548425e85c50b8e146c3d48631160d)) (q (ReplayFast.packedGroup 6 0xdc472583c31efa01b47ce851d06de0d5c6c48f9b1f021e84121853f00b21de49af941d1ee20bcc439406da4b201b44948eb280db10344f58f35081a392c7cd82231ee21bfc03685bd063203bc13183d31ea213cc18a882481df0f0c7be8f9b047e1c146d8931d02960d5c3a680b11f021c4c07746ff881a392c37f89eb1f351bfe1e58eb3074e3cd41e18f7d0446090c7b8931d26be098c1578f51011a09ec48643c386ca0f0a1e9c06d04c64f147a843c38dfe0f0c02c88ae87873e6c8db8f350a320f0c1e98f9d1ee21d1c1b18f9b07a63e747b8806f1f2e063c34983c721c51d1e759806d074e2e947a8836304c61aac7cb470580de3e6c7cb818f0d2619d40b88a9887a73dc47cd83c31d66144c01583531f022194122867502e247521e1cf9b270a3cd4025806d020a1e5449983c31f123d447ce82651b621d14890955680db0f4c7a8870500da3aca382c6071f3a103472587051efa179c48f406d80da084479a406d8c0e3e741e98f510b021c147be851d0eae103472585e704ca57f43e383a707721d1c3048eb30ef23e6c9c1806d04450f4e3828f7d0eae181c7ce840d1c96179c3048f9b07a63cd4111875d2ac63acc7c086870ff90f4e3828f7d081a392c3048f9b0c0e3e7428e80310eae179c5f18f4107a6570c13783b9129a3aca382c7050c0e3e744788eb30ea63d448db8f3504d2103472585e704461ff4ab18f8091e30ffc3a989331ea11d4e3038f9d081a392c2f386091f3623c475983c9270a3cd411182650ffa01b67c0875300d923c63038f9d0c123e6c13388f1236e3cd2492c3bd00a123c62068e4b0bce1ff4457c3531f011d5e382840d1c96090c11e8f351e82181c7ce840d1c96179c8db8be31efa3d4448f82111d651d4e38283ff019610341408ebd1c961d5c34387528eaf090c2f387fd1f0243dc4578b668ea7181c7ce47058c123e6a37fc3671c951bf61218059005e2fcc8728705250e1ff40f487450de24434aa446ab82e208fc5f9468784ca082c7a844958d0e0042206c40d06e20cd45578f9688f309047b8440d86ce3df20fac7951f11042601f86aa80133dc4192806f0062361420280110f3e1e9c7a091270f662f8c7a881f5269a025c24983571f0214fc02c8349081a002422281091f210d36024915084473d0437e8223069a0d4c7be434d805e08f4a1a87470ef214642a0941d0eae11e43a94223847a150402b802f286a1d1488182230e9a1c4c893806f1f020d3494387fd06921bfc24a89de90cb0d8c7cb4757847a150402b802f286a1d1488182230e8e1de43a687130a32507403c90cf0ea61bc443246fd9e8223c44928eb304d2098c7ce8f510c0e163c4958f7d0eae45e437e492591e23d044928f9d12530f2c4584925820a09947a889331efa10147b848f19e820e9c47889251d6604144588f9d04ca3d4449983b51ef922c630388b0924b146401780b3124923c61d385e70b4e3e744588eb304c63d445d283b71ef922c62de8319050922be1698f71113b0abc046487787ae4dc241bc48100fd204e8298f1d04c6401a3fac61f08a51c6638c8cac8fcf0a3c4d14795813e21da39fcaa321ce109c840427184e2204a37bc6dd0dc60a4a357c6f719de305a2fbc23d2266366a277c1d7033e29e220fc6e30bee27421b6c159082d0d3672581911f010a7e39f848f256a0c4c49f80210316063ca698693237a076c0aa814f010a081c1b3835b052a0d341378691114e26dc41b8659053e0a2c12c836d239a20bc9c08319127e00840c5818f010a081c04581af09de1abc20f88e48d5f239485884770d5e2d9c2d28b9688ef11dc7fc44ef835e239420f8b990f2a11dc277441f9fda1f9c20f82b11f423f347e58fc71f9e08eca9b441f9e5a3ca420f8f2e8fcf0aec1578f5f12de3a8c7aa826928451e565cc86af11c91cfe2478ab68d5f08cc12086ae8e1f11dc15d82af1eaa107c7ac46fb927e008401f889d239d0a1e05082868cdb24fc01083310e7d197eacc92248c1b31fc64e45bf83aa25422c5ce87056e39d22c2c60d1559160e01a826326c115f611b8e1a8a470e9c028430b8cba566c185830302b5112e095812f15e50db60cc837504b10b2e1ff8a1101662d9a12ac95711ad087e8de94d31c2d082e13d80f900ca01a44a841338b1616fa038c1db0315001e0038071026503b600e800d04aa23a2063c93f0302031a03ec2430eaa05a403e40c58a4600bc15e823f041901f637d807c816f08cc673408d818a40544ce8fd3011a08d411b80ed1cf102364ce8fd304161d343d282cb20d2087c1659069133a3f4c046907b0a3e082c3a6871b0e260db40758107020a39e477580ef04d20eec83580b726724d4481a436d933a3f4c1659069011a41ec1b6875d1dd50db6165906906da011c21f8f6086db0b2c834899d1fa6023483d820b0e9a1e94355906d07563622165c2cb06a641aa165c0c5202a0d9483c8541133a3f4c046907b0a3e082c3a387790e9a1c4c3a2912706c641d41b38e7927aa1c3a046c20b0e9a1c4c0629015133a3f4c1b683671cf200bc02b808d01d601e2046c3671cf20f0c77582cb133a3f4c6d38da506a60d948359079011a1ff21e1c3c70c0e012c1e193a529b217c44df436d8c0e0db4775858305090db6834820b0e9a1e944ce8fd3076e362210fc3a71b11082e225821f20f2) (q (ReplayFast.packedGroup 6 0x143629190ba89db295c0988a70889f19c400443698ca219a2168c58102ed0b3644d86908493113c9c0424788120da45d741a5886a110421490d082cf14cc0a3c58d0c0e0efc2dd40d7973216945b340bfa83e1dba033c3f707fe019c2de92590b3a06941f68107051a24fc008831908ce0dbc06b8e4d29ee091c05f89a681af03fc1fb83ff00ce16f4083801106de1b0c1ab828d07da52b41fe893f17c22354469849080cf041c4e183f707da0414083801106de035c8848213001a13cc1d0816700ce502c38682450ac1019e0b380d7042613d4884800f051a137c91c92b1255e041c00883f7020a24fc0a38a8d049212148eb8066849324fc55488d1159e18e4acb414782ce035c10984f52212003c083801106de4ac45e6828d09be48e41008467034a0fdc1f683fd127e0ffc0f582cd04920b440a3885d18b231543e48c5a828f1a846438c25028e31da168c485122509260f58c371866307c3e4814704922cb2166c8d105de0ba4124c8d5184d059e06b81a507ee0fb40828107127e059c53b81eb048d059e884800d042613cc1d09239256213b44b7940b02ce20f206bc1a507ee24fc12480d7097a29da06bc249020e00441b781a507ee0fb4082828d1c9a0864166893f07fe2a5c5468a8f150e1bd406b94f30ed60de45e885228493041c008836f08ce06941fb83ed051a0ffc0f58249048e393410c82cd17ee2f7c5ff923f24a65082166c10700220dbc082828d0a19091e083801108ce06941fb83ed051a0ffc5b68bbb17662dfc12394210fa60c548c794c71751092625e81a587ee0fb41fe8105020e0a3449f801106de0d8c16681a505a209245ca8bc117062ee42768fed1df60de4ad794f313ba1a744f4854105ca0bcc2fb44eda472442410989e30ab9092616881a507fe24fc1468107020a0ff41f683f700220dbc1b182cd0a1a080495792b12472137c8848213179a003427983a10aba30d46408c7518460bbc0a38c5711aa320c2b3824909da40fa2aed40b0e1a05a44b7450d889a3934185c5bf1356033a168c1a507fe24fc1468107020a0ff41fb801106de0d8c1668ab114fe2b2c572821d0b4e0bc41718e6b15ce2af426f830b089906961ff893f051a041c08283fd07da0fdc008836f06c60b341ab80ff24b216f41398dbf295a1b0c18a83190d823c341688e4d034a033c5588acb128e1712168cb9517822e0c5dc8bad111217120d2ce4d0d52033c517822d11aa234c0d286cb137a244a166cbe917fa2dd454a82ef043a4964347424985ea4bf2123c231017f27c405f414785d2051a0fbd4970fe5051e0a380d70436212c6dd83290ede1dcc3ad87890f36092412382d1059a4c2c934855d0d92184c0fb933325421eac2bf87e089db099c20544478b9609e2193c6f10a190566363890e81170e9c04580511d89022e29183a706a63c143438eaf246a3c74193808b06c60d4c91a8f1d056e3b9c0ac8119009e48ec883813f082e13d43ff95ab0c95022e1a98f050a3e0d9c04580591c6d022e1a98f0506c63c54223837906ce48ec71b84f3005e083c3a29121224e0d143a8834907a213b489f83a11db6022ca798250888f11142238f1123b613d491d4327864e147c10081f10a4616741d385a113d21a5c89f91cd1d9e0f44181854500ba3b9c30788788d2f56cc4f4468786ce38dc0178ef5057608fca6d874d0e260d4c6648f048a470ebc2ce86871e1623fc34b85231fe91a5e3438f0b0b3a23fc28f826906c6424486183671d220d4c3558059218103060aa88a901811a1e34383b5214d1a1e1d3804b00a244a41b38ff506a6144474890c100b204143438d6d21211a1e8968f848ca71b8c4cd45bf83ae16fa0c4c103031118a6032922c8c170cd461c439981c20e622eec1e70ff116b613a91ce8b37163c91342598bba0962055d4850155055e0ab89a882ef14742d640c1818205da0bcc2ef02f10c3e314830e8a03140447d44799dfa432a17fcd4708de2e7c5e582ff1755103644b814b1542283a1e9c3d3001210a478943d3884e110475543c387863cd42148ffc8787109c2208f2c868f01ac9e2418d80de06320cac0f70e520652111cbc51fd507d6132904281df46f4a69859a80db2cb41758c2a801301b47ce83c31efa088c79a80091d661d740fa8f9b06e603bc72541f580da3e741118f3507863df40048eb308f21d72004c0090fd201b47ce83c31efa3e6c1da80091f2e3dc433a82231e6a09041e18f7d03ea01b47ce9165263a15043438f40844745ec004801083eb0f0c7be803d00623cd48bd8e4a81df08fc7b8400987863df40368f9d076a0022075c049020a1e52049c057006214746c2823d0a821e7cae1929110e61ef488185eb03d2515c6cd4079a79a4e5c404400981de3cd41b88e4b07863df40368f9d0a3a0c941b7835710123e6c7c0879f0f4614fc02c9121224e459c1a48347001208f47a082111d662f8c7a8891f0ff6360c2f5865319b6099c34b9574801301b47ce83c31efa147440487a322ce1e9c38a879f00620c946a08d3f124e1ef403c88730bd617a432780eb01aa07a40a4910d080a3d0400481f50afe370c0498be31ea1024e3fd80930d2e46aa0fac06d1f3a0f0c7be83251a7e3e243e095b31ea21604049400980da3e741e18f7d0a3a0c942cf8be31ea2099c3fd8eb30c16012400481f481df) (ReplayFast.packedGroup 6 0x100421d847f108e104a21dc40114e611fc4bb43b989b2134c1ff81d107d60fec63a80b314810eb600383b9087a0eb21dcc3630a62001c1e3843b028e0ee221dc36506a60f1c29c8de308765034693453986ce136426b8539269e0d1402c8cd68a730f1c3d691270f6e1fb41c585610a72152c6c545398a7e14e22b0cd870a97181c1a345398a2a14c433785690876179ca0693c51a310ee66fa843b281a34aa1d6c92909b2135c67883ad00d60ee41b983591986370402c83450f5a1edc29c83a7077e55346e245398c064f148ab85339afe0e2c6e243b9875a37344948cf1000e374433784e709b2134c1dc8693192e305452783e30166320a1dcc4d909a60fb45aa9559192d0eb600384d706de0d5c1b88dd11b82330c28a8301860236aa170c5f90bbd0b3e6e7934e831345f49a740b7816e32f41228d5c816f090411f8cd680fb120417040498632032a003c0491c46001c6ff807d19ba0dc42b0407d80fa387c0038dff077202dc6b180491c46090c0c48ded2ad221dc1a98d911a1e37640e0c263076e4c720c4c07d1c3e02dc6b18243005e14649a787b1224e1c543a787ed26de34a49d782f31b7901f60038dff07720124711860322ad001e1dc80491c46001c70f837306b2149c3018cdd1bda1fe43d687b7278a0e2c6c840078382343c0248e23000e33741ad81891bda36449a7911d0715001e1d68dd9016e358c0038d9107161ecc3cf83a91b11001e05b8d6304860eb46ec85250382343c1dc80491c460b3c2d681af008e36f400482bb1ada001c03e43ad8382343c02483cd1c45070605b8d6309ae00d41d68dd906ce0d4c1b28cdd1bda387c121934f03821ec43d6874f0f6e36c4059954c877302dc6b180491c460f2c1e383bf1a1e37646ff83ad8a4a20820e8c4d909a60fec1f58c08816f0124711853309a6181c8fa81471a1e02dc1f483ed07c616f40e893ff0a96012471180b707c614cc0a38dff23ea343c1d680511bb1074636b84d5038a074436684d318f6303c52485b3194502de0248e230c0e14cc0a391f51a1e02dc1f98dff0086337426c93df23e200246de83b102d22b1a05bc4d909aa134c6488c09016e31d42de80b527fe2d1a05bc4d909a6302426a8c910a6607e41fb8b77148206840578b46809301241a98dd906ae10c470c40499bda012466e83b9224e1e7c1b38dd9016e384c68740b7816e08446b143b9a69e1f72024c0b71ac6136426b8059068a1eb43db83b91a1e01243de80eb1bfd012605b8d630772343c02485391bb10ee626c84d700b20d14893879f0f5a1edc05b8d6300564eb46ff83b9124a37621dcc51d269102de3e987e11bb202dc68783b90f4a37b4add87f88f4b02dc68787e11bb21f4c3ae824306b2387a05bc7e11bb202dc3a687a5076a36223fcc4d909ae551a3dec3ab2aa102de3e9802f0a3e02dc872823f1b7902de3fc8e1f020a147c13287bd1b22002c0238d77001235e405b8dbc8ff31f846ec87d31a5236c41328d91020a02741b58009056a10b404688ed1c191f863e9802f0a3e1fe468783650096387c12187e10e8a439408287bc8fc30d9470f84d90fc11fe63fc83651c3d1fe613487d309b236c43a287e1a24e4ed41a98dec8fa733743e987dd86e6387a3e9ccdd0fa6343c1b38dd9077239646f282411b791f4e3e983671bb11f4e3e08dff0fa300fc08187948f83136426a857f07560e0c3d9879f1b111ef61328d91228a24cc0dd86971bb102fe05f88228f370dcc3cd47a1876a088a3cdc3710f3507de12e81f7116a13ec281815313b11e6e8bd93a906ce10c41114789810a020c2e089188ef3411413390ba8b5334745f58c370b523142149c52f05251dce4388d10882b1054209476f8cea27723b5c4251f1d108e004808d08460ad47fe475b93021a7a387c8e508ee1c3c15788f51eb5038649f8021026e05fc491405f927e00840ed805f01c22852364c6c904451d5e18c86448ea70cfc0a2883688330554491841923191d1e1b984948d4f1ba43538e608e531afc3744713883a10d479647058e0a069421980088683311413382691e450ade4c882b700120ad404642b7856e0d02386cdb11f691c160d28009084e3e2a37fc7051055088e1118c9c8c1b1bfc8b642238c1a088a385c70b0466090481847058e0a08cc1208ece8dff026404d81831b011b2637f86c90e0a0ee4385d00504763eba382cec504763ad237fc337077220aa364c23304823b3c1dc903082a32a346008151143d1b1e14195028d6b280c5a08b37111a2cf2087c36713850096012810e8d571c2c07a46a18562023234bc43f0b411a1e15782bb1eb9104600e92b30c8e10441d2464b857a0022307c985003a1ad22fbc00d223d172e020910682173c042e588a31116042c141925d0e5645aca7745cb82a6486c36f85cb091e4ad2085cf011146222c141925d0216033a2e5c9af0f7d07ae0f581e3167917160f481e30632280a2cfc51913a5151646b8ae28693054c0094325835e04ac7658aa8859f09d406542998a3a0eac9bc87dc83e708dc2a2805d007a07cc28e83251b122e4c8b2931d26be1e7c2cf8265224e440c3a187d106924f34918928d05ce0a640a694bb059d16fe03780108b4310f4004456180d6051a2a5c54b17f90c2e13d830a8abb019c14a44f9806a147c27c415982b21aea2a0c5d914f9)))) (q (q (ReplayFast.packedGroup 6 0x7c19a80070732117430f811b09360cc456983b90cb621fca36804106ed0cc696789410a520cc41bb43b989a6136464b80070c5a0714366844928ad0e66003862d09b2071436684d308ce121c2428ad328ae325a1b6c40f08c20db48ad438d881e11841b6800709aa134c1eb8399071a4c9c97c8c5e871b1184269838d22b6315a1ccc3d707b60f642078461024e007c19a800709a6117c993849909360e641cb838d1342119423e83b90cb621c4a3680410f5111f626989a108c2001c967889f128214a43d443b989a6320c003862d038a1b341dc8aca88cb049c003862d038a1b342698467039a252464194571595117e1eb840f08c2049c003862d038a1b34269845d08ce117c1c6847d08ca196c6419457090e2b2a23ec40f09a6049c230845d08ce001c31681c50d9a05545659457090a320a22fc40f09aa134c1f18c7a88bb001c31684d5038a1b34269845d2ad6117cafc86dd03aa1294652886b15bd118626a84d709a62d5463c838d19350ee6358945686db001c877940508c200341dc862123b611f4289836d06b2564400383150c89144e36a84d9038a073c36684d3090a121c23f8c9715a651e461e447d800e43bc310940508c200341dc91db0cce04641ec88b8881f007c1db80c48773135426b84d326220ee41eb83e9081d1186a028313220d103e97c8c9a8773001c26c84d509ae134c1d28c91191a4acc24084608763187c6594059a90e07349b5401f80b20ec41dc834b1b82007c691840f086a3732207c37106de330c6e882cf0f621c544708daa8773103c062801f00b20ee426c84d509a651a4648440f818a007c02c83b909b213541f483f307f60c645c08dd528d2324c63985a319290ee669184d907720fa41f983fd08fa103c59b447d89b211f421d8a0488fb136405a80b114410ee626c84d307722d1c207c131081d0ee626983e3077206c459e43b987da134c1dc8a07087702cc0a543b987da134c05a86728763031426b84d307620ee45a78b5507c60fb463c80b114850ee626c84d707e60ff41f48b4518e202c451f43b180b2007c1d884d909ae0fcc1fd83e9063216f46388aab0379016600f80590be235c4003835306c60ec429a845f00fe1a021d8c4d509ae134ca348c9a83a3181c36185bc80b3031402c81d10362136426983f307c62d1a0e8c1d1077a0e9c695954d0f6a1eac3fc83ad86a6349a0e8c1d106ce32e20e8c367086a0d8c669405986ca0d4c1b386d5038a073c366805121be074465c8d271a6e344c3fc80590486146429f87b1224e1c543a787ed00f634a4a3c856c83a303140e8805106c60eb421a8d58875b0d8c1b2835309ae134c1d687b10f9e1fe46f18de702d611f433a8dae875b0d8c1b28353075a10d470843ad8e9e1c541218531075a37a470a816b26dd0eb600383b901bb1b0c06e4297886a38520e8c05106ca0d4c1b38cd7197a331c9a787b10e9e1d54660401f800e031414b835306b61584661801f03a248dc6a5853104c637546bf86071a890746003835306b6330c2b08db10875007e1a9801f075a352a00fc3530e8a1ecc1d88dc507ae0d6c661856109b2134c121801f07e62f0200fc3530e8a1ecc1d88dc526a235fc13183d706ae1364269801f1baa0eec2738c74803f0f5c003852f0b2607442db93db003e488c35e929f0c3e115c2a7440f89b2134c61e83fd07e628b461980b317cd0a5e00384d909aa134c2078dc106c648d41de83f307c632445aa85f51afa50146348c5d1b320a5c61e440f800e103c28985290b5a1ec43a785b31baa17e43018dc5077e14522d6c7f90b5916ce20785ad081e001c91b8d4b04d2147c5fd823f1b55144e20785b30a2637522d9c40f1ba24d3c2fc85b31b8917e63d687b7076116ce30383bf0a73313400345158d8616da289cdd1269e1ec43a78513075a352c1348bfb048236aa21dd2371a950ec61d8954c881f001c9949235074e0ef41b28367059e1ec43d6874f0f6e55346fc8ccb1bf614c48db8d50859f4d3c3fc8cd6818b001c0628cdf059e33c499492351a160e9c1de835306ca33e467a8d050a2a5542167c431059d0eb691b800686031864089840e859f0c0468082cf076a342a180cd0106020dc465a43019a020dbc6828d850f3e449c3fc8538859f001c36180070a5e031466f836f1a0a109467e861f268a4cbca96866b19ea338c6768241059d03160628363087e33c2062c4351a01001e1d680c50602001c1b184331a010eb60628007075a0d8cab043ad820a0eb42138006875b0eb48939399018a0d9c1b284d7199e381499983531bbd0eb6062836306ca001c26b84d30f9a4e647008e050cde11f40b19316818b0c041d680070b6617e421d8cf11baa110469182111a961b5c3a280c51b551b5e3d986d71b8a0ebcaa846d7808e1e522fcc43b1986001c21983711b99177e1b88cbc8b670c0421d810519e114ce04f809d0a6516b61b98cc28a730d5c67a4515aabe1ed2180c3ad000e10ec28a836306de0d5c1b88dc1179a374466184d70601145621d83ad000e14e470a8dd506a60d941b38de91c3a33649a785150cde449c3f693af048646dc6af45398876001c29c85ad06ca10cc70845ad8fd237422b0c35306b2374229cc43b0a7210cc00345399b9a0d4c1b38de319a64d3c3d8874f236e3564298c2691b6110ee21e80068827) (ReplayFast.packedGroup 6 0x3c18a91e506021b0c15382cf063220049e581212b5608d477d93230d861afc0e4807f13b90c064008315280a0dc4395407f91a2197403f842a849320041f182cf054e0f3c18a86210556479412442a78c420c5415386bf0a6a0c04451864686030c0431083150a6a07fc1ba85db0c1d0c0631083150556003c44242cf862a188418c88f905550a5e445822c849300741d28d6f09e6104211ac27d04b5083616a8555045e005c45941d3a1fa54920e7c05b2b95071613781ab06e9062613f9496820705fc0c080108003000439e40fb8002074a062c0010e0d02de00087e480ff0a24067402f91ce08ba00fc6971af5001e49c8e1680071afc31f83ff004218f419181cd07fe008419186e90cb2228c303800312220f041ff81090021000e32c83f507fe24cc04e879722da5064011400180020d6400340018002000c6f1836f000f000c00080071bc6007c1b18dc0803f0004003801f087e349a00fc02f023618bc00f402f8002001c2128dde800f000c017800706ae02da003c3b90006001c1ab8d58800f01fc03783b90006001c1ab8844800f000c00383571b69001e0178003003e001c062824901f64d7c15d82af1a661be46cf40fb8006007c1d383a9076a37d443b8e14818b00bc08d8003087e0d5c699402f86ae00ba05bc4251c0101fe03f800319a600041ab8cc680ff000c000837106b6378a017c0030002378c1a98dcc800710d4001400584ca36c2001c0010862000c1d68d22800710c40018467003e001449f8021005e01fc0da805b0b8101fe2188005127e008400f804708ce00bc103881e805f007c0038099013e026c88c929f09aa135c26984a309ce326a002c003000a0d4c00f8047265a50e407d8dc91b2a0e4406240058376007a001c001003e001c65f8dc0800300bc19f800106020ddc0018431000a007c01f8003000200bc03f8e011c2234cc081934f0422449c6ac879f1b120e9c475932c800b10fc001c301005e373403f8dc9003e10d49cc8d2280030c0405b8001018a1ed43d581888003007c05b83c1074e00bc0008003086237d2001c7ad0f6e136426a800309d60e0a000c01f016e0f041d384d909aa135c3fc83450686001400084e906721e7c3d9838506e6332a05bc0b706e6071466c801f020a0c046ea87f90f5a1edc0178e15003e073c6fd838b1b1a473c02384391a75073e017801f0f2a011c14b8d3a838b007c00386050a722ec49a5804909b21354269893f07da0ff46488ad324aa347a05bc373060207146618301003e1fe43d687b70a6600bc6e6801f086a041405b8d22838b00bc0e2843119a5071628e87f9224e1e7c1da8808816f011c064402f80fe0c040178dc9003e001c05b8df1038a1f049fb8d54838b007c4948e08816f01fc017801f013e0f0405b916d199d02de03f8301005e372400f80eb1aaa00f429283c1020a1fe43d887150e9e02dc9b7820d02c604bc9d28d151a5d02de121836f1c0900be180801f016e0dc466187f90f621eb43a787b7005e07146ea83af1b8a03ac6a581cf1afe09946d8836f1ba1073e180801f09ae56cc2cc8d6b197608d4a2241c5860203141c6402f803e24a418080b706e2330c3fc87ad0f6e449c3f687b10e9e1c5400f86d5038a073c3668dd52aa237140758d4b005e147c1b78dd11a52090c9b79479275d031600f83a707960f046ea95511b8902de1b88399018a001c30f801f0c8e1a246dc82cf19ae1ec40188715016e4dbc66481631a6e011c99640b7803e454c05b4399818a001c30f85590a2e14fc9a791270fda0dc432383990cd615b405b8d49283a33021dcc00727ee007a1ccd153003d031600385110a5214dc1cc80c5224e1e7c6c488090bbd0e661d380070a5e13cc30f801f076a0ea46fd915d22fe126c1ed85d28603001c29a8611003d01fe00f8007083a01fc1808cbf085234ca180c36300fd03161b882ce80ff1094062842900fd031620e84251b9a100c19f80c506021f0c3d587f906e2330a062c127000e135426b84d31b2a43bc08c940525f2031498891f1193506269a785ad1ba1031600f8d1500ff007c003833d1a45007e00f843f073201fc00f80c51a660edc1ab8d2703120ee469b4189803e145c062803703120ce21dcc07f07320dbc69943998862007a1c9c67317f90e360e8800680ff103c03f433187d616f203fc07f000e0e64198801f066a0ec41e7407f800e0e6430f91db07260e3419884d909a631d403f924f27fe07541dc861f23b61b8c1ee8463090e04f21dcc1d709b2134c63a83e108ae127203fc38d09a63214af680070732187c1c684d309b231d48ed83930662495436f83b907c201fc1b7883f0c890ee600383990c3e476c1c684d909a60d2c63a407f83b60f7c03f864487330e4c1c683310732134c9e3897512590e661988393003e0cd400393c709420f3c30e93a087271354269838d09b232441f1840f18f50e463e28300871b47c41f98331000e136426a84d707d2103c6388c73027a4ffc27384810c890cc6198838d23e204f21c6c00706620c641b6c4e7069f122c32243318662134c1c684d909aa32442078c75072626d423080c5069e0fdc520836d0b822d1c0578c0886db13641c684d306620d5c1b68c5d003e2b4c61e82e5086236d2198c4d3071a13641b68c5d09aa32442078c7507220e4c4da8461024e)) (q (ReplayFast.packedGroup 6 0xe9c028853522163c9c9a180450a3e3a94720826906a60d947b286fd1ed90bf6337928684f318b4440843306c63daa0f5c2b7060620bc04e8503046a3c320b9c72916a505be22d94a511c505361158999061a1a2a096c037006200f471440f181e2092425440f19ca635cc71d40c58696039c2f188d28183064c12682fc817f1cbc39987390e4a03c2039c07314be03140608b3908e605bc1ff8a0315ee01d4335827903d501ce0b783ff04f205cc062866b03d6031457b83010aca157c0b7828f163a0ffc065814b04f22cf40b98a03025a030459c864f118201cc11e8243063e2cc40a6930b017e1e343c385d10b9e1f2c408876d24ca1614319431f80de1cac91c8fa30616181c4ee430182de0ffc5018279167a07b4062812d01824aec59c427987f605ba0b9c16f01822ce4062846f060105be0608b39018a11ac062866b15ee372c59f812d01822ce432789c9103620643ed880700ce280c1a28b3d07d2368459b412d818a2bdc1788b22818305cc0b78b3d025a280c062866b15ee030452f847b00ea07ae1f586b482e705cc52f80c1818253420b9cb3f02de2cf40968a03018a19ac57b8dcb02c905be0968a03018a11fc1f48b3707f62cfc0b98b3102be199c46790eb02de297a0b9c0c507f62cfc37883e9166e19ac3288af71b96368417588051646205431c867882df049457b412d818a0ffc59f893f14be19ac09683fd167a4ee43eb881515ee0d0c193412d927e297c062880b0fb64ee41fe8b3c818b0cfc096817302de2cfc27180c514be07aca1087d90e4a1f5c3988af700ea4aa40e5832282e704b4a6580c5825a05bc59f893f140607b437a8b411186086c2478b3902e62cdc06a85c902160044598806f010a020c18f814d0caa460c38f87bb018a02dc9288695092e0de44b28b3a82e72d040b7893f11860a54247893f01ce178c0858011010a020c57181730dba262c076835b01fd05ce247884082df05bc5a0817315ee01bc1ff8a0300ea148452f417387fe280c09681ed1682460c38f918f15ee05cc59882790216297a13ccb4107fe280c09681ed23061c7c8c78af702e62cc432e87230e6203541478b1d0ba209e410c855705be2ce40a28471064730b4591417387fe280ca95828f163905be1f58b36825b2cf41fd8b41167a2cfc57b91f114be04b45a1816f16460bbc1918b3900ce280c2e2807507d22cdc8c187230e3e1cc43dd81730ea63012191c3fd025a2d0c8f88a5f02922c8c177816f1406171403a81730e661c948c18322868b11bca92434396820bd42f38dcb0da617244e48b3708f60fa459e41598dda0d0c40a81590cf220a4369920886871bb44028827260104b657b814b025a0cfe0338a02825b1bb42d2812d10161c9c1f48b3701aa4aa48f88a5e825b4c0c19140c18106121c060835b025903062ab8b3104362d0457b82eb0181086e1b0883e81832d0457b893f1406020c042806f090e00842738b3d03da030459f8dcb12aa2cdc1a59507025a2cc48958b1d01ce44c4443911910924efa060c48701822bdc901815502960a3c92e8b1d031655e491c8b3104363b347d182690c0e4072191c3e9166d0c061fd8b3c84eb010410b810106d64c7c2b541fd886a110484e41c996022be44fe8a2915fd06963038b8106320d8c1f98b81091a09cc20986c3021b04f446c4053821a181c13a829504fe09ec494858f1256166c0528d4503c206942de83bf03fa03b418985f50d3e1154431837100a6228446c405380a6072409e41fd8c0e163c495810d034a02942cd8929282e003418d879d037906962c780a50b36078413a8315282e003414a827f239a1b04253894f08aa218c6a2879d11b104363038275052a09fc2c7892b0b3607f403583470b72051c55386c30cc6218c04340138026062c0ed92b51072478427e89770aaa13c491e893d24ae1a443b881a509c20dfc605810d040610820d2c6910ee223f40d284aa8027018c0c2817f127e0084180801306262d42180c17f00c6172c180884d04510c060318041030a24fc010830105022b8a180c041223d0b3e1898500821b119c95a93212432478427e8281107225dc23392b506fe24f421140e197ba2e9c1738b988113112c27640038c12000c00886070602000c1fa83ff019606bc10893a50f2e0d9c01f916d01123fb4167821f108602640b1810b01c24e0448488e51dfa11e48ec870f27520432180c0030bfa534a001c36307fe0fd4306879700462bec1ff83f50c1a008c3048797059e000c147959904590b3e1ff83f50f2e1a4c003860d00450b2e34689390cba1a2a153c35b138d09de30086e884bf109c214800881d30f6c07442498576192a0ffc1891156007411a8120838f0274971416583da1bcc03a847b05ea509497690f50db2072c0e3816481ff23dc14a407f80ce28448f88a7103d201fc5cb828f05962df45b380d301fe2e3c2e892810e3e463c13b824d06262e2a07fc07f07de2e5a03fcb6706322e640338a1123e229c40f480b307e20fa45c7405b80fe18849e5824903fe4ab43b8880100b60c6407f85cb288e003c08e818b119103fe03f801080b7041c1bb80ff07da016cae081e083ff01fc28d88010c7e01fc35f862103fe228c12f878a849301fc28d82a680ff019c361824900fd0a2616a8288839325240c1805280ff1884a23811d003a) (q (ReplayFast.packedGroup 6 0x2ef21f6c32f17aa0fb41fe8a1887db0cbc5ea916307f62f621f2c3e917850cbe19787d487c3068c8dc432f897e0c645ee424d87e62ef2030c06127d503060608acb049a0f92060c3fd13ea03041f4824d15a22b341978073158e172406a92c515190cbe1268ad1065e18ec554432f87d22b1c1268a8d01822b3456886ed0b4a4c0c401824d15a20304566880f065e1a6c1898ac4864b01cc09e83e0849b2a3418c8073049a02bc03389f4849b0c6418a8aa9151a29dc0608acd049a0a3406583252562050c8bd92392212102c0078283128622ac46a8e3526cd0c960398aa914ee080c192813d1d3d09362ae80c187fe27d455483ed062a0c645628073151a02bc1478a9f14ee034c126820301821d8c13543ed87ca0fec56543e5897e2b421f0c32500090f7e00d843900090f7608080ca87b702f448c81b5110619b21ecd26107af48443309408879b132c6c743c98d660e8a1dcc2b31d6d0eb635f813f8c7e1782096c6dd132a1efc16e405fa94e12ca014c12d00520eb402f818527d5017e02f813f23cd017e1dc83ad023604b402f80291c4e126c1e481850cd90f261d6812d005252d43d793ea877304b41d68029002a242c9f5413f86ce04b601583ad025a397421983631cad04b61de923480bf017c087802b825a364c72a802b1d75017e1f4813f020e36dc1d6813f0236045c00b8371020e0084014889f00be0f6c1b991bd1d7e0f8c1af413f820e00841d6802901ca04fc44f81b702810ed62ad86e88763196434843ad8c160eb41b390de875b37cc75d80331e510eae76a89e911e61a8c1d2c53f22c90e662ec85d50bae3584a5540c1a31e1e44060439182ae35d21c5c5d90bae51421c1c00b02024c7c030424f8c0e093a149c38b0706181c08783912c1a2ec46f083b10a0e162414990f287230e2c087843d18f90e36087838b18fa00141c684432c190e361c180dd8c0e037215cc2b921110e2e92c8382870b10c400d438393ba0e0c958959687070e141c18adc870b277422192390ef90e0e8db89dc86ff0a3c18988ac86ef2e2431d8ba686eb168c376863706ee4d8c2f686cf06e90dde31b86d30da2509c6a14375a35a1aea1b5c59129de0a5c05383e5120d0d9630386c886c3188402d864883f724fc47541a580ce07ec14a8283034a018c1b085b10b6a1b044c34361834a093e4b08400834b0d8412785b103490d8614a82830aaa253a127c24f034b00440d28400849f0a5414181fb0b6a06641278987052a0a0c31185b506320c5412b8147278d0d66453885486671254abf42fba56a01c472741a3810602140d14299816210ea0bbc0731512052a082d46f027a001207cc64528b6002200dc5bf1d020d9c1ac909b01f2420c29585bf1d02041492b8fdd007a041c14a826f04f640f400d8177007e1e5414c908e82ef0d6429585bf1d02041492b810701f20a5413d903d04de426c8418fdd0a4a00f47798361251103e630385bf1d0204140318609043e03e401f83ff07d60fec1fa82fa81f304142df8e8100c614ac92b8609043e426c1ff85e721063f7401e83eb07f60fd417d80f90f2a006c81c908f075605da17dc52b0b7e3a0492b89db06c22daa082c3651fba16fc740837306660dac84d836721061d74779810505f50dae2df8e8106ce0d621b2c5bf1d0214ac92b43618b7e3a041b3947a86b3420c879843d07624272082c105003633a421f800485f7420c84d83b505f50d4e21f8b568697162c72943478e7e07cc4b84345836e07821a0c21d232615c2131c341188a3ccc1318f4e86870924049433f8202150a19ecfe31d0e423437e90a086471ba418388aa84bf097c86a84411f1d0c3644c82fd897a13245eb42f784ca151a150c0d5000107f61b3801083e70af444e41eb91f2451447441c193320684560419583da065209cc0d301ee490498d410982722182075d5712725033628f82690b8d024e002836303f901461b989ea800b01447b1800525621682028d1b7000b024c7b780511c823c9c0028ea500220dbc1b180531eda3d8c7a282430381024e0288e411e4e001475282690a3e024c1b2835306c63db47b28f6b05fa1bf2049cf271d4a3d8c3ae8243019a3db2028c36706e23d8c2188f6a806345c41508d82800b00147b180511ede00c408282111e4e00f4049803f06e607cc3ca8f67052a0bdc1378f4504ca0a62049c0051ec601447b783b504223c9c6c487a70e9e39041868f6d0486024c0f54031800a3d8c0288f6f07ea18247b683eb07fe0c8c7b380eb021244fc7938e4100623d12191c3f507fe4e9406580051ec618041bc843d001210941918f6927fe22da191c0030c8901463039307000a1b0c4404005863e3d9c1b28f6d07920d8c7b58005067a0024349866f079a3dbc1d786b90642322a002c005079a3dba002c3651eda0d4c7b283631ed60d9c72083c9000a4e549998f69088a1052002c3c9020a012c8e78f4506ca3db41b38e410f621d3c00280511e4d0c7e04f83c900964542186c0cd1c810c061b892b483e70d6c7b283671ec645ec7b78f391eda3c9c1da81f2812718b40378f6306023d1418580111e72008c2338d451ede0ed40494301a5623c9c03780311ede004413cd3370d0a181c4dd4031806209e4939800483d73c9c7b187c726be09940f58f4484f3147419c827906020ed47b143018012) (ReplayFast.packedGroup 6 0x3f2c993843f1e49126e30385bd0933043c7e284978d8610f404643b7874e0edc4588eb6876f043c1db8fc4892b080c09887131e5d12061d383dc88fb484485284f680c33cf40824045808a018223cd2050f2624ba238c13d08ae0012235cb750b4a2f5a12ac2550d3d1196028959085470144348410990c20424436411382260a8a080c10119d1118e2aa8628881f103c9f9446196d22ad210ec00b221505d643a953f1371059e10e8e030b1a0e9c0ba824f02ce1a3c0dd424f820e08741d3824f074e0874701858d06e20fac03585ba80b32ec4297805887f30fe47f0445f85760abc7af417b875e05ea22ec93f0042039c2a2888688b701d45b643d3827a0f4a00ac015001a4faa0b8c69d1db205c44ee4457a93604ac0978b2887570eac2bc435386a60012225c5c90895114e2e4918518a5112e37885f2887716ac043811b003d10d603a8c2c884f0de40ef441b80a60a4a1e2c077030d032e1e280ca881f01dc883440b90de01dc28743d382c2022400440f98d6e03e2174cab105d230aa1e1c5dd0fe2275a09fc6bd027d0eb61e1826907a50eae2ff8d1087170fac259435186163b6211ec2f3003507d60fa90a280f708f403d41c78202071a14fc53727e10a560eb80711191065606a85c9032909ee03b84dc840f081c08b831907ea0c32103c3fb022d03b607688c680ff01fc5c64117822e2f4c25f8bdb06322c0408b84c117a505e603b8866822f0fcc0dd8bba817f01d40bc8129017d03be2e486f525ad03b6152838b14b900a60428083127e008410381c3031500762478011010a323c24780110216020c076802129a61a4c474801d0f120a3c8f8802881db48f410f4029810a008424794d303d646f413d883f01062b8c073837329a60d9c14a802108020d44042828b01da081c013818b022e00a2076c25901da0eb418d4029874e46f4958810b004219ac03790ef253e227c0d1827d06361adc42b86c3228e15ec077829f07563b5401e8028853f052c14f833704463a6c37f429f896e2dca145c077053d06ae13781ab0a8a0a2a1fec42126410fbe020840b27d50f9e0df826917210bfe12682ff08350b36166917b20110b36166837321b90b36851855904820dc4166869304990f961a286ca875f2404120823f1c6d050608c92e700ee05021c8c3e702960e441d784c917fd0ebe1d783e502950ebe1f983af18250f9e1f28bff035e12e21f2c3f30982304a1e6c4c102950ebe18c84bf18350e4618c8c1a865f0a0c067417782ee0cbc1f242b7856e0fbc15e840e86fb0df41e6893687132bac3568a98851b32c41464377903a1a4217ed17b00210b3e131843f1da9095e04482628437095c14b42098a320f9a102d1b722f6137c01141bb83760c640e7c4c905fa139c8f881cf074e286c5428b7b173202cc097848b0c8a05844f08009112a3be20f7c2f30499073e1d383fd061906ee26581bb15fe55b40dd8aff23e2295c1268af3089604f4179800483770e9c6624137927e075440f91f2826b007410241038cea093206dc3af071101de1898319020604d409b893f036e0784071829500ee036c43e864481b701dc21d8103026a04dc0db81e101c622d4229923903760c6449f829513ba0b3c22492d323e205f443e8b2d01b60bac03684bf185d036e06d8d4682fb07cc1dc81bf056607ba03bc319087648e40818135026e06dc0f080e3116a06ec22989dd059e112496980770c8a05f40f981cf037e0934171945b18c905f637186dd026a0c648f884b5086a0e440be41cf85ce0bc40f98377037d01de37186dd0876040c09a8137036e078407188b508a648e40dd8319127e0a544ee82cf08924b4c01080e523e2086c0e789b91aea12d41048077084e1a1444291e6884f109c0df42098cd61b8c36e820303e6082417e8773110a0eaa229c135020604dc0db81e101c60c641678449037622d421d923923e206bc22b845d08b61b74371865b08a51176322867b2086428c80f8ef91fc633fc5c384bf09f1116e09a8103026e06dc0f080e3127e21f414a4457826a040c09b81b703c2038c1678449127e0a542a4887d026a04dc08181b703c2038c18c82cf0892152410d91f10dba1b8c229c9b908a335d43574449a5aa4982167c1b714ea0b3c5f8443b826a04dc08181b703c2038c49f8ce087af0f5c16f4435826a04dc8f884b515720684964866c859b4bec4bf801a82cb0a04473893a819b0ecc06640fd8ace0592074c0fd01d109ee32c82cc844309ec11040a78b22029a11ac10123410286050823486630f8c19844338a5a4832215c1db08a50e2e1ff838a83f307e438b4429976a128a19bc70b066d0676010819c884708dc2cf442182a6213220ec45112f1105608089b08827076c3fa40c7808e031a191c90905aa0c8a208c319062622ac15585fb09ea521a207c2b3057e3c92205c7af0d950fde00283f7048208ec79043f79e6208cc79f43ef8012023415882b687db0fb47bc84251f190fb621f951287cf09049ae875487730f9c0f983b91d910c46354814c834724fc01081a3010a259c18843e5952628aa197c32f02ed02d614c8a25016a282a197c299016a2872146cba31801022e78d808b177d09361978bd5049a2de41978bd507da2e141478bd907de2f741468a19016647c454181e907e20f921f7c32f17aa0c641f98b030996))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4a05ac0b500e6300405783f880b3181c02c44e9849253ac15f8f28827f16d409f853082f305e414544e18c3a397a07cc13d09d203e2227c44f0009116e4198fb48713181c2f39087206e088c7ea86831dd908e6060845b047108561b383ce819701c418c821500e2032a10ac28b0c89035e7d982671d6d032e2ce932506260c6400a850707de500c2708d7127ea035c06589dc81af0c64010896101ae12d417782f105c60e24abb8abb157a12bc56140d7822e28e406b85a505ca2784abb8ba681975694318402180420852033c067019503b603380ec8937019c24d454580ce32aa14ac06705290dde01083768787019c1e143e180420f822a1c02114f504fe010813e826b008409a401d80ce00721edc02107b50ed601083b480bf019c02f40b580ce02d22a0c067228905de03381768063019c01841eb80ce07aa07fc06701fd072603381c882a3019c0a8439380ce0e4a206c067081914e60108544869300841a4453780ce150229ac0210ded14ce03388be8267008409945318042252a0cec067033914b60108b768a57019c2ee45298042259216dc02105b5149e01089688a4b008456d435580ce0d52072c02101c912ce03384b28a3f019c44b451b80ce23e228cc0670fc5145603387f08a27019c3cb451180ce470a287c067276d141e0338db68a0300843f744f980422b8a27bc067131113b6010890289d7019c4a244e980ce2472270c02110f5070e01081c289bf008442844dd80ce4e9226cc0211039135e033931e89ab019c8e044d380ce28d2255c067146112a603389f2804f008401344a580ce283a24ec067142111be0338a1288db019c4fe446980ce289a22fc067143910e60338a22833300840cc442180ce27ea20cc067149d10060338a4487ff019c52643f980ce28ea1f3c06714650f7e0338a16878b019c500438b80ce27da1bfc06714350d7e0338a548623019c50442ff80ce27b2164c067141509ee0338a0684ef019c51b425d80ce294a12dc0671409093e0338a0c847f019c200423980ce287a10dc06714a107de0338a4683eb019c51e402180ce00820e7c1cf047208fc79041cf907638ea0adc1f51fc505567f182432141047e0288e4c8237257422f83f8820b046c020827b2659040e164805d16e101860fb92b100c1033e71684d480c30a3c0fb805107f6012430383ff062a016c35f806102b622b406784211b02096c08284a91c5a3a9c081410587f61242067c28f03ee016c0308a81062a22b435f815b07f60c64008928b0046086c06782970352002c323849122d61e3a030c60703ee0144127861b0dc60c6414786bf062a0fec0248155122e3494008836700c20fd4692811e80c304f44f381fb020a2a2c030411f80220ffc010811f0106021448a835e82ab0fac12781f70ca6181c0248319051e0c54352825d039e0554354861b0c8e14d401183ff04ee12740c5427786320a3c0fb824f0c0e012418a86a504ba073c2438652849f07dc35f827683ef18240fb41bf837e0f9c36d41f7849e0bfc0fb8319051e0c44127831506e21cac196d16b0a0208b217fc37106c6008a127c319051e093c008804107fe0e2a081c9dd1db21a8c08189e8849f07dc3498607062a0044252818b010a481402483ff00421c0c30083eb07ea1a9a0fbc28f021e07dc1fd824f09220b2c416424f851e0c640fb810f062a22b4354882c83ef0a3c2b18607062a01241ff831900220fec1028db71b02096c12782b703ed093e30088aa83ef1a4c19684ab1db251ba0e7c0d913ba04120e0c235002101261fa83ff009106b600182930cba0a3c30087f28337054c03883c481971b0c2c680cb07720efc0d640ed941e2dbc5148b748193155c06c4071862601c41ff8021038210648bd8319051e03b4064807707f6181c1b3837106e6006c95a82ff26421e8419b4179800605e2076c31303820ffc076828f07fa497427e83eb08d103b618c80c90f36073a064c1c1019207dc0768071051e0c6418983fd07ea1e6c6a940718382020c1ff8021010a066c03b848f00e2000c45e40ed862603b20fbc1c100ee0c020e6c2b7030707349cd40c987ea043c0e08077000a0fec1ff802103ee00fc3cb80c9013a026420c819b0306006c127843909a5093e5fe8bf908de000c60041f7851e45ec08781c100ee181c1278a4b13ba0c4c0fb848f07bd093e1fd8bfd0632518a0e0c3f507fe36048e381c106e20d9c127801b07f61ac41b9801b07f620fc23641c1a2f6182418c837107f60ffc2f3828f0626360420a825b06fe081cac881c10f350dfe3038e2d01b23b641bf8ad889ab4e9c00d4419890e01dc041841889a7181c8438add0422535225cc7eb2b8912a600d89dd274d129e7a68eaf04ce3e62252c28f03ed128618181fe893b010425941fb9daa3b6421c8262836b07ec0da833e893700844b29255276d06ae29a92e4820f010412693eb020e534c10f817f003a09f40d541f9a56607e20a0c04f0281126603b83ee816302c4953449782621aaa249c07723d5107e08c8322883301c420c43b785061792199c3b71f9e0ccc1b98e5086670edc7e786050a4e12642dc8573083e01bc19943b78936124c24b83b7011a126c1e3843d1f89124e1e38fc4876f14bc24d83b70c0e0f1c1df83cb1f8a3f2475b8517006e0ce49c4879f1f661ecc9a688db0926) (ReplayFast.packedGroup 6 0x41fc0188eed004e40dc04880d3007202da048c09701ba00dc0d88253210e04047ea95850e8a1d243d9809122ce052c8a080da81a7083c15a80b784ea0012048c0dd210a00dc0d88253210e040403883910bd217ac12f857f06523f54ac281f11b5244843a191bb0c2e184c14e80b70e3e03cc22f403181ba00dc0d88253210e41fc2bf832920ae04047ea9585210a07c46d4803521d20244018903704e61d143a687490f661c6c8b393ad01a602e408891750b5e035434c81e501ee17ac2f492c30e3e02dc29f86130e8509ce7ea8de50616088a018c0dd03623f5482b803704a6421c0809585210a00c46f2917704460ad40318005286204141fe825f210209bc30c874080631d143a4912122ce00c212fc53f02470d6c83e4101820224a420d410194961f7c013c03f020202740e38005070626cc013827d02462d5a129c371002906c68bd803681d70b0400240dd86ce00da019c3bb0065034e1d98708806f00dc0878e7a806706c40199412806f03ac01b80dd1d0900de0699239066a094c72980371c5e394c08f875c81a70cd4069800484a710fc2188425000a006c73f804703ba4cb2075c43d1d0d034e21f8e7a806f167442f8e2f01d6086473d80370a3a0ce43cf87a722421c7412982691b06160c28280d3088e0794ac940eb8b3a217c717825f14c639ec12f8e5301d6094e1858e6c81d700dc28e808f22e203ac17b87f7035e04c489080051b06094c09e916b04de0be4196822884bf39ec01b8be31cda099c168424597fa08362638c02840b232c122816683fb011434941e7821e008a0ebd4e928421b4c24f41d3808a24bc49c8875076907461d6825e838b019c072c479008b0114008891700c218fc31e81c50ab901161b881d300a2018431f863d1a4a1a4432e83b123c246f40eb9325002a016c18c866b03a2039409e836721e63bf4387847703fa30449af804481cb021431e863f0d220ec48de81d7002a136418c80e5042a0e3c1ca91fb0042079c00e84b283fb088c21893a881cb47c431f86910762136432e91e106b608fc0fe80e5073600820fec083029e11742ae41e7829e062a0e8c4d9132e4e04a88850703a20e5c8f8823e83af005431f84d9063200fc6f785411381074e02894d283a3196cacf84d88393054c22441a9840a1572081c23b020502c60f280b0834b030c1ed40c7818e2f3a0ccc6fb038d03a618c95a48147028c07440c780ee031a0b6c2cd1d39051e0b183c2827f1b9415b40eb84ce03aa09ac3a7068104b61698288823b11cc9b9410d8dbe04b2076c0610fcd038e29993a2819f079c0f28438810f074c4af406780520f8c0334053866200a601493fb00520054303808700ce0efc02981190f3210a4208813d0aba060403580250b6a16c418a8d5725a501ae141832280a7021c03383c7077e00a43cc88d880530054303802900d60d8c1b7808700ce0efc92c8053090a21d449c83b51bae265ca1583470969014e014806b002a021c303806707960dc41b783bf06ae06940298493063617d4012405380ce0f2c00a83630922456c4a180530912033c149867b12da0cf2067c0150922456c06c4087802a0d8c3038b8108fe12341f986c1063209cc45d8997021901ae0e88607176214bc00a80590a6a0edc1ac4029802a09e400a8371021e496401440439dfe110c78e4029802a0dbc23386070b3a393408b804300d600a4245848d07e60c641268089027a10349d1844f1d5d01ae303801506de393408b84670b3a0adc2ae83190276014c1dc840d07e616d42d880ed039204fc16d8293015e1462021c607002a0dbc726811708ce16742de930717020e9c0768053052600a40f9840706660acc4098fef080a3ec2014cb8f093a28a45ca40158fd20054303855c802b0044021805309ce019c1df810f01ba01ac1f7801509fa480c21d4015821e01ac020835b002a00a48ad84db07de04d447486e3259d01ae06e801e8053139c3038067079601ac06e8693002a021c214852d035207540eb93f5034200a42d888c5019e275406c838c810f043c06e801f021e03749ec8086808b3fa47818290802b005402282a9054a181c18a8dd6805f47848dc802e808b047408c818b0a0e004200ac0e309ce019c0088015028e011428184f50c42140419d8041003d011607180110a0e0aac18a804500a25644970404581c600440a3855727960fbc0228cea828f038c008850702671b1c19140e389ce019c30390eb02a6062c04281190aba0f8c07181e10c4a0f840d28dd7055503fe3b0952480cf04cc1b8813306de565436186070aba04cc0338485091e0d8caca8147129e1b743038273063204f446c841d01ce27e2033d59506324964aca8147129e0c5403380b502ee10341788e4d041a0d2c31c815480cf5654303855d028e253c458813302f60d5c11f913101fe08340338b8d172a131457941478c0e14dc2ae41338c0e16f40e886071b7e01ac170813307f2134418c8285028e05dc0b68b2c828f1344303806b05c207446df813307f2051c0cc816d095a4f1c2fa916f24b20ee20b6c5cd02da267a0ccc4d10c0e01ac17081d11b7e04cc1fc8273033215ec0a3823f07a2152c0fe80b5070e059c149807309820e4a1c3c9ad0cea19c44b190b9218e413c01b8517012e33541c344d18c0e074403582e11b7e04cc26883f98e8e)) (q (ReplayFast.packedGroup 6 0x4d20afc1d902a6057c18c822d0d8a189c09e822a845b076416b81d50d7e0cbc39441d983b20b7402d86c506420434315822b91b20d8c38241d98dc64814330865d0cca0eac94591f106320fcc1f481d903f34acc192857122fe059a0ecc3f3063207644b081f911a24e8c1d781ba8453088c19c8fd5032241f2111c7a70f461d3c8b382232aea427c6d88fe084471c3481f413982722db2107c6c50c4e2362106cf31057e401a00fc37106ce007a04ad2b3012a1912013c06f004e0dc41c240bb8cd60bb417a80ba84131bc40ca86752835081e6c191551c2507ee7cf884f08b507c68ec83ed04820d4a0f3c9dd0576098a0ecc40d016a0bc40bb41d780ee06f20e1c15d15322a542b381ed03ad06c604b84d3189e3c2461f41ad954a12aa0d4c0770315069e1f18bc08337066c40d87db0982514c25f846d06320dfa0cdd2f306d22e7a08bc319049a0b9c7d280188007000c08b417b80060a320aec003072105460018bb6829b000c2d4413980060542096c0030865048e001828a8227000c38c4111800608c2082c0031b39040e001919e8203000c59540f780062baa076c00316b1038e0018ca281bb000c57240db80061002069c00307fd033e00183e6819b000c18840c780062aca05cc003188502de0018c4a8153000c53340a38006097204bc00318a102460018c6a811f000c5a4407180062cca030c00315c1017e0018c6280bb000c5b0405580062d7a024c003186d00ee0018aec8073000c644403380061572018c0d52551008e11f800387ea00c400180610065000e14780610072008c0f38003062608840a6819b11a200dc1498238806301841fd80390046079c00186070bce15dc008848f051e0b2c01892b106fa0c4c1108207089a383a018c039006e008c0f38011091e000c11c81ad10d20a4a011c023021e00c201cc06100e200ce1fd837c8063000c3038efa80470fac018803307f6012401183670076052c1b8801b0c1227940018061051e028c01c86ff06ca08341c94039851e00c492e806302ba00e42aa836b043e4e9c44f92b48093008c1b8836700de0fec304803313ca00c41bc814b00c20a3c06780a300aa01241cc925d073e155418b4049800601249d483652b221894a674055894a2dbc09c8b648093000c37f836502ee0b8c5f740239386008c1cc8055006600c40088061051e00e4024839f1c5a1cac9fa805f1291015602a805d0cba043c011828f0071017630480550c9a00cc4f2803107f6000c008814b08ce0d8c067803b02f60e4c0bb80b50de613943eb88150c7219a202ac3fb006600c4001801102960d8c01183990d4e059c122403b8006059c5b64033806601c40f3403386f200c410c803316de53cc1478b6480670a3c01880710c0200ec10c8379000600e40cd8061006601244de803702ce08e2024c0391146165432f8d61074100ee03889c2807308ac3dc82288063182401d80030c0e00c401c8011089a181c00189e90bce0d8c1ab802b1daa23cc0dd8930807300ec3038003006218244f483fb05260a3c030807101460d6c1b8836711e63b6433a803900c6087c55f40398bce181c00189e90a7e3fb476c86750ad21fb4881912703f60424351805d02061d440ec8b710a3e093422282c70d264a7c7278ee480630a3c0d44003800601c40d340038006069c10880110092181c2f383630c02182401183eb07f60fd4153851309ba0a3c1898297045a08a4063832316a6038ca6080ed0e56216429e82b7028a25d4596840306aa00e446891230dde082401840398c0e00dc2b8803901822e341ea8c3480732ad42698075173100d61e085f480672a3ca798a868063143429183a92191009e01b837301ba06c401b8027006241fc0198eed04a6421c0808fd52b0a421413a835b000a41f401c8035202e088c02e943508461d2413791670aba179c038848122e900d613a874b06160dc481b8035256a4c8201ac00504de0e0417d9088806700c401380dd006e06c4129908702023f54ac2803521d2015418590370066018c2ae807100c20a5c183831a80ab00c401b80dd0362094c874908720fe15fc0808fd52b0a405c1118bfb019a12946cb874503ca179c88187b30aba4eb413793cd258500c601380dd006e06c43e88031206e023c05180550aba0e240319321052e0b4c187408f84a6421c2c087d11dda023c7ea803502025614137825122421d146f28223006601563e8816680671604047826f04a244843fb875f0e3602e4aba81af0d6e0c6c1838305025a05ba018d3c9004f037401b81b104a6421c7ea9057004e1f4477680310082001415a91770e8a440c04b8fd50fa23bb4129908720ae00c40208005056a45dc3a6871b006500c63e88eed20ae094c84381011faa561484280310e8a1d3489080b700aa088cad9943f206e56c41fe405584be1c6c88187d11dda01540028091006640da048d5b32b5e024480b40558eee1f44776805504de56bc81b80a906563592054c1052101015601a8817206e56cc8e680a9202e0be43bd811300aa070c84040b78fa23bb401887452206421412f905704a6421c7ea82b5000a0414840832b0c321fec04bd0372b6656bc80b8223012309bc9e681228063415c12990871faa37948bb8223056a018ca1f800506e20ff4485828109f1009e06e9057006e06c40808fd52b0a) (q (ReplayFast.packedGroup 6 0x3cc4790840506e238ea058c2b1057610fc7e2409b86de01241b181f123b20aec1b18059016203a441780b31e8e099404d86ae81670e9c21286e11e9102c63b58f7a815308440248363006a00a415b916f11b1026e1e0897481130a040194035806a085a040c33f002100d603b888321c100a60408029062604ea014c21101020c4c1b880292746012418a8ad70112001401a83f315fa0bbc97b408981020c4c1b88029062a4e8c28d80890066082c03586b307e60092044cad7023e0222014c08106c601240198313062a04fc28d82b700d6221c014840904de4e8c1d380f1013602a408f840901621f7c221815a816305a412484e9057e15bc7d840a981e2001412484e9039e3c842028079041a0d74795409b8626052c0248033062a146c15b806b0262001400481cf0c762dea040c081033e026c6f78010810300440408315062608d42a28099113e191400f4081862600440e081c7003b00740194061963e2d748d7805c8077018401d84bf01ba01fe04b808080c301f406e806100fe03da030c07d00ce039c0308319096e02a204bc097016212f406e40b1812e01f4264803a812f12f40598093012e0a641d393a30162019c22b813d1d6102ce25e85a30b4e2a5403e8a9a816301f404b84c9099629aa04bc0b1012e169c04980b3099202dc03e8a8512f620343b4951d009102de25e84c9044d02c625e84c9016255b411340b195de01f45734097897a2a5404b956d1531025e25e8a9500fa2a6c3358a6d0ace0124716837480ff01fc024409381260bfc04b807d099a108204bc38b0126130417f40938632108404984bf0715024e03e842107e6025a03fc63900fe11d425f8421007654842b38a8480ff130423a8639063202a417f95210ace295a036d56d00fa19141e94049809255b4596806d00fa024c03f83f307d202dc5978c3b187e02c4393880b1b422e6205bc093016e168c024956d28b601f402983f300fe19140bb93a31e3d02de02483e907e601fc049806d00e630cc06a85c9258a2f9203fc04923e201f41f9807f156a025e26480c080ff012403e83f3029a0fa402980932ada1914596806d00fe01d4092816d0c6a30fa049c06d009247c406381e92ada01f404b945b165a1bac2738105000601d44b9847f017102061f980c080db0124ab68b2d009201f426980cf093a159c273836f23e212a422f89bd0b4a014c84f404980da12fc040804902960c645f6408b8ca20bac2b389c880930124040c4c100d90126036808102020c6404b84c3016e0122040c08b063202041f18ab88117024c5978067016e05dc9d1807315e603940288b2d0ace022a05bc3e30101024e25f806c810301b404083c5063212fc26940818102024c592806d020207b403380b701ce2cbc18d85a5084e17d2073c045064102de080806d165a02dc3e48af2816f2cb423a806c812701b418c8093097e30fa049c093016e02b401180d500da1bd40d0831900ce075c0de80e706f203bc0ef84530ab216940368ab508c211ec41f8b2c81cf128c20583ce816f024c18c806d03da4c3c28483f103621c7c393855908ce1eec405925106f249545cc91bd1b422cb2049c31900da12fc04b408181020c6425a408180da0204033831b02022c945938b210dea17240cb831d15e602dc40585f31b4215640498b2c816f035408086f503da1f6c39380fb09ca4aa48c1814508ce063452d408186260c5459384af165d01b60408137016e2e5403689bd156201dc180872a816f04dc5f480b701ea313c2d286ed010212ac59481ad03ca12ec94283f1188e308461e93f501ce2e540f0806d137a054c558413797d202dc07a8c4f010212ac0b58c31062606b45ca8219026d05ae5f480b701ea313c2d286ed010212ac5ca8219026e02cc61a817902d61c9c4059303043905e607a8b9505f20c6c040817908ca0ba20b5cbe9095602dc04080f5189e2e5410c8137016630d42478ab103d205aa09bc13701e508665ca84ab00de01d4008848f156104de2d287210e4e1d94405826d048229ba07ac1c5062a23345f48b950956020418c8b2903ca06b405b8067165a01b44de85671562086407a80f301a201bc31288ef0e5643ac110813724720dbc4f442198ace1bc40c987230e421c9c40a8739101606cc19381270da64ad422084670ced05ae8c1821c8103009c040816b08ce001401b80b709562e5403a8ab10e561b9c2438c2b165a310437885671a62206c40887cb0f0e1db4985842f085a086408f87590425020601380370956020455880751729020605b822b165a1bc403b802700ce5344620864f172a159c0c78467030219fc40c8807089645cc61e8c2101ce237404083e3186a0144a5b418f804e00420b5c01b000a00dc0c7816b156108ae0138520843b0f8c61e41f9804e00da0edc6dd054507661b08ed283ab00ac479844d13d20e9476a415f82fa0a4a09ac1db0c520b7a03ec07d01b30fa4014407da3e201f2064d21124c2016c902407d8be201f2049c045125d01f62b18093008a01f410740938ac6036410781350126032206cc3f3026a024c02d80c906321a949d183e901b2490c16c938103aa451c1ce8efb11a104d61f98319064a4e8c0878166812703948f883e907e6057c18c80930d7e03644c5821d03f1024e8f88319027a03941f483f302be0c8406c83250126) (ReplayFast.packedGroup 6 0x7e2018c467001e121423f8039090e01e401883e3097a01ca018c1470062000c02a808f111e0332018c03115f22d2c07e825a806350843ec87250fae1dfcaff8031049a11b498782690e020122018d4210fb21c943e48031059101e601e803b14ca29a41f1851514ae1f245304039898200e2034c0bf009100e623f84870072003c238403988fe121c24280070aae02ec63082ec801f0c4c007898d031207fc02483190072165c0e6800f000e00cc01c82590d3e13cc27d8313131a02840c481ff239a012403b81b7068a045497384ed08aa218c074834680730c4c00782610c6201dc46f400f80920c4c01c806900f248e4109910909ea003c155808d81120a4a03cc03306e209bc0348049007201640038a9113ba04240af81bf0d3a0afc15e8263048e0d5c0a088f31daa06ec03c408980b2005c00482b31d463d0c1338f5e80d300cc028803906320164003826f06e24ac408f869d021227a4a1b91030fda0d5c32288f30cd6043c9988ed480730c6402c8363006a00a40198211007202a4002809704fe027439b818304c101960038887239a2a72027c85b1e0d012e1b183ce808f01643b789e8805f01647af8f2504d23a8a00bc2bf0d410036043926d14b9002e02c80071cd61852003c00b00fa2e0400583f3001655b4006802f00fa001c00b8efb1121005e1b18011061600bc3168017001a02b400f404380fa0db2017c02f001601f41858053002e002c03e800d000e06fc4ee805113d20fcc91a80431db219d402380410932012c04d4047802e002c006864302e2120c01e402f802e00340178047009e06fc31093cb00660a0c14088931c9d013e06c800a808f0c0c110402f8016005c043807d0b0e00ba021c07d069d00be0248017001a0c2c02782630562277200bd259247200cc5f1800d2562005c0179597011a00241588048805f46dc005800d2ada04b4958923917c600bc2538443008500be8db80070016003417e956d17c60a4c1e78671049a12344de803c80170124005830b00ce0034017894313ba098c15882bf009e06fc15682811c9d00be017800b008e45ec95881430e5600cc46a8017131d011e024800b0616019c00689dd04c60ac415f804f037e188416993cb01120782017c04900160c2c0178067001a001c17e89dd04c60ac415f81bf008e014402786212796239c117959103560f3a027c1e701ae046a023c4f109f615342a8855506ee05ca005c00b008e0104008404780160c2c0178067001a001c02580650ee2013c0234065801a0c2c033923913ba0124207817c809f4acc20793fd0a4d012e0ed888b08ca011e11791e1132601a42a183e480170c2c00680070016011c025840f0a4a08bc278888b09c24892025c067005e0034003804e808f019c017800d000e0c2c023804b009f013c1e7404b881e02ac231879c8017002c032879c808f250c0238993045e002c3ce40478616019c2a88771008d00be1538007004644c4019400d8422012c017871100520884494800d274600e40028097887e1f7a006c033001a00a40178711000e0a0c140841d012e06e418c80bd018625d46e38164812f00a42878371063601f402286bf0e52262c33380968103099415782bb1e8500be025800d00a2457c01a80330022087c141803f0e96229c26b92b5005e238c278864080970d8c273804b09ae00440098080801b0844019803505020034043c2b7009101ae53282f516b5018eaf58b04800f018c019917b002e27ac003401785020036090806a800f018c8bd801124724ac40198283236e00340038017010d0036031800d22f6004491c894322b6025e395849080871de4021400d87e60032031c00d077e00341e08062810f055c46c4063ab66018c00683bd059d018e006808700c650c41b883f30025021e024800d077e56cc1e0805113ba0ef476a83a7010e0d5c2188ed8810f3b544f4869d1b0a1e9c38a802b089a23cc0ea82f326dd0086031943112160082023c03513ba012404b811902f90036023800d010e1d5c9d14087801a4ac4043804700a20164ad98371089a191403e81bb2add021e023803305020a0c006805100b256cc9588011114e018cab9835113ba27a433a8087013601f48ff408780660c4c0ce80491e1a032c08d404780a2011c0088063043d011e023956d001a0114019828105060164ad98685014e0784209808713ba0df4ab6804503ae012401e82ef0619021e9d1831f006a00e41a94047a56200360238143008e0034884404d809226f40f7400d808e01340058033050645ec003800d0e56250a006c0470066027c04380b100fa003c00680332b66084c035831b09e60f22058d17b002212444a180c513c9027e04f834c810f011c91c8213221213cc00694690745011e02395b3010e02b602c803305060a0408a80968137016405a817b049a0904763409793ba0124191817c810f56cc02c89dd037e098c15f804880b303640334047813e13748a891a3008e012419182b6807b025c06040398152084418c804908ce00d401480ad00b21914ab6803d09ba500c08d810328ca12f425f803903ea549404387d70396123c39880c1086a1cd201ec0e9105e1914335959900b20dbc0dc804906c6026c8b7861f0826174c08d95770162264c05982af1eba3d0c7aa8f3704ca00f42be40b386c602c41d3836f1e52)))) (q (q (ReplayFast.packedGroup 6 0x1bfc0278ed08053130400c8bd7015e00041b9917b000e1bfa000c053098201bc00c80af03ca06bc014803f1bde13ac04c805d18de326418e819301aa00040a281e080bb02bc07987271016001c0d78d2d0066170c0f54053815e006400381af00a601749d1803f1bde00cc0f586df259101768bd801f86e6007a02bc06b17ad007e37f80028033006405781af008e0c5400f804922f600d402083b909424b4c0259438808f00240084019a562001c02880090022009c03780af00ae1bfc03386bf00b6011418a8047031247340508729114e085402e80c90106021401985390aa6000c12680190a5223dc10484c5096231ca02ec049035e231401e812912a60abc751404780a2002476c80470499015e00481af038200240088049035e143c28d86bf008a002401f84df04ea4ad4013849b29e2125408b4053835e044a025c049000e48440a981c907ae016c0c3851b22f6017201cc04902520bcc0164031847a0122016c01b001a0012015c45b03f60904119900c804b01d492592a8801b00342468025001201dc0a584cb09822ff2012c3e306ae0d8c1b783a7001a01dc2fb848d00ce00240a5848f090e07740c281630092119c0258379005a1adc018923725664a7c04a802b014a009401c82f10982305201cc15d16ea12940778b6e804b3fb401b8025045220248424031805a0034246806703ba012c1f180770bee2412016c00d091a002403b837a804b088c01b400d827a0c64004800d0cf619141b8836f247238b4005803702aa0892006c13d063200240ae837106de0124233812709160c4c00688d5280a55dc0a28225002e1bd425f8a9b05de4c5200bca9508720bbc03a8036801b122c004837106de48e409e831926d2003449c817508a10036acc822f1c9a0892005c00d091612341b8800906de0d8c03e805300162efc10281ba801b122c03e86450151002e1f483f302710026004803902c60034014800f062a07e40248ad7004a0a4c181813f028646dc0b3800505721cb40168059000e12e43d387150016407c02b807a8017001422182b88013003401c831515ae012424780290016138c018800f06e20094395926d00c20adc00b814300120acc7ae844f12d5018602484a1127a017427a91b703b1009600683150016138c018800f00c2128467b802480c3003401c831515ae123c0188007242201844a48063050e256c9134063809248e40324061809213bc1848064807300c400584e30072124202ec059037e098c15f89dc807300340148031001e01640038371062a04f401c805d06060a7c548825680bb003418a800f0062002c271802900721a14003847d04aa1acc0124039827a012401c82b7028646dc34688750cae2364440897708b2022413e8852807304f402c841711b246dc0e8400d8016138c01c81c500ba00e4247800d0092002c03086f500620164003837101924ac431684e3000e119c08f824d022e066a006c48f00620dc403180690e560032034c049001e001c2fb818107ae4b4c3ad806480c748e44c6804906e21cac21b82110119018601c837100c2018a032c059010e00d40af40638062001c1b88003114a01648db9239041d018600380032562047a02ec00b09c600c424840398016003c25f805d0016018424784bf0982138c0078467049e2d8c01c81ed00ca2c143e48b4c80c3002c00784670066019425f805d0dea1304582824f14d613fc5a6405d8982017201cc061049d002e01c806300e6023c0058003099a01a2005c03900c601cc047837100f201a42d2836f0015023e0f2852b091e1062034c0730072018c019800f00d2023c18a804900ca024404b841918da325c0c980d5092d025e02c80e4812302bc288848f0125023e574848f195d01a6039803900c6119c0348419038a086a03cc0730072018c0198031049a0f7c5e384f700d6123c0578bd714fe052418a8065175a2f0418e8193054101ce03984cd007101ce01c8063006201cc0698003015e0794024820305e204c431c82c50f061e0439d8767036612dc135819301c6092c67b809080e701cc01c84670092159c10182f1026218e4138867c80e701cc335803900c600c4003837108ce0f7c5e38a7f17ae13dc057864f009204c431c8079220a206c39d81b303260c545d6407985360062039c66b0072018c01893ba80d70f7c05784cf07e2069c5dc40638062003c246806300d601cc03c806d0b4a159c17a863502b101e637581e3000604ac31a82f503f2443403a80da80e701ac031807d00f2000c05182f500e501e60358063091a01f4018800f08ce01b437881e30ace0bd4095811d00d207da035c48d00fd018e246956d00fa003c031809300762bbc01e84d503ca0fc41f18ad480c755b4246807d001e018c07c835e80c755b4126846700d100e60358039091a003c1b8807d00da00dc031807914d601d41274063807601d40664039891a55b403e800f00c6023c02c800706e2093401c8054811f003c04b806c80d700cc018800f06e22bfc5a7806b14ca123c5ad808f012f0bc4024408f801e03b42b386f11a622064403807916ba0c54032844b168d01e62d28051001501ae007827b01da00c45a78aff06e220d45ad800f01da2bfc02c8007038a2d7401cc5a50016050c7de4031801e119c242848708fe00e403c803104f62bfc035807380ea) (q (ReplayFast.packedGroup 5 0x70a015c6b70082042c247812303b60c6c008801d007200ac4e2404180a20124020959100222a2c013404180920dc400784bf002d00fe0458bf4800b19d40024019a2220062019c967006500e60d18032806f0d240194031910e00ca017c0df006500ae13e8032800b00148024023800a3f8200fc0051f5d006e0028ec2803300147f94015800a3f8a009d001000b004c00c800f02c601240068015000a008c1ab80090322006a009c013003e004400ac049001a005200fc0130482090c01b4015802a014400f4023800a00540098037057638fa002c2af056a001200dc0151eae0aec82c40158036012400a801306860034008401b8c420054ad480452515005600a800d003100560098011002a18849e5805b0026080456b800f023e05bc16982d503c2566409a40198026004200ac6970092080412480eb29d5004e024806f03f20dc400c8023002a010400d808302fe00cc01481f30086004c024824d05ce000c22e9211173a14641048ba08053010420740158046012403781f905760abc1b880150402092400d92b505f6062c2a4811b005e0664040402386e2006433580510046006c04181070065008e02883710d2607f40ed801b024600cc18d82fb0345007e10086871cf9006e00780198092006c037837103f2090415782bb0032092402882fb1eb9006600c801b06ce012403781f9048208cc1578085003e103c15780512025007e12986c706160dcc20f83fd2066419c773907704de081a00dc3ef009201bc00d82bb03f1006e024850700de08040fc8241055e01441fb81331eb9006603781f9082a0dc401f801907ba06d460391f1256a00ccab9891b0045006601f8371034a1504273801906e608cc120827509d60a5488c8371002a08040098337205a00ac1328c0a803300fc09185410039003e00d801f00722dd4004800f049a142c018400f803600e45ba800900060064235802915fe003c376801f00a20124ac8863b025e2e8429d8313175a273416187850d7500e625f800f803200a4582801f16f60124007801106e6009c02682e52b222e9a014c0190052006c1bf800116f500a600d8029098e0f7a014c01b003200045cd401baada006400f806d009a1d5c0b083f32b2a04448514019863201f400d83df15fe00645ba401b8632007c04b824d009a11ec00f801b007200240a5401f80fe29fc00f83190ee9007e049807f14ae29b4000c047015e001c8bd8029003e00040d785748053000403780af01e61c9c40584c1003207940d7857522f6001c03383e3020617bc7688ec7046e015a000d17b00de02bc003806703ca014c000835b06e600a441885a507e2) (ReplayFast.packedGroup 4 0x20c171800d024600dc02f400d80a20032009c00500160024024803b0022003c1778026801b0154ac88070800b1adc005800900b2001c2d2800d002245ec0418013003e0064002801680330164024807703520c4c01b811b029e0a9200bc00b00120044042802700de0004003831b00660074018824d16b62d2c11d8194801b002c2d2800900b2001c008800f22f6014419b400580b2008c028800480170034273800b001900561788026801b003421c801508d20c641e64015801a12fc21c400d802e00540338049001a00440138e2d0a9200940a8801900360c544d28c0a803730741788b7a8033057495a8035002245ec0378013003603fca0d80d1021e0dcc31281151fda008400c4025982a0bc45ba400d802e00540ae804908ce00341b880410e56152401680292a4a1f5c40a802502ba307401f8b7a8053305c012c3190262052a00bc0150092014400b801103fa56440138b7b05c62fd200bc051002a0574024846706e2123c007801703da54943eb87d90e621c94012803d03a62a6a012c12f00490056015801522f646dc10992b12472004427a846700821cac0c3842b0a9239a200ac02b0d6e005400880271c5a152404192b502a600dc014810d00720c6a00ac467001a0dc40208ad70e5619ec2a480148083003c71681f900ea))) (q (ReplayFast.packedGroup 3 0x934042808305c609dc95a92110c4a0016017892080070004024809305de003a000c005001600040018009000e0124006866b0022009c17382f1001e020c00a8319062a2bd41ec92b4802b003c0708037160900360058001000600240038049001a0044013808300260934171801506320c5459a804b03fe484200acb63006e3192009c00b001200440428051024600740fe8033063500360058001000600240248011001e009c17182ef001a2bbc18c8a68801b000c005800900a256440fe8ac28007000c002c00b0012139a001c00b00120124002800d00220054001400d800a002c00080090092004c0088003004e) (q (ReplayFast.packedGroup 1 0x24001818f00160024000800700920bcc17382f1012611bc00892b52422189404280830009000e0058009031e002c0048001000e012400180130022) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34094 : (runProg 6 (evenMask 217) (s34094,get4 s34094 0) p34094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h46 h84 h86 h88 h90 h94 h96 h100 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,Z7285,(R u1 Z3 1)⟩,⟨Z864,(R Z4754 u90 90),Z864,Z864⟩,⟨(R u104 Z2080 104),(R Z5388 u86 86),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6655,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z172,Z4064,(R Z7646 u92 92),Z172⟩,⟨(R u88 Z1161 88),(R Z4934 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2274,Z5811,Z2274,Z2274⟩,⟨Z3097,(R Z6824 u92 92),Z3097,Z3097⟩⟩,⟨⟨(R u88 Z391 88),(R Z4244 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1471 u30 30),(R Z5070 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2533 113),Z6083,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z6999,Z3324,Z3324⟩⟩,⟨⟨Z595,Z4468,Z595,Z595⟩,⟨Z1887,(R Z5214 u84 84),Z1887,Z1887⟩,⟨(R u49 Z2707 49),Z6312,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3568,Z7144,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,Z7356,(R u65 Z30 65)⟩,⟨Z940,(R Z4791 u86 86),Z940,Z940⟩,⟨(R u42 Z2139 42),(R Z5427 u90 90),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2947 113),Z6708,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4112,(R Z7686 u92 92),(R u65 Z232 65)⟩,⟨Z1259,Z4964,Z1259,Z1259⟩,⟨(R Z2342 u110 110),Z5859,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3140 63),Z6886,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4306 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5103 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6124 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,Z7037,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z648 79),Z4606,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1920,(R Z5243 u84 84),Z1920,Z1920⟩,⟨Z2763,Z6432,Z2763,Z2763⟩,⟨Z3633,Z7175,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3959,(R Z7432 u92 92),(R u65 Z63 65)⟩,⟨Z985,Z4879,Z985,Z985⟩,⟨(R u46 (R u42 Z2155 42) 46),(R Z5573 u90 90),(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,⟨(R Z3012 u106 106),(R Z6736 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z288,Z4153,Z7773,Z288⟩,⟨Z1308,Z4989,Z1308,Z1308⟩,⟨(R u46 (R u42 Z2361 42) 46),(R Z5983 u92 92),(R u46 (R u42 Z2361 42) 46),(R u46 (R u42 Z2361 42) 46)⟩,⟨(R u94 Z3212 94),Z6911,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4358,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1782,Z5163,Z1782,Z1782⟩,⟨(R u49 Z2598 49),Z6167,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7067,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z727 15),Z4680,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1954 104),(R Z5288 u84 84),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2805 u86 86),Z6535,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3688,Z7201,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R Z7577 u92 92),(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),Z4913,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2238,Z5648,Z2238,Z2238⟩,⟨(R u127 Z3057 127),(R Z6767 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4196 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1393 u95 95),Z5048,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6032,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),Z6961,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z562,(R Z4418 u90 90),Z562,Z562⟩,⟨(R u100 Z1854 100),Z5191,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2658,Z6228,Z2658,Z2658⟩,⟨Z3525,Z7106,Z3525,Z3525⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4720,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2029,(R Z5323 u86 86),Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6580,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3765,(R Z7236 u92 92),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7292,(R u1 Z18 1)⟩,⟨Z881,Z4765,Z881,Z881⟩,⟨(R u42 Z2087 42),(R Z5393 u86 86),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6667,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z188 u84 84),Z4072,(R Z7651 u92 92),(R Z188 u84 84)⟩,⟨Z1174,(R (R Z4938 u86 86) u90 90),Z1174,Z1174⟩,⟨Z2278,Z5815,Z2278,Z2278⟩,⟨Z3111,Z6840,Z3111,Z3111⟩⟩,⟨⟨Z406,(R (R Z4258 u86 86) u90 90),Z406,Z406⟩,⟨(R u94 Z1481 94),(R Z5075 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2537 113),Z6093,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,Z7011,Z3328,Z3328⟩⟩,⟨⟨(R Z613 u80 80),Z4496,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1896,(R (R Z5222 u84 84) u90 90),Z1896,Z1896⟩,⟨(R u113 Z2727 113),Z6332,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,Z7151,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z7385,Z35⟩,⟨(R Z964 u84 84),(R Z4813 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5515 u90 90),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u113 Z2956 113),Z6714,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4122 u84 84),Z7746,(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R Z4970 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,Z5867,Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z6893,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z471,Z4318,Z471,Z471⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5111 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),Z6136,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,Z7043,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z659 79),Z4614,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u46 Z1929 46),(R Z5249 u84 84),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2773,(R Z6453 u92 92),Z2773,Z2773⟩,⟨Z3642,Z7182,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u84 84),Z7459,(R u65 Z67 65)⟩,⟨(R Z992 u24 24),Z4894,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2197,(R Z5580 u90 90),Z2197,Z2197⟩,⟨(R (R Z3016 u90 90) u106 106),Z6746,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z296 u86 86),Z4168,Z7815,(R Z296 u86 86)⟩,⟨Z1343,Z5023,Z1343,Z1343⟩,⟨(R u46 (R u42 Z2365 42) 46),Z5996,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R u63 Z3233 63),Z6916,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4370 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1789 u36 36),Z5169,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6187 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,Z7076,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),Z4688,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1963 104),(R Z5301 u84 84),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2814 63),Z6547,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3719,Z7219,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,Z7596,(R u65 Z128 65)⟩,⟨Z1095,Z4919,Z1095,Z1095⟩,⟨(R u42 Z2243 42),Z5683,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3068,Z6776,Z3068,Z3068⟩⟩,⟨⟨Z349,(R Z4206 u84 84),Z349,Z349⟩,⟨Z1402,Z5053,Z1402,Z1402⟩,⟨(R u49 Z2509 49),Z6044,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z6969,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z579,Z4436,Z579,Z579⟩,⟨(R u100 Z1858 100),(R (R Z5195 u84 84) u86 86),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2668 u36 36),(R Z6248 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3534,(R Z7112 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z763 15),Z4730,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5336 u86 86) u90 90),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2860,Z6595,Z2860,Z2860⟩,⟨Z3773,Z7252,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7320 u92 92),(R u65 Z22 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4770 u84 84) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2128,(R Z5411 u86 86),Z2128,Z2128⟩,⟨(R u49 Z2926 49),Z6679,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4088,(R Z7664 u92 92),(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),(R Z4946 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2291 u106 106),Z5828,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3122 u92 92) u128 128),Z6860,(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4280 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1499 u95 95),(R Z5082 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2541,Z6100,Z2541,Z2541⟩,⟨Z3353,Z7024,Z3353,Z3353⟩⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨Z1905,(R (R Z5229 u84 84) u90 90),Z1905,Z1905⟩,⟨(R u113 Z2738 113),Z6347,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,Z7162,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7395,(R u1 Z39 1)⟩,⟨Z969,(R Z4822 u90 90),Z969,Z969⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5528 u90 90),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z2969,Z6721,Z2969,Z2969⟩⟩,⟨⟨Z262,(R Z4127 u86 86),Z7757,Z262⟩,⟨Z1291,(R Z4975 u90 90),Z1291,Z1291⟩,⟨(R u46 Z2352 46),Z5872,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3165 127),Z6899,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4338,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5118,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6148,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,Z7050,Z3434,Z3434⟩⟩,⟨⟨(R u46 Z689 46),Z4628,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u46 Z1933 46),(R Z5257 u84 84),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2787,(R Z6460 u92 92),Z2787,Z2787⟩,⟨Z3651,Z7187,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,Z7486,(R u65 Z71 65)⟩,⟨Z1046,Z4900,Z1046,Z1046⟩,⟨Z2218,(R Z5585 u90 90),Z2218,Z2218⟩,⟨(R u63 Z3025 63),Z6751,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,Z4176,Z7836,Z300⟩,⟨Z1366,Z5028,Z1366,Z1366⟩,⟨Z2401,Z6008,Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z6930,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4388 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1817,Z5183,Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6203,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,Z7081,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z739 15),Z4700,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1977,(R Z5306 u84 84),Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6559,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,Z7225,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z146,Z4046,Z7622,Z146⟩,⟨Z1141,(R (R Z4923 u84 84) u90 90),Z1141,Z1141⟩,⟨Z2249,Z5790,Z2249,Z2249⟩,⟨Z3086,Z6790,Z3086,Z3086⟩⟩,⟨⟨(R Z374 u24 24),(R Z4222 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1409,(R (R Z5057 u84 84) u86 86),Z1409,Z1409⟩,⟨(R u113 Z2525 113),Z6063,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z6974 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z585,Z4450,Z585,Z585⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5202 u84 84) u86 86),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u100 Z2681 100),Z6264,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3540,(R Z7117 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4735 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2066 104),(R Z5348 u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6607,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3795,Z7263,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R Z7338 u92 92),(R u65 Z26 65)⟩,⟨Z917,(R Z4782 u84 84),Z917,Z917⟩,⟨(R Z2134 u106 106),(R Z5415 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),Z6687,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4104,(R Z7679 u92 92),(R u65 Z221 65)⟩,⟨Z1239,(R Z4950 u86 86),Z1239,Z1239⟩,⟨Z2338,Z5834,Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z6876,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4298 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5086 u86 86),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2545 49),Z6111,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,Z7030,Z3375,Z3375⟩⟩,⟨⟨Z643,Z4598,Z643,Z643⟩,⟨Z1912,(R (R Z5234 u84 84) u90 90),Z1912,Z1912⟩,⟨(R u113 Z2745 113),Z6415,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,Z7170,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R Z7426 u92 92),(R u1 Z43 1)⟩,⟨Z978,Z4872,Z978,Z978⟩,⟨(R u42 Z2151 42),(R Z5557 u90 90),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u42 Z2981 42),Z6729,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z272,(R Z4136 u90 90),Z7762,Z272⟩,⟨Z1298,Z4985,Z1298,Z1298⟩,⟨(R u46 Z2357 46),Z5959,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u46 Z3194 46),(R Z6905 u92 92),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R Z506 u90 90),Z4350,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1735 u36 36),Z5159,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2577 113),Z6160,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3452,(R Z7056 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u94 Z705 94),Z4638,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1943,(R Z5281 u84 84),Z1943,Z1943⟩,⟨(R Z2801 u86 86),(R Z6483 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3670,Z7193,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R Z7569 u92 92),(R u1 Z92 1)⟩,⟨Z1065,(R Z4905 u86 86),Z1065,Z1065⟩,⟨Z2231,Z5622,Z2231,Z2231⟩,⟨(R u127 Z3049 127),Z6761,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4186,Z7847,(R u79 Z328 79)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5043,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6023,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3245 63),Z6941,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4406 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5187,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2647,Z6215,Z2647,Z2647⟩,⟨Z3506,Z7101,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z750 79),Z4712,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2006 104),(R Z5310 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z6567,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3761,(R Z7230 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4056 u84 84),Z7631,(R Z164 u36 36)⟩,⟨(R Z1154 u24 24),(R Z4929 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2258 42),Z5803,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3093,Z6817,Z3093,Z3093⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4236 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1447,(R Z5065 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z6071,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z6981 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z589,Z4458,Z589,Z589⟩,⟨Z1871,(R (R Z5206 u84 84) u86 86),Z1871,Z1871⟩,⟨(R Z2695 u84 84),Z6291,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3559,Z7134,Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4749,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2072 104),(R Z5384 u86 86),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2888 104),Z6619,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3813,Z7278,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,Z7286,(R u1 Z4 1)⟩,⟨Z875,Z4759,Z875,Z875⟩,⟨Z2083,(R Z5389 u86 86),Z2083,Z2083⟩,⟨(R u104 Z2897 104),Z6656,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4066 u90 90),(R Z7647 u92 92),(R u100 Z176 100)⟩,⟨(R u88 Z1162 88),(R Z4935 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2275,Z5812,Z2275,Z2275⟩,⟨Z3099,(R Z6826 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u104 Z392 104),(R Z4250 u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u94 Z1478 94),(R Z5071 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2534 113),Z6084,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7000,Z3325,Z3325⟩⟩,⟨⟨Z600,Z4478,Z600,Z600⟩,⟨Z1892,(R Z5218 u84 84),Z1892,Z1892⟩,⟨(R u49 Z2713 49),Z6316,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3569,Z7146,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,Z7357,(R u65 Z31 65)⟩,⟨Z941,(R Z4795 u86 86),Z941,Z941⟩,⟨(R u42 Z2140 42),Z5477,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2952 113),Z6711,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4114,(R Z7687 u92 92),(R u65 Z233 65)⟩,⟨Z1260,Z4965,Z1260,Z1260⟩,⟨(R Z2343 u110 110),Z5863,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3151 127),Z6888,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4308 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1659,(R Z5106 u90 90),Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z6131,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,Z7038,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z656 79),Z4608,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1922,(R Z5244 u84 84),Z1922,Z1922⟩,⟨Z2767,Z6444,Z2767,Z2767⟩,⟨Z3635,(R Z7176 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R Z7433 u92 92),(R u65 Z64 65)⟩,⟨Z986,Z4890,Z986,Z986⟩,⟨(R u42 Z2156 42),(R Z5574 u90 90),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3013 u90 90),Z6738,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z291,Z4154,Z7809,Z291⟩,⟨(R Z1311 u30 30),Z4990,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u46 Z2362 46),Z5991,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u94 Z3221 94),Z6912,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4360,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1786 u36 36),Z5164,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2608 49),Z6168,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3467,Z7069,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),Z4682,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1957,(R Z5290 u84 84),Z1957,Z1957⟩,⟨Z2806,Z6536,Z2806,Z2806⟩,⟨Z3699,(R Z7215 u92 92),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,Z7589,(R u65 Z117 65)⟩,⟨Z1082,Z4916,Z1082,Z1082⟩,⟨Z2240,Z5650,Z2240,Z2240⟩,⟨(R u127 Z3061 127),Z6769,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4198 u84 84) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1396,Z5050,Z1396,Z1396⟩,⟨Z2454,Z6035,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z6963,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z565,(R Z4420 u90 90),Z565,Z565⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5192,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2660,Z6231,Z2660,Z2660⟩,⟨Z3527,(R Z7108 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z759 15),Z4722,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5327 u86 86) u90 90),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u127 Z2852 127),Z6583,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3767,(R Z7237 u92 92),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R Z7295 u92 92),(R u65 Z19 65)⟩,⟨Z887,Z4766,Z887,Z887⟩,⟨Z2095,(R Z5404 u86 86),Z2095,Z2095⟩,⟨Z2912,Z6668,Z2912,Z2912⟩⟩,⟨⟨Z194,Z4074,(R Z7655 u92 92),Z194⟩,⟨(R Z1181 u95 95),(R Z4939 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u100 Z2285 100),Z5816,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3118 u128 128),Z6842,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4262 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1482 94),(R Z5076 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2538 113),Z6095,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3331,Z7013,Z3331,Z3331⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4498,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1897,(R (R Z5223 u84 84) u90 90),Z1897,Z1897⟩,⟨(R u113 Z2731 113),Z6339,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3577,Z7158,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7387,(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R Z4817 u90 90),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2144 42),(R Z5517 u90 90),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2958 113),Z6715,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4124 u84 84),Z7747,Z244⟩,⟨(R Z1286 u90 90),(R Z4971 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u46 (R u42 Z2349 42) 46),Z5869,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u127 Z3162 127),Z6895,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4320,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5112 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),Z6139,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,Z7044,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),Z4616,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1930,(R Z5252 u84 84),Z1930,Z1930⟩,⟨Z2774,(R Z6455 u92 92),Z2774,Z2774⟩,⟨Z3644,Z7183,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3986 u86 86),Z7477,(R u65 Z68 65)⟩,⟨Z1023,Z4897,Z1023,Z1023⟩,⟨Z2212,(R Z5581 u90 90),Z2212,Z2212⟩,⟨(R (R Z3017 u90 90) u106 106),Z6747,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R Z297 u86 86),Z4170,Z7816,(R Z297 u86 86)⟩,⟨Z1350,Z5025,Z1350,Z1350⟩,⟨(R u46 (R u42 Z2366 42) 46),Z5999,(R u46 (R u42 Z2366 42) 46),(R u46 (R u42 Z2366 42) 46)⟩,⟨(R u63 Z3234 63),Z6917,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4372 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u100 Z1796 100),Z5170,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2623 113),Z6195,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,Z7077,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),Z4694,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1966 104),(R Z5302 u84 84),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z2815 63),Z6548,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3722,Z7221,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,Z7604,(R u65 Z129 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4920,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u42 Z2245 42),Z5702,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3071,Z6777,Z3071,Z3071⟩⟩,⟨⟨Z353,(R Z4208 u84 84),Z353,Z353⟩,⟨Z1403,Z5054,Z1403,Z1403⟩,⟨(R u49 Z2510 49),Z6052,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),Z6970,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z580,Z4438,Z580,Z580⟩,⟨(R u100 Z1859 100),(R (R Z5196 u84 84) u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2670 u36 36),Z6255,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3536,(R Z7113 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z765 15),Z4732,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5337 u86 86) u90 90),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2870,Z6596,Z2870,Z2870⟩,⟨Z3774,Z7254,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z7329,(R u65 Z23 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4771 u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z2130 u106 106),(R Z5412 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2927 49),Z6680,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4092,(R Z7665 u92 92),(R u1 Z211 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4947 u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2295,Z5829,Z2295,Z2295⟩,⟨(R (R Z3123 u92 92) u128 128),Z6861,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4284 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5083 u86 86),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2542 49),Z6103,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z7026,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z621 15),Z4512,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1906,(R (R Z5230 u84 84) u90 90),Z1906,Z1906⟩,⟨(R u113 Z2739 113),Z6348,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,Z7164,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z7420,(R u1 Z40 1)⟩,⟨Z972,(R Z4823 u90 90),Z972,Z972⟩,⟨(R u46 (R u42 Z2148 42) 46),(R Z5551 u90 90),(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,⟨Z2972,Z6723,Z2972,Z2972⟩⟩,⟨⟨Z263,(R Z4128 u86 86),Z7758,Z263⟩,⟨Z1292,(R Z4976 u90 90),Z1292,Z1292⟩,⟨(R u46 (R u42 Z2353 42) 46),Z5882,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R u127 Z3166 127),Z6900,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z480,Z4340,Z480,Z480⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5124,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),Z6151,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3436,Z7051,Z3436,Z3436⟩⟩,⟨⟨(R Z692 u30 30),Z4632,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1934,(R Z5277 u84 84),Z1934,Z1934⟩,⟨Z2793,(R Z6472 u92 92),Z2793,Z2793⟩,⟨Z3661,Z7189,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z87,(R Z3994 u90 90),Z7487,Z87⟩,⟨Z1048,Z4902,Z1048,Z1048⟩,⟨Z2219,(R Z5586 u90 90),Z2219,Z2219⟩,⟨(R u63 Z3030 63),(R Z6752 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4178,Z7841,(R u15 Z308 15)⟩,⟨Z1381,Z5032,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6011,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6934 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4390 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5184,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2634 113),Z6204,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z7095 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z741 15),Z4704,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),(R Z5307 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6560,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,Z7226,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z147,Z4048,Z7625,Z147⟩,⟨Z1142,(R Z4924 u84 84),Z1142,Z1142⟩,⟨Z2252,Z5791,Z2252,Z2252⟩,⟨Z3087,Z6791,Z3087,Z3087⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4224 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1410,(R (R Z5059 u84 84) u90 90),Z1410,Z1410⟩,⟨(R u113 Z2526 113),Z6064,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R Z6977 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z586,Z4452,Z586,Z586⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5203 u84 84) u86 86),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2684,Z6272,Z2684,Z2684⟩,⟨Z3542,Z7129,Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4737 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5350 u86 86),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6608,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3799,Z7267,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R Z7340 u92 92),(R u65 Z27 65)⟩,⟨Z922,(R Z4783 u84 84),Z922,Z922⟩,⟨Z2135,(R Z5416 u86 86),Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6688,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4106,(R Z7680 u92 92),(R u65 Z225 65)⟩,⟨Z1241,(R Z4951 u86 86),Z1241,Z1241⟩,⟨Z2339,Z5853,Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z6881,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4300 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5087 u86 86),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2546 49),Z6112,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,Z7034,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z645 79),Z4600,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1913,(R Z5238 u84 84),Z1913,Z1913⟩,⟨Z2750,Z6416,Z2750,Z2750⟩,⟨Z3613,Z7171,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3911 u86 86),(R Z7428 u92 92),(R u1 Z44 1)⟩,⟨Z979,Z4874,Z979,Z979⟩,⟨(R u42 Z2152 42),(R Z5558 u90 90),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u42 Z2984 42),Z6731,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z277,Z4138,Z7766,Z277⟩,⟨Z1302,Z4986,Z1302,Z1302⟩,⟨(R u46 Z2358 46),Z5960,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R Z3199 u30 30),Z6907,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z507 u106 106),Z4352,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u100 Z1751 100),Z5160,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2593,Z6163,Z2593,Z2593⟩,⟨Z3456,Z7058,Z3456,Z3456⟩⟩,⟨⟨(R u94 Z714 94),Z4646,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u46 Z1944 46),(R Z5282 u84 84),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R Z2802 u86 86),(R Z6488 u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3680,Z7196,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4014,(R Z7573 u92 92),(R u1 Z101 1)⟩,⟨(R Z1070 u86 86),(R Z4907 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2235,Z5623,Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z6762,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4188,Z7848,(R u79 Z334 79)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5044,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6024,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z6943,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4408 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5188,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2652,Z6216,Z2652,Z2652⟩,⟨Z3510,Z7102,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z751 79),Z4714,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2007 104),(R Z5311 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),Z6568,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3762,(R Z7232 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4058 u86 86),Z7632,(R Z165 u36 36)⟩,⟨(R u88 Z1156 88),(R Z4931 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2261,Z5807,Z2261,Z2261⟩,⟨Z3094,(R Z6819 u92 92),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z382 88),(R Z4238 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1468 u30 30),(R Z5067 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2530 113),Z6072,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z6993,Z3320,Z3320⟩⟩,⟨⟨Z590,Z4460,Z590,Z590⟩,⟨Z1873,(R (R Z5207 u84 84) u86 86),Z1873,Z1873⟩,⟨Z2700,Z6292,Z2700,Z2700⟩,⟨Z3563,Z7135,Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4750,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5385 u86 86),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u88 Z2889 88),Z6623,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3816,Z7281,Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3828,Z7290,(R u1 Z8 1)⟩,⟨Z878,Z4760,Z878,Z878⟩,⟨(R u42 Z2084 42),(R Z5391 u86 86),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u88 Z2898 88),Z6663,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4068 u90 90),(R Z7649 u92 92),(R u100 Z182 100)⟩,⟨Z1167,(R Z4936 u84 84),Z1167,Z1167⟩,⟨(R u100 Z2276 100),Z5813,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3100,(R Z6827 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4252 u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u94 Z1479 94),(R Z5072 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2535 113),Z6091,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z7006,Z3326,Z3326⟩⟩,⟨⟨Z606,Z4480,Z606,Z606⟩,⟨Z1893,(R Z5220 u84 84),Z1893,Z1893⟩,⟨(R u49 Z2718 49),Z6328,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3570,Z7149,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7359,(R u65 Z32 65)⟩,⟨Z960,(R Z4797 u86 86),Z960,Z960⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5479,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u113 Z2953 113),Z6712,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4116,Z7743,(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),(R Z4966 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2344 u110 110),Z5864,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3152 127),(R Z6889 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4310 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5107 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z6132,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,Z7040,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),Z4610,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1923,(R Z5245 u84 84),Z1923,Z1923⟩,⟨Z2768,Z6445,Z2768,Z2768⟩,⟨Z3639,Z7178,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,Z7450,(R u65 Z65 65)⟩,⟨Z990,Z4891,Z990,Z990⟩,⟨Z2189,(R Z5576 u90 90),Z2189,Z2189⟩,⟨(R (R Z3014 u90 90) u106 106),Z6742,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z294 u86 86),Z4156,Z7810,(R Z294 u86 86)⟩,⟨(R Z1314 u30 30),Z4993,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u46 Z2363 46),Z5992,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R (R Z3224 u110 110) u128 128),Z6914,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨(R Z1787 u36 36),Z5166,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),Z6172,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z7070 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z730 15),Z4684,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1960,(R Z5291 u84 84),Z1960,Z1960⟩,⟨(R u63 Z2808 63),Z6539,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3701,Z7217,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,Z7592,(R u65 Z126 65)⟩,⟨Z1083,Z4917,Z1083,Z1083⟩,⟨Z2241,Z5652,Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6773,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4200 u84 84) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1397,Z5051,Z1397,Z1397⟩,⟨(R Z2479 u40 40),Z6036,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3258 127),Z6965,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z569,Z4422,Z569,Z569⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5193 u84 84) u86 86),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2662,Z6232,Z2662,Z2662⟩,⟨Z3528,(R Z7109 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z760 15),Z4724,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2059 104),(R (R Z5331 u86 86) u90 90),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2855,Z6584,Z2855,Z2855⟩,⟨Z3769,Z7249,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,Z7304,(R u65 Z20 65)⟩,⟨Z888,Z4767,Z888,Z888⟩,⟨Z2102,(R Z5406 u86 86),Z2102,Z2102⟩,⟨(R u49 Z2920 49),Z6671,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z199 1),Z4076,(R Z7659 u92 92),(R u1 Z199 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4943 u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u100 Z2286 100),Z5823,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6846,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4266 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1483 94),(R Z5079 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2539 113),Z6096,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3351,Z7014,Z3351,Z3351⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4500,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1899,(R (R Z5226 u84 84) u90 90),Z1899,Z1899⟩,⟨(R u113 Z2732 113),Z6343,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,Z7160,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z7389,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4818 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2145 42),(R Z5518 u90 90),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2965,Z6716,Z2965,Z2965⟩⟩,⟨⟨Z247,(R Z4125 u86 86),Z7754,Z247⟩,⟨Z1287,(R Z4973 u90 90),Z1287,Z1287⟩,⟨(R u46 Z2350 46),Z5870,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u127 Z3163 127),Z6896,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z473,Z4322,Z473,Z473⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5113 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2571 113),Z6140,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3432,Z7047,Z3432,Z3432⟩⟩,⟨⟨Z669,Z4618,Z669,Z669⟩,⟨Z1931,(R Z5254 u84 84),Z1931,Z1931⟩,⟨Z2776,(R Z6456 u92 92),Z2776,Z2776⟩,⟨Z3645,Z7185,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3988 u86 86),Z7481,(R u65 Z69 65)⟩,⟨Z1025,Z4898,Z1025,Z1025⟩,⟨Z2214,(R Z5582 u90 90),Z2214,Z2214⟩,⟨Z3018,Z6748,Z3018,Z3018⟩⟩,⟨⟨(R Z298 u86 86),Z4172,Z7817,(R Z298 u86 86)⟩,⟨Z1362,Z5026,Z1362,Z1362⟩,⟨(R u46 (R u42 Z2367 42) 46),Z6000,(R u46 (R u42 Z2367 42) 46),(R u46 (R u42 Z2367 42) 46)⟩,⟨(R u63 Z3235 63),(R Z6920 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4374 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1799 100),Z5171,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2624 113),Z6196,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,Z7079,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z736 15),Z4695,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1969,(R Z5303 u84 84),Z1969,Z1969⟩,⟨(R u63 Z2820 63),Z6551,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3725,Z7222,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,Z7611,(R u65 Z130 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4921 u84 84) u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u42 Z2246 42),Z5703,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3080,(R Z6781 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z354,(R Z4218 u84 84),Z354,Z354⟩,⟨Z1404,Z5055,Z1404,Z1404⟩,⟨(R u49 Z2514 49),(R Z6055 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z6972 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z581,Z4440,Z581,Z581⟩,⟨(R u100 Z1860 100),(R (R Z5199 u84 84) u86 86),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2671 u36 36),Z6256,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3538,(R Z7115 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z767 15),Z4733,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5339 u86 86) u90 90),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2880 u40 40),Z6599,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3793,Z7255,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7331,(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4775 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2131 u106 106),(R Z5413 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2929 49),Z6683,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z212 1),Z4098,(R Z7673 u92 92),(R u1 Z212 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4948 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u46 Z2300 46),Z5831,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3124,Z6873,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),(R Z4290 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5084 u86 86),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2543 49),Z6104,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7028,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z630 15),Z4590,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1907,(R (R Z5231 u84 84) u90 90),Z1907,Z1907⟩,⟨(R u113 Z2743 113),Z6411,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,Z7165,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,Z7422,(R u1 Z41 1)⟩,⟨Z973,(R Z4825 u90 90),Z973,Z973⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5555 u90 90),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u42 Z2977 42),Z6726,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z267,Z4130,Z7760,Z267⟩,⟨Z1296,(R Z4978 u90 90),Z1296,Z1296⟩,⟨(R u46 (R u42 Z2354 42) 46),Z5955,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨Z3175,Z6901,Z3175,Z3175⟩⟩,⟨⟨Z486,Z4346,Z486,Z486⟩,⟨Z1712,Z5125,Z1712,Z1712⟩,⟨(R u113 Z2575 113),Z6152,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,Z7052,Z3437,Z3437⟩⟩,⟨⟨Z702,Z4634,Z702,Z702⟩,⟨(R u46 Z1941 46),(R Z5279 u84 84),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨Z2796,(R Z6475 u92 92),Z2796,Z2796⟩,⟨Z3663,(R Z7190 u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z3998,Z7488,Z88⟩,⟨Z1063,Z4903,Z1063,Z1063⟩,⟨Z2225,Z5617,Z2225,Z2225⟩,⟨(R u63 Z3037 63),Z6754,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4182,Z7842,(R u15 Z309 15)⟩,⟨Z1382,Z5034,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6012,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),Z6936,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4392 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u100 Z1846 100),Z5185,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2635 113),Z6211,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3503,Z7097,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u40 40),(R Z5308 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z6563,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,(R Z7228 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z158,Z4052,Z7626,Z158⟩,⟨(R Z1151 u24 24),(R Z4925 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2254 42),Z5792,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3091,(R Z6806 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4230 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1414,(R Z5060 u84 84),Z1414,Z1414⟩,⟨(R u113 Z2527 113),Z6067,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z6979 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z587,Z4454,Z587,Z587⟩,⟨(R u100 Z1864 100),(R (R Z5204 u84 84) u86 86),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2687 100),Z6276,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3543,Z7131,Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4742,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5351 u86 86),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6611,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3800,Z7269,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R Z7341 u92 92),(R u65 Z28 65)⟩,⟨Z924,(R (R Z4785 u86 86) u90 90),Z924,Z924⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z5417 u86 86),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u113 Z2943 113),Z6703,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4108,(R Z7681 u92 92),(R u65 Z226 65)⟩,⟨Z1242,(R Z4952 u90 90),Z1242,Z1242⟩,⟨Z2340,Z5856,Z2340,Z2340⟩,⟨(R u63 Z3137 63),Z6883,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4302 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5093,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6120,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,Z7035,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z646 79),Z4602,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1918,(R Z5239 u84 84),Z1918,Z1918⟩,⟨Z2753,Z6428,Z2753,Z2753⟩,⟨Z3620,Z7172,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3954,(R Z7429 u92 92),(R u1 Z45 1)⟩,⟨Z980,Z4875,Z980,Z980⟩,⟨(R u46 (R u42 Z2153 42) 46),(R Z5562 u90 90),(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨Z2992,Z6732,Z2992,Z2992⟩⟩,⟨⟨Z282,Z4140,Z7767,Z282⟩,⟨Z1303,Z4987,Z1303,Z1303⟩,⟨(R u46 (R u42 Z2359 42) 46),Z5963,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨Z3208,Z6908,Z3208,Z3208⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4354,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1763 u106 106),Z5161,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2594,Z6164,Z2594,Z2594⟩,⟨Z3460,Z7062,Z3460,Z3460⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4676,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u104 Z1951 104),(R Z5283 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2803 u86 86),(R Z6491 u92 92),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3684,Z7197,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R Z7575 u92 92),(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),Z4908,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2236,Z5628,Z2236,Z2236⟩,⟨(R u127 Z3051 127),Z6763,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4190 u84 84) u86 86),Z7852,(R u79 Z335 79)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5045,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6027,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),Z6945,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4410 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1852 100),Z5189,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2654,Z6223,Z2654,Z2654⟩,⟨Z3517,Z7104,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z753 79),Z4716,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2009 104),(R Z5312 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),Z6572,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3763,(R Z7233 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4060 u86 86),(R Z7643 u92 92),(R Z166 u36 36)⟩,⟨(R u88 Z1158 88),(R Z4932 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2267 u36 36),Z5809,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3095,(R Z6820 u92 92),Z3095,Z3095⟩⟩,⟨⟨(R u104 Z386 104),(R Z4240 u84 84),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1469 u30 30),(R Z5068 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2531 113),Z6079,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,Z6996,Z3321,Z3321⟩⟩,⟨⟨Z591,Z4462,Z591,Z591⟩,⟨Z1874,(R (R Z5208 u84 84) u90 90),Z1874,Z1874⟩,⟨(R u49 Z2705 49),(R Z6304 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3564,Z7136,Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4751 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5386 u86 86),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2891 104),Z6624,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3817,Z7282,Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7291,(R u1 Z9 1)⟩,⟨Z879,Z4764,Z879,Z879⟩,⟨(R u42 Z2086 42),(R Z5392 u86 86),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6664,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u100 Z185 100),Z4070,(R Z7650 u92 92),(R u100 Z185 100)⟩,⟨Z1171,(R Z4937 u86 86),Z1171,Z1171⟩,⟨(R u100 Z2277 100),Z5814,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3105,(R Z6828 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4254 u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 Z1480 94),(R (R Z5074 u86 86) u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2536 113),Z6092,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,Z7007,Z3327,Z3327⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4482,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1894,(R Z5221 u84 84),Z1894,Z1894⟩,⟨(R u49 Z2719 49),Z6331,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,Z7150,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7361,(R u65 Z34 65)⟩,⟨Z961,(R Z4798 u86 86),Z961,Z961⟩,⟨(R u46 (R u42 Z2142 42) 46),(R Z5512 u90 90),(R u46 (R u42 Z2142 42) 46),(R u46 (R u42 Z2142 42) 46)⟩,⟨(R u113 Z2955 113),Z6713,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4120,Z7745,(R u65 Z238 65)⟩,⟨(R Z1283 u90 90),(R Z4967 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2345 u110 110),Z5865,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3153 127),Z6891,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,(R Z4314 u90 90),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5110 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),Z6135,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R Z7041 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),Z4612,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1924,(R Z5246 u84 84),Z1924,Z1924⟩,⟨Z2769,Z6447,Z2769,Z2769⟩,⟨Z3641,Z7179,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3980,Z7451,(R u65 Z66 65)⟩,⟨(R Z991 u24 24),Z4893,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2191,(R Z5577 u90 90),Z2191,Z2191⟩,⟨(R (R Z3015 u90 90) u106 106),Z6743,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z295,Z4158,Z7811,Z295⟩,⟨Z1341,Z5021,Z1341,Z1341⟩,⟨(R u46 Z2364 46),Z5995,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u63 Z3232 63),Z6915,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4366,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1788 u36 36),Z5168,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2621 113),Z6176,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,Z7072,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),Z4686,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1962 104),(R Z5299 u84 84),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2811 63),Z6540,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3716,Z7218,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,Z7594,(R u65 Z127 65)⟩,⟨Z1086,Z4918,Z1086,Z1086⟩,⟨Z2242,Z5678,Z2242,Z2242⟩,⟨(R u127 Z3063 127),Z6774,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4204 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1398,Z5052,Z1398,Z1398⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6040,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨(R u127 Z3260 127),Z6968,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z573,Z4434,Z573,Z573⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2665,Z6244,Z2665,Z2665⟩,⟨Z3531,(R Z7110 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z762 15),Z4726,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2060 104),(R (R Z5332 u86 86) u90 90),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z2859,Z6591,Z2859,Z2859⟩,⟨Z3771,Z7251,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7305,(R u65 Z21 65)⟩,⟨Z889,(R (R Z4768 u84 84) u86 86),Z889,Z889⟩,⟨Z2109,(R Z5408 u86 86),Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6672,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4086,(R Z7662 u92 92),(R u1 Z200 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4944 u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u100 Z2288 100),Z5824,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6847,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4278 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,(R Z5080 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2540 113),Z6099,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z7015,Z3352,Z3352⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4502,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1900,(R (R Z5227 u84 84) u90 90),Z1900,Z1900⟩,⟨(R u113 Z2733 113),Z6344,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3587,Z7161,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7390,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z4820 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2146 42),(R Z5520 u90 90),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2966,(R Z6719 u92 92),Z2966,Z2966⟩⟩,⟨⟨Z261,(R Z4126 u86 86),Z7756,Z261⟩,⟨Z1290,(R Z4974 u90 90),Z1290,Z1290⟩,⟨(R u46 Z2351 46),Z5871,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3164 127),Z6898,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u42 Z475 42),Z4336,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5114 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z6147,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3433,Z7048,Z3433,Z3433⟩⟩,⟨⟨Z671,Z4620,Z671,Z671⟩,⟨(R u46 Z1932 46),(R Z5256 u84 84),(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨Z2778,(R Z6459 u92 92),Z2778,Z2778⟩,⟨Z3649,Z7186,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,Z7482,(R u65 Z70 65)⟩,⟨Z1038,Z4899,Z1038,Z1038⟩,⟨Z2217,(R Z5583 u90 90),Z2217,Z2217⟩,⟨(R u63 Z3024 63),Z6749,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4174,Z7835,(R Z299 u86 86)⟩,⟨Z1364,Z5027,Z1364,Z1364⟩,⟨(R u46 Z2368 46),Z6007,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u63 Z3237 63),Z6929,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4386 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u100 Z1800 100),Z5179,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2632 113),Z6200,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z7080,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z737 15),Z4696,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1975 u110 110),(R Z5304 u84 84),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 Z2821 63),Z6552,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3732,Z7224,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z141,Z4042,Z7618,Z141⟩,⟨Z1129,(R Z4922 u84 84),Z1129,Z1129⟩,⟨Z2248,Z5704,Z2248,Z2248⟩,⟨Z3085,Z6788,Z3085,Z3085⟩⟩,⟨⟨Z364,(R Z4220 u84 84),Z364,Z364⟩,⟨Z1408,Z5056,Z1408,Z1408⟩,⟨(R u49 Z2524 49),(R Z6056 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z6973 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z582,Z4448,Z582,Z582⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5200 u84 84) u86 86),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2678,Z6260,Z2678,Z2678⟩,⟨Z3539,(R Z7116 u92 92),Z3539,Z3539⟩⟩,⟨⟨Z811,(R Z4734 u84 84),Z811,Z811⟩,⟨(R u104 Z2064 104),(R Z5343 u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6600,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3794,Z7256,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7333 u92 92),(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4780 u84 84),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2133 u106 106),(R Z5414 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2930 49),Z6684,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4100,(R Z7677 u92 92),(R u1 Z213 1)⟩,⟨Z1236,(R Z4949 u86 86),Z1236,Z1236⟩,⟨(R u46 Z2305 46),Z5833,(R u46 Z2305 46),(R u46 Z2305 46)⟩,⟨(R u63 Z3125 63),Z6875,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4296 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1536 94),(R Z5085 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2544 49),Z6108,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,Z7029,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z634 15),Z4592,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1911,(R (R Z5232 u84 84) u90 90),Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6412,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3594,Z7166,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R Z7424 u92 92),(R u1 Z42 1)⟩,⟨Z974,Z4836,Z974,Z974⟩,⟨(R u42 Z2150 42),(R Z5556 u90 90),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2978,Z6728,Z2978,Z2978⟩⟩,⟨⟨Z270,(R Z4134 u90 90),Z7761,Z270⟩,⟨Z1297,Z4982,Z1297,Z1297⟩,⟨(R u46 (R u42 Z2355 42) 46),Z5956,(R u46 (R u42 Z2355 42) 46),(R u46 (R u42 Z2355 42) 46)⟩,⟨Z3177,Z6904,Z3177,Z3177⟩⟩,⟨⟨Z496,Z4348,Z496,Z496⟩,⟨(R u42 Z1729 42),Z5157,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2576 113),Z6159,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3445,Z7055,Z3445,Z3445⟩⟩,⟨⟨(R u94 Z703 94),Z4636,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u46 Z1942 46),(R Z5280 u84 84),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2800,(R Z6476 u92 92),Z2800,Z2800⟩,⟨Z3665,Z7192,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4000,(R Z7568 u92 92),(R u1 Z91 1)⟩,⟨Z1064,(R Z4904 u84 84),Z1064,Z1064⟩,⟨Z2229,Z5621,Z2229,Z2229⟩,⟨(R u127 Z3045 127),Z6759,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4184,Z7846,(R u15 Z320 15)⟩,⟨Z1387,Z5035,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6019,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),Z6937,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4404 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5186,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2636 113),Z6212,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,Z7098,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z748 79),Z4710,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2004 104),(R Z5309 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6564,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3760,(R Z7229 u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4054 u84 84),Z7630,(R Z163 u36 36)⟩,⟨(R Z1153 u24 24),(R Z4928 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2255 42),Z5794,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3092,Z6816,Z3092,Z3092⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4232 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1419 u32 32),(R Z5064 u84 84),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u113 Z2528 113),Z6068,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R Z6980 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z588,Z4456,Z588,Z588⟩,⟨(R u100 Z1868 100),(R (R Z5205 u84 84) u86 86),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2690 100),Z6288,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3553,Z7132,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4747,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5382 u86 86),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2886,Z6612,Z2886,Z2886⟩,⟨Z3810,Z7270,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R Z7342 u92 92),(R u65 Z29 65)⟩,⟨Z939,(R Z4790 u86 86),Z939,Z939⟩,⟨(R u42 Z2138 42),(R Z5422 u90 90),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2946 113),Z6707,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4110,(R Z7685 u92 92),(R u65 Z227 65)⟩,⟨Z1257,Z4957,Z1257,Z1257⟩,⟨Z2341,Z5858,Z2341,Z2341⟩,⟨(R u63 Z3139 63),Z6884,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4304 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5101,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6123 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,Z7036,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z647 79),Z4604,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1919,(R Z5241 u84 84),Z1919,Z1919⟩,⟨Z2757,Z6431,Z2757,Z2757⟩,⟨Z3632,Z7173,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3958,(R Z7431 u92 92),(R u65 Z62 65)⟩,⟨Z984,Z4877,Z984,Z984⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5565 u90 90),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3002,Z6735,Z3002,Z3002⟩⟩,⟨⟨Z286,Z4142,Z7768,Z286⟩,⟨Z1304,Z4988,Z1304,Z1304⟩,⟨(R u46 (R u42 Z2360 42) 46),Z5968,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R u94 Z3210 94),Z6909,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4356,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1765,Z5162,Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z6165,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,Z7065,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z726 15),Z4678,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1953 104),(R Z5284 u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2804 u86 86),(R Z6492 u92 92),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3686,Z7199,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R Z7576 u92 92),(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),Z4912,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2237,Z5643,Z2237,Z2237⟩,⟨(R u127 Z3056 127),Z6764,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4194 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5047,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6031,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6959 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4412 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1853 100),Z5190,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2656,Z6227,Z2656,Z2656⟩,⟨Z3524,Z7105,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z755 79),Z4718,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2010 104),(R Z5318 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z6579,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3764,(R Z7235 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4062,(R Z7644 u92 92),(R Z167 u36 36)⟩,⟨(R u88 Z1159 88),(R Z4933 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u100 Z2273 100),Z5810,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3096,(R Z6823 u92 92),Z3096,Z3096⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4242 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1470 u30 30),(R Z5069 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2532 113),Z6080,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,Z6998,Z3322,Z3322⟩⟩,⟨⟨Z593,Z4466,Z593,Z593⟩,⟨Z1875,(R Z5213 u84 84),Z1875,Z1875⟩,⟨(R u49 Z2706 49),Z6311,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3566,Z7139,Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4752 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5387 u86 86),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u88 Z2892 88),Z6627,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3823,Z7284,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34094 ok34094)
