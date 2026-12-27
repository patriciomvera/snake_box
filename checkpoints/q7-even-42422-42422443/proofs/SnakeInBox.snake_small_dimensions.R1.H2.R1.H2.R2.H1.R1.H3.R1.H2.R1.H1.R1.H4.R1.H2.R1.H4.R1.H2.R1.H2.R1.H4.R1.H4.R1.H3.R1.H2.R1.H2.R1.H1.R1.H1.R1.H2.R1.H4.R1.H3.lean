import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 936830091722620948) (lf 57349)) (node (lf 6509830169) (lf 1135014320024813612) (lf 7674755369545411149892) (lf 6509830169)) (node (lf 61028331806791) (lf 7822194192156302082076) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 108858027065380) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740061028098951421958) (lf 3244369) (lf 1044928579017981988) (lf 9740061028098951421958)) (node (lf 6862972516324592599178) (lf 1008922877850550356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135043605) (lf 9298113868637915480104) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 1098993765584617535) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44533509398541) (lf 3506553) (lf 972868784883105830) (lf 44533509398541)) (node (lf 7717969971) (lf 7822194185559232315408) (lf 7717969971) (lf 7717969971)) (node (lf 136354476007636) (lf 123156980039726) (lf 136354476007636) (lf 136354476007636)) (node (lf 13872528070710259417176) (lf 936823494652854280) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12282159239) (lf 138551552344088) (lf 1062957271447273520) (lf 12282159239)) (node (lf 2097312) (lf 1116985074618007576) (lf 2097312) (lf 2097312)) (node (lf 1990891) (lf 136355548954736) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 76969840869388) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335431) (lf 3326247) (lf 936830091722719252) (lf 1335431)) (node (lf 1368103) (lf 963877534855512118) (lf 9002947965552190685254) (lf 1368103)) (node (lf 1712209) (lf 116558702215196) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144620) (lf 936842187357421610) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9597722763) (lf 3178841) (lf 936846584397053988) (lf 9597722763)) (node (lf 33538393350181) (lf 1117015865977405536) (lf 33538393350181) (lf 33538393350181)) (node (lf 134704738771141) (lf 100067101294636) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 7453115184498247565320) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 734172510832263184) (lf 8707800042780114944038) (lf 720655664502898824)) (node (lf 7852236837) (lf 9150404794865009737744) (lf 7852236837) (lf 7852236837)) (node (lf 14698586269) (lf 9298167915131978907694) (lf 14698586269) (lf 14698586269)) (node (lf 16712016089) (lf 1098953083654209544) (lf 16712016089) (lf 16712016089))) (node (node (lf 85232590957988797898440714) (lf 1116982328255512604) (lf 1062963868517138480) (lf 85232590957988797898440714)) (node (lf 15369674949) (lf 927837185984806936) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 9150593984532266614870) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 972854491232043020) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3473719) (lf 7748569341049868779540) (lf 2483200005)) (node (lf 1384489) (lf 1008913531397734458) (lf 9003074071839315427408) (lf 1384489)) (node (lf 16174948497) (lf 6420241649148895789096) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 891820484734795844) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 3539297) (lf 945863679390810148) (lf 95117487743115)) (node (lf 15839109260) (lf 927820693310210064) (lf 15839109260) (lf 15839109260)) (node (lf 119311441649815) (lf 136350985551916) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641320661) (lf 747672307484622856) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161207443) (lf 1080953530431176720) (lf 936842186350624810) (lf 14161207443)) (node (lf 1499305) (lf 8265096187314162008080) (lf 1499305) (lf 1499305)) (node (lf 778319) (lf 116560715481146) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 8707908112678497615880) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 954855485616750627) (lf 7969876243231931924530) (lf 86322065875085)) (node (lf 12175328513094792527882) (lf 14362001432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15638257831) (lf 972852292678778888) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 8707800028486463782924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 91263491948580) (lf 11208302727)) (node (lf 1400875) (lf 16107044931) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 100066832859176) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974385) (lf 936859779543466058) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3309933) (lf 1098992666072973348) (lf 9731956875)) (node (lf 26941189365801) (lf 8855139796094808195088) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426865689) (lf 9150593961442522431532) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986667575) (lf 7231871349203642138632) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 1335320) (lf 1062947375842476080) (lf 85771907383428)) (node (lf 137451504287898) (lf 10469212184) (lf 137451504287898) (lf 137451504287898)) (node (lf 876645) (lf 123159530176596) (lf 876645) (lf 876645)) (node (lf 1153060609606975724) (lf 972854491231846412) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 778255) (lf 11543273516) (lf 1062958370958917692) (lf 778255)) (node (lf 1663117) (lf 1117015860944044056) (lf 1663117) (lf 1663117)) (node (lf 136905372803303) (lf 1062926485121916940) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522833) (lf 945837291111481364) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 548869) (lf 3408159) (lf 1062930883168043028) (lf 548869)) (node (lf 1319057) (lf 927848737299611694) (lf 7969930296323065118788) (lf 1319057)) (node (lf 114912858300615) (lf 6715398554930970476572) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 118753631862820) (lf 16040943787) (lf 16040943787))) (node (node (lf 756683911430455428) (lf 3162451) (lf 107756703318052) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 981902379597906006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564368595) (lf 9150593959243499175976) (lf 14564368595) (lf 14564368595)) (node (lf 1085498367919587536) (lf 1098997064119607384) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 82209907356971112272592904) (lf 3391869) (lf 801731997163995174) (lf 82209907356971112272592904)) (node (lf 837769598262853778) (lf 8855211853688846254096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765696389844703002650) (lf 8265069182209072152622) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 136905775456473) (lf 1062924286098276360) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48929945346069) (lf 819744752848519196) (lf 972886377069330480) (lf 48929945346069)) (node (lf 614467) (lf 11543085080) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 8265096221399022469198) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 936825693676109836) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3359023) (lf 1098959680723976212) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1008913531129298998) (lf 9003074066341757288518) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 131951865233436) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091627) (lf 111057050353712) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3342681) (lf 1098976173398310948) (lf 11476787339)) (node (lf 59927477755949) (lf 1117024662070427760) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295802005) (lf 9150404810258172526636) (lf 14295802005) (lf 14295802005)) (node (lf 16846315699) (lf 8707493781512778776584) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155217544) (lf 819744752043212816) (lf 9003056034351061729318) (lf 936836693155217544)) (node (lf 1499191) (lf 8264979093723850162192) (lf 1499191) (lf 1499191)) (node (lf 15101239453) (lf 102266795671606) (lf 15101239453) (lf 15101239453)) (node (lf 8389615675) (lf 8707745983091911983112) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 774711505823563816) (lf 1098993765584617520) (lf 14698127515)) (node (lf 12027664488512300269574) (lf 1080959575597105176) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443613413) (lf 9150666047623862812768) (lf 16443613413) (lf 16443613413)) (node (lf 2105585) (lf 7674728317161321299980) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 9002947938064399990804) (lf 10000343173)) (node (lf 26940786663433) (lf 1116999922454822970) (lf 9003074076237361938520) (lf 26940786663433)) (node (lf 50033618231379) (lf 7600833269868454576168) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927727) (lf 972885278027612228) (lf 7449927727) (lf 7449927727))) (node (node (lf 95117487743109) (lf 3309923) (lf 1098986069003108388) (lf 95117487743109)) (node (lf 91276186993368266130636814) (lf 1008885487810838544) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9076798002144061571222) (lf 9150512896649229615148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205973) (lf 74770817515528) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7748434236364146507923) (lf 85764256006168) (lf 8707746001783609655338) (lf 7748434236364146507923)) (node (lf 16644489384) (lf 8265123208911926280208) (lf 16644489384) (lf 16644489384)) (node (lf 1827023) (lf 138550948364346) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227619436) (lf 666609714691473420) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537312397) (lf 1008898686447255592) (lf 7969930286427460468786) (lf 10537312397)) (node (lf 15772278987) (lf 16643981336) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 1098953083654496264) (lf 16577781927) (lf 16577781927)) (node (lf 3391755) (lf 8707836057283482812428) (lf 3391755) (lf 3391755)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 945847186716147748) (lf 11208417415)) (node (lf 90067113590792198824411146) (lf 16912449571) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8929206032956583854226) (lf 113260972589096) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129722499121) (lf 1062960569982378058) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222795) (lf 3408241) (lf 1044953867785797668) (lf 11745222795)) (node (lf 62125695688745) (lf 6862945479326081286160) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691900403601495457816) (lf 9298276000423524368428) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16712130743) (lf 8707610875103090622472) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 113262784528408) (lf 111055640952880) (lf 954848892909928580)) (node (lf 4094124061) (lf 1008892084880637976) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 119861129461846) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 747674507178983436) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 954857684640227372) (lf 1062963868517138492) (lf 1319055)) (node (lf 14027366541) (lf 6346436651858344083484) (lf 14027366541) (lf 14027366541)) (node (lf 136905372803241) (lf 81370236190740) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522835) (lf 1098959680723779604) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 7305712375291212873748) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1008901984982138926) (lf 7969939303522319876164) (lf 319523)) (node (lf 131405532717255) (lf 7895990175650529263644) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 882796792805621798) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92368641532038) (lf 3293523) (lf 115454224236580) (lf 92368641532038)) (node (lf 26941055131661) (lf 1135024764781297750) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443416787) (lf 6862972516317008347180) (lf 16443416787) (lf 16443416787)) (node (lf 1990771) (lf 5460866824533992112136) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849055752) (lf 3539325) (lf 1044926379994873894) (lf 82209907429036952849055752)) (node (lf 8929061901273685835922) (lf 95667175669776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16846119115) (lf 9150539919346505515054) (lf 16846119115) (lf 16846119115)) (node (lf 141303956283609) (lf 7969795155348894924808) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10330573015638421454868) (lf 13087506460) (lf 936859778536783920) (lf 10330573015638421454868)) (node (lf 1663171) (lf 981879282806915096) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 8265123246295321624660) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 1098955282677366796) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3506479) (lf 7748515297854340235284) (lf 1089541)) (node (lf 127005338443943) (lf 1135007172595253302) (lf 9002983996548232970314) (lf 127005338443943)) (node (lf 15101206735) (lf 8855392004271011168284) (lf 15101206735) (lf 15101206735)) (node (lf 132507057823917) (lf 134148203995184) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944059559947) (lf 3539291) (lf 114354578489380) (lf 15944059559947)) (node (lf 59926403915789) (lf 1135043458626453624) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 8264979109117012951084) (lf 1761367) (lf 1761367)) (node (lf 8121131123) (lf 666607514862911496) (lf 8121131123) (lf 8121131123))) (node (node (lf 5570224147) (lf 13087408144) (lf 936842186350526506) (lf 5570224147)) (node (lf 11437512784544503480342) (lf 119856431841296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2072789) (lf 131953610063926) (lf 2072789) (lf 2072789)) (node (lf 16980599003) (lf 9002920909869565952008) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 837761900606865448) (lf 1062977062656868400) (lf 1286173)) (node (lf 127008023109831) (lf 12214255640) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 74773166325768) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 8707745985290935238668) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 8707836061681529323540) (lf 13221666949)) (node (lf 57727649128485) (lf 13826023502) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020456222074355730) (lf 8855211866882985787432) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194319) (lf 909835982755938374) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611021453) (lf 3178857) (lf 1098987168514752548) (lf 11611021453)) (node (lf 96218744414351) (lf 6198808649475800924176) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348821) (lf 9150539918246993887276) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982863572) (lf 936823494652755976) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1946361877) (lf 94568939094040) (lf 8707836073776157229098) (lf 1946361877)) (node (lf 94905178124558541550665770) (lf 9298167898639304491024) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450662432) (lf 117661569302606) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020102025498824900668) (lf 747674506507878412) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 270351) (lf 1116999921246863400) (lf 9002983983354093436978) (lf 270351)) (node (lf 14027415749) (lf 1117005965339246616) (lf 14027415749) (lf 14027415749)) (node (lf 66528037642343) (lf 76972189777932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195149) (lf 9003074034455920082956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3293515) (lf 1098969576328445988) (lf 1122313)) (node (lf 102816082665643) (lf 954876383787122766) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327403610195) (lf 123156577386536) (lf 64327403610195) (lf 64327403610195)) (node (lf 111225344864161882050265136) (lf 972891875097378896) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13892968591) (lf 3539313) (lf 1099005860212703268) (lf 13892968591)) (node (lf 62125695672337) (lf 8855193839290336739344) (lf 62125695672337) (lf 62125695672337)) (node (lf 136903762043093) (lf 9150404811357684154414) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781943) (lf 7674611221371986198536) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 119859854393368) (lf 127550328635440) (lf 3691192343)) (node (lf 68723570860061) (lf 774711497837576216) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 138552827412566) (lf 1925349) (lf 1925349)) (node (lf 974943) (lf 8560036924712169029644) (lf 974943) (lf 974943))) (node (node (lf 1826971) (lf 981891932693938220) (lf 1044953867785797692) (lf 1826971)) (node (lf 1941701) (lf 7822176177757792567324) (lf 1941701) (lf 1941701)) (node (lf 1117020816129425576) (lf 909808494965243924) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408153) (lf 9002758786880050085908) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 9002812830075578630164) (lf 1335429)) (node (lf 1400995) (lf 878304194132918326) (lf 8707908145663846449220) (lf 1400995)) (node (lf 8191291231262545068174) (lf 100066027552796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792478765) (lf 1044926379995160614) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5033271307) (lf 3359063) (lf 134148203610148) (lf 5033271307)) (node (lf 59926403964965) (lf 1080983770423492698) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470319253) (lf 8264925065921484406828) (lf 134704470319253) (lf 134704470319253)) (node (lf 7718199347) (lf 6567671468958578475016) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520417976457) (lf 3441023) (lf 8560172046994641551398) (lf 88520417976457)) (node (lf 3422855189) (lf 9297942718657935556624) (lf 3422855189) (lf 3422855189)) (node (lf 1843419) (lf 8265123225404600696878) (lf 1843419) (lf 1843419)) (node (lf 16712114393) (lf 936823494652952584) (lf 16712114393) (lf 16712114393))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 1098989367538040880) (lf 1269787)) (node (lf 1459212463387459588) (lf 1135001672419213336) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315693637) (lf 9150666041026793046100) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 8707664920497642422284) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 9002893894868871446548) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 954870335869190202) (lf 8560262142076933308496) (lf 8486322024707362447522)) (node (lf 123709085573265) (lf 8265123215508996046876) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980484325) (lf 107758515421244) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652990688889487364) (lf 3440993) (lf 129749620326436) (lf 9887652990688889487364)) (node (lf 15839109290) (lf 783705503086870544) (lf 15839109290) (lf 15839109290)) (node (lf 103367511432038939215052822) (lf 116559775957036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131093) (lf 7674512142180183867400) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 981874338628845584) (lf 1098971775351783466) (lf 10403094675)) (node (lf 12282290327) (lf 138548129792016) (lf 12282290327) (lf 12282290327)) (node (lf 1826911) (lf 8855401025763917086774) (lf 1826911) (lf 1826911)) (node (lf 16846250203) (lf 9002947931467330224136) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478020867438799962132) (lf 11274838056) (lf 972875381952970802) (lf 10478020867438799962132)) (node (lf 1035945575395639430) (lf 927843783054671896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563847118569510) (lf 891787499385962504) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3318163) (lf 8560199054298754662412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 9003074038853966594068) (lf 4764803079)) (node (lf 15637749927) (lf 15033720928) (lf 15637749927) (lf 15637749927)) (node (lf 133605361361107) (lf 8264925063722461151272) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 1044943972181205062) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 3342697) (lf 1062960569982205988) (lf 1171471)) (node (lf 96218677297294) (lf 6862891436130552741904) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332287348761) (lf 8265123224305089069100) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 1098953083654012936) (lf 2023543) (lf 2023543))) (node (node (lf 5704491029) (lf 100059182293016) (lf 909824986230177840) (lf 5704491029)) (node (lf 138001260109995) (lf 756690501989793816) (lf 138001260109995) (lf 138001260109995)) (node (lf 141302345441489) (lf 136353267253326) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224719085) (lf 76969840771084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778267) (lf 837764099630121004) (lf 945863679390810172) (lf 778267)) (node (lf 1663173) (lf 1117010363385823256) (lf 1663173) (lf 1663173)) (node (lf 13282160193960349040680) (lf 936825694683004940) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375377) (lf 81367887282196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666230281) (lf 3490127) (lf 891806189405683748) (lf 22541666230281)) (node (lf 129205167038635) (lf 1080977173353726030) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158293) (lf 8855364989270316662824) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107241) (lf 1098992666073096272) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175854089) (lf 3375481) (lf 882796790993518630) (lf 26939175854089)) (node (lf 11216124826914795094032) (lf 6715389541134645952528) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123159866687700) (lf 9150422825756193669166) (lf 123159866687700) (lf 123159866687700)) (node (lf 113643749955258445950943320) (lf 74770817613832) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5838921751) (lf 131954482479128) (lf 936856480001851440) (lf 5838921751)) (node (lf 68723570745373) (lf 954855485616750616) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 138553095848026) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 7969759128750899150860) (lf 2105595) (lf 2105595))) (node (node (lf 2214830105) (lf 1080971124496269356) (lf 1099008059235991612) (lf 2214830105)) (node (lf 1062963874826322060) (lf 6420241642551826022428) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8255283307) (lf 1062930883168428052) (lf 8255283307) (lf 8255283307)) (node (lf 3244315) (lf 81367887380500) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 945837291111579668) (lf 90117)) (node (lf 6509830161) (lf 878301994572759086) (lf 7969903274725300846660) (lf 6509830161)) (node (lf 61028197556295) (lf 8264916049926136627228) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 111057050353700) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740061028098951421956) (lf 3260753) (lf 1062942977795899428) (lf 9740061028098951421956)) (node (lf 8633913991695816810658) (lf 1080980471888609364) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12544308436063486623812) (lf 8265105207707556298792) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141303419347153) (lf 1044953867785855064) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 44533509398537) (lf 3187075) (lf 1044926379994775590) (lf 44533509398537)) (node (lf 102816619585683) (lf 7895981161854204739600) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 131953073193006) (lf 1794139) (lf 1794139)) (node (lf 13872528070710125199448) (lf 945830694041813000) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 14429642887) (lf 878294296783290396) (lf 1098986069003108400) (lf 14429642887)) (node (lf 1597507) (lf 1134999473395925016) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 138554572243056) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 882782497342357516) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3162411) (lf 972858889278554132) (lf 1597575)) (node (lf 30239724216359) (lf 981884785264377910) (lf 7969939304621831503942) (lf 30239724216359)) (node (lf 62128917192783) (lf 117658213859356) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314407980) (lf 1062942977796333610) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10403029131) (lf 3211609) (lf 972875381952888868) (lf 10403029131)) (node (lf 26941055082509) (lf 1135030262339436640) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 7822239236948668891180) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 7674476113383164837896) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674566190327676371080) (lf 756694357259911184) (lf 8560235097389424853030) (lf 7674566190327676371080)) (node (lf 7852236821) (lf 9297978747454954586128) (lf 7852236821) (lf 7852236821)) (node (lf 2072795) (lf 9150666020136072118318) (lf 2072795) (lf 2072795)) (node (lf 9445854497302812360920) (lf 7674728314962298044424) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537361555) (lf 1116999920441557020) (lf 1098992666072973360) (lf 10537361555)) (node (lf 1026937276495052932) (lf 954858784151683096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906709733) (lf 9298167937122211463254) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 1044912086343712780) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 7969930269934786052116) (lf 4630683653)) (node (lf 26940786663461) (lf 1080966176089964602) (lf 9002984000946279481426) (lf 26940786663461)) (node (lf 132506252353681) (lf 6715389554328785485864) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211023) (lf 909834883244310596) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940491) (lf 3162467) (lf 972885277557686308) (lf 9731940491)) (node (lf 1433647) (lf 954842291477086224) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 138550008840236) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576213) (lf 765686706262540296) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 1116982327450206224) (lf 1044928579018129450) (lf 12013756563)) (node (lf 2039991) (lf 9150539902853831098384) (lf 2039991) (lf 2039991)) (node (lf 1843423) (lf 123157785346106) (lf 1843423) (lf 1843423)) (node (lf 70926889558125) (lf 9003056017858387312648) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361557) (lf 954855485616971816) (lf 9002893911361545863218) (lf 10537361557)) (node (lf 12175328519691862294538) (lf 14630469656) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911047) (lf 1044909887320743944) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 9002947933666353479692) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 882796790993436708) (lf 13355786375)) (node (lf 32438747504683) (lf 16107724912) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056162730178) (lf 102265856147496) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129722695761) (lf 945866978798223434) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956871) (lf 3342701) (lf 972892974139195428) (lf 9731956871)) (node (lf 26941189365777) (lf 9150287701274697891856) (lf 26941189365777) (lf 26941189365777)) (node (lf 66526963769369) (lf 9298167914032467279916) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130803) (lf 7674593206973476683784) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 1597464) (lf 1098976173398310960) (lf 954848892909928580)) (node (lf 137451504222362) (lf 927827290380009496) (lf 137451504222362) (lf 137451504222362)) (node (lf 942181) (lf 131955623329876) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 1044912086343516172) (lf 1056887) (lf 1056887))) (node (node (lf 86441664369572614215221262) (lf 13087637548) (lf 972888576092618812) (lf 86441664369572614215221262)) (node (lf 15906463885) (lf 1117024657037197336) (lf 15906463885) (lf 15906463885)) (node (lf 132506789404841) (lf 1098955282677751820) (lf 132506789404841) (lf 132506789404841)) (node (lf 3358995) (lf 972858889278357524) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 90119) (lf 3440927) (lf 1098959680723877908) (lf 90119)) (node (lf 15100813457) (lf 954870335063883822) (lf 8560226106682844512324) (lf 15100813457)) (node (lf 131405666967755) (lf 95667980976156) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 127550328922148) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174032212100) (lf 3195219) (lf 108856349163556) (lf 79174032212100)) (node (lf 1417261) (lf 1008923975214694486) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 9150666016837537234984) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731837136) (lf 1062977062656868447) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 82209907429028706310520840) (lf 3416479) (lf 9002812839971183280166) (lf 82209907429028706310520840)) (node (lf 1089973376620322978) (lf 9150359758868735950864) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12765696389844702937114) (lf 9150512897748741242926) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16712130793) (lf 1098953083654111240) (lf 16712130793) (lf 16712130793))) (node (node (lf 48929945346057) (lf 878301993364799516) (lf 1044943972181000240) (lf 48929945346057)) (node (lf 680003) (lf 927836086473162776) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 8265123242996786741326) (lf 1597603) (lf 1597603)) (node (lf 1153058960071049438) (lf 972854491231944716) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1335443) (lf 3408175) (lf 7305793440084505690132) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1080963977066709046) (lf 8560226109981379395658) (lf 88859811120682653817520134)) (node (lf 1513271053890756686) (lf 136349911810076) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175177963) (lf 114355585286192) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476885643) (lf 3359067) (lf 107756703416356) (lf 11476885643)) (node (lf 59926672416781) (lf 1135039058432458864) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443416725) (lf 9297978762848117375020) (lf 16443416725) (lf 16443416725)) (node (lf 16309182643) (lf 9002641686692668473352) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 878301992559493136) (lf 9003074048749571244070) (lf 1204243)) (node (lf 11437260579116744491030) (lf 113259361976336) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2072801) (lf 113261912113206) (lf 2072801) (lf 2072801)) (node (lf 8255135803) (lf 9002893888271801679880) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 878296496611885096) (lf 1044953867785797680) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 1116988373152940056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 9298240000213807661152) (lf 15906676933) (lf 15906676933)) (node (lf 2105569) (lf 7748515293456293724172) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 7969939277134040809492) (lf 13221568645)) (node (lf 57727649128487) (lf 1135009371618508858) (lf 9003074085033454960744) (lf 57727649128487)) (node (lf 102158438020456222141603906) (lf 7822194198753371848744) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 1044942872669577284) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940485) (lf 3424615) (lf 936857579513495588) (lf 9731940485)) (node (lf 91277957943850287122169870) (lf 1080943082922508304) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061472918) (lf 7896161321232462676012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 882780298319003656) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 85766403489816) (lf 8560199070791429079082) (lf 1220629)) (node (lf 1531963) (lf 9150566924451595370512) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 9150566947541339553850) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 8559955859918876213260) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 720662262378037388) (lf 1008913530189774888) (lf 9002947954557074407474) (lf 720662262378037388)) (node (lf 13893197963) (lf 16912449560) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 666609717040283660) (lf 15503777959) (lf 15503777959)) (node (lf 3440907) (lf 9002983962463372509196) (lf 3440907) (lf 3440907)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 972868784883023908) (lf 13355901063)) (node (lf 90068884532267570048622626) (lf 16912769148) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8929206034056095482002) (lf 116559507521576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129454063665) (lf 1098989367538040895) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892706443) (lf 3457393) (lf 1062968266563715108) (lf 13892706443)) (node (lf 62125695688721) (lf 92368640737296) (lf 62125695688721) (lf 62125695688721)) (node (lf 12691900407449987498008) (lf 100067235512366) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577880279) (lf 9002758780282980319240) (lf 16577880279) (lf 16577880279))) (node (node (lf 116558702747780) (lf 116561319460888) (lf 114354578489392) (lf 116558702747780)) (node (lf 8389107771) (lf 1080949679992307736) (lf 8389107771) (lf 8389107771)) (node (lf 876611) (lf 123159664394326) (lf 876611) (lf 876611)) (node (lf 1007727) (lf 747674507984289804) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 954870334929666092) (lf 1098992666072973372) (lf 1826977)) (node (lf 1941713) (lf 6420223628153316507676) (lf 1941713) (lf 1941713)) (node (lf 1117024664621465828) (lf 801722103908155412) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326229) (lf 747678905225494548) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 7674647256766074994708) (lf 1106053)) (node (lf 352291) (lf 1008913530592428078) (lf 9002956971651933814852) (lf 352291)) (node (lf 113813078204559) (lf 8264925057125391384604) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 891803992060379174) (lf 1941613) (lf 1941613))) (node (node (lf 92368641532036) (lf 3342675) (lf 118753161773092) (lf 92368641532036)) (node (lf 59926672416811) (lf 1135024766928781398) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916693) (lf 95669054717996) (lf 14295916693) (lf 14295916693)) (node (lf 8255348851) (lf 630578717038575624) (lf 8255348851) (lf 8255348851))) (node (node (lf 79724190736521) (lf 3359103) (lf 1062940778772791334) (lf 79724190736521)) (node (lf 4094058533) (lf 8264925050528321617936) (lf 4094058533) (lf 4094058533)) (node (lf 138003407855771) (lf 8265105211006091182126) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249018101) (lf 8560090965708674318344) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330573011789929414664) (lf 927848736091652124) (lf 972888576092618800) (lf 10330573011789929414664)) (node (lf 1728707) (lf 1008900880973791256) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 8855446078252865290324) (lf 7047258181) (lf 7047258181)) (node (lf 8658067553) (lf 801717703512834060) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3211569) (lf 7969876226739257507860) (lf 872488965)) (node (lf 100617059360903) (lf 1135014320695902262) (lf 9003074068540780544074) (lf 100617059360903)) (node (lf 16174948559) (lf 9150539909450900865052) (lf 16174948559) (lf 16174948559)) (node (lf 16980517101) (lf 882803389875388466) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944059559941) (lf 3318163) (lf 115454224334884) (lf 15944059559941)) (node (lf 59927477723149) (lf 702640708586242064) (lf 59927477723149) (lf 59927477723149)) (node (lf 48934106587207) (lf 8855274919476792344620) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566579) (lf 6567707497755597504520) (lf 8389566579) (lf 8389566579))) (node (node (lf 5570453523) (lf 954852740864573456) (lf 972870983906361386) (lf 5570453523)) (node (lf 12282388647) (lf 123154966773776) (lf 12282388647) (lf 12282388647)) (node (lf 1745053) (lf 136351656640566) (lf 1745053) (lf 1745053)) (node (lf 16980598971) (lf 7969930263337716285448) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 878304193193394216) (lf 1099005860212703280) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 1080963973643681816) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 747672311309844488) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 9002893890470824935436) (lf 3227907) (lf 3227907)))) (node (node (node (lf 882786900221427845) (lf 3195205) (lf 9002983966861419020308) (lf 882786900221427845)) (node (lf 57727112224777) (lf 14228676692) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953392339) (lf 9150359772062875484200) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194287) (lf 936857580520210502) (lf 16175194287) (lf 16175194287))) (node (node (lf 11610988677) (lf 3211625) (lf 936859778536783908) (lf 11610988677)) (node (lf 131403384971431) (lf 6346382602065745772560) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526426882133) (lf 9298113870836938735660) (lf 66526426882133) (lf 66526426882133)) (node (lf 1117027414004498644) (lf 972852292208590856) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46731190542357) (lf 107213926793240) (lf 8707908131370195288106) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 9150666003643397701648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450596896) (lf 119860592590926) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139105067245805) (lf 765688905285795852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778273) (lf 1135014319756378152) (lf 9003056040948131495986) (lf 778273)) (node (lf 1712331) (lf 1080980466318344216) (lf 1712331) (lf 1712331)) (node (lf 66528037642341) (lf 882782499154460684) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 747678904554389524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271623) (lf 3342667) (lf 93461709930532) (lf 13745036271623)) (node (lf 96218878664843) (lf 963883583041880142) (lf 96218878664843) (lf 96218878664843)) (node (lf 48933972369429) (lf 131952670539816) (lf 48933972369429) (lf 48933972369429)) (node (lf 111225898279995991998988336) (lf 1044949469739343952) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1187857) (lf 3277173) (lf 1099008059235991588) (lf 1187857)) (node (lf 62125695639569) (lf 9150341744470226436112) (lf 62125695639569) (lf 62125695639569)) (node (lf 136904298930391) (lf 9297978763947629002798) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 8560054936911655288840) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 123156241842200) (lf 129749620326448) (lf 5838675991)) (node (lf 4094009373) (lf 783718697226534936) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 123159932829786) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 8707610877302113878028) (lf 909407) (lf 909407))) (node (node (lf 1237135) (lf 1008900885470511148) (lf 1062968266563715132) (lf 1237135)) (node (lf 1613965) (lf 8264898035527627112476) (lf 1613965) (lf 1613965)) (node (lf 1117024664621465768) (lf 936830092729516052) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424537) (lf 765693303735009300) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 882786895388966932) (lf 1597573)) (node (lf 1466531) (lf 13087719478) (lf 9003074065242245660740) (lf 1466531)) (node (lf 8781650092566125297806) (lf 8855256896282189807644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930605) (lf 1062940778773078054) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033385995) (lf 3408215) (lf 97860561813540) (lf 5033385995)) (node (lf 33538124898317) (lf 1135026965952036954) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564368581) (lf 8855220876281263800364) (lf 14564368581) (lf 14564368581)) (node (lf 16577896691) (lf 630578718649188360) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 3506559) (lf 8707745999584586399782) (lf 114908697043081)) (node (lf 7852154917) (lf 100065222246416) (lf 7852154917) (lf 7852154917)) (node (lf 15101288605) (lf 9150566940944269787182) (lf 15101288605) (lf 15101288605)) (node (lf 141303956185305) (lf 972852292208787464) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3959660571) (lf 1008913529384468508) (lf 945870276460675120) (lf 3959660571)) (node (lf 1459221259480481796) (lf 819750793317302296) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693605) (lf 9298239993616737894484) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 9002812825677532119052) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 9002902902068126203924) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 963877535123947578) (lf 8707836094666878156880) (lf 8486285992611741450374)) (node (lf 132505178595473) (lf 8855446047466539712540) (lf 132505178595473) (lf 132505178595473)) (node (lf 15906676909) (lf 114355585286204) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997286160605194) (lf 3473761) (lf 134148203708452) (lf 9887652997286160605194)) (node (lf 129753983303820) (lf 819734300642705424) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311441748167) (lf 117659287601196) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 7969660047360073564168) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013707411) (lf 981891930814890000) (lf 801734196187250730) (lf 12013707411)) (node (lf 16577388711) (lf 8265069165716397735952) (lf 16577388711) (lf 16577388711)) (node (lf 794719) (lf 8855446061760190873654) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 8560262102494514708488) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478020867438799962124) (lf 13087604776) (lf 1044932977064640562) (lf 10478020867438799962124)) (node (lf 1663051) (lf 1116994970222805016) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 909801897895477256) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 7748569336651822268428) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 765703198936973348) (lf 4765048839)) (node (lf 128104447402121) (lf 15033983072) (lf 128104447402121) (lf 128104447402121)) (node (lf 133604958691475) (lf 8855220874082240544808) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040911023) (lf 1062958370959122502) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3178861) (lf 972891874627551268) (lf 3154255887)) (node (lf 130853629149350) (lf 85771570872336) (lf 130853629149350) (lf 130853629149350)) (node (lf 66526426882073) (lf 8855419034664868462636) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 747672308155727880) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 100060054863896) (lf 936846584397054000) (lf 83418980732527781374738436)) (node (lf 138001260109979) (lf 774704900767711256) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709622460577) (lf 138552290541646) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249050869) (lf 882782497342259212) (lf 17249050869) (lf 17249050869))) (node (node (lf 188431) (lf 878304193461829676) (lf 972885277557686332) (lf 188431)) (node (lf 15906463941) (lf 1135024762163740696) (lf 15906463941) (lf 15906463941)) (node (lf 13282196222757368004648) (lf 945832893937762316) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408145) (lf 882786895388770324) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79790579942186610048679940) (lf 3539279) (lf 909820588183601188) (lf 79790579942186610048679940)) (node (lf 129204227498123) (lf 1135020368882270286) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327403610181) (lf 7896161319033439420456) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107217) (lf 972892974609006674) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 26939175837705) (lf 3408249) (lf 891803990382477350) (lf 26939175837705)) (node (lf 11216124826914660876304) (lf 6862963493724590800912) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1117015867454570708) (lf 113261375242286) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 13872528070710259515496) (lf 882780298319101960) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 84023517546404981246148614) (lf 136350381572120) (lf 945863679390810160) (lf 84023517546404981246148614)) (node (lf 516155) (lf 963862685005709336) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 131956428636256) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 8560054939110678544396) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 1116987276527599660) (lf 7969885260326791331908) (lf 2214830097)) (node (lf 1695823) (lf 6715389547731715719196) (lf 1695823) (lf 1695823)) (node (lf 7315742795) (lf 1098959680724262932) (lf 7315742795) (lf 7315742795)) (node (lf 3375389) (lf 882786895388868628) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 972858889278455828) (lf 155653)) (node (lf 10805813393) (lf 11678277678) (lf 8707773037675025088580) (lf 10805813393)) (node (lf 100949364644900102929465358) (lf 8855211860285916020764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 114355585286180) (lf 15906726059) (lf 15906726059))) (node (node (lf 92918464454791) (lf 3293521) (lf 97859890708516) (lf 92918464454791)) (node (lf 8633859947400709554314) (lf 1117009268907638868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308436063486623764) (lf 9150548923247225389096) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303419314385) (lf 1062968266563772504) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 44533509529617) (lf 3219847) (lf 1062940778772693030) (lf 44533509529617)) (node (lf 133603213631667) (lf 8043555114444149587984) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 136351119769646) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 972852292208689160) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905047) (lf 774708756574732316) (lf 909835981346619440) (lf 14429905047)) (node (lf 565315) (lf 783720896249823256) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 138555109113976) (lf 1925283) (lf 1925283)) (node (lf 2023663) (lf 891789696731316236) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3244331) (lf 1044916484390223892) (lf 1204363)) (node (lf 56628540203047) (lf 981891933365026870) (lf 9002956972751445442630) (lf 56628540203047)) (node (lf 53331750412305) (lf 119857237147676) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788191944845590572) (lf 107758515421232) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476770955) (lf 3277145) (lf 1044932977064558628) (lf 11476770955)) (node (lf 59926672416805) (lf 1135030264486920288) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704738771093) (lf 8264961094718503436332) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 7969624018563054534664) (lf 16577880243) (lf 16577880243))) (node (node (lf 936836693155233932) (lf 774708755769425936) (lf 8560262118987189125158) (lf 936836693155233932)) (node (lf 7852040213) (lf 102264245534736) (lf 7852040213) (lf 7852040213)) (node (lf 1794205) (lf 9298239972726016966702) (lf 1794205) (lf 1794205)) (node (lf 2056315) (lf 7748515291257270468616) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 1044950569250865200) (lf 10537361547)) (node (lf 1630279) (lf 981880382318559256) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 8855446081551400173658) (lf 16443580645) (lf 16443580645)) (node (lf 2105593) (lf 1062926485121630220) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 8560226080294565445652) (lf 4630814725)) (node (lf 22542605918217) (lf 1080971125435793466) (lf 8707908156658962727000) (lf 22542605918217)) (node (lf 1080987069898670224) (lf 6862963506918730334248) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584210991) (lf 936856481008582724) (lf 7584210991) (lf 7584210991))) (node (node (lf 11610988683) (lf 3228003) (lf 1044942872669356068) (lf 11610988683)) (node (lf 26941189349415) (lf 963849490866044944) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571270) (lf 8265069181109560524844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028069) (lf 74770012209160) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 1116999919636250640) (lf 1062942977796046890) (lf 14161240211)) (node (lf 16711606441) (lf 8265105194513416765456) (lf 16711606441) (lf 16711606441)) (node (lf 1827035) (lf 131953878499386) (lf 1827035) (lf 1827035)) (node (lf 70926889558077) (lf 666609713080860684) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 88521223348365) (lf 954870334661230632) (lf 9002902918560800620594) (lf 88521223348365)) (node (lf 99740291233317385788735498) (lf 15033171992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 1062924286098661384) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 7969939272735994298380) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 909818389160312868) (lf 11208351879)) (node (lf 25841543503883) (lf 16644333688) (lf 25841543503883) (lf 25841543503883)) (node (lf 8043744303020015894674) (lf 7822257249148155150376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722695729) (lf 972888576562495562) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745239183) (lf 3285391) (lf 1044950569250865188) (lf 11745239183)) (node (lf 62125695688749) (lf 6346436645261274316816) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691900407449987498068) (lf 9150666019036560490540) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712130791) (lf 7969741112153366380552) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747794) (lf 113254932439064) (lf 107756703416368) (lf 116558702747794)) (node (lf 1126002723126591642) (lf 963856087935844376) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 136353669906516) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 1062926485121433612) (lf 1056879) (lf 1056879))) (node (node (lf 1319067) (lf 927848737165393964) (lf 1062960569982206012) (lf 1319067)) (node (lf 1712325) (lf 1135039055815114776) (lf 1712325) (lf 1712325)) (node (lf 136905372803301) (lf 81370236092436) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424531) (lf 1044916484390027284) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 801722101559345172) (lf 155655)) (node (lf 1843361) (lf 963877534318641198) (lf 8707800059272789360708) (lf 1843361)) (node (lf 131405666967751) (lf 7600842270470639566876) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250155) (lf 129749620613156) (lf 16846250155) (lf 16846250155))) (node (node (lf 756683911430455428) (lf 3227987) (lf 111055640854564) (lf 756683911430455428)) (node (lf 26941055131685) (lf 1008923977362178134) (lf 26941055131685) (lf 26941055131685)) (node (lf 134704738771155) (lf 9298275998224501112872) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153054011731804368) (lf 1099005860212703327) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 82209907429036952849072140) (lf 3441021) (lf 882796790993616934) (lf 82209907429036952849072140)) (node (lf 1089971177395601554) (lf 9297933711458680799248) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14698569931) (lf 9298086850338686091310) (lf 14698569931) (lf 14698569931)) (node (lf 16712130777) (lf 801715504489578504) (lf 16712130777) (lf 16712130777))) (node (node (lf 48929945329673) (lf 837759151358033948) (lf 1062958370958917680) (lf 48929945329673)) (node (lf 1614019) (lf 954857684640038936) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 9298167932724164952142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 1044912086343614476) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3440943) (lf 7453367392674450538516) (lf 1597587)) (node (lf 100617059377319) (lf 1080971125167358006) (lf 9002947967751213940810) (lf 100617059377319)) (node (lf 1513262256791076880) (lf 138548935098396) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906726061) (lf 118753631862832) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624500363) (lf 3391835) (lf 108856349261860) (lf 13624500363)) (node (lf 33538124849165) (lf 1135039060579942512) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470204565) (lf 102266124582956) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 666607514057605128) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812111379) (lf 837759150552727568) (lf 93462515286058) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 116557896908816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843357) (lf 117659958689846) (lf 1843357) (lf 1843357)) (node (lf 16980599027) (lf 9002902895471056437256) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 819747502097350696) (lf 1062968266563715120) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 1135002771930857496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 9298276037806919712880) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 7969876222341210996748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 9002956945263654748180) (lf 10000375941)) (node (lf 57727112241161) (lf 1135014320964337722) (lf 57727112241161) (lf 57727112241161)) (node (lf 102157552558725185994768402) (lf 7895981175048344272936) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194347) (lf 1062957271447494724) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293082253) (lf 3506535) (lf 972886377069330468) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 1116971880478343184) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 8265096202707324796972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513108) (lf 891787497707962376) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1677893651) (lf 107212852920344) (lf 8560226092389193351210) (lf 1677893651)) (node (lf 33539064487979) (lf 8855446040869469945872) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450662480) (lf 8855446063959214129210) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 14020102025499227619388) (lf 8707529812508821061644) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270363) (lf 1080956280485314600) (lf 8560262125584258891826) (lf 270363)) (node (lf 129207314800843) (lf 1008919572671741976) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 76972189581324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490059) (lf 8707908114877520871436) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 1044926379994693668) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 16912449603) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 117659019165736) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184976) (lf 1098989367538212938) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745222791) (lf 3482023) (lf 1098997064119549988) (lf 11745222791)) (node (lf 26941055115281) (lf 7895963147455695224848) (lf 26941055115281) (lf 26941055115281)) (node (lf 12691900407449987481624) (lf 7822239238048180518958) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 16577880247) (lf 765686706665242632) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 117658683621400) (lf 115454224334896) (lf 1237015)) (node (lf 33539064438813) (lf 1116978477548142616) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 131955757547606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007711) (lf 7674593209172499939340) (lf 1007711) (lf 1007711))) (node (node (lf 1269911) (lf 963864889196724268) (lf 972892974139195452) (lf 1269911)) (node (lf 1712269) (lf 6862945485923151052828) (lf 1712269) (lf 1712269)) (node (lf 9150666052579048063144) (lf 882786897200971796) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326231) (lf 747678906030800916) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 7969795161945964691476) (lf 1138821)) (node (lf 417827) (lf 1080971124630487086) (lf 8707836088069808390212) (lf 417827)) (node (lf 131405532684431) (lf 8855220867485170778140) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930667) (lf 936839988334166054) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3391829) (lf 127550328537124) (lf 1138699)) (node (lf 33538124898341) (lf 1008926176385433690) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704470319301) (lf 7600842279266732589100) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679251) (lf 6272523563778688778248) (lf 7852679251) (lf 7852679251))) (node (node (lf 114908697059469) (lf 3383707) (lf 1098969576328626214) (lf 114908697059469)) (node (lf 4094058517) (lf 8855220860888101011472) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956382669815962) (lf 8855401021365870575662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238745) (lf 9002812823478508863496) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10330573015638421454856) (lf 954870333855924252) (lf 1044946171204288560) (lf 10330573015638421454856)) (node (lf 1613893) (lf 1080958476085461016) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 9150593983432754987092) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 7674647252368028483596) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 8560172037099036901396) (lf 1409359877)) (node (lf 127005875364007) (lf 13087752250) (lf 7969939310119389642832) (lf 127005875364007)) (node (lf 14027448465) (lf 8265105201110486532124) (lf 14027448465) (lf 14027448465)) (node (lf 139104396091565) (lf 936846585403932722) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957921293) (lf 3375457) (lf 118753161871396) (lf 24740957921293)) (node (lf 130303739125901) (lf 756683904919994384) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106587159) (lf 9150422824656682041388) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727597867093) (lf 666607515668217864) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82814444134824463330082835) (lf 954870333050617872) (lf 1044928579018031146) (lf 82814444134824463330082835)) (node (lf 12282388631) (lf 131951059927056) (lf 12282388631) (lf 12282388631)) (node (lf 2072733) (lf 138550679928886) (lf 2072733) (lf 2072733)) (node (lf 16846315739) (lf 8560226073697495678984) (lf 16846315739) (lf 16846315739))) (node (node (lf 85835946946058649289785356) (lf 11274616867) (lf 1099008059235991600) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 1135007169977434136) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 74773166424072) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 7674737324360576057356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3227973) (lf 8707908119275567382548) (lf 1105927)) (node (lf 57727649128457) (lf 14362894422) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605092925651) (lf 9297933724652820332584) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943823) (lf 945864779774967878) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611119757) (lf 3228009) (lf 972888576092618788) (lf 11611119757)) (node (lf 131403384971407) (lf 6420169578360718196752) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106603545) (lf 8265105209906579554348) (lf 48934106603545) (lf 48934106603545)) (node (lf 1135041812513980628) (lf 1044909887320260616) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677893637) (lf 95668450738200) (lf 97860561813552) (lf 1677893637)) (node (lf 94905178124558541550600218) (lf 9298239956233342550032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471083827036192) (lf 123159127523406) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 16980599029) (lf 76969035464716) (lf 16980599029) (lf 16980599029))) (node (node (lf 221207) (lf 819749701120606252) (lf 9003074055346641010738) (lf 221207)) (node (lf 15906513099) (lf 1008923970718318616) (lf 15906513099) (lf 15906513099)) (node (lf 66528037642281) (lf 891789698409218060) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293453) (lf 81367081975828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541129293831) (lf 3359055) (lf 93462515236900) (lf 22541129293831)) (node (lf 129204361732267) (lf 981897981551394894) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158341) (lf 136350717116456) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225898279995991730552880) (lf 1062963868517261392) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 26939175854093) (lf 3309941) (lf 801731996492890150) (lf 26939175854093)) (node (lf 11215841098488869093392) (lf 9297915697060171284496) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930389) (lf 102266258800686) (lf 136904298930389) (lf 136904298930389)) (node (lf 2039929) (lf 8707628889501600137224) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 123158389325848) (lf 134148203708464) (lf 3691175955)) (node (lf 8389107757) (lf 837761893560287256) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 131956025983066) (lf 1876163) (lf 1876163)) (node (lf 909375) (lf 765688905688498188) (lf 909375) (lf 909375))) (node (node (lf 999887088542466190) (lf 1008913530458210348) (lf 1098997064119550012) (lf 999887088542466190)) (node (lf 15906414733) (lf 8855193845887406506012) (lf 15906414733) (lf 15906414733)) (node (lf 1117024664621449384) (lf 945837291984273428) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3473689) (lf 765693304540315668) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 891794094777925652) (lf 1138823)) (node (lf 3020234789) (lf 927848737836482614) (lf 9002920943954426413126) (lf 3020234789)) (node (lf 8781650092566125265038) (lf 102265050841116) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792429613) (lf 1098969576328912934) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5033517067) (lf 3424599) (lf 882803388063301668) (lf 5033517067)) (node (lf 59927477723179) (lf 1080987066810892384) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443449557) (lf 9150368781461153497132) (lf 16443449557) (lf 16443449557)) (node (lf 16846332147) (lf 7231754255613330292744) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817677) (lf 89619861536784) (lf 8560199068592405823526) (lf 114909770817677)) (node (lf 7852154901) (lf 8264961079325340647440) (lf 7852154901) (lf 7852154901)) (node (lf 1794261) (lf 8855446057362144362542) (lf 1794261) (lf 1794261)) (node (lf 17249018089) (lf 1044909887320457224) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107144219) (lf 1080953531236483100) (lf 972891874627551280) (lf 6107144219)) (node (lf 11953940565910645915652) (lf 837765192095219736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 8265123247394833252438) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 882782497342455820) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 7969903248337021779988) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 981891933633462330) (lf 9002983999846767853648) (lf 8486322021408760414342)) (node (lf 16175079633) (lf 9150666010240467468316) (lf 16175079633) (lf 16175079633)) (node (lf 16980484269) (lf 118753631862844) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997285959254020) (lf 3490145) (lf 909834881834975268) (lf 9887652997285959254020)) (node (lf 129753983303820) (lf 837748699420622864) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804250415315) (lf 123156845821996) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187077582389332) (lf 8559955857719852957704) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 891806189405831210) (lf 14161191059)) (node (lf 100617327796375) (lf 8855364976076177129488) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 9298167919530025418806) (lf 778331) (lf 778331)) (node (lf 16846119099) (lf 8707836055084459556872) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478020865789331144716) (lf 927833893154439208) (lf 1062947375842558002) (lf 10478020865789331144716)) (node (lf 12175328519692063694914) (lf 13825064984) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577798375) (lf 936823495659749384) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 7969930265536739541004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 91262686642212) (lf 9597689991)) (node (lf 15637749897) (lf 16107044899) (lf 15637749897) (lf 15637749897)) (node (lf 133605361377491) (lf 9150368779262130241576) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040714415) (lf 1098987168514752575) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3195245) (lf 1044949469739221028) (lf 5301739535)) (node (lf 130853629149326) (lf 7822122127965194256400) (lf 130853629149326) (lf 130853629149326)) (node (lf 66526963769429) (lf 9150566939844758159404) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 6567788562548890320904) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 107214597963800) (lf 972875381952888880) (lf 117108525670547)) (node (lf 102816283967642) (lf 783712100156669976) (lf 102816283967642) (lf 102816283967642)) (node (lf 9445746397715736690848) (lf 117661971955796) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 17249050861) (lf 909804095509135372) (lf 17249050861) (lf 17249050861))) (node (node (lf 516119) (lf 11543085091) (lf 1062957271447273532) (lf 516119)) (node (lf 13624713357) (lf 1117012562409111576) (lf 13624713357) (lf 13624713357)) (node (lf 13282196226605860044840) (lf 972854491702034444) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440913) (lf 891794094777729044) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9740061023700435124228) (lf 3178833) (lf 936842186350477348) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 963886881576763476) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972254741) (lf 8265096200508301541416) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074449) (lf 1044950569250971730) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361882121) (lf 3424633) (lf 936839987327270950) (lf 44531361882121)) (node (lf 1466419) (lf 94567664025616) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 116559910174766) (lf 136354006221012) (lf 136354006221012)) (node (lf 13872528070710259515480) (lf 891787497708060680) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12282159251) (lf 136352529055768) (lf 972885277557686320) (lf 12282159251)) (node (lf 516151) (lf 1008898681950502936) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 136354475212896) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 8707628891700623392780) (lf 2105583) (lf 2105583))) (node (node (lf 6509830173) (lf 1116999921515298860) (lf 8707755023276515573828) (lf 6509830173)) (node (lf 44535523139655) (lf 94568469331996) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742763) (lf 6375735332) (lf 7315742763) (lf 7315742763)) (node (lf 3391773) (lf 891794094777827348) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 1044916484390125588) (lf 286725)) (node (lf 1319069) (lf 13087653934) (lf 9002920942854914785348) (lf 1319069)) (node (lf 100949364644900102929432590) (lf 9150359765465805717532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 115455096930340) (lf 16040943819) (lf 16040943819))) (node (node (lf 92918464454789) (lf 3342673) (lf 4026925092) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 1135023667417153620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12544308436063486509076) (lf 8855446054063609479208) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1153054011731837160) (lf 1098997064119550015) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 82208726765350394861289480) (lf 3375485) (lf 1098969576328527910) (lf 82208726765350394861289480)) (node (lf 133603213598867) (lf 8264916043329066860560) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072629275) (lf 138550143057966) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130805) (lf 1044909887320358920) (lf 16712130805) (lf 16712130805))) (node (node (lf 963870385950048390) (lf 878296495806578716) (lf 936857579513495600) (lf 963870385950048390)) (node (lf 581699) (lf 819749693805658136) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 8043735292514105196622) (lf 1990851) (lf 1990851)) (node (lf 2023647) (lf 909804095509233676) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3309867) (lf 1062930883168141332) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1008906383028650038) (lf 9002983994349209714758) (lf 88858040197222780681601030)) (node (lf 62127843434513) (lf 123155772080156) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314358828) (lf 108858027065392) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624254603) (lf 3293529) (lf 1062947375842476068) (lf 13624254603)) (node (lf 33538393350157) (lf 1117024659922944112) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443416773) (lf 8855256905078282829868) (lf 16443416773) (lf 16443416773)) (node (lf 16846315731) (lf 8559919828922833928200) (lf 16846315731) (lf 16846315731))) (node (node (lf 936836693155233928) (lf 878296495001272336) (lf 8707908129171172032550) (lf 936836693155233928)) (node (lf 1387172460931465236) (lf 7822257235954015617040) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1843413) (lf 9298276001523035996206) (lf 1843413) (lf 1843413)) (node (lf 8389615707) (lf 7969876220142187741192) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 1062964968028782640) (lf 12550643867)) (node (lf 12027736550504854511682) (lf 1008901980485435416) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241477) (lf 9150593986731289870426) (lf 15638241477) (lf 15638241477)) (node (lf 17248952545) (lf 1098955282677465100) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 8707800032884510294036) (lf 9463472261)) (node (lf 57727112241189) (lf 1116994973108994106) (lf 9003056061838852423768) (lf 57727112241189)) (node (lf 1728595) (lf 94569274638376) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 945863680263340100) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720901) (lf 3260771) (lf 1062957271447273508) (lf 86321394720901)) (node (lf 26941189349391) (lf 981863889643962384) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191327264458147414166) (lf 8855364991469339918380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028053) (lf 801715503818375176) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 1134996725959720976) (lf 7674728333653995716650) (lf 14161436819)) (node (lf 2039977) (lf 9150548910053085855760) (lf 2039977) (lf 2039977)) (node (lf 1827031) (lf 136351925076026) (lf 1827031) (lf 1827031)) (node (lf 68727329366077) (lf 666609713886167052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805813397) (lf 963877533915988008) (lf 9002920932959310135346) (lf 10805813397)) (node (lf 14698537163) (lf 16107044888) (lf 14698537163) (lf 14698537163)) (node (lf 16577781959) (lf 1098953083654234120) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 9002956940865608237068) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 936839987327189028) (lf 13355835527)) (node (lf 58827026571307) (lf 16644595832) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929188018558074372242) (lf 8264979106917989695528) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084186161) (lf 1044946171204460618) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13892722831) (lf 3375473) (lf 1098993765584617508) (lf 13892722831)) (node (lf 26941189333009) (lf 6420223621556246741008) (lf 26941189333009) (lf 26941189333009)) (node (lf 12691792317210438565912) (lf 9298239971626505338924) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16712130775) (lf 8560036922513145774088) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558232961156) (lf 113254932701208) (lf 108856349261872) (lf 116558232961156)) (node (lf 4094124077) (lf 981870486713761816) (lf 4094124077) (lf 4094124077)) (node (lf 942183) (lf 138552693194836) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 1098955282677268492) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 954857684640038947) (lf 1044949469739221052) (lf 1319063)) (node (lf 15906513093) (lf 1135043453861691416) (lf 15906513093) (lf 15906513093)) (node (lf 132506789388457) (lf 747678908379611156) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490067) (lf 1062930883167944724) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 7231925398996240449556) (lf 155659)) (node (lf 303139) (lf 981891932828155950) (lf 9002947964452679057476) (lf 303139)) (node (lf 114912858267791) (lf 7822203199355556839452) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 134148203995172) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368171745412) (lf 3277139) (lf 114354578391076) (lf 92368171745412)) (node (lf 33538393350187) (lf 1080981571400237142) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307530389) (lf 6715398563727063498796) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011597586640) (lf 1099008059235991647) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 82209907429036952849072136) (lf 3506557) (lf 972868784883204134) (lf 82209907429036952849072136)) (node (lf 1089973376418857106) (lf 6715398548333900709904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16846119123) (lf 8265096203806836424750) (lf 16846119123) (lf 16846119123)) (node (lf 141303956283625) (lf 7674647250169005228040) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330320810210796666888) (lf 878304192388087836) (lf 1098987168514752560) (lf 10330320810210796666888)) (node (lf 1630403) (lf 963864884028997656) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 8265105231896812109908) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 1062926485121531916) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7674728321559367811092) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 1116999922186387510) (lf 9002956974950468698186) (lf 96218610196615)) (node (lf 1513271052884099088) (lf 8043708243428550230044) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175177957) (lf 129749620613168) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 3490139) (lf 111055640952868) (lf 1155085)) (node (lf 59927477723173) (lf 1135043456478969976) (lf 59927477723173) (lf 59927477723173)) (node (lf 9002984002601856041108) (lf 7822257251347178405932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 6124985639985762959368) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 10939924496) (lf 882798990016774186) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 117657408552976) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980385949) (lf 123157516910646) (lf 16980385949) (lf 16980385949)) (node (lf 16980599019) (lf 7674755336560062316552) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 878301994170105896) (lf 1098997064119550000) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 837769590141796376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008067021611204) (lf 666607518017028104) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3187075) (lf 8560172032700990390284) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 8560262109091584475156) (lf 13221601413)) (node (lf 26940786647049) (lf 13825761358) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438002440724053245970) (lf 8264916056523206393896) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 1098986069003329604) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537279629) (lf 3539303) (lf 1062958370958917668) (lf 10537279629)) (node (lf 91277957943849737030778894) (lf 1134986279256260624) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777753) (lf 8855392013067104190508) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863588) (lf 909801896485879816) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946329107) (lf 107213658325016) (lf 8707800044979138199594) (lf 1946329107)) (node (lf 94902964506261946789871642) (lf 9150593946049359642640) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12986944728738332016672) (lf 116562057658446) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 14020102025499227553852) (lf 9002677717688710758412) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270359) (lf 1080971124227833896) (lf 8707836078174203740210) (lf 270359)) (node (lf 8634058124478159274122) (lf 1080977167783411736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 76972189679628) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 9003056020057410568204) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 1062940778772611108) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 16913031292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933972369477) (lf 119858042454056) (lf 48933972369477) (lf 48933972369477)) (node (lf 111225898279995991999184944) (lf 945870277333106768) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13892706439) (lf 3506545) (lf 1062977062656868388) (lf 13892706439)) (node (lf 62125695672361) (lf 8264898028930557345808) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509781) (lf 8264961095818015064110) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 765686707470549000) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910023) (lf 117660831105048) (lf 118753161871408) (lf 1677910023)) (node (lf 68723570860077) (lf 1134992876326060056) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 136353804124246) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 7969741114352389636108) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 963877534184423468) (lf 1098993765584617532) (lf 1269903)) (node (lf 15906513037) (lf 92369446043676) (lf 15906513037) (lf 15906513037)) (node (lf 1080992019110461608) (lf 891794096455729172) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375385) (lf 7969741118750436147220) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8560090972305744085012) (lf 1204357)) (node (lf 1368227) (lf 837769597188259894) (lf 9002983993249698086980) (lf 1368227)) (node (lf 8781650092566125297862) (lf 9150368772665060474908) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722712109) (lf 972868785353195558) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 2885787659) (lf 3424597) (lf 129749620228132) (lf 2885787659)) (node (lf 24741897609229) (lf 1080983768276009050) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 8043564137036567134252) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679219) (lf 630578717843881992) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059465) (lf 3408255) (lf 7674728331454972461094) (lf 114908697059465)) (node (lf 7852236851) (lf 9150368766067990708240) (lf 7852236851) (lf 7852236851)) (node (lf 15101288661) (lf 9150548926545760272430) (lf 15101288661) (lf 15101288661)) (node (lf 16712114409) (lf 882780298319200264) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330573015638421438472) (lf 963877533110681628) (lf 1062960569982206000) (lf 10330573015638421438472)) (node (lf 1459221260487139394) (lf 1116987273641295896) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7852630117) (lf 9298167936022699835476) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 8560090967907697573900) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3326257) (lf 8707745989688981749780) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 927848738104918074) (lf 9002956978249003581520) (lf 6715398561535624495238)) (node (lf 132506252353743) (lf 9150548916650155622428) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177901) (lf 1098976173398679602) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 127550328635428) (lf 9887580933094851559428)) (node (lf 11611226252) (lf 774698303697911824) (lf 11611226252) (lf 11611226252)) (node (lf 103367511432038939215151126) (lf 113261241024556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389599349) (lf 7231790284410349322248) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 1062942977795948586) (lf 10134659219)) (node (lf 16577388723) (lf 136349106503696) (lf 16577388723) (lf 16577388723)) (node (lf 1135030266031145116) (lf 8855392018564662329398) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 16846315707) (lf 8707800026287440527368) (lf 16846315707) (lf 16846315707))) (node (node (lf 10477894764999764770828) (lf 11275624488) (lf 936846584397135922) (lf 10477894764999764770828)) (node (lf 1035941177349128326) (lf 12482723864) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 882780300131205128) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 7674755338759085572108) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 9003056024455457079316) (lf 2617319431)) (node (lf 11342766217) (lf 14631329882) (lf 11342766217) (lf 11342766217)) (node (lf 118211795902611) (lf 95668786282536) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943791) (lf 972886377539240006) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 3309929) (lf 1044946171204288548) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 6715317483540607893520) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769431) (lf 9150548925446248644652) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982748884) (lf 1062924286098178056) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5704458261) (lf 107214061027352) (lf 882803388063301680) (lf 5704458261)) (node (lf 102816351084699) (lf 9298275985030361579536) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272273) (lf 131955220676686) (lf 15101272273) (lf 15101272273)) (node (lf 16980599021) (lf 801717702841630732) (lf 16980599021) (lf 16980599021))) (node (node (lf 221199) (lf 878301994438541356) (lf 891820483057057852) (lf 221199)) (node (lf 14027415693) (lf 1080981565829988376) (lf 14027415693) (lf 14027415693)) (node (lf 13282196226605860044900) (lf 909804096918732812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326221) (lf 801722100888141844) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271621) (lf 3457359) (lf 882798990016725028) (lf 13745036271621)) (node (lf 102815948431499) (lf 1008919579315667022) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734814781461) (lf 138549740404776) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279994892218925104) (lf 1098992666072973375) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 44531361898509) (lf 3252619) (lf 91263492030502) (lf 44531361898509)) (node (lf 91882494582086001678942224) (lf 6420241635954756255760) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1117015867454570708) (lf 8264979110216524578862) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528306077785) (lf 801715503818473480) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691175943) (lf 131952334995480) (lf 891820483057057840) (lf 3691175943)) (node (lf 8389107741) (lf 11274616856) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 136354072559706) (lf 1876131) (lf 1876131)) (node (lf 115457138689183988937637950) (lf 765688906493804556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1318945) (lf 1080958479508570156) (lf 1062977062656868412) (lf 1318945)) (node (lf 1941645) (lf 9297915703657241051164) (lf 1941645) (lf 1941645)) (node (lf 1925227) (lf 1044916484390510612) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 801722100888240148) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 909808493555843092) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 954870335600754742) (lf 8560226107782356140102) (lf 88255274378863047984037892)) (node (lf 8781650092016033906830) (lf 113260167282716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 909820589593149482) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 80396297311661228071944203) (lf 3490135) (lf 891810587452260388) (lf 80396297311661228071944203)) (node (lf 59926403964941) (lf 1080987068958376032) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564368533) (lf 9297942734051098345516) (lf 14564368533) (lf 14564368533)) (node (lf 16443662547) (lf 7305541231908302716936) (lf 16443662547) (lf 16443662547))) (node (node (lf 114909770817673) (lf 107212047581200) (lf 8560226090190170095654) (lf 114909770817673)) (node (lf 4093943829) (lf 8855256889685120040976) (lf 4093943829) (lf 4093943829)) (node (lf 16980336853) (lf 9150593962542034059310) (lf 16980336853) (lf 16980336853)) (node (lf 17249018073) (lf 1062924286098374664) (lf 17249018073) (lf 17249018073))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 1044949469739221040) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 11677319192) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564517) (lf 8855446079352376918102) (lf 7852564517) (lf 7852564517)) (node (lf 2105597) (lf 936825693676208140) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 9002920916466635718676) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1008908582051905594) (lf 8707908152260916215888) (lf 8486322024707295297670)) (node (lf 15101206673) (lf 9298239962830412316700) (lf 15101206673) (lf 15101206673)) (node (lf 9298240007368016167084) (lf 134148203995196) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997286160605188) (lf 3514795) (lf 936856480001851428) (lf 9887652997286160605188)) (node (lf 129753983303820) (lf 9663873040) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311441748119) (lf 131952938975276) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028083) (lf 9002677715489687502856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 909820588183748650) (lf 12013723795)) (node (lf 1107986125593821334) (lf 9150512881256066826256) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778327) (lf 9298239977124063477814) (lf 778327) (lf 778327)) (node (lf 9298289549712696230074) (lf 9002983960264349253640) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478020867438799912972) (lf 927848736896958504) (lf 1098976173398392882) (lf 10478020867438799912972)) (node (lf 12175256455500754599946) (lf 14227767320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257863) (lf 945830694914506760) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 8560226075896518934540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 801731996492808228) (lf 10134560903)) (node (lf 127554691580040) (lf 16107462768) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410953375891) (lf 9297942731852075089960) (lf 120410953375891) (lf 120410953375891)) (node (lf 8855513644349823500462) (lf 1098987168514957382) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3244397) (lf 1062963868517138468) (lf 5301985295)) (node (lf 130853629116558) (lf 8264843985735028801552) (lf 130853629116558) (lf 130853629116558)) (node (lf 53332287332377) (lf 8855446056262632734764) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986896951) (lf 747672308961034248) (lf 7986896951) (lf 7986896951))) (node (node (lf 117108525670533) (lf 107214866432024) (lf 1044932977064558640) (lf 117108525670533)) (node (lf 137451504287914) (lf 819740897712504856) (lf 137451504287914) (lf 137451504287914)) (node (lf 843877) (lf 119860995244116) (lf 843877) (lf 843877)) (node (lf 16980549869) (lf 936825693676011532) (lf 16980549869) (lf 16980549869))) (node (node (lf 778263) (lf 11544059948) (lf 1098986069003108412) (lf 778263)) (node (lf 1941707) (lf 1080987063388209176) (lf 1941707) (lf 1941707)) (node (lf 13282196226605860028456) (lf 1044912086343999500) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457297) (lf 936830091722522644) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740061028098481635332) (lf 3211601) (lf 972870983906312228) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 981901280086278228) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610133) (lf 9150539916047970631720) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 1062964968028889170) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 26940249612301) (lf 3449251) (lf 945847186716229670) (lf 26940249612301)) (node (lf 3959873587) (lf 7600833256674315042832) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007638) (lf 117659421818926) (lf 136354476007638) (lf 136354476007638)) (node (lf 13872496543863466164312) (lf 909801896485978120) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14429642899) (lf 138549404860440) (lf 1044942872669356080) (lf 14429642899)) (node (lf 516143) (lf 1080956277062172696) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 138553498501216) (lf 1892515) (lf 1892515)) (node (lf 2105567) (lf 801717702841729036) (lf 2105567) (lf 2105567))) (node (node (lf 2214797329) (lf 1135001675037114412) (lf 9002902928456405270596) (lf 2214797329)) (node (lf 61028331806795) (lf 7600833263271384809500) (lf 61028331806795) (lf 61028331806795)) (node (lf 7181262891) (lf 107758515421220) (lf 7181262891) (lf 7181262891)) (node (lf 3440925) (lf 909808493555744788) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e0e3298686a703069c0e548f590b223d2908c0ed01d200ba1cec3850739412e2be8023047540c6825847108fe11ec818504ba09611e423a9032a097412c240921088cf0e4c233537f8f2e14fc9ba8449115622b448a890b116a226c3db81cf096d4df62d185f0a6f71e5c26e936926f307f49bbc8c1037220164278804a6eb067c39584490a114dce399835ea5f34be40db45558a7615521d1c04b07454dc62e085f09edf3fbc88781b31edd4dbe27084dd09a62f529b6c64f0c9a16329b5c8b911fb23fc47e53698a7607f42a853678b8217b29b2d039242e11cc90944678d56119a9b1c393071a12ba9b0c79d0c6a1d829afd02923de11dc8ef51a9a306402c23b91a888cf051c233494593a225f403c8944a6bb2f2403c8b36a6b70e44307858ca6b315f4011823ca6af01840445355827a11a29a9c01b004602229a8d34d269f018411e534d8b9217143c5534b85520acc7aa5349872604f423353478e660d82975c79d25d54d161c98466a68716cc02c85db00fe497e46b87c591661f123c3c78724bd4d061c785bf076d47fe8ff920707fa483a473c2170b8208e2414c8e710514cfe06d82cca67b1ccc1b1533b8c1e02b414353398f1e1adc3a65337840a033409253338b26176a134c213012e09a2998c2db186f196c32b858c87330e141cc4b478a4e2d1c998933309ae2f125a3d335168e138c6b54b47986e335c05a8b46a66b136c26c8d7ca6672d9456280b5171d4cc65b68acd016a2e5a997c59307394cb63c8874ca5170e242ff928b04dd49d601f839e84df084c04e826e873f16641cf485991662162462c49d0da11fae42d884d0fd520962e59274903b05640dc47df8b46170439647b789ba154236fc42904061e6429d864506fe036c1a588b51176245447688071052244c3ef88eb26520b34086810f0ce619d413085b500ae025c01985fd0b2209bc4138825116623dc3db88c5103a00442b6822b02ea1b7c0f1877703321c941b1532b8f5608341c053298c8a0dfc17580db059523a6484890b11d14c9e0728124a64b1e7c1c053238c8a186c33953218a761e642148552a63f08241c0531d870a16641cd531b812e4b2a949c59725253c8e79186691df54c66396879b0f15150e3d58542a62f1c2c38e878a8abb027413645438a8608342ae5315a62a167c2cd921aa62b431c2cb90c8a627093c1249062a623422412290f8865f0df4197530f8f82214a986c03907354c2e1999274a613115c22f8d86a60f245441453058a76154c0db9303916e4c0648587fc82d7138c0b5472d8e5e1cb42c652ff8412039409352fda11e43f41228f008477085c11d5275842e49d297dc5a50e2e17b297cc1d7021904a61048128a5ef067428552f58c8a0ba433a441b8a9203c420d48bd917e22f2979c209024d4bc60269295005d4bbe395819f06a54bb639d92eb8c9a1e2a974c5450e7a1e2a973c6ab028e0c32972c0e525c7082409052c58ada4b1431252e18b6e016c1d652df848a4b7692d92db80fa4b6640987c1920a1f0296bc6530d154b56399878aa5a7237c40a52d183620582967c899122a1fba966c25324b54b2e01980fd01714b263d78850a58f15d42b783b6a58b236c48188c2a587199431052c185624afe33192bd8bf6188295dc0d7038207140fa52b98736189495bc85511bf23dc46f486990d2240c42852b5803a0054045421f807e084c14b85a1043d4ace08d808aa56316740218481073d4abe33f86790f154ab6379818509914aae0fe81e30aa2201c48a88b4a55321a448187ce8e0b1c14387878aa54f05cc36d81950e024a963fb88bf12014a8e21992a18ca21a2a94fc65305bd05ae1be81710dba0cc4380883b122a23e20b2c16b002e0592049c0a501ad0246049801301211c6e2a1855c8e131c2438d878a8c4f170412c833900d208f2311c6270ac2188a347d29502c11a26344877d0d1d4a762fd8624a53715942ec5295827204dc0fa528f85264a5220dc65d083549862a4865d083d21c610d926080130024001928e9043152420d47bd8f7a2082432c8b310c9208e438882291cf2454473485d920621a23d7c7af10b9001e00380010b6a08a294cc90310454a5e42f886aa52b001c00185fd04d94a4e3a38624911f00940b047b58f6a223a948c0090002234e2d983aa8f631ec4469485f8f62217a947c5fb07814a3643688f711194a2e1e087b9104d4a26312928790d221c648188da8f731ee4438528589464a0a40dc90310354a0e1c683a2a50304f42478168a4ff1af42738700a4fb044493dc8bb24f323b43ef418182fe060c017417d830205f401752778d16168c346527580da08f2939c207070149c64228915120d49be09d830c8daf0214043802e820f02d408346d18dae15cc368526da4d63dd41589136a4d70a94151828d1ef949a67aa9097053e41ca933d0eb21260aac7b05265a1e642641558f66a4c70ac41528f9097b3137c26e84d117b1498609d86a10619497e0e181c703e9497610b80230afa08fa92dc20f043d496610b857b060a08fa7c9cf931eb20c6c7d352578ef2069c1b05255a10e0c6c8aa5253a4a619a43319170a4a745cc33591f6a4a3019403481f49e8b01340b44e91a4a23a4401980371e893a469288ead007a3a42928c03500760104749524f85660aa414e8f74a49b0a7415482af20e5) (ReplayFast.packedGroup 6 0x1a96352878aa827081ca08c7a90701503e32582caa81b0a7c339540b8bb650263d88812a80f22f42aa5405807e02f2a01c063011550063068288a7ff1cec1b147e181b619143f053fd8f26154a9fdc2710ef21df41b181ef27a14bd645d88cb24f222d498382f301b6191497a88cd049a043a36fc2eb0dbd4fe69e893f78f060d8a9fac19b27e71ca41aa53f18a2a4b9c1b053ef8c0a0a0a9f6c5ad25054fae3d4868ca7d3098c1aa53a5a74a19ca9f3c555272206529a8c79926a24c829f2c0710442097a9f1c2d905be195c14353e19032216a9efd27b0aa94f7698387d8a7b7037c20353d98e7a14529dac1fd08520bc405a9321276a22ec0eb92790219032606480c1005d4f5e31b8688a7ab005c18653d381c6049a9e8c27105b94f3e3ff87f303214f369808808a7970f3c1fc4911900a24429e4c19f0e560d5299bc0e5266d4f1e030823aa78b4d442a953c38b8208ea9e0c17303294efe2df8416a77b1c9c28553b583fa4ed29ddc15303711d963c284ca8cef034409246718cee1d9433853b983fa154a9dbc0e505b94ed699093b3a60606ea418c8bd10614ec606e932ea75f49e408753ad8b4a17c29d5c19b03754ea69818552a74f4c043f853a591de15529d1c19d0e4e112428453a18aa623be45e88eea73f194c16e538d8cba0b729bfc64b05994dd6088927910014d963da8856a6b723243bb53598aa24d463a7934b919222da99fd321265f49ec0875323849a42523f6c8590fd94c6e40688b4a627127c0b2531180ba017c0fa530d8b4617b293ec42924fa4c82478c1e311851f8608686730fc223c2982c0d725ef007404448af8e4e22ba975c0dd021d4b7e844859d21314aee3c98550a57311d47fd52ab919619ca953c1470d560c3a945cf090b323bea48dc013003e05a248cc04d2575245e29d92aa922b0e1495c4913842e4e32485c6db26fd242610b9350920b07f49824903806e4b7a47fc4db254d23de818936491e74c4c98847b78f2e1eda476c7912645041e0fd810691d714f49ba48e580724cba397c72f25d5234e04e928a919f0abc9a548cd86fe4cfa3efc2170fbd0e7e1c2839e917f0e14986455d8bfe1572459c29f263522be29e92f6909f0e1c46942cb86fe0b2a135c21304d509b6109826c878b0e241e245538a76154a1d3c387074d0eb61c383ac86630df4198422b842208aa114c2110451089e1088226859b0dfc16642c986fe0b221e0c38907810cb61be832c86570df4195435186f60d42167c37f059d0e6e1c2839a872f0e141cb444f8716113a1d4c38707510eae1c383aa875f0e1c1d7444b8716112a228c38b08a111361c5844c8a1714f428544058a8210123f4c84f0fd11f3642787cc8fc3213c3f041e3917e078a09ac8bf0269027e45f809e900722fc4014879917e21e2426c8bf115d1fde45f87f682f721340bd4011909a004241bc84d106d206642688188faf21343eb47c7909a1f1a453c8b3114d221645988848fab22cc3ea489191662242465c8ed11d521de4768876905f23b4417480b91fe202a3f1c8ff0fc5225e47f8896913b23fc44e47bb92161eea464c90b121122b648588ac912b242c44a48479216211a41cc90b1071203648a880c8fcb24543f247cb922a1f2a455c9151155226648a889890eb245443a4845922a211241dc9151075231e47288f2914b239445241a191ee0682440c8f7110121b647b886c906b23dc41a47d391ee1f4a451c905114521fe482887e9067241441947f992061fe23d6c9030f59222648188888eef245c3bb48c392361dda407c9190eed203648987768b73233c2dc480b919616e2403c8cd0b7115b6463856c8ff3230c2b647ed919215b20f1c80d03c51fa640781e28fcf202c0f147e5900e078a0d0c7f9034105ee3f6817a826b1f9c09a47e38fca04d23e6c7e902691f2e3f18134813f1f3404f47c98f96027a3ddc7c9013d00463dd80108f671ecc00847ad8f5a00423fec1fd0a76154c45b890b0ffa066c0dc89090e521d3445a8915108a0c741a9434f86f60d3a1a9c37b06a50d561bd83548a1314f428444b78a7e12da25cc53f0971101e2a08406877f0e241df43c387120f0a1dec3890779154629d85508a9b14ec2a6454f8a76153a1d1c38d07454d3e10b934ea6ab08649ad532787264d52985c5cb26154c86101932084df17fc13752ef84124c9a958c38525614b1e03192c6a5c30dec9775285870e4b82937c5a72509107e2a4841e85030864140428584320a12141c21905050f3e1c883ce8a8b086c93744198a92106220bc549082d10762a4841c88c70e4c231423d842e08f211cc217047108fe10b823e850f0864143430984360c22186c21b061911ae1c9846a88cb0e4c2324237842e08da1dcc38f077113362a384cc8997151c26544c98a8e1322188c21b06210c2e10d830a861f086c187428984320a221dbc38f076d0ece1c783b2876b0e3c1da4469872611a2262c5470989131e2a384c68a2b151428a533b84324cea2c5c58b26b14e761039324a55b151c95652e784364b9a313c2170c4d4e6e2d286cea733194c3465397819e4c9a9cac12700ca08ea9c9c191272322e43f9c8ff0fe54e3e0fd80b5020e075c0da538d846e08f42e282dca71704f40b448099012078a9c4c04307394e1e2d285ed270b15ec367489f917e227a41fc8ff107d)) (q (ReplayFast.packedGroup 6 0xe7495b8620ab0f168cac355a58562496aad1d2d30c41566602c9598ab4316cc33185d8ab3f16ccacd559d80fa497c2ec559b8cd61762ac9d593102156661fe83aaa52f02641e0529187fa002494b9290ab2f16cc2ec48ddaad62372acac0612929564e42e83c0967b0ff459e5591a52e0f02ac7c49b2505563638a85eaab1700e41ce930f00f9562616082b70c0a0a22a9fd53f24b5561e34085eaab0b1f1c03f47e7907e1f9aac1c17329b256069528190aaff16a43af86ccaafb1434231557b80b201faabcc57b047155de2c086ceaaeb004c00f8166aa67204c3d89532aae70c2c184857b2ae3007c11f556f814a0a22ab6c097017155ae3d885d8aad319942ec55678bfe0f02a03d4071085218e3da8862968b136c2718b44a5b34b6492d55658a82037c0f155639122205aab0c5cb00da08faaafc01d047d554e04c9552aabb16cc1d3555b80c60ee2aacc0990179555e2ab84f8aaab018c9595553902e1f5405e55518d3e1b32937c05124dd4b0e2c892c2aa9f1a84185554d812e02f2aa5c4ab2a9307240b25547804a059aaa2c7d3102951060289440aa87169c94155418b4a1b4aa9fc81710b20e6aa9ec0492a4d54ee0e48f44aa731d7c36855378d3e1d7c36a55358b6601641d655338b664cca9a4c4bb269154c625d85bf077154be34c952d8266113aa95c0492a531264a93c13d02cd54962d684a1074551062d69440aa47014494155218b5a0e8aa8fc5a70745547634f9326aa37018411b549b8c8a526aa8cc37b0e522032a48c1e903de5242a8ad5152a2e35542138b32aa2f10a42118b2aaa2b2cd46ab84251af5544e022839727c2496a230c57b076e1182a88c219042e0b6a230c46109991aa63d085e90d0d1a9635486a4865b1b7417f832caa1f1ca43a74273805e484413944438416110c3d3871aaa1b15449b58702aa1707b428a541781be505aa84c77b0f0a1a1aa83c7270f2607f49fe83772905524e10180dd29261552a42c7932909541607080e3005d540e0cd872906a55406378833ea86f080c2129436a9ff1df493953f586f2098c9fa54fd86f20dc465954fb907e2122a7cd0b91e3e093c8b94f41a3623d0412790eea9ef16841ce54f5a6961d42a79c43525fd53c645c88bb11fa232c380876f0cd953be24684cca5e3029410c92f0a97f52fc6c054ed884630a29d9d3b30aa10cc60b886dd066153aea7582b105564252a75cf8d054a3d8aa74d0ef23620a8c7e65335978a4cd46b554cda99a2f22284c7270a11539e36d94d9120222f444f855529cb073c25b5267a4ce539415882a51f1553968d682a31f91538e30d8750a9c3061426653e784024f9aa6fc727278953761008194a9b7536c6b784e31781536e26b84d91791536636d86fca9af05c4a6454d58af20a1a0a2c145028207d2a69c17329915346025808ea99f137c6b254cd89ba2efaa65c015003a023aa64c7970402138c9f354c78e4e4cb2a62c1a706c5530e3d492a2a9831de439b873b24ee163219ed259067951161428655288952fe2118d5891eb1974078841c8d7b16741cd88f50d7952f68438f81052e44b2a3cc17928f152ee05294b8a8a351441cd54b98c0a0a12a5bcd7d296b2cdc2128d58a967069c9a345f58d421b4a1aac72b06a917ce2f9856f0be9506e3c882030852506aa58c1fb085252be3cc941aa95b49ec08647d981da08cc16f4189840614ec08787d924f21f9445d81890aa952ae02380d6a953114c2645375a6ea06d207cc19b06f607ec07c81b501ea03eca53c7e70fe6063a07cc7ff0ff61fcc3f280f9031d52962d486cea947015c11554698cba51a2a50c6bb2369527e0a881f903715276393874ea9370bac3395499832a1fdc42153cfa79e06faa35d46b0371525e18d8f0aa92b01240455493880a21de43b88baa92303540e554878402521aa47d1751f4e03ec790548d82760c22a45c1850995522617982f118a5521e26f94858aa2520e9a5874ca78b1e4c9e2548185be08bc1198348a8ff484416f547d85fe4552a34c0f105bd0d56131932928d20d52a3dc1db021d51e6370832ea8ef106c99d938ca8eb22d42a954738092022ca38c01f02c151be1788cc090f71fa443d4d4b8e521c9c6a5546d922206eaa35c803109551a6423882aa6a31fcc3f352ab8c360bc4214879326424d4445d876b2555519e488874ca8cb013406b546380f24cba139c27305b951861aa850b109a212a284c19d0a11517e22992aca8bb172c03683b8a8b709c49c6c0f12719516604c803f28af0e6c05c94558fae216aa29c3eb058151462ed944f8f62214aa26c049262200baa25d1f5204612048ed5449a6961542a23c1ef024d51163078820a74f07e40a98197274e06daa0fc1fd09be054ca0f9368a8874c040dd5441895a4a0aa1fc13b02cd50b613b942ca87b18dc160543b82a606daa1cc8ad116d50de06e810ca86b4f841ce5433a3420abc84754318a661b429fdc65127d54fe69fd8271070207940f493f8a85f07a41c0542d860600ba0d2c7a9263d068e0d181a50dad4fce0cd93f2a857068c0d2802ea85306ac0fa5427899e132a9f9c37127e5509606882c0a8470824992433d867a0c32a10c555283f4e440cb540d8c8a036c45a88bb260e49e44659329281a0432a0ec7d711c5506e97a9320a8331bac3c554178c961012a0ac73706c2) (q (ReplayFast.packedGroup 6 0x824b64cad315f60dc458640a3815e5b0405196c52d8f437c15490b0ad8b5b0cb5fd6bf18a15b0e1259066ad831e0c3be87610a621b1429a852b0a46437c85886650552301466d8ccf19ca337c0ce879702b22412051c5710ade1e0c3be80a3047208ec199801d050a45041af96bb1de3324c16bc2e9197d028e2b787830f121df416982d71de20d7c1b194c5066657140f280a31212004c09380d69de30b4c8a0877d2d76095477880471da13bc63be82d322825aec12a8ef1216253f4b5fc66521bd53f660294fd19cd3bc69ab82d32282033c77890b0a6af15cc2b783332b8a007c1884ef1a6ae3bc479b8f0f0cca5af61a68cb2ad7749ccb5d5141a2820aa4147914ea28347a41499140ad772fa46288c55188a19941b891e8a8af00fca2b54518b265142ac1c4db2b0509cea888272a8430804a1054e789ae539aa60c7832981520607694808fc30bac3f0540d85e2503248ac59912294b062cd92c0ad6300fc1cd55e78f1e579aab4c5912ad1544e2d09512a9271094a49433d80d20cf2a74d4eb29d1538e3c894e2a90f1e4ca43490b89ae242a3fec36b0ff95abeb5896aead2711ecb53536f8b765a4a5ecd36f17b159ce1019672ab4b00f4ad253898b264e22b5cc03f07394a762cc929ca57f164495f54cf89c6533ab5bc37927691ede29d87b691db0b94476416b8f2e05aab1cc5a12c715aae14f96aaaa6f1244a9b569f84b65a7a966c0372599570612695c09d3b011474e550386e2540a9a4c48f269154760fe93fca4eb0e1493a48e5870a23922aec2130ab952ee15a94ba89331264a8e56b583ca07bc09256b385420a348a056b185ce0b8c4d456af92460b8449256ad8b2622fab55c0970bfa09b2b54c47d07395a9e2ce839cad4b4f8c14056a3a52a05a2b50c04902cd522e379948aad3f169438a9370ad3b16ec2de878aabcf1374af3569b8dba0cba050c0a501420b7243bc55310ee101ab4cc04b01155a5e3c287830d5a4db2230c01f02fe1182b4ac607079d5a4e30085a30b195a4612e8090ad1f170c1db568d80ce07d2b45cabf09be2cb2b44cd7f1ace137c5e55687ad0e3a9675280fd02063e2a752cea502023c12b43d19d1e6603ec7de5685ad0a40541898fe2ad0b0c7c18a90a2ad07081407181f4ad0316d41145013a0260c6419291caa027412418d9012a023404418d8319207540468088325238959feb3f91d3064a405ab3fc31b0632415ab3ec6a5061d15262a480e703e925be10b838f0b961cb24b6c96d12de1632b3dc6f52669597e26b965e9b4314ec29f8da098672db40ab8c32acf33b4c78883131e352f860ff8201169d2f665ec8be117b213546d0432785fe0c9ab3bc6550b1959d63c18820ace70bac06d8429295a4c82b38c61b0f2219cab10d5c70bf60fecb108620acdf0294143566d8f361c8a970c19b06d21e5c0fe8551117222d445b88fd108a4c0438192e1063a06e2b35c43501ce19de1048676acd3312c03c8b00accf0674b30566589a223aca1c854eacc707f40dc566183fa06eab2fc79729b1597647e86fcacb70bcc08756599aba13646b056578d4256f2b2ac6a10d9d4ace02392b2aca700041ce56518b5a012c2539282ac9f219440b564d827605a2b25c0132505592600f830cac8f012cb0d564584ae4d3ab21c81b0f7d590602681c902c158fe0528284ac7b1f1c433563b80c25342acdc59504a2566ab1cc0450735513e1fe8d56a4fb080c93e5333a89e4cca6cdc6b91b3558de0199342ac6b00940b45633866608da481c057120558c609d8160ac5f00f42ca82a304a2496aa05d40b24b558b61fe960eac57513c1ce54578b2603eca2b45d78bae214ab14c5b500ae093411452cd8b2a4b32b13c59524b558963028286ab6f1a8425595b6ac4751541cd56218cc21112b0fc7ef032921ee43d8404a7bf109406e820327be043ab0ec0492c37095caf856198b564a0ab0bc6050c7d175e3d885d6ac2b04ec187561391fa203ab08cd6b084635b23bfc77f03d60e02b07c05b0b6e0eaab06c7b310da571ab05c173040213643c99609a7261542b03c869073d58162d684a12a45580e056860f079d056e01d812f071611dc0ad9274a97f52fc6be5601803a035aaffc8fd0e0157f6298853502c957ee02884a302cd503e06f940e8fd718cc222415b8fd6056aafcc4e72bef228c42955f58f3210a499095f391de19d2af8c061011d57be09e8464ab671764ad9807cabdb018c1da55eb8b260944a8955a78bf61664ad355e9a6d61542af3c53b0d6a1edca76d36b0df9307ea768c1ea5ab1e7496a55e5a89e1762ab4c2552ad1578e19992590619578602d8228abbf1704ae255dd908e0d4a759ceb306360c747564eb39d660c9476355db850a57662bc823aab431644ad095d7a812496aaeac2552131574e3a08622aba303ecae7c099017157360d48514ab97140437384f8ab8f0264ae355c98b6601641d555c78bf60f02accc5b32b315716199823cab871ccc3b055c18b6a528aadfc5b30bb556f6199830ca9c31bcca705289813217ec94483c09d3b00f401b8e9cab77090c92d55b98a1a4c9aa7bc04529ed5596ab288c2ab6f1d7cadac5a90da956ce1758228ab6317f431255378b5254daad7c7190da155560239554ab5b04f42498168ab57160436647bd8f7a216a3f6c5b50fd956a640d8228ab4f) (ReplayFast.packedGroup 6 0x583c0488ed4ac1f42dc3c180fb15ca5b241248363267641b2333d5cf0fae216cb5846238e32140205fc623055232fc3c1877d0ec2188cb0782a90cd2199c1a3932b07020d040fb82092d9a33a45cc8ce31956138c05f8554ad9b0aa43a390f121c209741f68ed91ece5b2e07d8afcabff1b7438040bf91721b74aff40bb817e000c05d560f85521df4b078ce718a21d1c1c08209172a2c2403c80911db1583e15487830efa19a4b5d874721c20e0493981e504120fb40488f671db203ec57296c904920d8c99d90708c471e0c3be87610ae615c485b90bb0c460a4cb2490752cde02943a2960eac8f00e4b23560f852641d42b880a5050a0b4c830877d2c1e0e04939820929563b241248af102060fb485856c580c64d02b07c2f10c360bbc98f8af48c47169c855862304ba09648308cbf1d92163c3be866921624cac1c08209088a0fec20690ad2c1e4b2445f56bd8a4e1112311c77d0c46339cb5dd31f217d188e3be862318a20e041048b95161201e40488ec88e87109466346238e861df433490b126560e04939820907da3d640488ec901f62b4c5728b070ffa092457d862320c1591e03e9457a61e22fa9ead36b0aa94d5e10280cf024142fe62a82f3161919b6051866d0b4a43ba3a2c7830efa0e04939834103ca082406b93d506c119b685c866d21e615cc3a24c4581ca0b623a2c7830efa0e041a081e526ae0d842a283231fcd19b63c1877d0ec242e433690bf0efa0bbc93994568cdb1e0c3be8761014643cc3368c51070208245ca8b0900f2024476b466da1de42e43be8641188a41bc9958381041219b412496911dad19b662a8c4f15ca1d1499084291176232c3364c458f061df499d9083070207941b196cb188958561028126a6af42e418b8323214e58547f3528f83ca07bc0904c45a6ae31141a690a6a1a708140e540a38ae2163c051866b251e090486995c92c920aa41499075014a0a1416182d320c2001c1f990aaab9319ac65f50d3848219ac2b8858f2172434c14796492106029414282c305a641bc00383f3218d53f603183b6800f16d400350d38cd61e0c3be90d30b5a0e843b090f3199e1aec67350d38cd642e412085cf0b1e16bc86390d32b9222fc081885b106e0bea947c0a30cd61e0c3be94fd251e0aa4628824b04aa5aec2d6876119ce1d1c76c964720e15aee154866b0b9e5af2947c66b0ae2163c9479649052641d499d80a520c20a142da824b05865aec85580078bb2234446b881b10b2001c1cd56bb87e65922947c66b0ade3144125825520c23b24b5d933b278e41d416185fd2586236c470929910b24a3c2ae90af07ba4c7485554fd8cd61df485c94fd051e420c99d906f049649cc1b98bf4a9fb42e43c1877d18a2092c12a906f2da253f436287608c4715cc2b8878326765b341b1833302860c32051c0a32d8a188a85fc37506e649cc61f49098cba5a3a311c9090b9e5b4c85f86650c455af62d790d32b9314c436285350a565af2963c03f19b757941cd462384820f942d790d30e8214c436285350a56148c3118ccf19ca301466f8cdb11c61e5c0fe815909ba1edc0ce88371172241417d87f301f6065c5ca50bf87da09042e7858f1eca0f4c1f290d9218e026401f95c920de097c2da92c7219e016c1cd885110b6214c40d87d70f625a0485f80b8adab1034b4755c98ae215bc12b8ed72d5a214494c87af2daa197c1fd840d2b92433ab6ac2c305a6157484156d3a172199465f56cf8b6a1762484c9092d8b0fb4b24d64905520a9c7b256499eb20aac85c52c7881a4b1a99dc5710ade4ceaa2bc2f10702082457a837915a124263c1877d07da2424a2b8c4704963d4483796490e821d842d683d320c6419401f96bf8bf62452b24c6650b1e339c3a390710b5a0f4c83190650bf64b0c47088592d61515eb24890987da1e0c3be96bf12121d8429886c50b5a0f4c29a852b28ae0954a7e86652d7b333c6728c0519be1e5cb5e54fd8ae215bc76b8061278e571416996cd214e420c1a68cb30baa32d2a2bcc510cca3d94b6290c721b23b5c04c9456921315cc2b8856f0efa5b3c12a96d10cca2424a7e56d18ae215bc3be8ed700c25714b6696caad9f0fb42b8856f18a219947b296c51dae03ec572843525ca197ab62c5710ade01849e395c505a65b348539083069a3112b60c20502415afe1f6856f2d7742e47ac866518a2095476493c705860b4c83a85fd2d56208c9615649a1724184332824b18a12426b6688dd86665924ae240a3814642c446e82a921bd23762e787830efa237448490df0cca5aec3b085310d8a14d42958ccf19ca097c6028cdf0f2e01c4b5ed41f17295aee86f86652162434e3be8ce706ee49cc602490984ae04a476890df1ebe03ec3328b0891bb42c4120858f015e5b0448490df0cca419c2da83e121a617ec46e92c2a9fb49cca7e55b380ae214442d885310361f1c3d895b2a17f0bac2ec490984ae437c768866519ce1d1c87085ad07c242fc86996ad0bf6215446f92c28147028c4849141a2820aa41538fc0a2833e7c15591e892135b142b8856f1212450499dc2d30476007414249098ae21e0c3be96bf04aa42c448496cd2d761d842d683f921be428499d86652d7a41f2484c7830f121df419989091da15b363c1835f06c20b4c0558284ad771df4b5d90b12d970e0493994fd05e6)))) (q (q (ReplayFast.packedGroup 6 0x451cb3780a50e8948062ae83e124014836161824104be3cd41698037229a496c40892990aba48ac1ee953f24153cde90682f105ca3cdc588865d22a74cac2224f37a41a0bc41728b11241a0bc4146865d22a6169c79b914fa656545279bc2410b1e453c1698f372241454e12f82d3229e19ac8a9520d87da338c120858f0cba5d4c2d3920d2eab32dc2138afca41b54fc90657538482163c1f997532a7f0114a9f5753a41a19ac90c55e18b6e5782ba8c30d06c1335666a9700ae9f1df41c05727a09e0c648e656eb841610fc09255458846313a9d4c03d217e55b299dc03d017642feaa2925a9ee70674a36949c9e6f3cdca76920c9d673acc75f83191e292dfe0fe93a92ccd065e0cb87ff8efa4c7a0e6c449248506fe39085f2837b1bec0de81cd037d1bee35b87910ffe200c47e890f26721d443b486fa911f010492d41978146223c5bf8243032e0a9493582a326763dca0cbccbf032e2dfa7a6c4912559065e17796f28327065c0e7819296ff42fca7f96fb18a20a941518bf516fe05447a696d189560592b05c15926f53d2e7a586651e99509e0ea81b8a17f326c32e87830efa19043c2932b070249cc3b081f703ce538c5728c4918a25c9c6278b7117d242fc06e879902a20ddcb058cc710ee313407d83a5284e5082a71c2a1054a0a8c7d2488f911e028a9f1d51d2696538a663d51d260606fa37dc6650df5223e64d865d0efa4cac1c0927303ce07a49f18343111e5d3c2d29751049e5b4410e8b09172a33946638cdf180a054427187972ea55b46b6882ef05e65baca448b0715fe05443ca84e308465082ba8c77d24e65d446288bf516fe0a841528151204d5d46b68975105420a94178902702a22ad2ba8d6d12dd605441f69044ae9f1df4939932b193619743c187612e9e093cba8821d16122e546728cc719be301467381510f1e138cba9c42528415d3eba8974f18a15d46ba896d0911f1e2448c804d111d5d46ba790bf2dd652241bb86b702a240a2ba7c2a1054a47e41929026ae4f2b942138c48a7c71df41c081e903ca15cc2b787832e9e004c00a8017047a0c349f156fbae4e311a9f1c36127c55b46b7d82ef2da15bee56882f117d1326e57896fb18a22c241738c9aae9f1df41c0927303d2024c06b82d9003a244aba6c7930ff92426b99806d12115d2e000839aae93140427f848909995d1e0d586d6ae8b348c1718b52ae872bcc1788c8aae5301a411e5725ae4a5ca2ba0c43f09fd434602d9680a13f13fc29384fc9fbb43447ee831d213d5cfe32e96feae7b2ddc0a88bee95e32bc417882e505de2b9ab7fc4450a56149c1f296feae77039c21a92f2ae7334046828b9f2e6f5c5c675573585ca0bbc62b573380da08ea760cec104963b52987d30f01055bf603496fca0d73b4c124906aae632f1cb97cd8109c635ea096c52b02595cb6875829320fd5cae874866521d55ca684182911ec95c9e1788aeaae4b0aac1498f52ae473acc76c54ed80ae591a6cdc6b902ae13848294d3982e605c469c4bd39b362f7c26e8bd29b37138c2708d9298b71e5c36e8b158d6e53b42aa4879840205520d0c6b71b35055636e95e6825b2cd46c08d31178e29745308d571b060df40b886dd00e6138404dc5271ac501ce35b878f01ba15040ff86fd120223e43fb887903c654644068191032a1014096809b0e4e05440aa807303421eca578cc5b15e20b8458a4c5b85c60bb462d57218cba5c72b8fc06b09820ee2b8ecb3505c6340aa66d4cf29995c6e69897178402138c36e81710f2e5c5ab8ccb3505da31cab8bc555117259ee3f9883f11fa5a6c0c8831d0df9411e332920ca08b411c8224d95acf6365291cd2390cca48eab8ac5310a01411e335866920a94116823866520895c4e3c786b70df95c46a458348ae1f138c66f570d8dba05c4478570ba1d2092c83557099db2040c87057079ebe03ec76857058f2e08042718554ac03004cb0057039726135c5c74cd589c6136c66a5701972e338426c8cd6adff1b442d756fbadf60ba41798af6adb72e141748b7090cb15c42b796da903f207c4329284adfb0ce411e56fb95ca0bac62056f7adf619a4b7b56fba1de19ac86f56f9807224529e0c4db27811036206806d076d5bde33290dcadeb197467156f3988e0bcc57e56f1887e1402b77c7af07595bb601a8ecaadd72adc1798b7099c7338c57e56e982a25b9e9c98554adcb055c0c85489a9122c2ab71c19103aa06d2b70cccf0a62339ab6fc1511729583eb0796dd83e60482b6dd2ff024e039c32f525fa4be01f2b6cc0592c8d5aee2ab8444a79f1cac98d4ce385d6324a336cfc101f63cda0adc02501ad02fe0fc93ce8147028c336877d017e169485b82a902b649cc602837719ce1b2c667816502b23f920adc0bf0b4a42dc154877d0cd243740ad96bb068e4cac93983ed1ec6338c36581651fca06cc5ad96d782ae3002671cce91732338c46284e321d15b4e3ea95cead7702fc0ad85a50cd2437485b82a90efa5aec365942324e60fb40b28f631fca06cc5f496d185e62b4ab07c5710ade4a3c090854901ca197a0adc5a50cd2437485b82a90b5a43143be87412c1e0d1c99592730da223141f68491095643a47b190e51fca06cc0ad8c0709c6300ab66c7192d931274280560f8b4a42dc3a0866921ba0aa43be838124e6079410483ed1ec6) (ReplayFast.packedGroup 6 0x2afab1ec3410dfa1b7455d552d812e501c2ae952d2c270d1c59b552d8bce54b41a08b332c1f5c5c58d455d812e501c2f3955f0ab94eae0a893aa8abb025ca0385e72a5a15741718653068e57fe1a09738ab53138cac9c7970aa9157604b94070bce1574aafc4210c5e1a22a96c62f087a1a222aecb890aba501aa8bd3930a9d157604b85e70c5e1a2421e8cbd068e0d042ae54f583fe1e5ca6b941f81f6507aa6bc15109c61e5c48296e6a80f025c329940729ae0bb41708b10a9af501c04b94d715d5538e0c2833ea9af194ca37c2e318ad4f9662393e515f9501e6238afd012e194c9f2c2e719254f8e1278fe4a7570ddc66353a9960e0b9c64c5379956e0b9c5c2535198a62c2c1738c9ca5b72b4c1738bf8a59f2c341738c9ea41b1e5c35b921e812f025c9068bc6a47f5b6c17782e516e548363ff920d05e2025c55f522b82f212da900c3732401487ea8e837729e9483604b8b88a4031adc9f151fd82a2055c618514d82a25b5a8a5d3e529ad4526038825ea28f4de42a94aff88522bfa890d74519c9446e88d8cde95ff108c57f50d1840207fc57750a1a9120bbcba1501387c61062645c7971915278612a824f13c1328e651971719993ca6b3f89e19e5227848784f37a02643847ef831d21413ace02c95352c7a01f25a9ceb32e45025e995809690cb1d2c3b486fc82eb322c1768b52812f21943ff90d1197e5c8404b85a3088a545479b82a1051e0a9c83e81751ebd3cde04b85a321620a8cb598f9f02eb3cdc0ba511b969a0b8c68e50d18ffe219404b85a31936024432e84452a2a3cd46394fcf83f23f3a432c8650ffe4046b798fdd85de5bea7e7c15103213ed6031841893c30c7419290a490cb1ffc43283471f9127763cc8f9890cb1ffc4328071012e1df432087951f9e08341a08ce30cba3ed426786391fba0bc44ee975513c13f763be8b1b16721b7435b86fd12021fdc0c9815124e62b6a7e7c0710682338c32e95151f9e0bc465e94d719413f3e58d94d71665338e6718fcd85ca0bc45884fc38e4e584a789c7f7120257fa432d32b10c93b5676a831b1e25219643280970b46097c110834706823f0c7e4d46f166d3f0e7e182e505e22c445998b1b0cba545cb8b4fc38f2a2bf465e8ca108523bd2432c0970412583c1f78864986705446194fbfa4f204227decd8109c2358a7ddc2050a913ee617e93469f6b0fac38d4fafa59e06527d4c17f08d13e660b893e6920b07544824f359e6a09541288ed09f2f07b419f4f9582e25a6a7bdc1fd06da4eaa79ad0dd049e3cd27b6c7971de93d2e36d84b891f7232447d4ef584023bd2799c7990aa93ca6b3f8fe49e4740447ee4ef58662138ca034ef3830608fa774c0591d73497cacb4cd189be138c6684ea9a6a2064204bc7ff012d3a9e280845309fd21ee25884fe8e8b16dc1d7466d835e06ac234456b997a0d1c1a08b890abb3304b8b8ca0832f00dc966805925b505d62b8856f04be0b4c14283412abd04b627187970147065495286fc812f028c0cb812d29c632fca71809704ba5bd48a9858f0482025c2d38e9d24b6205441a881710b220440ba96f50cd2169c2d2877d048215c42b7865f05860bd42ae80fb1e463ce41cf92b108f63ae479992732625157616185a70b4a3f0c7518fa92d263ef42d38fa90b4a3f0c444881b048215cc2b7834104b23db402b82290ace16dc7da93410766007c25884bb061a3eec7ca84752a5905d604b825d02ea5bd48a941758b1e025c2d285a71d3a090492d881710b205d43a2856a82eb3aa47e88fb12d263f240ba8fc12dea5aea0bac10315f9025e12085710b1e05d495a866d0cca157401e95a51022205c94c881b10ba1f5443d8ea707f6197420595c7050a025c8a5487b8cca19a495a857110f61974142914d012f025cb5582eb017121ee2b8856f0cbe53f4161921f2d56453416995e1223d15763328669256a09042b985710b1e3efc8a983fb0cba102c1428fb91ef602742ae85ad00963f3c045801f06820c3418d8f968abb17ecac9855c8cdb19b47e68afd19c6040432e9153247d19b6336962f1022206c335817504822bf467182eb0cba21ec025808b00aa0184b4091211d4f0d1cb7f487b8ade53f4120858f2a7e095c8fe90d1223519b612085730b1e54fc1a08fb10b5a21ea0bac2410b1e097c1a381750cd219947538811102a4a6441a866d19c60b0c16982f52d5603ec779466d9f7e5cfc671417582ea5bd4baa41758cda16b42c782411dea496c408825f04420d042b9887b0c822bf46508ce305d603ec32e8ee902ea32da43dcfd106360c947cc85451e951d160808afc8cdb5bd42c782411dea496c40b885904be15c42b7865f05a60e6c3a2456b8cda2bf22aed25b2b4a01147d7426dab522042134d6a102ef007c0454175a53200f492d88170faa0df42a0820f0aba025c134954d275209b40cd81fb01ba15ac43d817502ee1eb2753d25b2b4a00dc7534ef5806e00f47544745a2923ec479480fb275104b60cb80a31e6e1d1477a971d0cba19041a08347229e36046988bc72e2e04b46bd4ef59e6e1d1465f4ee99dea0b4c7744f378efa4ad493994aa8e8b0fb43a249e193c232dc57e8ca119860df436e817100e51d1679b82a519c63cdc3328669054a09042c7920d2a7e169c16182410ae615c42c78f23006e496c40892992402)) (q (ReplayFast.packedGroup 6 0x4d6c56c8add2d361ae40ab883d10720c9a47dc8fb0df924fe0eb82f1012e24fc49e8b45186d51d60eb82ef06825bea9adcb2705fe2b6262ec72726b52c9e0fc81710dba05445c88191164e1fbc17f8c5c968b1e540eb82f10efa1e1458e8adf03f20544a3a84cf09c22d145a08455099258260f38380a8eb05c436e8b9119562d0435b853116a14f962118bbc9f931ffc7e453a9a73a25327e4c6531f922f1c7e48fdd83ae0bc455f4fc99fba194c7e48d8097172e2c2664fc98efa4c7c7e48fdd8ffe3f729c9c69f0d861404ba24fdd8cba194c7ee93930682152ca8a971aa727194c7ee971903ad3f7632e86530a9654540eb82f11fba0d04b074fdd9fba075a9bdc29320e94d46b8b8c1aa5b71e0c3be83f70ec14b3e9c981d502a64dea850c54b099e135c5e98b5b17ad329e0b886dd2cf505d685081748ad7137c5c441d783ae0d1c2b581a5194d44964f189df0b193b963c996088ad715ac9f24ee39dc6093c8334ebb8b7617ba754c021076d338e1278ee499a70fdc3444cd1833a1f92658c57b0b02197a488c19d0e4e06e44889338995705c436e952c83af4cac0eb49ef87260e3ca7089ee994f338c65f4ca591721542651c7932ee5301e0f98126980b05cc7544c039fd2090c7f841d78efa4c7c0eb4bff83e604925fdc50109912e2eb8584ca83af15ac0eb935116161df41a09273172e32a40b88ce119c633943288cc9084a14ec10196bb180e2e3c65a877d070207940f38b8a971f0da407c4b8b972e3384b5d8ca902e21e0c3c2836125ce545c26784c919a9075e0eb8cbc96b7115426441d7971e14cc0eb492789c65b6a0ebcb8f124e075a283c1e50701075e3cb853b19c615ac04b8b95156e2e144a8895316b65dfc328820301b64db41a08b8b084a141c22a947506fe19043c2887527b6075c1d287e502da1332493cce30ad6249c60292db15a619441a08bff18022fea493c4e30f2e054449383410402154445c88b70fe64c040c9819103aa05c40db80fb15f1249e2b58c9b0692193c32681510402025c3c1941103ca509c2a88369117222dc3f99301032606440ea81b701f62bec182892698031094b8b4b8f8efa49cc5c78b9397262e5c6688ce097274494ba18ccc971f4b3c1a08ce3171e33945858b9719c2301c6548651040605440b88cc9084a545a5c7d2cf068215ac3c18b8f160e32645c98c03194a07fc06d837f02a25d640b8876703221fbc41d87e52d3606640cd82fd06c232c25c7c1650f2e2e3c5ad8c0117f60804bb64b8f8f2e2e3c5c68b872cba4da25c7d77b0f2e338c0a88cab194e2e3cbbe825d0a022bf40818eba971f328ca7a8b8e994f333c9d48ca6995732ac66993a982e24e4a967c56b2efe4d449d4974319364b6c04b977b259e59a4bbe864f0be15dfe9bc8b70aefb10843198688acd305440fe87972b52508445c966911fa53d435c86ff04aa2b92bbdc78f03fa5d9abbcc3b729c120760cd83691039582610084df02ae5822bbbd3910aa15dd621a8124aee70544a134f1389c608040b887952e2e05443358f130321338e3be931f19c55dc60268160aedf180431f5759999a300c65291252eb15db60b886dd17215dae304963eaed34dac37f576786ee5d9aa13c1f90aa222e445b87f32602509c0c857678d6e5b5eb6b8550a747241c3a647778a7e4e8c39388ad0eed51aea818371033651aabb2c52d02c95d8e2dd85eaa6ef08040a8939326d207549bb56778cb259da671c56b19c55d8628092acaebf1e3c35a86fc8ad715ac3298cbeaebb4144332904eaeb733045c484e119715d660b886dd03f22e422b5d32b0ad55d5e2938cb89723055c35c952c83af1e0c32081d7033206742028b910776117428a575389e25d4abaac22d04bd5d4e22a9745899213140c183b6a9270e4c1c784c49977086c1c986ab0b192e3e585971715f1227626c8cba8a0f14ec3c1864117162e1c55b8b8f06fa05e436e820301ba135c2aa9493117222d41dd889d101a1f9425b85070332111c28a8b908ad719742b58703997a108c65b456b8ad61c0aba1d12519a22e32b9fc95112a61632b96c9fb13fa16324fac9f313ea16324f0c9e116a55c96023808e860b0c141b05723864643b2b90c31d21454e4e26f820102a64e4c9b4570b88aa1402b7fc24f21d11d8e3b1970aa29b45345c6815916b51c0e3ff8702adeb0604265476384a21d8a892c4e109ba2e4a3b1c24322491c0e32996f48dff1c0c3b186feadeb404465f4927924e24942c65489a9123392b79c6b50e995b6e35b87972db5597645c86b92cb9317641d969a95e72bcc17682e1162d2bce62e82e315e5320635c86b719014ea69d48c4eadb75b5c2a652dba5b62fa2b6bc8b9116e23f446486fd0ed24ce2967d2cf18a93ea62658fa909895b0e0548284ad770544603971717f52fc60ab8bf0ad575c5c69a5151a2a25cb26cdccfd1b363412693cd211a4e5c5c6795693840205c4a8b565d8dba5972b40c74d2cff24440dc5449a892543a432c6b710c9454614682a522a13b9e12882431dcd501e3c993e6881b1034a7e825e8abb122c2664097812e06942ae511fa80e447aaafc83511a9447e86e8243223d4e569e39394906720cc409540784a25b0a836c2550492093c836526ba4d65c922aec097280e179caaf855c91f723ec3a8552dab021bf22aec55d2a5a) (q (ReplayFast.packedGroup 6 0x2f228e6d1cd0cca473a91dc60905114486a458d2ca0fb1694bb150118b4e5d8a7fac5c307653f260f396dc9f872e7412f4f7b963235fa6ccd0db247648246cac59b2a7d34b6a6d93349a1b05cc0b88d2c980f524cb7a4bd983ce301a5c5c15128d52d5e5e48b5717952cfe5ec94cd1b292ca63508b288f13140427f878517162cfc266848b0b5e4db232fc65f0f12343267fc4d719fd34460688128857b0af41b082889a1b171412f4cc783fa331a685c5a32ec51e263c187890efa5a74bb185710cbd1ab62cc964688b71e0c3c285870d5a116c0174b9d8f061e243be8b9c9a131e0c24e936099a34044b8c4bff80ce0eda5f0c60905092e8e05581f4973b4d3411f4b57aef62d825a5c1e5288d06863ff81a09687359435d8d84967f53bc27f4b29997612ba590d4cf1af92bceb5990b1051e41f24abc1530f26137ca13495583ce2ffa48fc72906de521a193c51d1a3106860eb8097064e068417182e5159a247448f8acb26da25544ab852b1591255e9ce8ab306e618cc5718abd0336582c2988ac292ab068419381d705c60b945658651158215041708ab5159a0dfc3208acf0f1e504c559895515920d0455d86dd0a4e10f45618543099e1464baf8fc3158d255619381d703420b8c566878f05ca2b2c3288ac10a82025c48e891f26da0b8455a837f0c821e140fe834115765dec36e8155099e135c5618ac50a3a11542648ac702da0674393956488b34fd4685884b0556200c7bd41a183420c9c5d5845926562e9a22cc09712aa255c0eb8ab905e22ea49b68459273a2d741b9863315c62e740cd960b0a622e8a571c7830efa1d84a0886a103ca4d1a22ccbad08b2504c5ae4459840619445d0842501ba25544ab936d0f0619041bc80b52a3a331c45a88b710ea4c0420296672cc20eec5d281990a2a11640ac8ba2864f06840eb8d9916522bcc89086511a120dfc1718b3f01be0c9c590852d15c52c861a08b2102e215040fc8151087a150c267851903222d2c66887ee864f068459481d71a120b8c6cc9121064e504c5714327864e068459481d71a120b8c5ab8b4f0f263664890837917c22d0c26f937697c3075c1718b4f0ca252d45f04d0b86f24fd4938950e97c3075c1bc82e3169e2f8428e8b4b27560aaca6f4d0983423664594912103ae2bcc58b932b034219446858d1f084a57fa62fc5932c8d0c9e6cc81a1064e44842958be118be347c58b86511a1610940eb8af3273a305c0a8834119e205c45fa85311a21317e19381d705c62cda5fac4df2a2d0c9e295832696772c6c58c8ada96534cac1934b1982a207e43c786b719552b6622a936c864f2fd4a118d090ca219345fa81d716320b8c0d083271676150406f81d705c60b84577939d15be0dcc0a8837f0f061df41c0834103ca2c7456c8fc91652098c17f8ff5291a44ea56ccb1d02e207e41b19347050a02b417e92e70a2a3e545a48843033a078a193c1a116322fd46848c5f09c61e5c327864d273a075c17187830f121df43c28381069207949e78d0d15ae2b641b38531064d4f3e271879704020d8c9a38285003a009411f830d0d421d84957825f0aa201c445c87f3194e064c0a88ad698bf075c17182e109c61e5c9ce834118be2b42684cbf503ae2c641718d990342508c684511b8a764f3c9b44fdd84021e5c2718c589a13446c2718797273a2b8462f81d697eb342458c8bf5034a075c1718b329a132fd40eb8b1905c2366464383411a7653fc6cc8dab0d6e1e3c61d81f902a25cbc6554bf59fba2c646cc8bf5034a34229adc6b70f2e5b5a684c1d709c61e5c10082e305c21df49398ad10682329662c8ad697eb075c3be927309c61e5c10082e117ea0d0460d8c59994e32925f5c19d122d2c6658c8d990342025c5f58d1d1422284c32686510c9e1634684854118b233bc0b8935b273a304c0a881d706e61e0c3be80b5171e33dc1c081e5268e0d8c1838285014a00540b08f4898b306845f58b1903ae31649add42316252fae58c939d034208043cb84e31fba2fac60486dd02e22e442988c0e97d72c640d08fdd03ae508c9ce8bea9fbb075c686c4e30f2e317e1b9977296331df498f8b189803138c6514b199b3206843be8c5f163234346009273182530063be8c0124e62b52600c6510efa49cc6004c0d82e21b7410086b72e2e040c0964c01981230046064d0da4e6305258ccc5f1fba34042718d0d2ef62c62686c6511f9a34342128d2698bf317c3be927303ae2fae1a08bea98bf075c62f8b1318b30bb41a08c5898bf07e427181d706821e5cbb38c5f05da2c627eecd1d1a4a3f36271977a97d72b541768bea9f9318241414d9983421df498f8fcd03ad30f645b81d5260206da619c1730db62c9a5a2c6db02e6560438041a18efa4c7c0d0483982b22d820d0c653107206845e348399fba06867e48653034220e46d4852d0ca63f240d088391b5214ac3298c3d02a2025c7e48da903ae5dbc2938dad1b321aec5a24839a9fe4d6c293935b1072068461981650a56194c04b976f2ec610fc822535b9f9206846be483983ae0bc459b81a1a9fe4d6c293935b1072194c29581a0a6b73f2432988391af524fe3c7893e8343025cbb781d723fa06845a2c1650da23fa4152905890731ffc41c4b2789c22e4249fc1f909c2054c35a8caa907353fc7e49475265624fa193c171164e) (ReplayFast.packedGroup 6 0x1e541758c13017e33ba3c4c77d070207dc9958f1b169a2c743ca86dd02e22c9c2988b40817f05c40a88cab03221fbc41d8f95062e02fa0dec7ff081a06f49958f1a837b06f499581a101a603140ff87ff081a197c3c28789099e1ff41758a9d153e30ec6d58bd31b3e05441bb8181122252a46d247fd89c2133c5088ae31426304c6908d0f030205441bb94a9122234623c4c40d0ffe197c3c48c3b1b562c641a08d3a8f130bac1a096d6837b1ffc206865f265602bc78d8b4d15be2d440a883770379197e32f932b1b51197e9958b4e881b2b640d08ae12dd206845708ad92dba2b843fe854b15b22f8c1a0840d04061df40d0927315c219443fe87970a962b6405787850aaa22ec93c8bdd00e2097c10b8b9d24ba4f3c03686370f12132c32f9334881b06845708ad92dd20d0457081a10ffa152c56c80af0ffe2b342068b1e959b1df49398201159a2b5a5f1c4e3081b133c328864f03421e1406280d327ae34b44b0840d180d2f76101810917ba037406d8ba097bb138c3cb8555299222ec0ed8fbe96ab10a45e34ae195c20d045f182030efa49cc3fe879716aa040c2148bd118361b740b88c0d164e30fc2988c3097a3138c101879702a25ddc0c94b5589c6080c3cb971716460bac60d94f52ece34dc2988d3e96475c5c27182030f2e152c60494f52ece33b42988d2695c31ffc3fe8ae1157d2c7e3be9273156607f41a08abb0dba0df43cb86412ece155456788b911fa0e04b1e81e50d5e1ae491c8ac3056a147c99e8ac722362af2570c3410efa49cc3cb84e304022f445918b5515c22c7c96d81510d5e32aa591c20109c61df493987970cd62c8c96d86af2a192c8e10084e30f2e329410084e30f2e5d9c7898b2297a308041a0877d24e602bcb8b8ad7a9ae2b5a5ddc8c90e912db610094d6959b1e5c8a58ef48ffb2b6405787ff0342545c5668bab0ca25ba45e887fd2dba2f9a3fec77d24e62db43c1879306ee1ff4a8e8bbb116a22dc43a93010702505cb33834103ca0eec9f88bdcaa2f068406a8d392dc6068456c8d392a2e5ba621093d6aa2f02bc61582012756361269cd6bb1a7130f6100854f187a545ab71cad903425b7631a8b3aadb704ecbb8539389c62afa96cc13b01aa5dc2684c14708d12e462d0953e8e8b016c3a24b57808e022a56cc7ff15b22d5c2f3834117224cac3be81a124e6194426785011a124b649c98c191a6a5dec69753938efa49cc99a93932e2e30342128d5aa7273dec61352d99a661df493986511ab230ac5e48d851afa07ec0a881710f261094b734b91a6561df49398679099e16ec27f86510f0a24c455f892f26da2e449c9923896af068406a932b16ad342e0fc81512dc52d5e685907d15b2133c3ff92d9068248e4b5d8b571e365606ac082eb2daf304c6778b191a412d5e5ab96d7085230a4b6cd77b1b055b5eb9c82eb2e3536a668f82eb1b515aee6c082eb1a094b6626787ff068248e491dcb911b3548e63c1877d0ec12b660d080d515b134e63ff8b3695b32b6468bc3ed0a852b6656c86791a152b662dd87851a2e34e491c85e70ca234b4ba2949315b22f1291ccd1717c71ffc6cd4ad9a99a258456c4acd97c62eac1758acca0274b6403f4d399a2e09743ff81a1051609046cd85e70cfa34e40d080d3250614c499a4f1b974e2f7c1758ac888d7147423584ae9b372afc5e382eb173d34e669c8abe9643533459084e11ac1345e68b81a10efa03141a083810f0a07940f384c905724b9ca234d9985720e0405281e5288d345e12e865e9a27136468b4ae389c6136c689465f8cbe2b8c31b81a095c7068457182c09b2b3c6c07d8fa095c7197c5718b3b87da1a22571c1a10cbe179c33e86511fea34b427f87ff04820a2c3c182c105720864052923b282207940f381e904b20d041b0806f15c634e41c6804f1b2a4db2571c93116764db45718b389b2b0c1c0174d399b2a040c6cc4b9196762ce232fcb910c0234e4b6b877d04be197ca2e838103d20f7c20c416b8cd605aa5c8cd3917225b5c69684ff0ffe48e469684ff166a36046b68d7b185207fc752879702e65ba269ccb9103422fae68582c097235b5c5c886011a16197c12f945d17d60d045ce4beb80ca404a5c8d6d71a5a13fc3ff8d39202248e459a8d031b0235b46bd8c2903fe0dfc06d86db02e61e5c5f58d752ef62e446c1851f1ac534e6b6b8d2d09fe1ffc3be8d9b24720e041a081f71a722cd46818d811ada35ec614837f01b61e5c619977b17d6358c6c1851f1ae9366e69684ff0ffe06843c1877d2ec641f42b98761057202941c0834103ca511c2a292e7095e366cb5d8b3b05d636046148b191a612d565708b5516322c7ab6bc3ed28a6068259dcb3b166d5aee59c82eb1b0534665a48da505d63462b59c49f039559ee06f82cea7cb4f945e256698c7a2f925c5c2ff171559760739774abff05446145581987636ac58c8d3aa9df06b4ba344398416039c21c8124a9b7138c52c54cf840204b2a5ad1b7063647aa6cfc4e309b6367a8f3d1e90cca479a853d0f31fce0c7485354758d420c32a35c0e70831511e3c1836124754fd62d99568a39b5cacbae831923994b7601b92dc9e7b1664b6c4d959da63cf46ca8f26a79f01a45ce524588ae132291cd2390cd619a49225377ae4e43a299acb57178949c627084db1ab9473e5df8bc109a6))))) (q (q (q (ReplayFast.packedGroup 6 0xeda938c76324e15e5e66186b719815e5637784caa13b3f6c18e909caf07194c94f978305b55e4e2bc85710be15e4621e8542af1f1a94185578d97de01e45b0578baf162a1c35c8ab0af171aec35b8a84af130b6c16e80ed04795e1e00e80e9047a4a7a353c07916a51a8e35386a30f155e16375878b0d4e1332bc1c0e9050d0536b1c977d085501ee0a6807aaf034d042df8bff00da4a7abbfc5c104795df64408854aeeb1a7434d878aaee7095c048576d84b24dc2bb1c1fb06f202d40dd575d8e4e1d22bacc7a125ad520e3c986bb0e52520c2a6537f81be4dfaba3c6e50dc61632ba1c6db09b61c02b9cc6e709e21c8a954d5cf2552571ab99c4370ca21e9c3464f4b82e6136c7a546f98f325cca33ac79508525ccc45c88bb11fa232c37c876f0ce95cce10184290aa959b635f966c81071b9c2654081810600040405727809e550ab8dc5c70f1532363d59272990332046464b4396861ae4b8cc6b71acd5c2ea2e82df0cba3fd2b81d511005e484403082de991b31fc35d8c8cae030064010808cadf715ec36956f58b4a17ac2bd9540ab5716a4ad5863ea99b15ec2f5524d8b7e17aa91dd4cd249a48ea754c57f1d51277e4ef89e3005d5bae2bd8bfeadd315bc2bc863eadc70ee40338820adbb07ec1bc80b51ee55b5e301863ead531e0c3bc8686acff494c8b556698f061de4345472d8bca178439656638bc6179c396563d8f461c6aaeec5e92b5b1e8434655a98b7e17baad2c5a30af2180c98b85ecab1b093ca8b4eb980b219942c882551d7156062dd958ca26b3e3414b9134aacf00d4b54526b8b325ac219ec13f067949a69359268a647168499155458392440a69fc6131a7d2d6e3758b5aa7b7192c9ed44618dd61182a8bc59b2b4954362e59732968f2d1c68c4d379a6e3cca484c5c512113efe33c8fbeaa07133427f4cd5ae023354b8154f58f2e15429f2d2b7072d49b600b801f011d349e14f8d26a4d349a49f2926d052e3e3aa6bc5bb0b4e17baa66d23b08f611f4805549987e60b02927ca8f15321124541429fa49e0a7c7ac82991eed0a7e158829ea87b447ca1e53d5803200840474a5f8846297a8f8c0632d1d34565d484d91a29413647b903108fa11bc826510fa3e2443c12390b4a4e3424c8d58247220146a603092dea2974f546284fe19fc249c47f44fe188ea12047f04c3ba29630ec8d4543da11e467c12390fca743171411c4edb8f324e843394ec19d823b6a9f8c4d519051c0e3818cbe9efb0ab47be53e5a4d20a649364bf583fa054c5fa429f853e0acc83a53e19e12094c84b53d5aa8a31229d2d3e5178d41b604e95669d2b0a5474a4ee784320ae2760d06d1dce3b02873c46f21cd4e4e2ce90f0a6a34f84b1c53358b2a492a991c5990b2643ba987c5950b36168490c52df8b8a08ea95cd2df0b3e16848c1527188ee439a92ed133053246b2926d1af0902401291dd18322fa11fc7fd5103809a56b276dd1031e0e3b6c7625103a2064c8c82e510384a6091488151cf90a221741e1514ba35211e4240917a9db7094c1238edaa223444478e8ec9048e3b7a888d111216e09348305111848a094c888514990d20f0289bd0c11fb611e486450418892054c820511b9ac6353c2118d60a1433c148809003848a424a7dfc5bb0b4617ba7dccbd91696049c2a48bfe9e373c14849825323553bd66b584d5178936a663a8c7109ae31b26d2cc7518e2138c5bb4d9f85a62f826b7c8bf00724c3a684c6ab1a1135360208eb69a7f166498a4d3ba11e0ac47c44d399a72493489b8295212d34e689691730532421a69bc7992be51576280855d09fd349e7d29145052e42e268cd1cf24e2359426a8d6e9a1f1e142e197451fe933b60ce966298bf016462f4b21a99a2c845e24ca5a2fa2e448494c3f899634b261dd2b9200523be477867098631e649d2412387ee048a60dc3c70831303624f850097d7309c2718b6097cf32f42718b8897c703441fc4bdd8a02115c27f4bd3828e12ba0dac19903691d3eb3f874e97a30344b754ad7899e2b5a5a8c5a92ca92c563cb8b14969f1adc5a6c79709ae4f54b2f4b23ad3607541a94b1f8d6a1374a424b1d8c6a0b020f1c2ff03c6212ca8142cf84320ada039c4db0db605cc03940bf83420b3c05f943c8457016c11542cf8efa49cc1674adf82065262167c341059d21060a8817105fe066c5c78f950eda577441e42cfa65602fc3ff81a1058234e456f82cf1e362104570c2eb1a012106b97863d2b010b3e56f81a1017e0b0415b821910821df41c081f703ce34e43c28797059e10a4212863d0c762b844bc8b6b179e2f94b3b90a12ecd2b86214810317a230fc6068c1a859f1df41c081f7034202fc15b82610582184c1678ae116d64834b344ae18c260bac5ae920d0c7a2eb2167c7970c82138cad488b5260e2c8c17580db26a20b3c0a882212292508256fc7ff1666068405f82c11a721ffc31e939324752b66b5d8b369083068405f8bea905f20bc4204ad7980e34b205fc1a1017e2b641f693d6959b0ddc4884a1189b653623c4c66b0cd2492a05fc1a101aa02fa32fcb5704bd10369248557248106f618f9048817f103405787ff0efa197c0de932b07020d0478d81f703ca1e2405f84e10a622f4c3fec2eb1a1d02fe3fe8c3b1a7605440b880bf03221d9c3f78b8f107635347dc8f948ffb) (ReplayFast.packedGroup 6 0x150429d809f03c310ac3318e7f1bf23a149a48e5a813f15cc2c785410a7a21f443f885d10a60e6c00183bf013e39ec1f08e632692394209ac0950b9e16bc09a814d0cd60fdc6e741358b1e01141cd97a910a2040442e80a707be38a2053c5410a7a5f0a04ac5b10ae6087c44385a32b72214442e80951b8a36c46fd80451d1236ec6df850d264e0c946d7409590a621fc428885d0a8214ec73e8dfb085a10ac07e8103012a37341f08e02812b03cc428885d1bf6163c01c93650ae6025403a953f05160a6419280a71bb6388c6e540a7814e027e1f08df0812b0c9429f88510f5e15041d4820f01e621746fd858f00724d9442b88a5118e216c3e383850ae607640ef81e1012a027c03f8241048a09ac2b386972efa37543e487ad026a1854145927f014f1acc05380a51c3d09ae18d882d03c21dcc16688490a7e1ebc2a083a90642083c42e8dfb0b1e4d9494c83850eda07640ef83530b72185409a80110f9217f413546158ee61dc448088070c2916e610787730ee207640ef81e10532185c3e487f90f5a04d4403409f905a14fc3d785410752083c42e8dfb00724d9440d83850ee61dc40ec81d303be078429d80792a7e0a6430b831b0f920b2c3d681350f961f3442187ef065e0644113847b09ca16e435887f8812b14fc3d785410752083c079885d1bf6163c01c936510360e143b9877103b2074c0ef81e10a761fcc41f809500f254fc14c8617063606443f1832f08f6139400886b10f76027c3fc882b100e0b2c113409591fa14fc3d785410752083c42e8dfb0b1e00e49b287c7070a15cc3b9877103b2077c03f8241048a202c30a828b0c2e1fe434b87e3002202546ea86b324ff376c711d7b51bad37566f78deb2616379a359c1c928c91856107885d1bf6163c9b283850ae6388c35987f90c2a49fc2368e7b2a92376c9a48dd4a4ff1dc43b3853f0a7649fa359c5690d655df61078851070a17f414c87f90d671acc48a55b98b1e22fc6e28db1008a4c7273ed7a72f52040c71748879b86163c01c93651cfa15cc29f853b2efa4c9c6fb8481073a56e442b8489114a221c741577d8a8214f42868e67117e214442e8dfb077e3a2c04c83f71bbd087e10f85b0ab7314f46af421f843e15cc2c785410a7e56e402a80632efa0e5c42887af10ba22241d48dfb2f72395472897b52f554c9e2499326aefb56e40318055043e15cc2a0853f090211d4bbe88510f5e2174bd583a91bf639ec70097a31ca95df6b1c931d1bca381c01f95451b9956e6bbe94952f5539ee236847b1cf656e473257b5892656e2bd5c21f0a8214ecbd58de52562214c43f842b0cd237f2bd5c21f029a19a4711c3251bd1087ebbe858f2f4e01149b2963910a2216c42e88190f5e5eac2d18e7f2f6a087c1928df8843f15dc2ba85410a7a012409e802f012a0efc73480a7015a3784711821f04820222bdac5410a7e015403183a91cb55eaebd3963910a21ebc2a0853f064a37dcbd5805500c60ea472c57ab8b1e01149b28e7d2c72214442e85770aea15cc2a0853d0092124c09e9327005e143404a83bf1ccd4d9623a9364af4f5ed4705577d81e65df402a80630a8214fc29d97a9085a21f43d783a91c015df607985730a8214fc29d977d08f6120423a97a72f5210b443e887f0f5e214c98e8001075238046f28e0726923822bd3c0f30b1e150429d97ab2f4e0e6abbec0f30b1e5df29b2c39d26ca5ee2be2cde107c239a2bdcc53d0a7e1a5422557ab808a5eacbdac5a31c195df62a0853b085a5df41cb57ab808600fc01885770aea14e46ef8df70232044c94a80c3005d5e960e493129d1314f429f84750d2a3a241cf57a3864a37bc247953c9d134d942254e378a7e14ec0c6847309ce5efc44488a08b635e9472785410a7a16c443e885d1c6e378c1ec97c31cd938de1fa8e8f1bf60f747364dfb8a8214f42fd83bc910f063427345b18b625ee474645b1af6a37ec71b8dc9006a150429d85b1048209647188e1d0206015c216888380fa1f1c44345b19c6e37242a0853b0b62218444097a3085916c6bd28e4f0b4e38dc6e497b51bf6150429f853b0b6219842158883114a3a24bb685f11c3a16fc9428e5e9d1314fc29d86f50e423a240c684ea8b6316c42f785bf1cbd38debd28e4f00965f1443e87af2f5638dc746825d011d38debe2887d0f5e5eac44288d72f4a393c02597b51bf6557472f83f11d1e198c2c88e370bb209040474e378b6a387412b930b1c6e0c64707555d8a8214fcaae57c58a8214ec21680f32f725a4474657b3af66378a2d8c5410a7e0e9c1d492850b62016470e85ef04b63722be1c099077d5f069b297bf8a7a14fc097844caf6b5e9472797b51d1a5ef62d397bb80a212a494157b78cc610aabdad7a51c9e5ed473697b710fa5ee62a0853b085619ac71857b78a8214f442e83bd077e17ec04c8e8f07ea378abdad7a507b2393abd9d62f1c615ec63d79534af5f150429d8d54af5b01641d457a98a8214ecbd457ab8a8214fc02a80630752397abd4d6392f4f5df421657a59c62383c2d085410a7658e40a6885310fe10b417882f32a7d05362a0853b02995e8e0818e30ab771684add57a18f32154abcfc6bf0d8a59dabcec6e90f15577632995dcaf3710ec072929f2f3301b4bcc52518bca17842c6509da4a208fa807d09d064a0c6c80757998b96)) (q (ReplayFast.packedGroup 6 0x40e26d1c59327253686237847b1f8d367601f80bbac4602ea6c8c5790ae217b2424c84923f5362e2bc85710bd5361e9b68686986b00ec0d980bc9837166cad1951697ab5b4c40b4b23804a00540b04a8b8e2a4eb246bc4b3250922b61fe889b89663542443c4b32a6921ae8a496389093489c23a922290172aec17f8abc8ee3092480147398b2a094c96694092b7d09b6136925a8d930bfc394878f0d6e1b249d147118f521a1a364c83b108a2c8a32ac1fd290916c637384c48a7322b444d44c38d921b042c644139d323aac18d8e9288234db4346409f8b7e0eca04ac0950a8214f46a98519013d06de2918d8a829b1c542804135a8da1d3204fd7af012b0254210814d0b52169434484c3078e14e40a684130842027c29d8d7b012a16a42d684c30d5e1db40ec81d30ece1d6c20881351afe14941fc8e850e92393461380af121e11f440181b6829b027c261814d012a1d6c28e86d48a73027c04a87110eb62312261c53d0a76104c6b944158b4a17aa209c7ab013d053604f87ab1056025434f809f0efa1de421083c702990efe61381511789053620b84131041027e1df814d013e14ec208c51d1ac10efe415814d8a4e027c29e85191abd027e04f852b0299027e04a846d013e1bd4368414d813e1bd423680950da214f429d853f029a148c6ce41df835e1cf41b0409f813e053429f853b17aa14fc04f853b029a02546d081df186a14f42928d9c83bf14fc29d86af0eda07640e9876703be10446d141df8a7e14ec5458a8d0a7a367429c87312f3e1c1c3c5409f8a32027c0a6c53d084205340f483bf03be20ac38d84f31aed077e1df853d0a7635cc0a681e908421c6c26786f5077e077a09ac0950b4a16b433181351c950efe1df83c70a46146429c80952eea11b420a8b210d9a14042d685a90b4a392409a8e84882b0efc29180950eda07640e987670a761b9c97485190d5e14942d843bf829a07cc04a86af0eda07640e987670a761e1420a84cb077e13cc5e285250a46309c6bf841186ee130a1dfc785029a07cc20a84cd09961464753414d877e10846c883bf0f06053432a87390976104446395cd012a1abc3b681d903a61d9c29d85230b6335fc5e28c270b62350a39cc421183519662bb85890d99195628c83be8b630dc4261d4672775077e29e81de877f0534267853d10920efc0efc1df178507862d286cc83bf14f46bb80950d5e1dc40e981df0ece07821e6c659076210721dfc46d029a212428041e1aa5a054c2968c24829b053429e853b1ae610842a1414d884236440f083c70299078604a842109861a7c3c294930caa19641e6858c829b02542d685a503c204d472183bf1c9504d609a8dfb1cce380c331814c826b2174428886b10fe04d4b1c8e0a83c302542d285a91cd2078474544c38f0a361c26484111b4d0f3629d851914b1025644385190a8214ec6aa88870e7202542d885390a761084405839311ae114c22e8a591ac259dc1e684c307621cd43c585231afe1ad43d28d7c879b59dc20b841d079a07ccbca858c9b2f194412e8eba91af14fc29d8d6a901714fc29d8d97110e16c446b880b0d76363a6d3c1ed03e659d428a4d97910e1ce42108d871b2e1e143c184112a1613226cbc421110e365c0f98d909b2f108439c8d87110e13243c084131b230f1c410441383de104c28a4d87898e13140f98785083935e62938d86910f20ac293882b0a5616c429e8d5f0a7a1aec6bc47398e7214f429d88871ae535a620b84190f0a07cc26648878e72221c29d85231afd235e29f853b0a46368a443c8870d7616c2463c1af27b1221e44388d7118e1ce429d8d9109e235a26c8c5231b2d35a646b87390a3a140246bc7391055231e39c85b10a7a14ec44388c71b2213c435b8da6918f147439c853b1ac1221e29f853b0e7235aa405c53f0a7614f428e8d9c8e73146404f85b109de13cc295853d0a32202a39ac7350e721632442c651104121f6073841c909314f429d84f31ae520b62ce9364905714f429d8d729017357c6bc86b51aed1f8e00c802b02c51f3600a96348f9716f4375858c877f198c1df47c9aad238923ddc04b28051dce02884972505000e2a0853d00051ac602494028d2f118c73241e19c5e07847064615809e4a0a2dcc1ed0991118e01f80a7085721a41cd43bf8a8214ec6fd842b10fe21aa04ac09508c60efa2c7c6e70e45118e2d385ab0b1e1084344866308c5163e2d585a7084238bc344866b08c714f429d8d7b0a3235d21dfc0950b62169c70583a1077e10b629e853b0a4a14b46b943bf864a05946fb42cd855e4a4a135c3e11c85025604a85b11bfe0c8471c421f8d764a220f0c5410a7a14ec335842b10fa221442e88d7077a1594acd41358a8214ecbdb409f8a7a14fc6b44095812a16c42b9858f026a027c01f81e126ca0e6c42887af10ba55740538e071c02380c704850d09761224231409f8b62163c04f84752f721ed442b8396813f04d46e683f7013d000e43087af10da21441df80030735027e2d88095026a37342b9858f0a8214fc29d821f2aba078404f84812562214c43f842b0cc639fc7428e5b0976122423185191b1d078629f853b08f61bdc1cb95f709c9027e2b9858f0a8214ec04f839710a621fc0f0421f8b1e150429e853b10c21ebc440886d10a210ac1cd866300060efcbe2409f8ae6) (q (ReplayFast.packedGroup 6 0xd041868507050e50bc9cf41eb8f3e0e0432981e903d65eac94f878b0676162a1a9c79f070207a45428635253e4e0c12c858b06860d4a542c79f0702079c9fc852b126207ecbd185870aea160c2be838f07265f2405785230a6250ec29d97b72d260374542897112f22efc4af96650e561e64321932106f65f0a542cc3d14fe2a0c51c979f150a06743cc837b122d30f60a984df187950ee0fd8a77148225d4540854101ba0dec0cd97c7279a50eabe4c63d05815f1e1c7839302e205ccbe2ca2929c22a32be1c96d116a133436c880cad270e3c1c98a3714ee29d44b48a712cca054c26f8a732d26538450e492b9256538449b570d955a293453d8a9b1562260451986430f2a0dec0cf854101ba1cac0ff970c86a715d42be87a90c6e0d4abdbc425085229e2bdac98b29c2265abd7c77907013a5674d8e951d255eae01485830f061ccc14382dcaf53190c6184b8f8a820bfc4d3802d003626040b0817102a22e3c7fb47e785fe1f9a283c79f0a0e4d1aa49c6e729255e9e2368500ad03056435d9680aa1f0dc4a8757a38cba0e3c1c880f1083d5df63288416950b138c26c977d150a1b9c53e579f871e0e4c0b88173143d5df626784d9292629f2930c0f124c15d9e92b9272943f287ca708a7cae1f0c848514d878ade15ec2f08d86aceb1ad4b2ec4e11955590e4129468a3f3409c85c832523f13f5e7eb832110453f5eb218fe9062e3f5ab21c315064642a29edc2090a911d76a34968f05bd1d5e3ae87570f1541a61ef8820a0b710d4bcc42aba0b65e6404880632e4a0aac21a92eea0b70aac03194692d1e0b7c0728090849742dc125906085570aac0484d0185d22c42234c6a308d110ee345868d0b7e4df2155c2ab2cd610ea67dc1a72b1110ee1559423051634042a58063011e012c0189725087657cc079950d074a0694160905b1ee2418c67d911f07aa419404c80b90fae216c1cc846d0a0241a267dd3db05d2108c67d53db8a9652fc3cb9731178e360c93882010a0214ccbb38c1ea0b7590c2a58da504120e043c68b770402155445a887518ae4f6c6344ef18a661402155d5f30342018cb92843b20b657cc15581a108761c44b3a42ababe6068403194cb2e4a10eca868f71055659743888ef0acbb57cc21d81a100c65c9482dc2092e1e416c2b7965cae1f08242bc965dacba53f282dd4232e1e18fa155c2a305220aac82d906eae730824092570f88824faa680d32b18e24cac68082e9034a35ea680d32b1a0159d6b3a8c72ada72fbcba68c62aceb5cd4623564398e658f62118c68a28f482491e84812085403e0fe914697a3039c5e8443babe617cc2df96c5201e17c421d87a924ed4f160fe93c4ac6b047cb11c7a50701416ea5c905b04964202a1cc06329a13dc67b8824328713dc67b882511ea157ce3d2931ea01f19448f84da7a01e369a105c20b2c79579630086030f15570e271817129b95066a0c8380a02b414c7f1831b2029522631d862d0b1950a616894292c4905d60ba9488ab7347f40ac8b6aab27143429b55778c0218149db474396121d0c66f556b8ae255daaa4d0c321c611dc7f1532382fe4392987c6e7248943169879323218e164486252198d7e1b142c6520b90261594ab55047a41619ac823520ba41619a490c550b88525d32a71c20b0249512eb878b94a053512ca51901b08f640a2a51c47d08fe477a8f3d25323cd51b61c0877906c5519e37386f3069151563cf95c2a24f449c828847b20b1449e23e848124913f166d08fc508ea3f2a891c285050218341b0511d872e16d4af2506fa23a092c128906ea23b43bc1219126a1cb1b9c2645069a4e2418c237847b20d2092c12190e52a6e43c2834d06904a2448ca9b9128a0d341c4a9b9068a2330b7c94f90e9812e5dba86bc60521d13f967f283152149418e86b90630496431286bc25104864462832d06504a2090c88e5065a1ae092c832543984963d8aa0cc1e905bd5036021839a800f164c00354038b2616d466d53dd8ca602fa9ecc2c1014a0ae205dc593020202ea9ddc77b0f0a1a32874d625050602a416f4fafa1b619ac8744f4b89b605cc7d78f4aa75b468c8ce847b22f14e8e07282dea7274b24b1c53658c0a0ad4b37530d89865ce2474c2032b2519be474866e919f233c1509648919f233c84b82ad1f1d4ac60eb8686a533311c57e807917114a4e37994e2a50b458c18c900aa4ff4cccb564da79b4e4322913c50d1a113f1e2488fc6a4471024bcc51bf8bca5d1a8a4c57b0ae617aa806c23d11ce019416e500388120eda7e3c69f0a1a11a2755c31b06420c94806482390460c6418f91be904740a418990188fcf05c43f38f948c4b0ddc35b8750853b0a74312882304dd3a9e0cd83710375065e12981969d33143424c45478a8e506241fc3ed05810d4e2f8938286a315ec2b985f0869f0bfc45c88b5107e21141a9835103aa0984195822105b507460cd834e8223016412485b700fa590ca51410b8216074408848958aa2121c44a88b68a17154ca1c850a9cfb08747624e7b863a4262733d6e9261938e69d088e70d1938be1ba92aa91df10a447793209c470dac3644ba3850202a45d148cd85e6088c06d8645119a4f740874e1f85d61914703c7990df210a4af94dd58f321be4214940c816f515405b4dbfa92613240fa813d2a09369e80791c30632) (ReplayFast.packedGroup 6 0x4a4bbd80cf13211ab61458073140e1dc44df893101a2069453182e917221ab24dfc7712656296c14589cb13762e44769896302060d041a38a1b2e2e299a356c771071e3b4c8668f6100b203ec35689bf21d5273e3c993b293970b9c4e2c073140d26fe1c790cd072243541f583f721b63d841fe80fd14a251ac49849b3871a161c0168a1b061a470418d831905fe485c8198a350956161c016857500361b54a5981688ee3424c782877113664574189916e9367161c0168341061926ae190916e8ee3008c2ba857d1376424c3b88253220246ac9b895c50e2e457418d91ae933f166445f4997a0d6090c671498f8b42496a4c1d2c90739257ea2b807e92af1adc8d7422b8b6e08aa3ded5e10f7a58e24a7c38d072640c490b8945a0a611dc92149279466538454946a9899e4132353c433071e0e44bbe4529886a51aa1c1c38f0722194421b841683c7034415b407383c601ca1a7c52712e90c464c789a71c46262a0f1c209062203943ff82df04ae078a19dcaad13f22a7c5548979133e0de4600431181ca1ffc16f8209003657c40f1d2e503730fb40934073837201cc0f18991065224c4bd18391072614b418893f9273a49cc3bc877d0f4a5734b8697a306762aa45508a491a964c841b5834e8677388c4af8a45146e2904213971686230c442c38329005a0c3419d89ab273a0d1c50089fd1c465d9c4ed433b8a6a15d429689310b0e160c31f85250a6614a436a82f1071a0e4c19d8383150e072461d4529955a273c54f8a9915060dd41a382030e4e2c7c554438385e20cec4e98347119e5e2c8ba433b85e2186c1ba92ab29422a02188c329048249cc3d2834885db3aac41141e3865224c4bd186532656078ca0989931336260c212894d2e2e268caee83eb0d51078e3d49273004615f4120823d0036161c016830d126225349a9834902c201e4760871716a504b60ff80792cb501ce0dc893100e604b40f1894c83d70cec11e41e38b0e15d40f1895312ba0d041a18981129e25f436783750d6e087485d41e3840e5e8c9fc83810f4a3234a09897504065edc0f581e3145907ae33082032f6e4c8445b88c903c628cc50c8a2f0e520dac99c41e38b0e15d42c1857d071e0e4ca70896d13022d3c4be412da75201ce03981e303d60d0c09641eba73a268a0f1c073126207fc1c78393025a53841a0939d132e260c0b984db00f206543f988b929ea4cac4cd412da73a262a039c9312f46161c2ba812d03c61bd436781eb0d6e01cc1a0898b13ae0dd4a09917505e228b2039c6f526a60d243c781ff071e0e4ca70807300f2260c4d589c706ea136c619935b138a14a44e540738d6e0e3c1c88dc71e623cb476c820f00e60dd47904073870627944f7840307fa01ca0f5c1ff2f460e3c1c8839314f6280451980dd29c20d04549935313a605cc26d8079043a0bb40ca8f4b1d9e1fd41fe93ae83c7078c1a08347145d078e096893126a6078c03c81eb1289078e0f189d103d70d0c4d741e383c60bb473e41e393ae0d0c4fe412da7f25e8c49881e306860d041c7839329c207fc0f5898f149a28ec4d98a49191a1adc0b986db00f204b452041eb8b0e15d401693f9061e5e8c49881e306861b3c1a0935303d62ac44a2836b1e423c3418d8ec883d7161c2ba802d27f20c3cbd1893103c60d0c367801b06824d4c1c7839329c207ac4d386a71526274c10381c90386059c26d80792d6659e20f5c36b0e521e3c35b9339121a23f40f58a11132d07ae85d948f0392208a0f1c98b14662864646927328260dac51487a52f6e249c51741b992625e8c2c3802d00360e3c1c981b103f607ac4f193f903c60c4418781610d4e255c50e8a190a8203741b5815106f6066c39481b90ff6200c3f2890f02da05cc99c8a21145e1b9c26649578b0e07ecbd18575071e0e4ca70834106864d4c367895700f225144df89b3138e136c2a080dd06f6066c0a88c0492af006c0d8802d02c2161c1878b528d4f161c2ba8a3306820d0c9a989d30d9e1a9a188c1e313c64fe449897a3005a161c19483110362255c53d8b8f1499255e0fd8a85146e150406e83771716067451e85190a3a29044ab8a38971705c41be93cd293d2a160fd8b8a83c724c4bd181e301ba25a20f1c9e327f224c40f1895d06824d4c4af819b13020dc439481fb0362161c016857500360c3c0b0834312fa1b3c3c786b716a604d407d92852131078ebd18a8527f2078c0cd895e950b15044b441e3a7f20df40fd898112be0dc40f185870aea160c2be838f072605b40bc896d099a1b9c364897c93c72a144f1500f82e630f626c93e6950b4cac49897a314b629440fd8a6f06f202d4212951d116e4c04753966706a5295e4b888c712bd0d4e1c88393146a231c52b41eb836224c4014801b0a560d4c06b81eb150a02d48079353187a2a7c4ba89cb05e201e474b4c3d926206c429580290036035c542900f26a607ac80783731879403e05a81eb2f46161c01680290b060d041868507050e49a429883eb28765edc5798f88950b24c429581eb2f46161c2ba85830afa27944fc89f5084e2a141a0834713ae5cb4b8b973e950b15f42c185750b0e27d44fc81fb13560bcc5424c3d816a4ed474d897900f2273a542d7b70b0e15d42c1857d13ca27e4b9f89ab01ba518c990458b82a2403a0f5c79f0b0e00b4014858303d6)))) (q (q (ReplayFast.packedGroup 6 0x67c48b8a710972230c3258770897322f444f884d0aa215349de81cf07fa12e248bc9632f4614a43538a0b126a2a0c37c86452635243e1c7839329c228dc533890d0f1e1ca42c385750052160c366837b07221ad44878a8d14722a544758449109a48bc91288c3080627ac53b86a7153d243e4868a670d6a0e3c1c994e106521e3c394890b1512067c487836f0e9a241c039884527d2271a487c02912c613dc05e490b946e2434533836b12161b6c35a878f0e522c7c3a68203120e24ec03995190a52283c3258a74921b160c53748f18b0629bc014890d12d624344ba8a670f1e1ca40cd837b005207e4bcf80731416243c53888f10a52036c49a48f192c60e3c1c88393122e2a0421885191ad2105c51b864111e1243e2a08a2e921b0dc453386b50f1e1ca43a6890f1006243447e819b12c6527c19d86fc92fb10c452845838a56160a4baca6700520e3c1c989748b07296c0148a530a6a2644533896303fa25f42c1498783fa4da44bec8b7260220724bcc449245525d636d86dd143d25c6321864b142919ce1c783930db61b7450942f188520bc4339494d87fa25324b6c0290a01254e8248475205d25361c6838f207611d4815491182a233b23a8c2012dcd160e3cb93688a434e44a7a451781161102014c531005229ba1c1c2031ba90d3e1c88393101a546439389d2805327141bf896300520a2c05e85870aea160c2be851712fa0cec3c7971311f214844ba84ef12da14fc1c1880d2a320d3a1c1c6450c9625e41c189688a43258c19d9713120222f447c878f06fe0e3c1c8853b2ef6253429089710e4e20342a686410c96108450345178a2e1d4448882010a661e3c4b18a352bd25c4a488c5170a66149c4cd47518a66268a28bc5870aea1b3c01489c50586145c8258a67003600b40d8816102a207e41a483290f1e1adc8059583180626ba28bc96306ee328c0a881f9051602f41a085170f1e1adc58c9583145213bc5104517a6562a821a7c72714390cee2c385750b0615f41c783930db61b744b694e112b900a64ed85870aea258c2c1857d0a6600a44a9972d130e5dec0fc815113ea244428b89f0805314cc4ed8963069e149c0148aa11946268a014c78f0a66276c4b186b70a4e00a43098751121a23f4b8987690caa28e2014c5330052006c2ba89db0b0601cc142926901ae00b40b085870d9e47e40d2833a869f14cc4b1897d129a5dec1a7433b8c36149c19d49db8052160c039828506ee0dd41b5898713b653143bc92729477080c9974a39871e0e4c36d86dd2f8928de29f853d151114a61c783910a5128761c8839314ad28361c78393143a5384539492b871e0e4c495419583b6036406892e300e20652493c79712c60e3c1c986fd2cbe1b7449349c7871e0e4c50194e1141926be1c78393138e53844d74a35871e0e4c36d86dd2f6928be325956494272a24a708a2494232eec45b465592c61954a4282011299281e20b896889db13b4500d5f7073127f623d917a93f30dfc4f7c0731425274e54a88c71481258e4b189d314b527ae321864514ee5e8c50949d393a627aa4b1c9eb0a4e258c26a8a5293d72954267949313d6258c52d84e314cd27ae2938a53099e524c4b184e114cd27963d2927293c747bc23791de93bf01e446649d389b2258a4e8ca8f034a24da4e5c64514f126fe12282431ded215642a90929367454492e909290ab21547bc82a32265215614682971f1507c60f8878a904f059c4a747b99f8a3eb23b8c07314151ab643495c68ac3069c1ae44518a7e14f4228426f86420c7c82940bd817a161c0118575071a15f413791db172258e4120885511be158435687710a621b3c2559023063246e4ae28717221d1dc61c991ed0722478c1c691db0b0e00b42ba801b02d21b54811874108ee4a744f5863d23e51ab62c385750a6614d436a4561805a006c8fa83250ac2408c29981668ac300b400d832502c2408a137c0bd04de0c84189831f0ac22e44b1c885511be1ab418f8321005a006c3b8816104820c7c01185750afa5a149b196552b8a1c5c7f78247209d1dc62c3802d0aea006c0b486d520a51ab6016801b07221d04298816920a640f43af929d20a115861c6801b238258c4819434d8dbe10a497a426f817a0c8418f8587005a15d400d85330a6a1b540b39052817b00a42c1826f20fe0d34137907f0ee242d41c790cd072243541c690c3005a006c3dc8f61013202f43e787d710ba216c1cd856101320f041fe86ad21b502f661a80bd25a23f8a3dcc26f20fe1dc485a839121aa0e3486185870aea0ad484990eb0b3217ec1cd891510aa1d043a388df21da188436787172e551dc61c690c3005a006c01f80431ec23f8c3b880d502c11dc60148583069b01cc142426f872243542c3802d0ee2209c137834b061e428c1a690b48ee30e4486a85ff013a0e3c8668393071a430c01688590f720f041fe90db0d5a0e6c1cb803f08da5524a9d8f608d5b16641f590ea888700dc2cd95a324b511062218393071a11042c3802d0aea006c35685310a6a294c369816911ed1ab62218a670882161c2ba838d14de1b3c35b921688870e3422090c308860d144d94443871a110479387711376093c861444180e6281c3b8802d004600a42c1801b0d5a277c14282e105c60b948a889bb1262298c3198347088611045378a6714b6) (q (ReplayFast.packedGroup 6 0x1a9c354cf59052241d2353c28d05463dda339c219297919560a885db80f2064a2c3c21b043215822c1c7910c361d2a0f1c21903c5063e0ff8079031d15f61ae81e52f5e0d7a2bac21b104642ea29cd1152176091479043539d563f620d7c1af06a514a61a380908a2f170412d934e8a0b0d841ae860d2c7d12e62788082888319ec3419774880716d42ca82470bb510062d0859321290ffe3c2877d0e450e4e81888f70d5225121c8c04b01190e3e92a9174871b006c39b873b24a10d9632895ac86a7086c10c873d06c90d3e0c286f32e92522a1a5c203005310a43f0401b80520d1c00d40238f424e0a00dc34b1376008c2be823d0052258c011801b011e11043908ec086970d0c014433b8c6e0ae2188c25b0bdd0656370897882d3217483640bd840a4e5a039c0db279a5d8a016c03912bd00a60149423005900a6039802912c6008c00d85010a2d01ce295802d94de299c4b185870aea00a4366833b07fe1ad403980bd081a00b41c6801b07260fac2004073817a0ffc53386b50f1e065418885410676161c2ba80290d9a01cc1c78391072629044fc8a39118e2a54bae834b120e0d3c201922d07d648ca05ec0bd02d21c9c039835282d3258c2c3857500521b3419d83ff14ce1ad4294858302d20c4429c84030f1e15041c783930e9a241c40686dd0972538450d44b992c6008c00d84b90a0a110421f808a8b073a1c2ab8e768a73258c1c6838f072621242ab92208a530ffc53386b50f1e0654188854100e60e441c98a4113f228e44638a950e4e1d34483834f0c9627ba05ec19514b6161c2ba80290d9a0ffc53386b5017a161c2ba80290d9a0cec1ff802d071a006c1c98557241e48dc23b8167209112e601484fc869748841f59228832b258c533833b07fe0d2c0ca88b911fa12e40398587005a0e441c98529061a14e450c88c7144a541cbb3898a8a731b74baf45298a960e3c1c994e107fe161c2ba80290d9a258c016801b09f6209a1a5c4b90676299c4b18195117223f4493431187fe299c1a5831114b60cec0398a6712c61e5c5378529032a22dc464975d06a514a6039835312c6299c19d8195116e23243cb83110b0e15d401486cd0e4e1d344b680bd92c602f415790ec862325f41ff8a67062214b429c431187fe0cec2c3857500521b340398a67072629bc18886b5246d14161ff833b00e6299c014802d00360e441c985050d6a29345498981118e14b454d81632082269a282c3ff0676161c2ba80290d9a00b41c6801b07261006907923708ee254c296816287ff00a4529433b8052294c21085870aea00a4366807314ce0cec20083ff0a0a14a432a83fd0b05195623b8029005a006c1c78163207514a65338a6f0f1e0e3c28285870aea00a43668393244a0cec1fe8e8107fe108403983910a720d4c528899114aa105c36d86410eed14161a58a6687ff00a4bc5852d067610842c3857500521b345338963071e0e441c983ff248648941fe84fb096235a432a43ff8a4a14b4200833b0b0e15d401486cd14ce11dc1ff8673089214a21ffc52d08420e341c7839107fa397481d81c907f2184c1ff8a95084a108c49d81a515310ffe1ff8505089229bc04a838f07261e3cbae8907101a1b7451c8425084624ac0d289d129c228b2200c4010a4a00a4bc585870aea00a4366838d0726484c200839108420e3c8ff86730892299c29685298a521a9c32aca7b141a29dc43c89688a5300a45288421071e0e441c985291ad224dc32a8a8c8ce71084014838f07220e4c53a852d0a521a9c6b48a9512761956214924e8803161c2ba80290d9a299c1c6839308020d2c9094401871a161c2ba80290d9a10041c88421071e47fc0398a670b070c4429cc38f07220e4c2588d69141a29ec4c9893f12d1100619d84210b0e15d401486cd00e6299c016801b071e0e441c986b508f229344638a9b08922a4c6b48a7b02c6253219dc5870aea00a4366838d07220cecbc5920686770cec292833b0a5a161c2ba80290d9a0e4425c833b072648bc23b903f03920e3c90e8e6b12c648c4210838d07f2184c04a842114ce00a41c78391072613eca708d690a721e3c2c18a39152a100453b458394ce1e3c2c1895d144a0804bae934b0f6d160e533878f012a01cc36e887912d22874200c40118ba5d7229cc963154a26045198797040232aa25cc0292f150cee533833b06971ad4537433b8b0e15d401486cd005a006c1c88393245e11dc0b1903e862329542248352832b1e5c2a6416992c60e449168557246101ce039852d14ce00a447889950b0e15d42c186cd0696258c016801b071e0e4c0b4894f0622538427e4073921a1ca44788a67005201cc4cd89950d6a0dac32a40738052294c29284b90ee2299c486878f06f6258c1c783930d6a14e429d8073109a1b6436e8673099a280c0cf816d0676080448f855113ae22e445a87f30fca036c0ca8930909b230c29d878f0e520dec4b1884d101d230e039878f12c60e3c1c883932826230c6b484210a9a213445c48c392e2272c504484d91fa5d7a29cc90d14ce1dc47118a2889731dc45338963097221345468a39152a28a44bc853911d521364868a670ee212e44858e23144112e651b8a67121a1e3c394837b0052258c25c477194ce24343c7872906f600a44b1838f0726538451b890f097325d45408a7f14fa) (ReplayFast.packedGroup 6 0x1e5ca7342678a4a0f3a132c5990c3d00860cf83548033006429a802082c7039c41040299eea0a547aa40278f320d2a00cc0190a56008200cc019004218f47738019843608640109373004e00644ec8029059e0bfc4ea9423068221244d4402984360864010937306cd006601380190436086401093730e9a098c51f821b043200849b9874d04c609941338367043234e410d802126e619cc16283e307ea18cc1f7916922ca290c8b5842310d5009e00c8027051e0a3416240278e9a0064163821b043200849b989d9130a27cc0cd81fd0a76009ca118924804f086c10c802126e627643a6837f01e65abc1a0834713aa0b8c4a840198436086401093730e9a0dfc0138019053e1e7ca1183810052249406b81f712a227644c289f301b6066c29d81632d5e0d041a389d505c71f9c4fd4163930a00840158219003244b47ba81b31fe614c40b1429f853e0a2c10d821900424dcc3a6802700320b9406b892d11ee0b8c7ba429f8042508c14f42e5a846008214fc28b043200843a680270032035c14f82e513322484178899d067618cc10c8f7d21050cee01082190c66349a178c6450f324ca441482f085cb0db433942e187ee4512162c74d042e08648439075058a4182167c74d0436085c10c913b22aa0b1488441e3812a38ea0d7d4ad0aa500a610c8ee707ee0ada010c74d043600ac10b8219003200840f182e5035e00a44d489ff04460b3c2b089850e760ddc0a881611fd90b3e01081e300521d340d782e51352088c10d821713b21ddc17f9108835f1d34170864505ca15dc2c28021034a078c31f821b042e086416781af0ac20cec5118989135a28c44ea837905d21e4430d91132172091c33742cf8aee161401081a503c618fc167874d05c21914172802103c60dfc10d8217252600a44d489ff12a227644f687910e5214fc1a189fb0db6203c47e85d52e8500a617085770b0a00840d281e30c7e00a2170c2e50aee161401081a503c618fc3a68219139a27dc1708d388677086c10b821906be0d743c08f9685cb15dc2c28021034a078c31f82090b12086c10c8341068e0e043bc86cf06be1ddc167833b05ca15d219dc5770b0a00840d281e30c7e2aac01489fe85cb0b94067867285cb27ec71189d880531d3410c8028859f1d3410c8a2b13aa00a61728d3880431d3410d85770b0a0864010834106a6161c19d8a2b0052158450b82cf0c7e275430d836f04c64512167c21b043200a42b0874d0586009c364402986a6161c0108341067628ac3c889290e9a08644c481fb0ee20b3c99582b9015e289c30980288ee326242bb80270b0a086400c863f01ae27541bc8d2686770d04a09833b13121f844ea458780420d1c2bb85890d9e1d34161821b0056009c10c80190b0e3f5c0b085610eee1b2606a95888b0f00841a983470aee162436785870e9a1b24175821b043215d42b087710d6e45d23b8c21b28fa291a2bac21b005600640b085750d6e3aac4d0897b02a23f62364c21b0056086400c88c312861b2435b892d0aea15840b045878b0e1dc44a047e186f2208a3b8c74d01b6086c10c858712ee2a9c0ff8e23148606bc2b0835d152e26740cc853d06ee2e2a2c3c21b00560064a09833b02c23f5c2ba88230d6e27ea1a9c0210682251c51883531556504c19d89a513fe0dcc411435392fe0d1c557932b15460afe214971680431d3410d821726561f84010833b118e0afc4a38aab040610a43cc92f50df225fc03c84d9119a2a449498a30857f231cb80802106764cac3f082bf12820d4c54b81af1486086c4bb807906d63c3442682ff14550d4e101874d01b614ec3b8897700f225dc2bf85770bda1d341bf821b0056006497d834316a628ac0a5816102e2529c2c3819f14850afe463970100424cac3f0874d05d223ac47889390ee21c9c3a686450f26086c01582190032173c48e88c3040219bc30982bf015e03544908161033a05441a981348cdf19bca4e48f1a6561f840109701118e23ac3c9833b0afe08640d7892d0e5223c415f861307e2149428e8921126607f41b8819b0e9e5124a5192fb0ee123c647581af125a1ca43c9891d1186080406a851d124224cc0cd968091d7506c3a648c780420cec99587e10e9a086449189cd05d6080c32284292ce63b6c30980af057d008699587e10e9a15dc2c282192d5e008431f8d39135227fc492941b13ed1cee2c485770b0a15fcb9f4021804224bc46389b6804329ac00c8021011a1d34b57821b004e086439d88eb11e2035c74a88f706ba0794a0848f7931a02d449648f1843608642b08019004202344758e7d136123ae3a6821906de098c77748c780f22582461c21b04320dac1bb892d0ac224823f0caa30fc2086c10c836b06ee28fc2b089988fc324f4010821700321f844f9833b118e230c0448ede918f272403c8972918727243a680210032088c5138089109b15dc2bf8771068617b2424c021042e006484390f70112209e1228ef88677086419d47e193921d3449e82e715461f8454e88238516009c00c941301ae19ca3f0c28b0aee1614330861b0c7e45ca1b3c36713b20dcc4c6436786ce0da44c247778eee0dac1ba89d88eef27fc1b38a4a8ee3085c760474d940a085c10c951105b21df4a17474b89ba4aea39ec519079d1cee2c485770b0a15fc89246e1a6f642e2339c2190ce6))) (q (ReplayFast.packedGroup 6 0x27dc11f4a8f80c62d5a546c8212a290c1600c8783012e247c1828b9c951300642f185a30cfe27ec2c64303803200bc11f81ab06061412543c13b005d29de2cc93e50c4104d60ce87270269242e53b890a950b01747da4a839506055c0ac8ab295072b0c0a88adc9503426493191b494eb29d457e4a7fa28234ec8d04a7d8bc6267251bc05f146e022a53dc77b0f0a1a2a53cd16f064646ba53aca75196d29de192928494eb109465e4a738b364af4969925a94ab097452a4a7181861b5a533c2a314cd29be4fc808a94d7166c2cf905894cf040401e90bf14bd298e293951494bf00f4ae74a5b818600ba52cc8a509c9295e15885fb1835295604883f314a9274e32689d294ab534402e83e52e71294e86d923d06364722528cc6d18e213645bb4a4f864a4082526c6a50619292e30583ce8a27144c0f8429d8bfa0a72524caeb084a31a2523cb1b084a34aa522cb391ab610946bf4a43871a1e2a520d093200a0c648ae4a3f87fa4aa251ec31f0642402a51cd015064a0c648e84125824a5ad40a48928835b06b40d5802e946f03444aa4a358ca23aea18ec24f12c50bb6176831d1fb128ce6398aeb18e221f4b1e427d84fa06b49fb82dc9463168cad44a2f944a093c1288f42945b01a403281f49457051c35595bc932b1a544ca4089a1720c648de83332172052cb2285c50af6018412b823723f20c641a48713237a287c4fb95bd06b2005c9db8088940f09542da95b28383281c0e081f4945312aca9d49238ca210cc410841b2d85145e2e085170cfe248c2c686ed0f15289e1039380944b42648d982531e15288e08e89269443046408989db03e91f7e2d187df2dad25ee366897b0d361a7433e86850f1525eea6686cc8eff1dfc4bd45df8efe177a4a8c77f12a125763bf895c88831dfc2204a1f8efe5e3a50ec77f2851286e3bf95e488d31dfc23447578efe1d5a384c77f0e1128663bf8ba2942f1dfc6df4a158efe5e12509c77f2cf91a8e3bf86a2941f1dfcbba4a0d8efe4272505c77f2b4928263bf979c940f1dfcb514a058efe5a0a501c77f2d3927fe3bf92d48d4b1dfc35249278efe249a0a2c77f028924863bf892093f71dfca0a49f98efe4c4248cc77f12311cbe3bf872e93ef1dfc9a649f58efe4c5a48bc77f122d1c163bf870493e71dfc95749f18efe4bb2347c77f0d1d27be3bf92948f171dfc3c541f58efe07d24f6c78f2de527ae0a9965c89a313444f58c7d09b231ea4f5c4df27e113465bc8b7b09a22df24edc77f03821a3a441c3fd00b2220c21747a38efe25ec1db458f8cd226ea279c7a309e6163a4ecc57b0ae617ba4ebc8130f62565a2f6c5730bd9275677a84d109be2f024e9c62b0d15272619489c893a30ac45c849cf88de544a4e6c03700ae091403f49cb84b2577a4e4c6f50691271e0099470938b127cb5048638966235c431952e93770a941278442936301240b049af8b4a1c5cbb649ad8b8217ba4d4cd7f1796269e26c8d70934b05cc3a849a384022d324d0c4dd26d12676315862f0b19266e00a92f6933316ec2d38ff5076e2d6cb254995825e11dc22746eb8dd605fc26349938b4a1c5cb2a4991833a527a4c7d15b23460c6c847498d9eaa3dfc18d8f909317080c08649899d8a525c77b498585d6036c4b54981a0163fdc18d8fd4903f05c40b9881e92ff169436a497d8b4618fa4bdc06b2d1925e6056860f05090c7685d831d213525de077802e92eb080c58f4973819e434a336c69f0cda4d1a4b8d50d12db106cbcc439180c60e42285c19d03fa142a4b5c42904064cfa4b4c0590206497cacf4963854a2e42470c2a301f600dc5ea958c8dd71314a4586eb0619224644888e092bf430c769803921d6569c86a464b8c9659ea4aec58d0e5e17aa4a9c051027a125c0b3481f903e08aa2efc5c1042e169438787052eea18342c643118b820c422eec5df0abe17724a8c5c32e35253e26986db089253943db401b803648624a6c01b2911251e00d8d86928b006ca3f4943803646fa4a0c01b2619130e00d84c28e6b006c39a47cb80361f2a208c01b082124f600d97029277006ca1549398036598a396c01b0e5924de00d9746926b006c9284933803650b2498c01b29dd068e00d81a2925f006cb3b492d80365a5a495c01b26dd09ce00d82729253006ca82492780364bc2492c01b186d248e00d94c09243006ca2640c98036032248fc01b26d9247600d93308fbf006c3ef491780364c620bec01b02f9060600d81808daf006c36b402f803600ba2c6c01b0b19243e26f96e4921b499415182a51fa1242e73d908491ef293c52f8a5884cf099c1fc48f18f061a321afc1fd06bd0d4e2b9835291d707f44e74399807e0e62466c0452b75231e2d2958091870294a2342e58dc60b92163c455058d21ae022898e90cb13c4987484d8b42368a424c7a925ad2106371966c812b02546f94829812a38aa411c0951c89203e04a8dbc8fcf025473947e1812a38523bbc0951c691dc604a8e208e77025470246c9812a3762339c0951ce919be04a8e608b0f02547374585812a39e22bac0951ca5158604a8e7088b7006c161874d242111663c7886486cf0da4420435f8f2651221aac58908b50d4e2bd8b2886970a2c668433b8f2e4b3a172c57b2ea50b8e1bb8ca2859f1e4c22c42c78af65de2162c1f927550a7e3c9921e852b) (q (ReplayFast.packedGroup 6 0x5c50e8207012505a60468169273e0aa60f4941085270114128828f8b662a320b4c2a10d4e023400c828b02d20a84353808d271a0fbc8a78af282d355dc9db8c45012e0684bb785c500364b6a046c28b011a0a3c0d294110f52504c0f281692c920a4cbb5963f014a0a0404989f10a0a005c19b8a4c852705a4046829102d202343704169851e50440f481a5059e19840b4808d051619e4340829312f252eca5c8a9710420074181934105520a9c7af8e931ea2040c1248aea85533d6476490b1215e41848568101006609244414293811a0aa2147c169011a0a3c2d1829305530fdc35442938516197ca119616851f05a4046828b2c920a4c14782a9060a420a149c08d2c9205a414590b9052641d4182d76b2c7e15e42b8860d05c327d42f5422980fa1efc3e3881b10b608a42af88be859f05a412e808d05162a7cb2486a9133652e20b4c08d051605a4b248aa905c20a3c15490831dae43bcbb5963f04aa15e418283e9218a431c50380f30e220b3c12f8341047e0154b234a0785165dac3888aa2860b02340b4964905160b8414782a9210658fc2c0897921b243bc5548ed704aa029414086892dee2a4c86f8b4b0a0a31cc54a825e85c32aa404681692c920a2c85b8ec9217216443328255052641d4bb58711154603cc18283e9215600e4b568eb9140e31cc85682e120c10c1604681692c922aa485c829320ea0a2cbb5871115460824b1f85791f720c12554c08d02d259241458aab051e0aa484189792ed658fc052828121b215e43888aa90236058cb7b90df29fa513c8674aab811a05a4b24828b216e42e4332829320ea25e4bb5963f014a0a042bc87111552046c0b190b129fa2a946ab4aa9808e0a2ca558207034e29ba551c28b2c7e16042bc80a505022bc412f8341047e004c00f80932b7a5d9a54ac0f306662a742a290cf1fce00d44414a93811a05a4b7b868905162bc412f834706820684ab08305051e0aa48418ed721be433c4bc810321b2105c59e430582d2023414590b71d9242e485890ad02060a4c75c907525220c12148c28f0552420a0b4c08d05160a440798a9529760fd4551816904120694a1183ef2dd22bcc1f18fb915520a3c8408ec320f62a4c83c4aa9a16e3b2485790ad152719ac12a8a9282d3023454a94bb07ea2a8c148828b0236046457981a528460e04b74877d07c6058ca7e8aa702d20a3c840907b20f219aca274aa784ae4f1a0b4d0b720ea42bc856824b02d12a9685783fd21592a56148808d0d520a2ca5c80a925c60a2c04686a90c0a0a0ca5c80ab004a2a9408f94cb034a2a52552c08d05161aa4a5c80a92e712a56a1183810682585c3bc85732ea12a362c98cda951342c4335867b07e242aa354c6a9051e0a9c7a9430592f242ba170c3412ac10a461fb83eb05220234546828b15120a3c1538f5f1d2619ac12a8103166a0b84182825e95130234546828b21623d6476481010cd6095459a82e127d60d1c0d04291811a0a2c544808d05163d641488a9520e92a8e855828f20ed2a3685b82a71ec52a2614782a7152a3d4a182cf532972181400e802501560a0c182868d0ef2578c1b0467b8b264b1a046c28b05420a3415282a3011a19ec54491451f4a5dacb1f85790ae218344fa976d0be2444c120825d05420a9478f8057006e0a8c7d280f300fa1f1c42d963907e64772544c67b011a0a2c2d18209034a508c1c096e90e3a17aa33dc08d05460a9414682a1051619ec8a28fa52ed658fc05285790ae2183414089f50be217ac1a094110f52504c0f280930a0a005c526467b811a19eca5d8aa28cf7168c15182a105161a9c54b8f6b0486197c18182e08cbf0a2c3028283297200945788aa12c2d0c0e33c94b90c0a435c0558a88859f5cd4639408d859e0fb404642cf85460a94150828b0d4e3e94a5c8605004a02a40558283059e08240d29423070207d431f87790ae60d8419a830c859f0a84151808d054a3e9414586a72972181414180ab004a3e8c12882cf0f5219ec4fd82e1068e0d0455094a5149a3e4a170d46f15d50b3e012801d05162bc41a08aa1256a5ba411f825e811b0a9414682a105160234167820905c252ecb1f91e923ee15e4128859506063c7c7dc803712d24782181c2a1054a023414682cf28460b84a5d820907020a2cb1f87a50606044c04289272ad647e2167d32b011a0a94150828b059e0d1c1a081a127d62a344bc94bb014a47a4a8a9445082e03bcab0865e951b0a2c04682cf068e06849f5828d05422bcc8a1866b2e39023615182a505420a2c3538fa51f463e7c4bc94b904a2005400e80a9011a4cacb9c834703424fac546408d9f3e5ce40468e9b02062baa551c28d054a0a841704aa1868e0d040d0879f149a141a167c30326560a341508af10d125044a0993eb297607943c18af322863bbc1b1863304a2040c5748af515ce2bbc1678ad086070a94150828b05562a7c08c81a502260e043be841d154225e4a5d830323ca47a48f0906f07fa494c63c4aa1854a0a34150914515e6450c89e83e30cd6094489f83fd18f12a7e023828b15e2504c9824a9d8666558254dc0570b6a567254cc3e721552a5e2e08019297218142d1801d01560a0c2c692590e6e0d82181c04700c20c0a54ad2b529712a4e01c8882860758fc052857906060a020b4c5932b3e0ff40b488d09523) (ReplayFast.packedGroup 6 0x1a204bc00705221b82034c0072c920fac03492ef0119022603197990eb901a600396490d52023400c828b012e01a4340808928d2454a034c0072c9201a415380d707e23d6a06bc00700d20a9c7af9649012e168c3548605011a0684749810301ae194c33f9419003217042c68a0f0d4a3d9c18b8f568343001c03482a71ebe025cb2486a9011a006414581a10ca619fc28b9418834300640448169a8d2453a06bc039000e01a4153808d0586035c7a88057049208a206bc28b000e592404b86a9011a0b4c1704097800e59241f5800700d20a9c7b18f5f0cd6023404b8e930206151459a4097800e01a41538f5f011a025c47a8545229d025e0038069054e3d7c046806302d251a4b4793eb229d01a604b800700d20234a34964901ae1a048a940d7812e02340349469000e5924858914f0ca619fca0c4097800e01a483090b70b6a092c04694691eb2592404b81a11531025e7ac9061049642dc2da8a888113168c30282ce80d3001cb2483eb000e025c76496490d52181404485a3003217042c6808d05a60a2c034979928ba51dc3e5873713e6197a034c00721623d6401980fb2c9242b402c80d700fa1efc3e387af10ba216c03485650abe5ac485583db215e2a9494b4069a15a01a41d540d7800e42b402c83871eb200cc07d96490d5218142d180190b82163404682d304820bbc06b86a50d46426c85983df042a04cc8578aa5013210bc44087b281af168c38e867f26cd025e00396490112168c04b86810621025e044825b0556001cb2486a900320234169828b216223d428b914e8113001c0468f592c92022476480d721560f9c01980fb216e0954858866b07b6106c8578883012d035e76480fb216e095411082c30b26035c8588c5f215a2bacbcc8d6f045a10c458d8b33068e3db459b40d78b2603ec12a866b2d62216c41b82f88113001c7ac9649011a022485583e7216204041ed841b16565e645524089800e42dc354808d05a60b447ac9649011242c406b8169215a16cc0d083d5083d068601f896c81af090404840898b2619ac08096b110a61ec443f842f07f60224acb8097af3242b2044c241055601a61ef8aa4800f023400c828b05420a3415282a3000e3e948a281a101ae0394034911305be090c04b892501ca0b7c3c180a52d4a02248ee804f07d229545a5812706c20814350963123f10226889946901e60b0c2d087bd29da3c7a034c08d01ae068415282a1051a001c8a282a31f4a01a48ee83e914aa4bfa034c2d301ca03cc2d080891e3e53e448b811d0bbe478402c958b08da25a40268a2300d207022efc5c105a60394bcd806d144647e42ef8414922f0224a7c8f1f0b420b4c07280f313e20f8441040d783420a94150828d000e45141518fa5011a0a2c06b9469122e454c32986852831245ea3491e912de477452a83dd1e3e4794081914f16565e0448b496fa226090ca3482c30b421ef478f80570206591a3ded6c50f7a478206bc2d105a6029406b896f12d347e42ef85a52ed9245e1fe91e083430a941508007011a0b0c14591f704a2245ca34911312d2039416f81a10dea266c40d88d10805266eb1495e11e3e47c48f04969854a0a8400382a31f4a023448b9469222625a41f491dd008a47dc2da825112db2a34330915292d30a8415291e90d12453a48bc917054a0a841468007228a02348fb859504a20a8c7d280891e3e00dc4cd91dd07d23c7c8fb91e912d247841ee896c9337022478f91f70b2a09444cd80f3086a27c6b23979900b247824cdd2ff01130b440308119124e02248134917854a0a8400382a31f4a2cec15282a1000e0a8c7d283ed122d25be0528919038a01a449340d781ae519400b902723f20c64b2b91bc922f001c48b808c830f061c0fa491785420a948fb91e905463e9448b91dd07ba106c8a749178cd6094415282a105860114b1c8a8d10b616cc41b91e102d23c7c08182f882d3095c155400787ee0234003816908830aa494f4169811a001c32981690c0a0a8c15080190882168c33f85c10b1a283c4cd45178b461814340825b0a2e532c1434441800e18cc220468382762932220c2a105463e8c04680070ca6245c210896f04621a0c00c899d0882266e3528f9292df094415182a118ee4caca098c7117de2ddc0a88cc6922f023400385458ca64faa167c5450c7d001e1fb808d059e03940b4860505460a8400c828b000e168c31f854505be068449286bf1f4e14d42988165064a3d222a2c2d30b821512003c08d05460a841618fa304a2245c7b583eb07e23e7c7ce866b000d245e04682cf25ca095c04682cf25ca0b3ca1182a3054201840b4828b2c2e5ba42d495c51f251f7e183858c8d4f293c8f5430584a2093c78e42cf82d21814046828b060a0b3c3ef86a704be0d2a3efc0190eb2446416f86390342249435f92da8eb303b45ab45458bd624dc48b42cf85160c140b4808d05424cac1f7834b045a15149b28507154204fc1674545ac2e0f8c2b985a9083654548f594b5064a151481046a78b4618fc353879f068e0684a0c46a79f7e1e7ca0c430585420a8c046830528d2453c8a98f9e860b05a415182a1011a0a2c16983051f460b862d187df0b820b82182c08d05460a841a5822d04620c141f58f9e8cbf18fc4b7858d0f3e151a182c66b166a040cb228e9a86071d6450742cf814a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ec18c90249503401c84a831922bd175e2d985d68ec7001c66a876318a62dc462794d31899290e3d08a42921b24345404a23822a288a4f5c1f913d5269626c89a4921f0804487496d8f1e59d2168c2d112d929f600c8a7c8cdb124433640bb807e02ea4a2d511128939ce00392b09a73001c69c43538b020d4a56bc0072ce12aa600392c2923b006448e4107800e041a17ac00705e90bee00382fa85ef001c17b49a18f2a2aa213ec1fd257503a6074827c933b1e5c4d048cd80322672432c007119905fe0bf886480e707ec039496192c22b5a738c79529e139be1bb96809cd7001c9c740bb800e02ea6cec5931b3918963c7862498370ac460d4e6186d6520a505c601141524ce10d8932852f3f547f982971e8d075e00381d69cbb46ac849917d151a4402729c28510a92cee0038b3b22dd3916844918105623e0a13cc0071faa40241588f46835706ac13c48d7a20a463446b91a69c773fec844831922ad2b0e00c8ac29c6b29e48024e2ba30642241928ffa9c430fe470ac51d079d27c60fc89f0860b0c147648255216d2ab6b7f8f3a8c972ab42f84611a60e21d4325941704c20eec3084af38f42086c33c8af29c0b0814b5a812921a63346a658cd0858f13fc163850094cb1a8c264496194ca536c4b04c3f899e30fa6f9c59b25b909e600c827906c53766ae7941d2579375687d8245211536ae6d58c2a9b0f5a1481190b5063246e267bc9311b0d1f7e6908cef1a3e388c67b46578cae35fa13cc2790fbe0d826e3d56104bd36fe0c084c89587247c5614dbd80321cb438b9360928f1e744a386870c9a006c1ff4dab983a30b47118c189b473614615974d1a8d361e055828888d305142344d6fad922cf26abd3412d8a4f4a2a3c5470f15352e39689f49a7f1e844a3490b8296242a1afc37106bd34ee5c48cc119425c5c65e4827a10e209c87b4d2b8ca64e82693c93715261d4c3c54ced945a08ea671c9972141336e12a82511da5334693689208ad732e42b58cbc998f1e5c35c97691341328e50795408e631cc43c54c79890211e48ec4a958f022a5244ecb89113a32f2636cb89198632f41718bfc97cf2f9c6604c5fa5265434a704c5d86b24fba05bc03f016e0e6261bc467072530d65f78b7718ee0b8c6384c0f96ee31dc6308c7118d605c47724c058f264d620c3c9f9030d1b3650786cc942b2854bca858c8baf164c2eb8396956305fc5584c0389fe11542664c019f222f7684c829722712f561fb8128978342248c1831b22ad2eee4798efa9747001c7c19089052e44ba5c7c01900361d82546c0450b6a091c54645ff8b2a17fa5c5c34f09fd17fe01b85fe9537093454d4b7f8ade15ec36645ff84a63ba204ec5ff013a0ff4ac8962c96fb18341414b4fa10e45c41298ef8969b5e1c1414b3d8f3a1d8259dd1ad055e424a595d08722ea0c947fc4029800e2cac01482ad053641ca014c00700512cae00394bc919f001c46790871f020ac48b94b29983230acb8b8b6090ab001c42a4b1f80863f52552c11915492bce352893495e35d140f9882086971a941a5462783e6189c16f45178a2e2cca573c5192795117622e969495bf0fe428c960295bb2f0c3cb8b7e958718442c64ab188ae131a544c5a315112abe5d38ae31a3d2ab69b89500955714c40b247018f2a1c02554c7970f1e36aa552c11313de1b5a4cdcaa513362efa552c15702b22d72551c59d0b4234fc8794aa18b4a283c3674a9f895e0e4c5df4a9987d604a254bc5bf2f292a5630887ca82932f740a44a93926e1c8a544ca1b0c7d293e061818094731e743434a1d8b5255ac31f4a07941e52924f8c1511599195e6a186571a5d23c63bc88f0933705446074975945a08da4b7d571061925b60f496c30af228324b4c6530c661c424a8d6e921d25e2248bc0650479085600e82148eff31cc63b8c7517de480463840c78efe0ed204bc0c7012d22062e4823c90ff0fac2a147bd8ca60b0c3a687a1126e1e2a3d9c1032b851d7626791208ddf27dc11e46eba5ce1baa10ac01304291b866bf86e11b09151e2a386ef0b191d66b1585dc8ddb2f146978b19184d1b86b558bca8d53405451c972121d919ee2c082868cbf11b4ae584690725196e10189750ed2579a32bce231af9177e5db8e23176115161f593ea8a2f2b6c59c8abf1f9a2cda282cd2d09fe499a040c0fb010110be28696028757564c1fc434b8d460522198c951076d0c4637886ed0b190be6161874d0cb6195c26183fe85df182c3c542e1a24e4852169c7950f2e35ea167c7070e261e2a153d0d705b50a96302858c854716cc33d42a189c2055c0c942918202040c209428d81f63d820b5c16b1ed90a068fe95b9177d092e386871f0f1508a65ee950283d74a3c869416982d23e7a0e0c0a50a0a0a020d0c77906c105a608080fb1e31035e2e481ea80d31e6c3b0400780d20fb40034097847a24ec0be81f4811b1e942f9400780d2035c04b80a5011a0a2c0038169034251a40e094ab0a5a54543ac929e842b007c49e41c1811a06840b4806901ca0464ba782de834305a403480472c3505a600380d7011a07040d0884902d20232003c0d7000e5b1a0e0c0d7011a21240d081c104b20d2a0e0c1a101ae001cb7b8221011a0d2c59a822d26560d1c6988d7b1b022f1c7b681710406138c56f833083434bfc04640d787ee) (ReplayFast.packedGroup 6 0x2ec1f28091017610e408b8091017610fc1c384350496047c38f8380849748ec1a180bb084239d403887a5177e092c6b18d611aba34343cc8c3c84971b9c39196c512164b9c2d841878a2611a208bc353093a02ec048843506a649b41c384f1023e045c73a890b0a0a0c34184857b0e6e4d3c0c38357188a32c4125450586860e1a21cc439070d0d4e1c380bb01220d4c21cc11f0e260e021a9c38724da242c1a9834306190e1e1c380bb01225bc41c380bb012210fc590900521260c7c8b74387817639d42f9809108720e1ca1c804b07ce534424a95252be2017c263843f1a5a141493882c1188d0e1e1a48439093a02ec73a85f301220fac21f84350da61d741c346d388723d34af64607a8ea04fe0a1813f03e910e621c80bb0c0e024421f84cf0a6614c416088cf18d9181e05d809108720b04467843f17ce38d221cc3eb01750f3e18f82a2870f3e2c8be91ad200a424c18c89d124e20ccc8ae42a386324552105d0872a26459205dc439070e39d4048873d01765ce4070820b0582075c4c08607079e14444fa85f284170e1c160873d0556001c1058e750da6314415190468da70e1c04892ef0e7a5ce407089810416447ca8d93c706860ccc2b785790af6099c71081650da63cda303c6070c1627d46c8488195060bcc14042a3800e2e4486e8f5f2dee0a8c865473d870e024497780f3041645e405d8f89007e423c39e87d710b658e239ecf8914fe0b04ab6897922611b5635086d48e632efc0a88c208baf130c00d853688cb10bc15d438787be02ea10ec79f0e61082e05d8e7501224f54a65926d2d6a255497782091d0e24842a4804b043a175c0df88810dea0d0c105870d0e321194a8d93a509f20f3c2928c1f02a20e1c155873c870f0e1c740488192aa5ad410485490692140427e87ab0de60bbc1ef8eda8baf0244104962301222554b5a82090a9239d42a193a5043a4f549368e870096532c49092ef01e602ec2f98b210bae0aac61d815102ae381461045d7a00a46ac7c5917d02a222046ce421d81224f549368e8700965ad410489f912aa1524a65892125de02ec73a846d043a06fc29393a50a66307c0a88e150dea1e941a1871909e2546caf68e811466175a740cffb1faa401ca7b88530f62100c7f54e1586922e2c1db85791c29087604893d524da3a1c02589552d6a08242a494cb124202ec73a8543274a14cc60f8151043a0aacb118c3b800e17cc1a4875d209e40cc7748fe2843b150c80296230be60d24a5f8da5043a34b2177c60705dd175e7948f231b4e19ac2eb4a33949a0c241868ef503ad2606073973891030a2c4bc8028843b3d34440898107be12bc2ea821d085e0aeca25484d919e311a40fd659177d1ffe1458e808e7b1434266443987b202ea105c20b0872119439e464382a2064a232c6070c16092a1c3c50d1875035e286846481771ffc9ea809124da3a1c025973901b239d405d81bf070e0aaca35807101ae4cac88f8007099e2ddc6398c6918e23c7c32187990402207c9f340d7a656035a3ffc0911cea02ec0df83870556213499580f30ffe28ca426d32b27aa02449368e87009639d405d81bf070e035cb66884c81af0244b5a820913f24bbc4aa8e75017606fc1c382ab01ae546c1a19748903f207c43b4f1fa0ce2e4488b4f1d86123cda426c84d02023dc21c3c09127aa532c93696b5041224841c3863fa002423c18f916a870f4f54048926d1d0e012c1fc80910412588c1a4932b0122255405d84ff0de65d2405d84ff01225ad410489f912aa152416393d524da3a1c0258031299624840798e7512e253f4949856f0af2508c187863f144e0a2c60f838702a24e9278cc32321313c3610293809dd309445c84e7983260804bbb4a09880626f62ca95d6909b001c83190651ee22134a2c48819dd2425205dc54301751bbe50486ee817702ec378d5f30121199e8469159063646621c3cffb1e8e3ffc200866681770244b5a80bb009608244fc808e817739d40488387055602eca3585f3000e1bc49388c7318d231c47d7842317224822378c75d069102ee73a80bb26ce168c1fc40bb80c202441c382ab12aa49b4047888100924bbc9e391a92a3615ec378979507f21d5ca52846b16864d14923921720a63f2c91e8a9f02a202ea1c3c0911e1a50e452a804b28d63c6473c919d21263e2c8c4919324e24404107803d01320e1c1fe805b2c5a26f44338e870256004278cd63b1e1b39d42f980911e1a3c74b9c80e71e313c76849917d24e20ab45c84f19ad6a39d4104973901c24f549368b211b4a14cc490943d297e4e9460f972f02a217548034bd382762f4a786c09112aa03cc73a806112e251ac0478049110246748be8f8b232640149d2809902a2055c05b4881987e1d744404ef5a7f232c273cce7906913bbe3068609059d3ba68038325236528563af8a1c9303425437b90989217242c4c047658eca2852773d64311e93b7e9a283929db7538c0708ae69d8710845194ebb80c65b52755c7810ef21c8a74ac6dd02e2533a743c9292e710eae71083aa9d0325e4934442f885e0fe22f6c57b0bd9307e60f8c269a4f1e6c6934e7d8ae618fa16bc00719260b5c6234e7b886a058a73cd4390eb90ab600390931f160ab48b74e77a896339273ac1a5012129de2fd8a76986f11b461b4cd599aa0c7c189901699ab)) (q (ReplayFast.packedGroup 6 0x2ce455f8b371662080439386b7142104b662d890f1fde184c4878cab040649cc3c6863d0aaa22ec7f692790e9231d46c08d8526ba04b40ed94068e93155445b88c91ce21adc58a87690e9139c66c18f5f18ed32ae59a8abf166e2bac2ea970509c639c2487d2730f1a18f430983410dc2316c4878b33178a35f432b8d2f03fe1adc513814b1955243e4878f7a98b714cc590490f840649cc3c6855511721fcc62d8ff51a6605c448790018a6635927fac20324e61e342aa88bb119622dc46488b911fa329c22c8d3106d6526c69493f919d5316e5d88c5b17913dee55f960f166d172e31e85cb159a3fbc28b8f7b08525cc27f7cfef16653dee7fa8516959b0d0428b8f7b16425cc42148c27178a35f45668d7e9ef73fd46978c27178a3dec6be4ff58852360c6c0977b1851172e31e80190c26145c5688fef06923fcc2678b211a5a1d746d2818516b625342e58ec09fe7080c4bb8c350aaa22e445d8fed0fe649e403c94dd0326076c09695fe9fdf31c46bd8bc51afa01e42ea82f31e0d3fb65e38b7718da39c45e44ad18c260d043708d77156b2b4455a8d778dc22c846bb8c27178a35f4566c51d03f605445668d729aef080c594920d06ee537c28e8d7695a334bc6138bc5163235f255ac6e1165248341718bc888b72b4455a42d988b60b627f5cc7718ea31c49068bee9f473e8ca864dc78682371a7e1c3411f853f9e3cb86fc9fc30bcc1738d1c93c71aec63b45058a0a278a7efcb431f4d30de77c917121ee093461b4fcb88da05948144fb98cd62cd27c9c03900863ab248dcf9312353ed61999572879f0c541e790849f5f0c84a8991829f575174956956081df106420b80ef25bd3e9e84c8b9123053e8e9c69799123a5bac16c4c37a2e23be48b28c3721ed072e0f781e903952d465a892e7095d3e7e79a8f71a11e467c1298f0086b72d0c8d741f1866a0cdc1ad81f103e93bae77583211e8609148944eeb8642094c1238eea9ea73d4c7b883171d8e417c12690a49f3b360c6bf84231ab536b6a8682372742019420f49a195d631cc2148c7092ef26843c987991b5903ae0758976883b019420e49df83fe277a7a9d1111ee23d4a2a3c54709913e5e871847521d93e4e0e381c303e93dfe1a185009efb0c7c19090389ef30054aa3426d8b6a09b27bbcb431ead0d6e0fa835b061d3dc618983211e2a094c8e94f6b977e31ac03c8b2c9ecf1dec2a34f63904a132c3bd87648ce317543384f5f8baa39c27acc733143d3d5e8768b91242d3d4e76c90f1049a41c27a8cb9123853b1e76c83171d8d3d367a68f51062e5c3a7a8d1d1062643b27a6d1f523720c6c85a45478f021e142a34d498d4e0bb497383931ac62cb42148d608d4f1a9c0dec1bd21c20c8c7ef436d86da0de46a445158e6a14527a5c01d2c493b6e76d8c4699a70fb46694f47ac7e34e278bcf1701f63e720b4c1691d3704040818e9a9e773e048b580fd1df1056e00b815a9e63075c3454cad923e1a2a198c4f906621332508c79314224aea57ac3591d012bbe5fe837119592b4657a8aef05c62b424ddc5fb13753cb679380fb1f590996132839e88bb006422e891e98ff07ec5644265a56e099263dc4e31aed2a5e5b086e12e9a2eda532c7a927051b0e36186cb0b191f2e54b858d0f9629925bccc7b16f2136c63f4f21a3ea476c23a91ec987b522c61e49d5965a35842128d4e903f275440f4f1f8b4e548a78cc5fb0885027eb71809e9deb0fb44674edb95d602d45f74e818c1a1cfa73ecc730c3631da73ac13f0619048e1f5812294932924638489b8966226c6b58425165d385620e8a74830f061c0fa4a5b8196296a702ca030b193676a5c88549abb17048064a01af760fe2274ca0109d134362d389ac99633c2476282b11d2d31b65e385d51791296642b86f714b130f6b9484ca9877186c3c896dc986f16d493f4a2d945a4f0a5c5c8252e52020a59fc69d0eaa25fa525d45d255a209426284c70b925ca22c1c37515ae1dac2c14a338c8a30c2510c0e52d85050e0a18362861f04fc18749a3861a4b9c991493d925e105a288c3f90a22292a3b1c5811cf90eae9d28151183d099e13383aa8e7b194c00c862b119a0c4411a85cc8e270dbc60241bd864206f2353c6a721611bc67f0913689c313845bd46d388465ea2289c513219116c62388faa8a27430c23890c08a0b11ec23891d885db3f5c176411799aa42da047c08f2e4a017c04880471442045a16bca511869045e3788091022e141404881a5011e011c93694cb03ae24f416b4505a65614141a4808f2e4a018c5c54505811e5c940318091008e57c41a481a50be61d749389005019e5cf2278cfe320a60c8481144698cc6402208fc56f2709045e068808e81773c647ea408f811e02ec1f280bb012210fc05d8091023e11a408b96230a01045e08b80bb2c6a024208bc34908d2024408b94230da1045e04894231cea02ec21084690be6045c155948b167e1aa41998467186e49c454f8c7f18fa31ec64089a288d302442349635017513be77784c288d302ec23480912e8211a41a48117055613bc1a74469822e0aac05d8e750be60244038843f06921084a29875d2916001c3b1833326ee10e66238cc10baa32fa1c3d62f04a254ca1a9c5952815092e00395ea822f045c047d26d136202ec048811f0092023c0e189f8822f) (q (ReplayFast.packedGroup 6 0x16944bd45c383ca276a2c4c4dd198d13863cd8b8e89b31d0c57f8b07084e331226ac37706e63152269c15f02ba00ba0a1c30d02860c2a261c1370999130623d90e685ab0b54b614419862e4212184d3670bda247215ac13f061109be15a826f2e463f8a1dcc3b9190a13545c043b989a6138216fcf5322210b6619b8a1a856b130481142a3984e308c26c8b60851b20949308dac81df106ca8680ee80cb105c20c80651739027689c9107231e02748cc42739dda3dd407e9130842b0fc404141cba55a34b20d5c22f04e503068b886f722e9020e04180c10343097404740c18106030404740c99ff20a8c84340c7ab7a15ecae240c18c7a03041a380c701a208240418087294a162412b85a92caa4c7c3be93a3056a068401283eb1d0d031e31e80c1068e1b4429986130a4e0d041a38517051a35dc1dc40c18682020c16c83eb0396095c06380c1041202140438019263e1dec3bc877d0b9a0bb406482150c763a1c07081ab2b11030604182d907d6072c10480870032030415a8e87004a04ec0d042d9a6560fac0e580830c7a0b6493982070efa0b7c35384c32a290b7e95a817700320124a4a892100ba276c67d42d9a65651cc14686a6856b006415b860519ed085615b8019027e1b5c13b83088397020c12b81cb008e0ad416c8c4502ed072e0418257056e09c41f582df266e53fc10a949503950b7e97782de898347d419290b485bf095ca34947306824cac0bb95151e3905de00b8176830f12fc25e818681930464089813f019106861c081a12b11072e16d82df056a072a22fd01b064a477a092d17f2a264252060c0c11549031e041808f068e4cac06380830c7a117c2e184c10976023c04380710c26140406883eb068226042998ea91302082428084cf181a049417e931f0f1a27749d294bf183e190c0a887ef0fe239e441d88c91f2a189469e45c389fe2f44af6445f810614a499580c70106023c31e86130a0214cc1a0828d0a0214cc26783b98a2e2ad437042abaa2645fa063c0c701060aacb3591f08557031c2e1808323e21974553801900c618f4145808f01160904024894d08be14a475d877d0e3a18ec30085c3129a1a7c2a381e70e361a8414582ab194a0ee4590445f8e3a0ffc155923b1f4e117cb8c8d6488bf115425743b988da0a2c2558e3b2a263f5484283150415031e1dc808307d618f431d862d0a860344b5a808f010e28dc22f82090cee260406380e129fa3aa436b85c72489117e06896b5011e021c51b8749041219dc4c080c701c253f475486d70b8e132422f90d30a6d1d260b295272d42081401580c7142e1dec2a3469b8f9a4e2c6df43b98106023c1a383eb0106018c31e8749294a047c34d869f076e0ee4264876983e641a23a4c083011e0fac031863d011601242a183410e922d44299828d1e6d1d262a18d488e4b11c44fe471d8b86556a155c2ab23e251a405f40c78a92031a2bec25913590ed6b8580ed01e20ed222dcf0b062e3bda1e6c57d06c61cdc186429f89225542041d32b010504b684c9107048a3c2a041c3f71532020c3a4871d068e116c518812d2c1212e2096c0830e920d1c38e92730c7a0a7c3a4828b0c7a020c39083470e3a49cc2d189ad025a0b5c7df87250b9e184ca0c876911de0fac1e68d828e9f41b4776472581061d2438e863d24e60d1c22d86131f7e2b6c59a8b3916662afc4fa81f902a21e641bb87250e9e067428e8b30825b338c0964749810617cc22d863d0c261d24299828d15a11d261a08b330a2e2afc59b8f7b09c61d224eec49d26261a9a49bcaaf126e33fc5d54937955e2b8c689445b810618f42d1828b126e1c8438b871d06860d1c9398381181e28c42f781e708b65e5440f49378be61b445a18241164214047ab416982d23cea278c24904863b4222dc1651c6a2204278412d825a116a487c24f17211dae2d1811f0bd51da617382f31a2a3f82376d16b23460c848474083a656020a2e5ca2f21e2575476c43b198ee5b4c63843118682283412f428d868e2b320fbc6e11b56195c54b8fcd1b4505f64f0890a825b32947968b91051a3b4a041c08301a22a62041c12d01aa0f8c06980c507de0ad4057862d0c7618f430985cb053e020ca8a89a10762106c760950d1b5a0d0c3ae4083853e00640418343062205f428b8feb1fe63b047d18c3e81070d243d2838103ee079c04145cb86820d1c56685170dc235dc2e58d7d17920b1461545cb8dda5dec59444c3a92241a21e6cc291a060ddc1738f3a825b18b431d863d0032184c09683430f4a0d1c49b9273070207dc0f381e9053e020c210951513423b9c1d884cf15260f3421489dd178e30a4681807906ee0b9c77c43cd957e5a2c26c84c3079a2cba1d8c5cb0852360c5e382e31851020e14f80190ed2133c0418a92853f2ccc3b58c7081071abc2678937121e277450884df09b20a7c6148bef1842308c17980790986020c78083b10889284614f8b6093bb133c5e58d83185a31dcb4489a700f20bcc0a890e529521264758490f95b60a7c59c4769986a1da4599876b9af6309c5e28d7f05e601e41bb8ef88ed3172c3b480790ed61e4c7cc942102a230623b5cd8313ba34d23b4cbc717962d84179837718621dac60245cb95b62ce41718abe825b18f430985cb18b604b43a4c5250e921da459947498e921da67788ea48e93) (ReplayFast.packedGroup 6 0x47400c80d915ea127c25492ad02ba0d0c06c8209034a271c0b0868f164658c409b813901ca039c1c0932b0ef61de46d48111067e020caec82bc8287036410481a501e60c442a18415028607240b0868f2c6204dc09c80e50702508c3bd87790efa0cfc1b0950d1d860ec220ac209080f588c1a44143811e04a2088c14b034a04440a1431181b2127c0af9313287e072497795f30692317c27d87ab263d057e247952682872dc40a18c4c82bb023c06c820902ba24a408e812082873144627914b0e3904466ce926681b30824b118763009a0b040a181a50be603640af81650a620c4206cc1430ec601341048049024203649478fc90a9204a4972801500260694b6195db1b223b04467860d034a012402692e5002a2f8413084210062052c0798c5316e231446208c490f2a191421f8c4f09c65c14a108751116a05c498388750c220b2c08884068623057c3b1814302ca149c026804924d205945f3849f025210840d28a410efd050e024804d251e082497281a5068e050ca11811f082a0c423b1c04900a206940418763068e050ca118a1c8ec757cc0d280510106184c0af8049009a4a3c104812908424b94a1196e9141610fc6768ec11fd5057e024804d251e082409492e500a200540d2939d02be2bfc58a8b010ec65ba4a5c8a0b087e33b47608b2916a30d0c6074b299642140442a8f76962b0d1c368814296030694026805115fe057c024939d13ca04a421f81a50da22c842f9850124ce290421c8c81248d2bfe04182c095eb124ca934a0b941625f238fc43501a21c7a577c00717211d863ce876107da59a2571d27b021526be2df9002935726ac571961d24e232924d5c1a1194a338c4d791af1356424a571ca4119492b4601e925a959b00dc809441d8e2a173211fd561083a08fa558ccbf15fa10a465e4a99a2be3bdc1299084940b3d5474b82531f1926ce94c84391e0d16c66d085b11f6513e65f58c2a8987130c27c44c1868e050e260812907ee07042608bd9169604a46888143019e0594104854925fe4bcc1a085272ee206946c58d572d864c4c5588d2d136513061f581c1034a362c8a48435087e10840a1814b048203cca128a99023a4a3c7e48acd03625b042998a052d863c7c2808b21268249a454b85250a6a4c9c26384c1199a2e34665863b13491306260933b0f712b360a181c1023a06946c5942515322c8c142926915a1047602680cf02392a6612c80e5188a4d5c4e38a2325c91726b088d508383172454c85c906822b3457181c104bd2b8e2e49269159a17240948ad1887e10841a08d3a959b0b042e4c143009a034406180cf04121a3c0b0963102ca07bc0f980e50a4e0d04104825f1b8e0c4411085c912c20ad41148976823b045408e868e94b7001c65f479b8c1a0a120e0c2d125c5050e1a3814307ee2a620a1c1c1284a09640d291491b1608241a083810ef21df49d1814305d91c7e0739469159901a63cd92391eb201a20e0c1c114b604a21d5c1a507550cc6386871f0661117e22f90aa959b0294a224a5b83820bb4068820906820e0497f92f304be2d2c3bc957305a20d8a4b7c56f0ae625ba4d9c9b3159918062d58082867b1ad47d343358f0a18020e0c3eb038102ae19a80ab03e9070612f905b03810ad60038ae283830d04104825f01e650940e0928f1d224b9409082d124d20ad4a368fb4856b2b4448541c1a84a0d04104834704be108408a932b07021dec52d82b51a7634e459d81c103da30fa15ac11505da28ac15a833d2a05296e12f822f07d20454104821715de04fc52d4aef81e6242c0038b531216369c01c8ad095c706946508cc1197a2e240b58cbe95a70f942574ad196a63ca479181971d72429a566c1a50e0634ea55ac6a515ea1e2a289c0071a7513062608f970a2513c62788ee2955f1d7cad54aada3ce59fa2d8cfc50b61130626085128e034dac3804aa797de30ac2ea8c28954b0cccabc95bc95473fe48b6847722c90706b1f81c10b0239d254bcaa3262919ee008887307810d5e38a85f2861f15bcb7d40ab81560d5c33d830e952b3b1c18983211e291dfe3bf8c469527311c1b98bee86df3ce4768831b1e1d0db6549836d185a0dbc60e4a9395de330a50bca1718e1045e66a8fe5022d2a1e6c08c292db235ea2cfc59f25b9290678d8cdb155928de19988e6945f3b547a14975a51e4b944ba4a179afa17546bd41439cea5b0c0a148ada34a462c4569194942347345204a0d83f231fa4fec33713fd135626a8be893c34ba419b81de93bb1e4c2aa48f3977623cc76582431dc11d8e3b195b488031004844859522fd276e89a90949303009422b8dbe8dd7522c375497b86263fda116c22d28d125de8d7915d0636424a48bd39f122e0b6a1afcc9f17f232441af8c98929b13541ba8bf6927f2c045698af9161a2c2c49f8ab68e271ca438946cd8b521b32490cf3f1e220c6c76943b987722de248ec3e70f19209648582911e6d1e3631b8082821307fc084451596fe554428a44c382ce549c261474984a2095475647439d6a40941298fd88e3b1e644d2467797e6137c5ac4297800e0a5a32fc0071c89019693080648c77152c4bb462d819a3c32168c1ef05a115fe2bf8d3e85ab182416a462584362a1a152c219054918063bd865e812f081404b434d8f320d32039c37f00e517b63c28a948b9b)))) (q (q (ReplayFast.packedGroup 6 0x98c15383430f59098e1fb862b0f9e1cdc33c867f141e1a8c1f886810c6606945be81690a66098c1c981c7070105a61b6802902d1098e6a08cb9165a33f4131800704e51f3e33f85a3003227cc50189430be11f066718aea8f5b5dfc7a58d5c8ed316fc04f8af10f951ab635685bf11991ab62df85a30be21ab42c0867900321c2c340867f0b461a8c3e587692e891ab633c85bf0d020f7c04f458f83ae2512213c5ad0942185217bc2591a190bd6003824f25b90b6602884a3287d02062d496d72ede0b3c50e402da1520bd4022803d23863e6c01683f523a900b617a90a9005a474c2ca8081221616d412382d92396198c2ec88d511be42a401e8f9b008a470c01691d305b2472c8b18007257e109a17ac081221600b48e985b52152091c16c91cb22c601ee00389bd2b3500b6040910b00f63c5402b90a9048a0b648e5802d2386168417a9646805b5ef401642f58206458a03dc07b14aa470a03dc081221642a4b1c885b103221948b1402d805a068478a402d85ea4064040910b2152091402b807b005a470a03dc0812216015c854824520320b648e583d9238e0fcc1f88f9b23aa03f4158807a805b16840ab802c85eb458c040910b2152001c12182f52a26470a17ad0190342020488590a90486001c16c91cb1e2a040c02b83d9238e01ec7cd83f523aa17ec2c7407b87120104107809914be1f3c3e887ad0f8201ea16cd16305b20fac8ea42db80924a0216cc3d307ca470c16c91d307da42a4040910b10ca205446f80070b42471c95e88170faa204442e881b04863e6c35688e12b8e0bac78a83fb2bc25b148e242d98102442c854824305b2470c1f383e907a247547cd91c70cca295a16cc081221642a41218aee8103458c04091d305b2199433591d507d6472a16cc08123a642a42ca916304a20b648e1800710d6205c42c82f501e60bdcaca82da85ef02048e990a922c6094416c91c3000e21ac40b88592d5a3c5216cc2f723aa0f9c17a91632396040416c42f785ea42a48b1808123a60944003883505ee47143ec91cb020256847cd9291084d1f6641a90a90102474c8b182510fb23e6c60d85fb07a2471a3ecc3e910690bde8b1883505ee472c46e91c70bf642a404091d304a2306c3ec42f791ba471c85491630102474c1288007257e236c17b88e291bb0bd48b183d1239604041ee8f9a906b42a48b1808123a609442ca80072a7e470a17ac2f505223c523ecc3e91f350bde42e88192f32589c1fd800885eb01c417a8081098242a48e99163000e065c8e292cd10261ec440a88df106a094417b91d52ad2159455442f7800e2bf417b82c31b8d0bde17b866104290bd6854808123a6458c0038197238a4b3440a883504a2543416182f48103458c3ec8f9b04b6020478a406d80da26ba356cf9b0d5a42a212dc25b011d20c6003890e8fb31f641f991c28fb309648b1808f1e2a001c48790a88fa7165412989d725991eae2ca89d7111d02068548007049e02047a846ad94be471a040c7ab0d5a475407d90a9049e001c04087c30fa6297c1ed91c68f571ab48ea80fb2152093c00387ab07e2470a3dcc72126f91eae85485a12a264cec23681530362059480c46ad81f642a41278007006e166cac688170faa02e400592dc8a8b0fa434444378d5a267a213c3dd238d0b6ea06901885b30fd47cd42a9800e5722148c257011d07164e3805d0026170c0e289f883e306940688cbe81772cac51e80ba811b023c04680ed000e00640d281d703e21a041a4871713ea1c843018543086e4a6457989210ad622745ad81e7282107c607681d70a89023607687a9034a075c0038343011e281c0468ec106664a6451782512f2e3b62046c0ed011e023415481f0811b168c07682db0f52075c1a18a07011e0a449b8808c83e3168c34087a9000e00640d281d70d4a0ccc16c81f103ba163410685bf1c290a460038bfd01da1a040d2808f084e052c4e38b23278651940ee929305222c0c5868b0b156e05cc26d86db0f1e1adc0fc952c884f03b404781a5000e4a645a942db81da075c047842727d63b0411a843305b5109e3d481d70686168cbb6941885b7075c3ec932b0686001c5f388cd058f0b1c52040ed83ae001cb7483eb0efe326c3d582dd271a254416d80ed0686399c0478427143a3cd4ae284d902fa14b49898542884f1dfc64d87ab12a2023c0038ae518a24e34624842718aa0d0c0ba83eb143a1adc94c8f388f57023c302897d0efe0fac0038c471e6a4cac0038ab08eff0fac3bcc08f17a91d8e0038c4683c3169438a849d0c2207823a9c099253a5074a02471d90624ca2347d239147118a6b8284e32ed118463ad8755141e38122d8d6691679117e7be845e8a4300f4aa98ad089e300f401b8e96891f5534a0e95b0886f24d475544158b621ee2203c1fb016a4dd206cc0d90d1d09a6024826883e307c473a43b98ae615bc46e43038f3a16943a986290cf20c0c702433fa8d25e02188d085137e43d215ec43725410236760824124e6504c04641dd89e24bf20b4c16915f906460ed81d503ba06220aec0790287023c7824139811e049a09bc1370f32322a09bcc870f2a322208ec4e3040214840c841118412101c0a1811d0032036457a8209068604e4a1f957502ce3de40b2893b13de04dc2a480e518be4cacbb384fb0772562408841398286) (q (ReplayFast.packedGroup 6 0x11860779514800316ccadf835311a20004b77445d8d5e02ea22bc08f1d6110ee09c939487571cac26143a38b324af200bc01713010af63d382bc869b07f450642678c621802044c1a50111085e5738266812f085c04b433184060d3215bc7e30d3508a610b8f62842718bc39e41f9827e10ea0dac65108b9027e2df809e832703440a2c1a50582022415b413f8d1a014c345411980a2125c9c540c38f22311cb5b96dd18e2146463740bd965a357c65c8d672dba3082044c3eb01120fdc97740a3893e1f32044c21507d61814b6194bb2e710096012808f010e02140af8229014606949d2842111ee1c0c0448511000e027405781190226033c60f80c3005e051415084cf28463e741bc808f04ae068403881f5027e066449893a71432084a04ec7ff07f10096a118229011210840d2808f010e23dc230802529721c0c0038347297e095cb748f9d010253f435b8bdd013a0f8c7c84089845206943818007014612c421080e5011202f20afc193074615dc02580a30842144405181932a420e8c2b794fd02be572c3738b21098e1bac4a986a882bf064c1d1856f29fa54840258229014606840d28457099613340af808f068a4b9c79482a91215064e0478347011e0cc41a081a5011e095c0428465009608a405193a5084201c42998c1f03f2144422b83b72d1e15e42bd93a304121184012898107560a1426795250946064c3f89301036a0a5c38141b5815e044c73a81f51fae06d2288ca4f12a911963bd931e88c329c474344578aba132a114c08f068e023c114808701a2115cb0c82c088af028c047808704520cc404281a50742108429994bf01a22554a118e8708c2115c36782a10756128c0f886b71f390cc60d288f68453023c04280d108422554051822905421e3415d8be3015a183c2888e2106621402150c4c9098e171c1db4229884203443c684648147023c1a38d2d034a52fc9d280710b920b4c051939d0a66446c5a182a1254a5362051c1a5011e0d1ca5f85c90db64e940b982d31a5a13fc0438085041201c460f83ab03f2028c47f86af045219ac9928a86845340144bb81479646189205ec1a511ea172404780bd0032021c12b93a30f0a051c01280c31d0d051e04780870dae301c0c082290e3213340a3928112150f765e28b55157d0c762368ede85eb2cd468182e718e507c680582f503e23fa217acfe92016093c12887c083e3001c3b083e51fd20fc453581f103423afc82485a7063a15f47f8900b00ae040c17a41f183e20fcc7a741f183e23afc7f4804b20ae0f7412082472be23fc21eec3e520920f7481f90571fd21654533900a87bb0f6c82c90571fd21e0482b83e52092198c7f485952a2e482c60d41f1a0160f747a781f1020615120f8d05707ba3d3c1fa90590cca001c0f8831d166915161f4904887bb415c05780fb07ba41641f38071063a41240948fb887bb19942c880fb006602bc0038071063a376481f83d102522cd218ec5451d7e402c39b905907ba40e418e8fe887bb402c39b905907ba3d3c2a28ebf1fd223841ec903e8f73016417a43dd9fd2151475f900b049e001c39b8a6b006e496c40a88df20b219841ee92bd207d0f763dc83dd20711ee62a28ebf20161cdc18e90588e6f402c39b82410a8a3afc12482551fe2415c2e087b902d11cde80580070e6e3d3c7f483f50ec32e4481c47378c6e151475f81a50e6d15163e885450ec23d3c81c83e52016068482b8fe90b2a41243448a6707b640fa2a2c1a10ec240e41fa85448ec31f447f4876117211f460d090570f023fa23e7c25300b200dc566925b25ba1ce43e981ff10221e54ac197b08f833afc0d090568f5b1654331929b18351e06128900a8ed309040474761800e402a39bd00b000e5b2a352c0fd25b90d2e42a89db0dee3002029c3f700a506f60bb89c480a705a4029849f02ca05a42f480530a5a3032029c1bd034a0fc4b488052837b29f41ef86790d0219fc00c81bd104207bc0f9834b01d506f653e86790cfe06f450787370cf229f433f86a5141e14b429386330c6e17a434081a5068224fcb488824837b06940b4867f0d0219e42f486370c6629f43098501093a147429981bd0e6e29d20dec49d0e6e12745fe81bd19861d8466c920d19b91d8639393c519791cde00386a512151c8e38a8aa08a5f129431181650a5e56ba1c5c6330ec1084e8b9912d22da45948aa90f722e2084c2fe838b0d3216643f683968b871ff46c9429d8b320a722a4c1ef0b85130e0cf9460840b128c0b241a38e46128c10283a30aee15bc261943929fa5c7c0d18548898714b425180492b96130a391c1772bf51b9625097268dc741f42d2869f123d0b563be87850cf22a2209cc0e502710a963d087230dca1b8ca84862f054902a605482d50f3627d2369c24714111ab60a88bf0854f137c4c3427384021b4a0b4c6370d02150c1ef81690d0219fc33c85a3003229f431586a304e63d9c3b484c484e719e433f816914fa283c35283df0bc617a434081a5013e5df413980071a5a25da139cbe714ea294a131cf67098905a631b81a501220fdc13188cd0b82069400c862b126a1a0435687cf0f0219fc33c816925d209cc15385272e22006431589351a590a9e7d48d1884e75a1c3e04169919a17040d2862b0d0218cc33c873f21ae14940b442638c561f3c33c83510e6e) (ReplayFast.packedGroup 6 0x1e463c88de307d216123c8c3bd0b0a0f4473688e11c610ef66e483bd03423a321dec585077a0f9472743bda6a20ef4bd947818b66150429f824700b6496cb2783ae877b16141de83e91c9d0ef62c283bd0cd30f5c73643bd8cd2150429e85fb077a21cc40c876910d519a61578e3e87370e6c4348dfa87fb001c02285410a7e093c02c925b2c9e0ea2149c665052500262cd8669020604047508e9f0bf60ff431088db11c6217440c800924b51dae2cd87b88e274f7409f463b8a024012316cb4303e115560d281a1098217ca232c5f3045509ce3ce8ca2834f3dac5a940e782a20512066ca1718ee31cc0668aeb1342080c0d38c632f4238bc07341a7942e03345758203134231dc0d38da513b9069e63a88b711921ca463986b706d64cb2073cc47137226d49fc833118ad033663a8c77142e2ddc0668fcd154d033650b80e718c6069c62380cd0ed5069e63b8b770402369473e871281cf285c5bb82011b4a082463a8c7318ee26dc31d81a70f0218b421c8e7d04e6039c23284212c2a33444b944658412155445d88cb15ae119432093b72ece02ac1a44781800e311c316c1110c591dae047811103d51d860fe951d26063a9a3a7c4a127d9187e30f8cbe8e87001c6498afd05d632fa39ed29306911cde7ea8ffd200e3ac421d87ce8e570da40a2461f816a30a2010cb2d1ac635046af802119f90c5618a831703e1185e0039095055e46c22ffcf47119d1776222858b8a4e5d921ccc4cd26e109b62ca826c84e309c415c42658f5204fa0d5c64301f60da468541298356251205ec653283102de05b8f0904ca162a05bc0bd034a2cb405b8f010c6e18ac65c83f707e20f7c74b8efb1dfe02d41cc8c2110a214b442e8d6113aa1094491874e817b02dc7808d6307ee04a459684291ac2146430983f10a5614b46b38791010602f2132c0b70bfe359c7808f0904ca358c2ee932b1ac1099605b81a50bfe3c0413287a125464cac4ea45dd8852186c59680d11971162e05b8129165a184c780932b1ac217744ea84291ac64a843d082658da22d0c78540b784ca02dc1f581b11e124cac1f283ed07a614dc77d8e971dfe140c1cc80990bf6473a132c52b1ac209941f68e9684cb0fac78480b70e8210841f283d30a463bec77f8d5f007e17ec0ce891504ca2efc15987990b1517fe780852b0bba06945a58bd927b6446a2eecd61165a27542148d630c661e74950445d82ca3ac205bc3eb184214b47848c21084235841f283ed07a614d477d928b1d2e3bfc6b383970132214405b885d0406571c9d893fc883f4f8c75e4391878e107a180c45d03e10bd623d847d03e10a6612082f505e63402115c241011e3b020fcc75f093a1c5c0b4876a83df04ec514414583f2406c1f98145204a07e480d8f4903de295475a41ef9fb207bc813822b2b1a3fe2115c8170faa07bc813829920423f6415892cb0016166c07e92dd1fb2093c7fc42118f5a5024a8b4145842240842e781450e8607bc8138663060108460f790270456173c0a287431fb207bc8138391203e17ec1088c1b1e910e460fc83d120350c067ec81f9203607bc81383d907e6407c52b8f48828b3f640fc901b028a07bc81382992042198c1ec83f3203e3d242fd92c11836236c120885d07221774ae3429983f20f9480d422b8cca3fe2108c1f907d2406a0fcc1f9204a07bc8138fd91ff209444b14179848e16dc02d8045042216641c29639151a51445c888510c2e0a643d7881b0ff2213c1d695e10456503c1808179105e5a6a0fcc1f903423ad20fccfd910623fe20a2c1f901a205140fcc1f920363fe40038fd90bfe40940d0890f1d6917fe7ec8ff9000e07e4774901a83f306947fc8007197e3fe40fc902103de409c332902503420fa475a8f4907a2407c4708fd883f306940f790271ff2001c3348cbe83df3fe415483eb204217fc0d283f703f207ba2ffc3f71e920fac8108ff90202001c1548afc8bbb0ff480e42a987e21e320fcc1a1025107be1549024822754d4abd84db2b7d038e31a868e81c319443d392a12e6604fc93b81f907be0d4449e40cb81060202054d1db23e6274485a407d834a01f41458d39144203940548d8a80fb0a2c69c80e5000e045407081ef00fa423c84b90950cc6164489180cb06660b42065c1131d8a425407180e101e6417454d80cb006a18947ea407d800e10ec089807d1e120abc77c443b8b3616548d8407d851634e45108579000e044c072811503d21cac2ff807d00b2015c8c691051b8e10ea03ec115000e34e439585ff234200dc07080e50226038c145861f01e601f42ee87be8bff001c08a82af22d60abc01b828b000e039407081ef01e6198c54d85ff2246459c54e90f68e57001c8d882af22e1187e12095db1d8117763d78037051634e4510857901ca25e400380e701e6094c03e87c30f8e237c46c85dd232e56645ff918c8bbb094c01b828b144216042b885f701ca038c08980e101e6198c54d85dd0c3e1bd4003828b0e821adc36784c12bb6441a36bcbbf02b22d6234dc389013258320d1c1a3040919c636e8fe68c6306c40b246058f1a0b02300d3dd0e2117267c780fd2341171e07d81031f8115de26b94f48adf0934a01455d81f637622a2cc7926bd1336ad6872102d1130ebc68ada892f164c88e427398d22ddc6d2827318e1119633888ed18ad))) (q (ReplayFast.packedGroup 6 0xec23785612a720f2638c806c828300ec22986730b3201b41fe8587073614f424881410ac211f43e084350cdd0506229867302821f9c1e4857500da0ff42c3849100761a7c1ca84bb2afa0fe21e4c39b007600fc3e8414180da0ff42c38491073600ec22986730b321a7c01f85a5028211f42b087152aa21d043aa875b140600640f1858d03660acc24787530ee2183c337414180da16941fe858709220e6c01d84530ce6166434f85410a7a1f043378fc72afa00ac0a09309079224bc7b3858d03c216fc265445380da0ff42c3869f08121f9c24887172afd102601d859307360f7c231866e87fb0e6c01d84772f7e22343da886d10ae49d43c8867283f31d7c0fc81690cfe19e438a86cc87131b3c08f869d0f525d14328878a841f24ac382414f8b4a1a143828a030be100ee01d85410a7a053c21885191aa5053e216853d0a7635cc28e853b029e0ff46f68c2702b235820a7c3e500770ff41cd803b104501d629e853b184e1464612403b812a00ec0368541094e0f641f8866f0ce60e2404c80a710e61f5c40c95210e76203c10782b12a2e5564954814f00ea00421fec06d07fa510441143fd873601b4a20840907fa37fa204c5410a7a14ec6a985191aa90ff6256828b00da12ac1fe94410812390c229803d0eda15040ec81d30ece166c6fd9289097e21cc3eb8e6f2ab112b603694410a8214ec0e18cbd086232da229c3eb1c990ff603683fd288239021fec3fd104612b43f384532ab912b603684ad2a3e203c3d6845390c221b4053845287fb0ff427b85c310ce20642ce87cd1c99170e0e387ad1c22096c6db459d87fa16740d08db68b3b0ff4712958d1bfd13de1fe8e4b2aba218443680a71c8613dc2ce83d51c99167672585911bfe00f415887812c3a384227bc3fd1c965574430886d014e390c3d788d10b6636dc1ea87c91c990ff6a20806c873701b41cd8dcb07fa51046e943fd9b9a13dc1fe839b1b9601b4236846f1bb61264286c52502c91146225844d0ac600141ce441d8d3204cc22843fd8d9237746e780070f723784036839b1b9612941fe841d1bbe19941d183d31bad13de022850c87fb1b2429e853b0aae148c6b9439b873611b41fe44bd8b260e721cdc6c907360f946e9439b87fa1b240368477008611f46ed8ddd0d3e155c1cd8ddf0b4a107438a87550eb613dc5018019097a25721cdc6c90b260fac1e98de10736375a2c2c66927110ff61fe8dd30086143636483d31bae0fac0db8de087fb0f9436443bd9bf6390a16dc3d71cc90b3601c80431b5d06deb038dfa80db0b6c0db87bf07da0f4c6f08dd70bf637ec42e88db036e37340db87bf1bc201b41668dd085b706dc03686c905b60ef42c383fd10461204aa2809487fb06dc1f986c8877b11d41de42db836e1b2416d83bd87e6208a16dc06d0f7e19cc2cb81b70d921cec022839d10a221746fd821f87c219ba0dbc1b700da1efc33983fd0b0e0ef42b084890e760b6c411821f0cde489c18d8776843f165c2a0821f0f810b6e1ec82db0cdd10d62868d5e877b1cec21a80af099e1f3c33783fd0b0e0c9404a831b09260ef221ac3d90cde1cec16dc5412b8e21cc3eb83fd0b0e00f415883252ab20b6c04a43fd87fa208c21a845387b219ba21ac5412b8e21bc3da97b9043e1cea1fec03f1d1106de03684530b2e06dc1fe803f1d121f0421a83d31cc510d60db83fd00da114c2cb87c1086a0f4c6f88493097f150429d8d610862353a21ac06d08a606dc1fe83d30b2e0c943e08e0287fb0f9425f81b700da114c2cb85410a7e14ec1dd95c710de1ed445297b907ca391c21a8e491bfe0ac41fe9288886b150429f853b0912155c6c48d8f086610d425d8b4124c2170c71243fd8d6e139216dc1b1023106de0db845300da0b6c1f283fd097f0f4c72143fd8a8237fc10fc5970562087a16dc59708f60f4c34b41b780da114c2cb83e50fa606dc2a083d31c864a240e1c0071c4906de3e9806d08a6165c2a0803f1d1212040db83d3038616720dbc557036e0b6c29a85410a7a14ec1e984350a46398c5a48c39016a4a2216dc5570a7635fa0e3c5410a7e1d120e1c7d30aae06dc2369557097612fc1fe82db0092071c0e18fbb14dd0ff622983d300da165c2a08585000e4a246dd8e5107fa380a2c2c5411c5216146fe41b78a8214f429d81b71b191f4e35d806c8b3b37946f8858585624a22229c7bf08a60f9472644538f7e01b42ce803f0fa63a1423d85850f823a2c73487d91cb6114c4168e7e8fb31efc03685851d1611ecb5388510f5e1eb40d08dc488a7150429e85bf08120ecc6a984531a9d1f4e01f806d0b3a1efc29e853b08c620b47348e7f0aae14346b947d18cd24c722c2c47b0b091f36430886d07aa029c72147bf87e21efc3e6806d0b3a118c1fb87b88f9f1b2441185610b3a11ec3e047cd87be0fac33745858a7e14ec2c247c390b6206439d962f10511f0605388692d711efe1f588228f730fac3644791814e0f7c3374669a59255722c2ca592d4d0ef6913877680db383c0368e8f0b0a0f9c72783ef07aa378c73685a108c50e8e6fd9287074501b670783bd0f22393c0368e5f27261eb2036c6691bc61e4472783bd0b3616144e88463048a094c7368e1d00da3a323d6c5410a7e5eb2334c5850f5a204442e8dfb0cd11eb61de80370b3638c4003824f24b5) (q (ReplayFast.packedGroup 6 0x13c2f782410036001c1eb8e651bf621cc40c886b1c11013e01d806d0e1e003400785610cc217a433e8019029e38b450789350c16001c1d18e64808f000c01d800d001e15842df806d0b4a006c2f586611c5a001c1d182da801f003c01d800300da16942df87150bd62a2c0298661003620a433980070746087a001c003008d00ee001803b008f003c2ba403b807601d4053804f003500ee01d800d00da003c2b0873b0fce09ac04a807f0b0e123425d846706321dda01dc12b0266071c006806d0076011c0a085610b0e1c6424684bb09f9011e01d801b008e0034001806d0aea395c7008e5502361c643b48045091a0244bb9808b0a0213f4709805500ba156c2ac8e27030e001c05f82c304d900ee001801b03a6006c006806d00c605042b0873b2e4a14bc12b809510521f8401d956310c90506aaa801a8267000c00d8e590fce55546e1412b8006006c03680750256549441195551c8104ae03a801b00da109c6db407f88ee5f044724075801a006c2b083e91c9100360a081b71c1601b438b807f0b7e16940db8133001a01d423e80430a7e14ec39d8db12b0e06342f8812b09ce090402a9585115106de03f8141026606dc6e185bf00da1694006807508fa1c5c6da85f1000e096a0dbc00d00ea11f40c6821a828304cc006807508fa06dc0c68db1049636d2099c14102661cea0dbc00d00ea11f4021853f0a7657e425e41418342003403a847d026607bc3f341338036555403f412b80fe003403a847d00861cec70689af036e380a03fc00300fe36e4006807508fa38040d081e31cb101fe001800d00ea11f4021801b0a7e14ec0c684e7114a215c1ce859907ee396a03ac003003604cc00d8075104601fcaaa8db680ff01d46ff806d00fe392c38b85bf00da169441182ef2b0e17c433086850cfa393412080191c4a283c003858d0bee110a03fc0751bfe01d4129807f03864b3203fc06d00ea003471b8e470d3e063401a88230a8214f429f853b1022205c42e87c5114e273403f84e709d63844005846d0dea488c721957f078a17ec726407587e6006a006c01b025601d4095806d02825104411801b009a01b4a9496311c8e38cc107800c8283072400d41339c820fa42ba412b8256050409941d387da15d20a0d545003504ae001801b04d637bc1cd8a8f04d637d423780031bde01b429f853b059a04ac6fb81d30b4a16fc27286f50be237946f48241000e273a095c26b1b5e37d4237806d0a7a14fc472885110362224226841d025637aca3a8329066605021cdc26b1bea11bc0018def012a006c036853f0a76069408d82cd1bd2074c27286f505de37dc1258de485df1694926426b8036552c036425b8482544a10dc53f0a7657e4a7b41d38a7a14fc45088a51112215c0e9844a83df092c41441e38496389a002c3ef1d09000e00d83ed03c6001400d88230ce6000c10f41e387ee006a0ecc037048a496a001c5410a7e16646fd800310ba0ea4428974a801b006c1f783d7077a3932002c00500da16b400d861507d212542c340058036003400281d907d215820ecc01b000a013e027874f00d9001600280a79046003e1f6801a801b001400d800d08e6029c007841d07da078a006c00d001f222c42f800500360fccaae85c31c950036002801b00da150429e853f2f7e1134225800f001a15a42b383af10c221b41e280a7288209aa0a0d5c11bcd029e00d80759bda0fa404a40058a8214f429f80a708de0504226844b000a01d20a0c5410a7e222c3da885f10ae0e9c1d4855f2ca5029e00d80a707da1582053c0a708ee11b40ec841d1116217c0a041e3803601b40f7877683b3006c099804d07da0724b268776826704cc00d41c780360fb4407413387da0252053c13310a21ebc44487ad038e5574bdf80a6826714f429f813308a1074e2b1839c8267222c42f87ad038e04ccaae80a7814e0506aae81c70282068400d8df70fce386408d959482831eb46d7852f00d904ce445885f038e1eb40368585014e04cc6e18db30b4a1c54bb641338b0a222c42f81c700da04cc3f0969f0fcd04ce02185851116217c0e3801b023604ccbb98e188267071c12d8133073e386a099c3ef0035029e6e08e1704b63a0a03ac00d0ac6260c1d4401b8282006a01dc4772f7d006e03a8519007601d400d85410a7a10c46bc403b807601d400d85410a7a10c42968c2e8077006c03a8557026600ec1cd81d31be2029c42e83eb10a249ac6fc41d380760e6c0d9847d1c7901d629e853b1ae610b403a851d0a763584291876d03b2074c3b3853b1cde35fa099c1e3026614320f1c1e31055083e946841c83c7006c218843f087a17720a0c3d3003504ce255806c803700ec09986730b32050404a839b007e01b498e846310a219bc444801b0eee1074107401b873600ec09986730b32118c33781e300da050404a84ab043621c435083c90dd21f9c38782ef0e1e25fc59f8a0300350f260998673073600ec01f87c32639078e1cd803b026619cc0368141012a12ac0f182b307921ddc350873b2a821f9c5c8825110510f260f183130e75083e74c8586826701b40a08095095654e429f820f0b0e14f41fe806d02820254adb87770266113444588a30a761bd41e484e50ac1083e0a0801900da1d7c2d4809509561a7c24c84092aa2143c10787e687fb050403680950956) (ReplayFast.packedGroup 6 0x49cc0b2816108da05dc056405da56a017ca4a805d1231027607d85e904e617a407d8009025e0f94236826b000e014c330824104ba0f4c1f6809d015904be2f480fb04d64f742f385e30012014c00c8241025e1a1410b89390f160f9410b8b2103c610cc0d283ed0a4604fc19a801f02ee083e1db820e842f1a145908007003219842e683ed042e0f9454b83930d4616342fb82e10c42238c40c821f10d63f8c24090ec843f3eb4a8b90c2842f0f9409fc66107a60684056412f8bd209cc07dc5e901f604bc10f8b211a3207b400487a70e36079c29585e70bc6014c00c82bd13a604fc2c685470eca5a3c4cc801d042d087e2f480fb0a4e04bc029821b858209e20f7c0192e8a36fc1e581f2825f03ec2f385e30012014c2f4812f03de2c8468c81ed057a1e9c53d871b25ae04fc4e9974503ca32ec46141ef8bd2014c00485e30bce03ec2938d2d07da29ec1f081ef03e75d1426481f3110907be696801908aa16343d489d2825f0fb409741ed887a2c82097c5e900a600242f185e701f6006453d812f1642346415e87a72e8a04fc371891f0d56242a097c0530bd200242f185e701f659a400c85271a5a0f84561858108aa2d6c0f6826281f703ec0048053235a1984120909307e63e2c60d85fb07b2464a07dc009200a014c8d6917d212603ec2d080090cc209044479513102a11b491d88df2ba607ba07dc00900a62cea056c00712be544c901921513763c9a02cc5e900b234b4004805316765ef44d540598012179c02982410032198402c91ad21262cec056844304ba3c12056c5f70bf617f47b39193226602b44d5877300a236fa02cc5e9025e03ec2f18053001201640f684c90ef64a8c1db801f00262ffc3c3816083db07b40f381f304361e8a07dc059001208ec2f48053034a0064330821f03062c84a4a846d01f60604269804d00a213e437584ab0a622a5c5e0898d0cce262445f85170926214405a87af14ee235a07dc009043e060c2f481f303ce03ec02c85e700a6178c00c812f2e8a098c2f6892704f609e64678be6843f00242f484c7025f124c59040fb80b210ccbbe405987c208ec2f4805300b20cfc3ff809d85822f9a02cc0090bce17a42f1801900b24d54307826308aa2c8202cc5e900a649a415d8be68013002412e85e900a60904330805908da127c244849d013a087c13c8557152e0fb41e98e910cbe496c4088817102a22243ea88df025e0b3416d91811f62481407d8a5e85b74af41929206859b40dc95e902c84f3087c04e8059093e11b40298241059a544c1f68278859b087c04e8059093a11b400480530482011454b943510d60c941f6890c843f02742ab80530012016424e8489093e11b42f4821f00ea422484b8fd5213242441cf8851111221ec4ca421f813a0f4c003809d00a6002402c849d152e127c236825d048219841f68e91043e0e7442d87d7106e0b347b290d92ba23b5a166ce91000e569c7678f5d01f60bea10fc0071d96431c85e855d1eb506d601b8d4c825f3adc792812f1e5502762f4827300b2127424f80ba80b30b6c2ab85e90f4e1c4c004824100a60af496b813f0a5607bc02c8fdf05165dac69c4059813a2b7c15d8cb919820cf46614009801210cc1664009836a49bc12e85e700a6090433083f309360f941ec928300264d0402c80090632233c10f4319820603ecb8389bb1f6d087e10f80fd23223c64847421f9f0e3c647aa4009843e0c642fd839b00123a5c60d8ec487373a8c60d8ed0801304040048e9286333a8479781011dfd016612e8e9100a609043308059043e0e6c2fd83191d9a306c74f439b84ba17a41d38efe863329cc7498a3f1da1016612e8e910bd2090433083a700b2422c7c291850562166c6ec405980b20c648468f87056237ca18cc5fb11063e2460d908e836b49bc12e85e70bd2014c120866107e60e8c18c83a90736122c941850109fa3a4400a87a7087a09ac25d813f1e1246848c681b51106465a1d4c49b07ca1404177826b1e110c6618c9008874f09ac28043a38bd2014c24d85010a5609ac0f791b48737014c0d2839b234e126c23c8b2c873717a418cc26b09361402177c5c70b910b6e2f48500825f04bc34a887b089d0b3602982af8f524a82139c7a90e2509b65c48cc119423db465e426b8f4e10f4389425b893e056c7a2423b8bd2179cbb6421f800e32c210dc4331109083e9338ca5041e3d8476990c321d6433407d8f3c841f2e4479392151e5a1dac8fd414d893a1c540a6830f151505360a6852b03df17a436841e384e61b420e9c715118e362c8a481e0838f3424336418985e610a4101879700f2138c69b94c928421dd40ed81d50311070e12782491fa506de4fb823a830f2e4484b41418032247a099c2c30e9a2492039cfd520120abc0a24003800601ca095c003294d03e600180f88193000c40440bf80061f92053c0030fd10256001880c80ff001ca19407580ea2c7c8444075808a01047fd406d81920f3c4bd8fd480cb019412f405f80be525202acf6b016d013e7ee8ab6808f1e644828bf48077075c9f581691e61006e53a81a50e05003e3d0870714361c5c38c85a900321afc48f8d26801b11bc8b640058b4a283c2c6400380da006c01d800300ea1b940534003801a003c2b0801b000a00340078e2d00da00ec2d280030b7e00340078561008e))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc1af422381ea001c0f7817384462c2a002c0070032054c0d3932b03de05cc002822395f62c1c3cb821b82a20da4a13400580f203d499581ef0f52023c1a4821b2f2600142808531044500160eb89970b820ccc0028920844703d41a88349011e075c9cd8223132e36541998a9484470d44bc9850109fe519c3c5851d0e7d086e3d481d727d61a1c3f5808c82e70d340f780f503ae001c5858cb519c2332403c80dd03360dec10d817102e632a466b86f305c60da43218ce90fe20874980891119b9087e003937883df133cbc8800701ea2f9a0d3c007172a001c0a98b0901ea05d464d807903de51dc9958cdf1cee13640d3421b817e587a0f7c17508424cac0038cdf1cee069e3cb81512841054e00381a502a64cac66f4153800e06946598b9501ea3394271879705c60a9cb70404782a6011a0cfc005029e1704399978282430fb4090412b87da49a207fc3eb270500c607a87a504820e0493981e9006203fc115812b138e2c8c11e94d5122504ae05d954f00d903fe01887a524e603d438b8241033e09040478827025a02eca46805986421062018c7a5070208240f2927326560064120808f01ea03fc39081a719c600c41ae83cd06c64cf49ff92e702b64c8c1c6897d00b100c612080f501fe069c38b87a524e600c410d81ee806303d407f812b0e2e1e94939803117c2086e59180ba806303fc39087a50702079c0f2878306c24b9c8728241011e03d40d388270e2e4cac00c844101d23efca6b92e70482023c671812d0dea23cc3928031061a2f4c40f40318d220c1c01780310d7a0c843a3909682571c5c3d29273025507be3d289f528321e6a0d3c7170f4a49cc0cfd77f0257271c05d40ff8f4a0e040f28241045603fc11c82370af2007400f8285079903fe120822b0f4a0e0410481e524e64cac00c808f01ea03a407f812b047a007c1e68d9f04fe27ec526858d03be067c2eb83e507d616ba095c0ff048208ac3d2838104124cac04780f50b8a04ac0cfd5ad2a2a3dc2095c7a507d615fc10f40ff8482067c11540f581fe02f43d28241068604ac07a9469033f3b9c1e9828c825710cc26692a281ff02f432e865101eb0a6405e8241011e5cea076c2390455036601f8039008a3a4a05ec0ed0f4a090406c857f017a08ac9c18343047102f606c801901da15fc3d2824106861c2c05e8d2b0d1627d46ae8a4307da1834160805e817b1c5c385834301b217940d2801901da15fc120808f000e1e9405e81d71e620fb494c89f514861cd450f844116a6104c0a580f515f22bdc57d822305fe3b7207ac00705ce03fc07a8c91170a323c64b837b02e2067c09540bd81b21e9405e80ed01b2069c3d292730e2e1c2c3908343034a15fc120808f19c6070c41f854303ba0b04069821b25ce07bc151815107e62a7a10dcb530206063455f41a78f4a49cc38b870b0bca00644e381651646069c1f6867d057627d45219400834f0064345891f0582034c312835481b303b4120808f0f4a086c939834301b206fc0d389c702ca5dfc16080d12d7a345ca8a81dc834f036438b824113b206fc1a1808f0476070c4d685c12efe0bdc5c583b9003e0c74af9846b034d070e0e18ead04863aba11dc0d90e2e09044ec81bf0686086c3d2927301da023c11d828104962d4c354818d178d092e186949917a508ee17995f301b21c5c12081bf0f4a49cc0478a832d7a150ca8a81dd135a0ee479b40d98f4a49cc120808f01b2092c11d888104bb1d2420f424b84560d0c10d8241011e08240688974848b055c41c40d984560d0c3d292730482271c0b282370476082407280d88477090404796bd14c63cd210dc7a50436087e99583810412111210dc3430482023c003821b1e6a1c5c0ee88e7135a4bfc1dc929906dd086e003932b0e0503b6120808f000e086c10f823b03ae03b412287030a861c343ab42459e6a07742d1857c8477085410fc6370436075c266421b84822474046852b28461faa10bd235247a11e4821420f8fe21fd498092791cd50326a2180c883c71cb4384418183423c1209fccb9016a2cb2061cc7318ee2bac0618bee81f717540478f0680a71944327864d025e292411585f10e421c5c67180fb025a26240298cbb0dd63bf444d8f02825f002412f40fb8ca20ffc0048a49025a014c6ea83ff0ca20024524812d00a6193c32680fb20ba0c6c87a8cbb0dd6226c87f40fb87fe19440048a490c9e1e1412280fb2e8a226c84840fb8ca229241228019123e04b43559085062e209a029cce30bca006448f85e10766014c17288f308f62752062d39b0b4a1e741818cac815b2b8c474409d8d5a1b5a035cebd1d6e092c756405f969a0a1a02cd2691139014e00c891f0ca24d040358998802b34b43ae8ef3187d0026004805f0bd2014c02c821a8013016405680530f4e0af40048015087a274c573400980be027400480530bd2031202cc05f013a002402985e9009a0164062c43d0a4e14b453d82b71a31016604e804d00be002402985e9003234b402c800717ce0354062818101f610cc09789c7054104be2f4805f013a01640038be701aa440a07dc00717ce03545908d2d003229ec00b9770815b5ef404e405f813a5ef412e87a900a6530c02f809d0bc600241209273138e083a02fc7a90bd202740d280092f22016438983d707d2013402986610482) (ReplayFast.packedGroup 6 0x49cc17e9256810b06948a4855528464e6a03ec02526562f9c03e8c470682097c11082b5004a4cac5f3807d188e097c0e080f3010a021c84984ff0a0214bc25084b100ea02240954087804a4cac5f3807d188e0704042825f01e6021c7828197231202266e394f32f31021e0e08341004a13fc280852f091a1284258846d00ea589c40888892a2608240798efb22f6065ca97917722ae371c0728606810b42548d58501094211b4155407d834a09047608a41000a10e41a4909506662a64540831b0a5e2892012c209004a0304044808500fa023c0dc4085818202244674025818202244678007022a01fc1a380c101120864145820900fa02940938291010a021c38f96a5035a00940fa85430a22427a08ac2090516030408a81230682173c12f82d1024104ae7628eb32115048e06080890236233a08ac0c1011204540d0811b29d104561a380c1011213040d29423013e45249cd40c18412030408a926900fa04ac093411581822f5406082090246045401440c1800e08240148d3926560e0408d83e30efa01fc0b18024813f001c30b917081172a4cb9e814480970534253814d0952022c04f804b029a149c0af408b829a149c0258a5507e2022c04fc3e50d4d022e21086892a29012e1f283f3029a0e841ec804b07e2053400c958f14022a140a284a7119e0b0404f8aad0d12030473d808a8183075c1ff8a790182339204fc04b013e023a10ec04b0f764ad44b0414d8096547cb0c83e507e62ab434488cf058232fa08cc14d06ad044e2d280ea813336146be8c2b2d6e360203fc63f0132263c03f84a900fe0144a1f4099a88201fe8478239233e04641119179013253dc42987b1008a544c145807f043a43f442d87c710a21ebc2ca919d2c3a3c0408991870dda12ac3af95372a72032c05e8faa843b45e40228595044616d420196cf043a1bd43308a1523450466120808f1f3d01fe8bc8099211e544c03f916a8133423c111919d023245e49d6846f233602641118119275a46748bc846f2a6e466a08cc223233a04648cd84710469046608c8f0108da54f208cc239233e423c111919d04a651048d1847123360f648c883f1211e08e48cf85952a8a04647c48a7f0362148211cc6ed0b4a12ac38b830f01d508d6a2091a2813f00246cb809e81333a648c891a10bf61264281963910a221741e180992a8a3e22033c489269215ecb8f953100ce246a111c63f211e14bc8d1832122d5087e2958500843b1abc8bc919d275a084625e86f7266507be11584611f3d07ae2d180ea83c7091439841dd82d219e40f141a7a12e0c6c8b0419986621be20c1ca852d31027e04f810882fb45241854175808a3e4a021c04300825bb20b9c5790ae203aa0a9c1650289053e50180ea82730c7c19081f081d717c400485ea813f105c410809f02fe03aa084c5a720224efc2f540ff946a105a05ec13908da03fc0b49759084217942f080090f42194c00c86271a961c2c38b89f514864cac1a1808f0212245c50f860d126a1f2c0a786a3076a271cbbf946902a602f41d8415382a605cc671812d063641748488863211505ce528897682a745741888a50829f03fc00c86530e2e04e40b497590f4224d43518ad28273194c07f801913ea17846a585e50e6a4cac4f28536822f4a6477c40ff8ca656b43d080fe82131e8493940cf899213140c193408157094c10840a182022cd204bc009029d013e35d81f0800b001407a8762800b001c6238097000e00141798ab7000a198404b81752656001c1798b070baa1e540eb820109c6013c57c80a1161a14d43cf8bfd02a22d1458186f30f1608743998b0525c22bea050c0972656001c00282f3160e19840ba85d50d6e2ac43144097811e082499580050cc2075c003942301424edc072813927464b941a49481014a02ac2108a23015e0ce411a809703ea2ff40cc80cf021233842ea82ed270e045a084c00702122e5c5cc83770df65982084c109058a33a2084c5d50c521abc17640cf98a6313c5b68b7081434cac0028007247e04240508c53189e04442719423000e3154047977b17fa033c0f54109800a48fca11932b000e08840848c53189e0444271816b18860ccc17688c51b0d0426002923f28464cac00382e91932327464f85d502121adc210862882130014174950d011e08240eb8007169621f45168c9508463cd2050c0050cc21192046c5270da100160038c47000e001465f80f503ae0d24084808d01421c42084c9fd0a0d02860eb87a9282207944fd80f5069207a49959273011e0694003939b014204241998be71e9904260038be719c502860038bfd03ae13fc379878b01420d6419982dd043e4c4c0a881c281434c4c1764005800e00145fe941314b500160a98007000a0424659932b19be02bc0d8960103ae326c0509465295605cc210876119ce1e7c0cd80f502ea056c50983692c16333c0be86cb034e5b7c12e41a79b2259bc184417d8be605f20b9cc9b01ea001ca3b84d91e6a07749b385c12b8a169479b41098f52042421e83f71e6104260d380f5000e2f9c94c8173000e03d45f387a9036202bc173823914ea07bc66280dd021107be07a80070212076c06e94c91991042608487dd0fe61952002c007000a2e220d3c007171100160a981a7265600140f787a90362088c1738239800e10cc95194770c26)) (q (ReplayFast.packedGroup 6 0x1c8408d872f01c6050c3198286828725a4141411b899e30d208bc94d09a903ce06c8ba3049210043ac40e5832e01fa070d41318e5032e35d872906d6521a062c07906e619540a8820e8147028c060c0251671028e06080a31b0503066bf80c1018a0d0437a86e0818b108421282650ca2356a060cd7f0f2e1bd463b8079018200141738d070f5235fc31b92d714ca4a8c2109781201e0d24a458d70818335fc271815d18ed028e6bf86f50852062463b83410dc1025e093943e80fb0304160406f80120d2403780c5265601f2037c0090692025c0b9802927b20ae4995833700f6028c03782890d0a19f44f08ab4818b00242d1867f2c12192a03ec02905820fb4037c02905720b0405181732ade59a403781c9035a01f2037c07b00120d449cd80a3034a01bca86808f0d4e02ec3d49413254229240e180e506460c7cb84851680df01ec0048351273601bcbb683b905d901be01482c1014601bc060c7a901821a2a037c02905720b0405181732ade002406987a90702023c1a481e703d201bc49940a3805203cc340883e812f18dc014407b805236f4004835100f619f40b9879d0c6a0b0415c838b0b4a025cbb68733283255ba03dc635003203142d84029834a00640048005005205a4065932b00f61e749518a7500fe19f46a58be704fe050a03dd32b282600a40b480cb0012069403d8005011e045a03dc36d02d2002400281a500f619f4050929917ce0602050c0190e16290a03dc009000a069403f82af14e900a600480050052069439081730142067ca0981e124de096c00c80a3181a03845734029833e1c8408d800905360a9c4f9802918ba1cf484f402987ee002400285cf00f606840d28029029d02860cf8633014216c208dc11b02d2032c0d08009000a0694050814fa53209ea08dc19f01e7194c00487a910920a6ca0c40cb9dea34e4467828b01962124b1f40cb9a7207040b940a18b4a1c5c050879d0eaa053a050c717273600241a8407b87e21d7c06583eb00fe0f7c1f8878d03f24eeca9b807b0e3213341b2864f1a1e5d1411a407b8ebe16a414f81f907ee3e341ef83eb277606944629539023e46ac29981f3168d01862828f20801b45bc00691648083199452d403da1e60684020806107d2490401e81a501a246d40038789197d00f6030803d16ad018602082b300c249047e8808f04820f6403d406187ca01063b48041243624345c84041a43600f4047824103422d5c95980f3248246d43c4800705f620cc435403d834200f405081f100c244ac031922924960acc12391b5000e223c40987b12b3e0fb4920403d8ed23f44020921b002600f424d83e52a860f6492082b300f748cc53391b4808302840f88fd1008201848958063245216dc01e84cf0342492c8da890d070e01eca8986f5081a5e9a050c03d003e1da48da8007172257ec90d403da36a0684012811b1fa200f492086890f12028201ed0f302363f44925962f1022217401e85650b6a16cc895922924465e64919805b87f64a5a01ed0f302363f44925962f10261ec412882b30bb2198400390f304a2046c7e8803d06a658bc40b88591022206c3d79249052244ac02d92290d621eec0af94f72435016e02d95e1075a0b0c26d8d9a8237001c879808f04820adc925811b16ae018c91482b504ae0fa49204257811e090400387890f5607140f8411b800e023c12082b72496095c89585b521e603cc08d92410f12566caaf82fa856f295415ad0f31722486a159c59b26690aae1b9814483d716fc0f542a78b7a07aa150d47b29910a6e2d18679073108a62b985810af65ca411442878e5e1ccc4ff864f09c10a0614d82b305e109569f0825504a23b5a13cc4d729b24dac2bb41e180da264c05d40a981523e8201cc039008a3b120cfc72102e6068413c80090d02067c0f085ff000a0a020f0c72104f200241a8867d003205cc0f0419f8e4209e400486850cfa00640b98287033e1c8a143c27900121a040d083ed000a233c140c27b04ff069494c427b9d8a3c2c1908ef884f309ec39082790aae303405d42798e42452413c939a84f74cac09042798e42155cb8a405980b24952139c3771321071e24881c6831317540c4403b8f5200ea0dac0390add00ae02281b4802f00ac00b426d804a14a2135c007016a07ec97c4263811e26ca129c007080d092e32c85148493001c4ed407b84a201ea122c5a50c21086610c84ee84870a34a34423d81aa0b020a3c9c7035a051a11dc02515d508e60128abe846b22b48d540978cfa025a111c6df264106b602681ad0581075e22281d6841342648da91831f2228944e841d7aa2a01fa0e0c6090c1a27d20dcc5fb2df106b6028878c832f26849fd8a488327360c59c82eb1a0d049e02881270f1a049c02682c0824f00140eb800700920d1c1a08193025e00249f582210842049c13641938b1604820b1c9a100fd057e1709127206e11fc90d414d8c6e001206cc0d91d3a3b2c0198f5a82570a041228a83229a357c6108c3b1acd049e1358004824700141a085128243009408ac005000e0d1c1a08ab11a75044e08f811281cb14e40a283251d924184124882681831df46cc4089a65635fa03ec5492c620d82012c193004a01f41a38343010b00c4623407d804a4cac042807d00e2023c1a0808928465e5a044ccbd1712328474a8cc0810f) (q (ReplayFast.packedGroup 6 0x344007834101c2039c6c08b351a6203941b386af28aa033a073c0e716363c4c59b40e785d610a4b9b8d0481c7038c99580e081c7366c1a0834701c62b6435b80e501ce33ac1758b1a81cf5c5c43c84290a662cb2072cb351a625c5c0818e9481c7152c3a08d9b01a23f34b5d851681c335ec5708b3281a32b6c61482eb1815033e6a28b2505d633d2063c0252c41030e2a28144817b1ad4a6340b9868251d205bc2551e8102060e280d116ad01a60d68624809f055c027405fa28e0204907847f205d00a601281a106860d1c390800f0052022c02f80b925ce01a41c984af1ed60194330801d01ea02da05cc02901160bb2014c02907da0d0c1a3800f017100a604580290276003c1a3834313ca5dc405cc0a100622132014c7a500521c847a68543068e003c1a1808f24e60b040b289c72ee214c4bbf817f14a226a415180f506ee209a014c7210a860d1c1a18029068e00c4088405f8e420f942a18343068e02e401280298052017a05cc00f2931028600782c08133209c105408b8e2e05cc00c85a501d616ec122811e8017002c05c40838232002400c81d28087010c7ed4065a65635844f28c2113ca05945968bbf1ac6019467e808305160d1c0a8814506d2022c06d82eb00f225aa045cc6513862704111408380ca33f44f28165165a4cac5df8d6302a205141b9836913ce27a4657856b0331019659689e502ca2efc041834700ca0594625809d0555020e0b28bbf068e4fe4032809d0e563192032c08f1ac603d403c80651df206cc93e406581ea01e422b4021840606ba007c0210c6e003a013d45b03ed006e1189468801f008431983eb0042009c99581a50c260d1c1a087a904ca1c4c328807f296e291400d80650d6e0dd43c7800f0dba133c47d408185ea451a010c08b004e0d1c0108c0d004a022c1f88083022a026404080ba8043009c1a380208117009410a852b01020fc429397650a4e009c0418099068e14b428c808a813314ac3198027068e5c54010408b825618b2013d32b004d01f61069410804f01f410a8005004e0fac03f407d87d6009c0a6807e804f0f7c0134065948e34ba013c07d00ca10843bf808b149208ac4b880270c5e18ac47887bd04561dfc04883490eba084c11982c6804f1084032877f01162924115897100fa4eec31780190f52003c013841106720d0c6018f7e8117108403293fb00fb0194210807c80cb019401481bf001d019613384210efe1e3431b83db2a2a26840778065045501f603e89a12a2a08ac1ef80ee80fb10843bc403b86ee039a013ce390f420d22007c61310fe009401d834706861e9400783f10f1a0014018805f03ae31cc1ea828d28d2315c5758c71004e49cc76d4065946203fa02fc0050062058a007c03b068618dc0188347004a006433080e1001e05a4002863310fe017c072403b87d600ea029cb2106b500ee0108637007605a403e807f004a1ea4346865110fe52dc53a93992776006431784110c5618cc330808b00a60a4495a8e5d29560a145908d2d069611541c44053807605a43d48025003210442bd939911e24eec346807f00ca014cb008fc3036d022ea09802080fb008431b803b00fe00943d481690d1a194443f8a75003218bc208857b27324eec315863307ea01f4939806480fb4ad410e8e5280cb0194072822b14822424b7e8c3e80cb097c6e3801501850086012887f004218f409081d700ca0f6c1f380bc80cb21fc01280210a6a18f4090806500fa14c45908c21027e3e2a032c87f004a008429a863d0242075c31c801907c60fbcb008b57011602841a08064811745240f5893c8043026443f83f10f1a022c1f583f707be01f42928533019e289c590800703ae3e2c20d8b2d1ac2358c010828119f9022e1f8808a81330aa404c40c3ad0e145a05ec10901860d040c1806583ae106c05e80648187009404780a0813302041f5809910fe009406380cf000e022c0eb85ab2ede030a04cc87f019e001c03f802506020f7400385170132054405184f912ad033e0128ab1024601fa061c3db0836105c3dd80bd9b8e0282045c78d011612ac299853109260fac2a183df004a51cc06389c7018602f420d96e90e8602841a0825f1f8608fa063c16912fa0b5430189f502e5030e2a180bd022a075a05ec0190a8618bc3d4803b0d1a4e6403f892d1f86014c09d80c681170fac1fb878d0a86022a03ec3eb0a860fdc236807d0f1a022e012808b02c902860f780e4811749cca0987a51642045415689aa80fb11b41f5854307be1e34012808b00fa18cc31794110076504c0f2923b049614da045c34706861e940189273011501f62368115155e48ea02fc61300be0094061405f8d020fdc33086f500be311cb9e829680bf0594236808f000a0f9c0798c46803b2d44070801d09ea1c6404e816503e214ac4f18c6a803b5e44639400fa6560d0c37a81a501c6003c03e8005022e028404780bd00be52e400e823701ca0f9c61b40a1805201f607187a1034a02f408d8717038205a449a92a31492028403e82c12db61a9a050c1c10e2e1c2c07187a10cfa02843518289019e2c8c528826e8237038c007863700bf038c1a187a10afe1a1c1ff8219181d003e00786351b7a251a007c343001e077438b81c10bc2515402f400f90820a9436287071dde003c0a08a6513fe0a0a071c70d0e32) (ReplayFast.packedGroup 6 0x2f2447488bb24f250dc2198bbc80eb002400d807918ea5c143cb88bb24f2262c0ed973d0ea1014e05a801b015a31d40628bc8809f006c0128afd17ce2e2466092990f2e53240c89420802b006c975802708663552004c04f0012032c21e805308da504c00487a9001e1c4432786512a125aa40658a65068e0904330801b0682027cbcc8a91279e00544e383e500ea5d24070409fa826069400480cb003604bc0bb89b107ca00240078711019604bc75d82410cc2029c04f8124814f01d40538497051e43ea053ce2b28ea38ea029c347003614043688052809f0d1c004801b0a6a032c21e853103da05940f1863a802305940f181448007004426780a71852000c6b18025166a2f1c0ab85351b0656bc027834300520d1c6988c7302e23b940c78d7b0fde146c27988991aea06546b6404f800600449958500802302cc0018d63178e055c0538c29004a0044aba94950a6a360c35d804f068600a4755834707fe1e943778c730d060b7a027c025166a07fc0018d631b023ef44b68f3f1a6201e41a08c728023000c6b1804f002102ce00180a7185202c629a89e50da1029e00780031ac6006c0d88159014e0ddc1b48d831a8a51549958d7b178e188c0b284df2009029e0018d6302b206c40a940118a6a360a001c0250a3a35d42998c29033a029c2938d7b166a080c2988d830f2611b452e8a61004e54540088cbf0c3e0de4bb196dd026a23ac3fd88011006187430c84cf115649e445785090776111c34a841b1a06036c001810702da04c425a80eb0316113c6b688930f6a35a487284c902f615b41d28d810db2089432486f7100d004629385311b062cd405385331852009ca8a851d1aea06746bd82030f2611b414580b11a0600441bf80db016622bc28480bf026a03244758f730b2e1a5409884b5257a224422740bf985214c41bb8d828167080c458880506ee06ea058d3f908364e346a283bb04c20dc41d540118a62360c59a80a70a6630a401380f70a4e35ec28e8d75033a080c681837f002202fc3fd8bc70a3a09cc6ba40118a4e35ec2998c290a62360c59a8203014e009c212828b016202cc07b8d03002209f45e381712e5e0d0c698401186fe14746ba8533185206742938d7b0a62360c3c98a5d14c2006c45a88b7260e22ac05f88c9115e1424098801101d705bc5e340118d360044a87887311a60f0432382ca814f149c6bd8b35040614746ba85311b061c9c3c98a5d14c2006c210844527fa14cc1fd88b5116e22ec4608c29260e22ac9809279033a5d8c285974d0a1232fc6a288d327f2340c1bf80db0592029c086810f0596015c09880b10166191c33d40e792a6469a063c59910e6238c06340e5803645c2070d18922fa0a3c8d540d58402080c55f40d3a8d2075a068c4331ab1032e0078688804f01fc00dc025004e006c00280cb27ae033e007883e8197009c04dc02900dd009e04d801b004e2bac065834318ea4cac4d08c71000a0bac62b93f918c6033c29a8c7701de2dda067cc7118c62fbc0cd83692c160ec42988c6a8197006c013800501362bac1758c5727f2318c63080cb13ca2fbc5bb817101d5032e00d802718ea31845bb932b18e22684b8b4027803603d41a4809b05e6009a04dc007197e026c00782b88137001c65f801b18e60a649fc8d4501ea360404d8d830a6a4cac61482d31af62f1cb97821a8137001c65f801b18e60a649fc8d4506d6001c65f801b18e60a649fc8d450e52098407a8d81166a03444258845117a032c4838101019e30a4ba689ed013635ea068d3f3279230a42928d7481972cd40038cbf003631cc14c93f91a8a03d46c088bd1006032c0678c2903f63a9a067cc8d1af65c145e340cb800e32fc00d8c7305324fe46a28b35020a3a9c614808f01aa3a6a013c00715fa006c1a18aeb05324fe4592802706d60da459c853515b5009e0038afd00362bac14c93f9164a2cd42f9932b166e1e5455f800f1666138c013821b15b5009e29a8b3924a603ba00dc3470036002400786008037006c013932b0195009e99583470682009c00d8b331a5e35f46a180e501a1032e00380e127f232f2013c0270037006c2a584452a2a0d1c06980cf06824fe40658bc717922ec45db85df05fe2f2c29a8b61001e0da4556817d236d032e06980cf27f20d041a3801b0a96545407380cb1a6634c458d84e32e0a22e445b87f3260203bc69a853503563062077d705116e232445c88fd09c60dac35b84590cca18a2065c01b0a9654541a380d3019e0d049fc80e702e25c5c59b80eb185614d437080cb200103ae0a8836901f1039e6a397171a51034e1a3801b0a965454091401b80360484003801b17121d0c1168ca102e22bf40ff8cbf068e33043ca86dd164e5d5a00dc3470036033ca2d822d01ca034c01340e58a6a323432b40d3a6562ccc6978d431afa03461b38c26804f4cac5e2401b819e4e3413094690442516c116801b17622edc17f834717920cb4071883d16c2211c1b481d08037033ca34822128b608b4068801b163605acb09401b819e08b4a2d9469044203442a5938d04ea006c32e801908520d1c007825901c6009c992879f058207940f38a1f01a604a455582ed02921b0c5908a1081c7003c11e40d1966a34c46a2817105fe0cac42187f701a20d1c6c040d18f663db2067cd9b01c6064c29a932b068e)))) (q (q (ReplayFast.packedGroup 6 0x460400a80e7235a12cc0058f090046460452a91b1006e46d437b9097087600543b4804d000100de8d6802300fa4602011c023236a425c0058f09002a023ca958241234e01344e74023a12e01140058f0908f6008c882808f034209048d885b50421008e00a800b2c3a3c22005c0931f1e008c84b843b006e01c405b91b1001646b404d80db236a1bdc06e92cd0e721b4c1a98811102e4634882856510ba1f54029807f07a2465c02d979881bb024c46740db80fa026e049802300e202dc46781308017024c46780150a5e46d40498f8f212e00dc0118071016e46c49668131102e1f5404d919707a20bbc005859e8137425c011801500e202dc09884a301263e3c21d86310a41024e0118071016e00541f98027026101f6a20801480470054011804d804e233a011c0090046460484b963910b620640458a97236a21ac0ec8241034e44141dc857c804f0724026828b012634e2011d7bd002900764e495c080330f9403f4015a12e402418f91728013026c00a801900120d2200cc0290f420d0c013800900fa504c011815b02a60074326801905ad032e84b90870e8e426200ac0150195031635c831500590206040805c816707245918102815f022c4798ce308f604b2032ce071e661dbc38040218a62004429a801b02ca02ea008c0210d8e14d4008403386e605648048ffb2d7e3ffa010c0650042055c0b585350d8e059400d8719200900860b586bf0d8a05a40a08133020e190403286c70a6a1abc3a080210222028c06280eb02020da406f801b0a564e9405981190a9e1e6461888b5112a4c1c43a940f053a1012010c52b02d61afc3628169028204cc08386410a6a1bd49d2802116d22dac5ae8b630406153c3cc89852ce6387c06d82eb10ee4bd401993430b2230c2010c16b0d7e1b140b481410266041c1b48021179a25944b38ba11772053c5e7402183f60da403281590d7e1b140b48141020e4e940b585350d8e059409986410ebe1abc3a080dd00422ea45ef80290a9e22e445a88bb0036225c983887524f2121ca07937f080a043c14e81b520a9008606e86bf0d8a05a40a08107274a05ac29a86c702ca04cc320816d174e0d1c3cc801b16e64f7c01095f5015e05ba0b6c6f502d219040b586bf0d8a050408393a502da2f120b7c24d0e320d0c9d08f6e82db0bac06e81fb0f3257d44c29673296230c443b85912c6d05ae0328535068e05ac99586770d7e1b140b48029068604cc1a393a1045505ae995836902d200a426783430d7e1b140998785068e4e84032816b134605bc115816c82df19b42dc934682db2dd426f8c6682d705a401483430d7e1b1409986c7068e4e8411584d082d31d5416741638662154a032c6c7004e01920b0c79704f1057e6368b7680ab023c02a415d801e51520adc00f0d0d054e007857e829f0e0c0cc411b8be6046a02ac01b00a90536149817882930c145a74073800e01ca0a1c42914761be2034d3d900d1010e8228043200d03b66908c1306ee01ba011c00f0afe008c076413f979631dc03c80c0808711a403f402b82ea00ac0214135abc63ed2098c1872301009601283dc81ab009406a40d3804a034a032c02500c904be012825a825700940de4129804a075a02ec02500b90156012805482470094134411f804a2ac208dc02504c50466012834c822f00944d04115804a056a088c0251505006600c8940821b009494c410b804a202a084c0250d65041e00c892e820b00948684103804a5192049c025012504060128aca805f006401740ff804a2bb207cc02515d103de0128abc81eb009456a40f3804a2c3a077c025162503ae0128ac081c3009456740d1804a2cb2064c025162103160128ab8817f009458b40b3804a2b22056c0251589029e0128aba81470094559409f804a2b1a046c26d0a560232048c0250f75018e031802529290036006820a80f7002400140758cc6000a037c01b1df1014e01b80fd00161a9200ec661003a009e013800f0582014c0078027119d014e007805301161e74739801900de14d451c864f0c9a1b0cbad8165229a087c802406f80a6022c00c800f0e32251a029c00f00f61a3a013c07b19a500562108027087a504c00a404f9b0a028c5e540158686002400d8025009e31c45998c271afa07ec0488bc500f200543ee87f3278235ac3798053077e176c75884cf164206b400b816080a7013c0128bc5001231c45998079184e07ec00a87dd0fe632f40128b33178a01e461383bf031e0dcc0ea8252809f00240278c2b004a2b6c101801b098601bc5b0404f8036009c027805300ea2f2404f88bb24f210cc5de9437015e2c745e5977b0d6e2c84a83851d1785027e5e48797277101d602780530012009404881fd003601d463a807902a23ac40d68161027a027c3ee87f30caa133c0e5409f8036009c97580d080eb014c0fe801b001e5c1427188b911761fcc93c8fcf03b6043405782c080df5c1445d92790541014e3d48009001e00945758abf166e145c3cb815100de26949c186872d5254241158b2f2a1a193c6b78c3c809f0024012804f00a62afc59b970509c622e445b87f32602190c28b8373067624447b5851f1661014e004804f003602d402984cf1a5a2c846d2945f06e601d408587db2602599c63d8bc280eb009403c8add26b9014e004804f016a006c013805300ea) (q (ReplayFast.packedGroup 6 0xfc03982030aa101ce01280ad007e010c26e87970d725364480889f129e149404f403f804a1ae445c88fd00e600fcb2f80ac80e7009435c965f014900fe02186f50a9611b401284fb007e052c26e84290a6a1b440398392810f1bfc2ea8b7a80e70f9410b4025804a017e29a8043807e025426e86b908da028c04986f9117223f43388b5f068201cc37f4025812a137435c8087004a026c45b88bb1192232c02192a700be2dbc0498949129610a42c18bfd27f2053c5ae405f8dea152c26e803f08da1b4402f808680871ae426e8025013622e447e8671011211b437a86d1007e052c062865b0dfe010c2ea83411705017e0a5846d0a02149468486a8804b021c223846d0dea1b4401f814b012a13742a586b901c2028c06088b9116e225c47e88c9090619c41ca8089030a081c05881a903ea02f42808025069e103c02f40bd8a96034473080f7144e0fb435340b1816211b4684809f018a02f2060c4dd0f2e152c06040878dea13743cb854b0d72021c0448671120222f4060c0250a99026e26e82030df21d2c038408989ba029c04d895912b62ed42148e611c5e2ebc0448b86810f11b4bb0403f88da1ae437a80d30da207c40b2854b09ba00fc04384fb015a149404f95ef0399021e069803f01c211b435c86f50da207c40b284dd0f2e03040538e230dba19c40aa80f711f2073c41d8087065d0306236854b0182153445c8897090a111cbb0403f8d72137410187b7117223f4338803f0136225c242844708da1bd42a59761007e080c35c8161014902260a78088807f036c71784290d72137410187b71172225c24284470f2e225423686f501a61b440f88165012a152c0e48501072a003c9248415247a00fc1e99231018e1f5caac40db8d72137410187b71172225c242844711fa19c423686f501a6152c5da976102c22f6a069c6f50d72137404a80c10f2e153445c8897090a23f4338854b0a6a111c2368b5f2ec22d94224852316cd03062a58024812b13742a586f5012a00942368159036205942809042812b1e5c0ac84dd0dea1ae40fe8895070a267445b9301117649e445c88fd0ce2207421080950b120d04075409583fa029c5d7809b12b209ac5c3816301134fe45cd40478f32507c02340738baa0272032c00701b9014e3358052800f003c003800100ca00c430d800280cb14d429881e32bfa003c039404f806e03ea018c089009e00c41a3813e80632f2c0018799018210a400d8031099e0192018cbcb00061e640608429003600c4032c14303b64f9a018c04f1796269c37387a50a960304001842900360d1c63b83431a6a277c683806500fe00b4018824301a6102c07893d1078e08a4740878a80cb2f2c63b8003018210a402783431a6a277c683854b0036016e9c6802c809f152c032804f00b5019669a8d8500060304214854b0036019468380d304423db45e540659b0a152c032804f899e013a032c0030c8a1b741be8799018210a41018a6d14d2006c4748065070628cc45c88b50ba2174c47e80950dfa17e434992c480b7030400184291b0a080c00d80650baa0d0463b404380e2055c0814023801e000403f80030cc642540118043063e0392004c5310022036c1e9801b0a620044295875f0a022c8403f800100b646aa001c0090005034e00480d2820700246b14101801231ca020c009008103f60048cbe81d700240af40cd80120332073c009023d037e004813681bb002408d40db80125bd206bc0090af9034600493a4816f002408b40b180120402055c009175102960048bd6813700245d9409380122daa048c0091a4501f60048d1c80eb002460a407180122f92033c0091a49018e03196d0803b003c862822b24b6204440d951304be049477d90f9003a1b4a031c4ab0161016e004807480b31d1c07240538cc60002026c8cf0582013402880bb17fa0ddc0b28531198501469958044809b0b04028804d0a5a0112028c535119e0b04661404d817600040658747002a14cc09d8f91000255d40b396a100a2460c10489d1139604b2022c009024100de00485f2804b0024012402d801204a2013c00f004e00b415c4027804e0724097402d804e0294007801b000249bc04183e102120a2c0118ec52112032c0dc908c804f003c00d800100fe49bc0418a9700163d547629099211203f445f885110b60fe43d787d7093e22cc068907308ea424409e806701ae10bc84584b107f65eb2011c52f005a1da40d180232c3a0684031800f0002009c158865f29d63e140a68f68804f14bc01687690346009c8c1832122c9009ea89846d0245008e024800f0392009c0b29631004500b600797a50015008e23695131781005602c838f062600b2005c00b06423e0400588cf06361abc000859b002a008c16c8a9922be262410280ab036201fc29083d122b1008e00a800b064205240058001064200664e89164802b49bc00583210002166c00a9517102e2164b589164802b002c190849f2aea01644e5882680170004005852f002a08240048019048206fa00cc01513a2460a00acf0b24de46cc05580188017233c27880010b363a5c7c88083140a496c40b88592c0a22fc7c14001a12e000400a800b094a46d419091728017002c8da80150a5e0002005c00b1e120054024943f034d00060058f09235a008c8c0800101224632000d1ad0046) (ReplayFast.packedGroup 6 0x7609d96410c09006654b8007005200ac09c845f24b601bc0a28811102e0c9440d8859222a559c02b822704de0ca4038803c801b00a400681490642172a006c009001e001c009802904825d5412f92e7045e00640058069291a02cc074804d0c4a049c006401980e200ea009c0290032006c00e80130046022c05d800b015e0022011c019003a004c011401d8032006c00e808b146e007e0038029003e0c848c1812d2a25007e00380290131007600c801d0276018c552803f006d00760038019003600a401580bb003a58cc00f9656807f00a47758008806f00a488880088033003c0148241006e11b4009825f011600fc09d80972a76000402680191f0100fe014825f01160d04038401388da28ac199896f0042010c09d943f002604d2010c5f500421b5201bc241001e00dc09d8063007e09640208045800e544c0078063152e00a4037820b221a240cb208f1680835904026403f806e018c0058007048200a412f8a2b00363ebc0064037800e090401b808b007500f600380830077544c22f4037805200ac0038241001e097c8628a9d24b6204ca8987b1006e0c7c7fd806b205640dc9fa9034806f001c014806f01ca082c8ee93f523ad00be1dc80d6805300a4040802e805300a4019c01b00d900be0198063005d00ce017802900da003c160808d008900be0148015001e0684160804d01ca010401e831b237900a60178063005259440174029803600a47fd831f22c900be013800f005e012c040804c805f009c024943f005e4b6402e402f88da003c003876905820134a8991dd22ca01040d080e48053001c3b48b90804b000c11c8429002e002406a94ae804708ac004d32b000e311c0118009016e001c0808c71047600c45f789b513725474ba6802518c5008e11d801b191a279401b800918ea36940118c70801314d4295800916ee04145f981510042037c63a932503ce14c42918c7d02ca1ae4619814503e2320c1b4946718ce071c5fd400982021e645bb852b020a003c3a085350052008463a84e3005e2fb407c853102a210a40b28c65028a508402386b9112a01dc0f88395001200ca017c0070a56003c62382b904c22ddc0108c7509c64c940f38349020a04049fc94550a62141c00b85230d5e0cdc02f81611a122fec07f40298a6a14c40b2809d028a0da45f74025a7f20cc400bd32b0052315c1a38017009e01ca00bc00f0052315c03e8025002e33f4017807900ce01cca2a8795174e1abc29a8c1313d60d04677402f802e33f4077802918ae0d1c5d3834100e607fc0ab896d19dd005e0178025002e00fc64c80ef001e14cc60980b506e63e92017c017193201f430d80790a62019a00bc533004a00a462b807507021dec9928d21068233bc1a38073001e0ae413b8ba7182600ec58c800b138e06b449b8017005d01d62988207182600a462b834700e62e9c69089f1064d01ce0398d1e80cf019c690402599ea009403d802918ae2eb40428bab068201d2042c0ab04724cac4f28ba72a162d7203dc52b174e008403940759c462e6a012c025006201d403c8cf50052315c295800f1a3e001c64c834119de14d415c82ff182609847ca836929f6074203cc029068e315a03ac02918ae0d1c0394025a6561d040148c57004a0d1c03a40258052009462b40758052315c1a087de804b0d1c0124073809e3412033c0250061013e012804f175a0324012804f00ce10a43cb82030052315c271970511720d046538cf2809f14d40278b5d012a14c467e404f8052315c29a8341019201cc0a8804f19d501ce03a82bf1811013e0b8811c804b009405f87930052315c06a82390682138c62c80f2804b00a462b804f004a2eac1a08cf102e23b9403c4025809e01cc21480252e2e00a462b834119d5009601280798a6633f2039c02900f6315a027cc0b009e4c84b5b950b116e4c040398c9d19f22eac139803b1a36051c0ef407388523f3435b9507012a2e9428e8cfc809f013c0484029848200a2038c2ed25ce010a014c029173e315c03c80c8809f3f340554029810a01c4027801b011e00a403780731d6205440d980ab24fa08e2039c14700c6116a014c08f18ae006c03a80f516ba1e642148189182e1e94014838100e608ac0f3900f2a1a12e4608408581c601c2039c99b08b9013e995804f13ca023c01080ec809f4cac03e801b18ae013c68f4071800e324a032d7bd00b3022c013c01b0175008e018800300461754066402391de016433a400b8036002c2ab80270045002e0078027005a0fec011812b00020fb41e983e5001642347629089086e3d52013d26f010604ac0328027001e00b41f683d300020fec00592b901b242348448f550856571a032c5570256009a02fc71d0df1010e3788139018500de0148036807f00fc021803f0686001c042403f80be0d1c0e4803f26560114a1880ba80bf04541a097712656011405d947500d900fe29a803f00870014032403f82ba045405c8506804b1ae426e80250086017c01f844700e601c405286f9117223f41a0808680e31ae40128043007e111c03982030db60a54af384290a6a01c2039c0ad0db613747f38901113e12dc29a81cf2bce038202fc02509ba1e5c35c805f015a029ca6c890111f2227c41d819528f2027c17e81df0215017e26e86b900be026c04488b911fa19c201fc4dd0f2e))) (q (ReplayFast.packedGroup 4 0x1b042a58025096200b401d8017003200cc01b82cf07223a02004c71900030d1c00d800f00020a2c37a800900ca00ac00f8027001600a423d808f0072003401e40098036003c001802f00a601fc1f28347001208ac00d800f005e009c04780210002007c2cb800b005206b4015847b072e2bd4428801514961ebc443801c807b24542b486bc804b0b0c012401780b6005a006c00d019500ee17c8016806f0ed400b4033a7a2005a017c00d212900ae0069088805300348494023801a3f52010c00d1d89007e0069098803b0034845401981e2005a00ac00d2121004e0738d3a801b0034009806300360052009c033001b00340098019001a019400780070142013407e83e5155900661f9800c802716b42538020801b00a4003800f001a1abc031808b00260904115814926160c7c12e873680270024009800f001a022c01497552a9e09c4973806300a24314014802b000e496c40b885900320c7c8038eb12d5a3fea00cc0071546082a006c00d0032008c01b801d000a00bc01b800b005202bc00f4037805204e405d824f00dd008e0048019801a003c00982c30482096400c813b00160074059804d00464b9c030801f024e163a011c00f00260b0c006824104b2006400e80b3009a002c09d8007068a0114054846d1f9601845c9851b1a11) (q (ReplayFast.packedGroup 2 0x4009400580020012001c10d0003000429a8aab0011000600d8001000600c400781130019002602c801b000700bc007800300a6033c03f40018002018c004808b000100261a3801b001200a401780230006023c010800f006a0634029807f00160f94015400b800200441a3801b0dea11f402a84ed09d2) (ReplayFast.packedGroup 0 0x2656000c0038341068e0002001c007000a023c00180208003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36464 : (runProg 6 (evenMask 217) (s36464,get4 s36464 0) p36464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h76 h82 h88 h90 h92 h94 h96 h100 h102 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R Z7088 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),Z4312,Z7741,(R u15 Z765 15)⟩,⟨Z1983,Z5081,Z1983,Z1983⟩,⟨(R u113 Z2727 113),(R Z6199 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3691,(R Z7199 u82 82),(R Z166 u36 36)⟩,⟨Z1070,Z4660,Z1070,Z1070⟩,⟨Z2156,Z5297,Z2156,Z2156⟩,⟨Z2897,Z6669,Z2897,Z2897⟩⟩,⟨⟨Z369,Z3863,(R Z7315 u88 88),Z369⟩,⟨(R u26 Z1239 26),Z4792,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5469 u36 36) u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R Z3096 u28 28),(R Z6799 u88 88),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4120 u76 76),(R Z7529 u88 88),(R u79 Z555 79)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z4935 u76 76),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2534 113),(R (R Z5786 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,(R Z7121 u94 94),(R u65 Z26 65)⟩,⟨Z917,Z4448,Z7781,Z917⟩,⟨Z2030,(R (R Z5150 u36 36) u100 100),Z2030,Z2030⟩,⟨(R Z2776 u38 38),Z6323,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3725,(R Z7220 u82 82),(R u65 Z221 65)⟩,⟨Z1087,Z4716,Z1087,Z1087⟩,⟨Z2176,(R (R Z5342 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u113 Z2947 113),Z6723,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3978,Z7381,(R Z400 u88 88)⟩,⟨(R u26 Z1306 26),Z4836,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u110 Z2381 110),Z5505,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u92 Z3117 92),(R Z6838 u94 94),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z643,Z4182,(R Z7550 u88 88),Z643⟩,⟨(R u102 Z1755 102),(R Z4958 u76 76),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2551 49),Z5858,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),(R Z6987 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,Z7152,(R u1 Z43 1)⟩,⟨Z970,Z4500,Z7832,Z970⟩,⟨(R u102 Z2072 102),Z5193,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2806,Z6535,Z2806,Z2806⟩⟩,⟨⟨Z276,Z3764,(R Z7251 u82 82),Z276⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4743 u76 76),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2224,(R (R Z5380 u36 36) u100 100),Z2224,Z2224⟩,⟨Z2994,(R Z6748 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z447 65),Z4038,(R Z7437 u94 94),(R u65 Z447 65)⟩,⟨(R u96 (R u92 Z1425 92) 96),Z4885,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5665 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3177,Z6881,Z3177,Z3177⟩⟩,⟨⟨Z702,Z4225,Z7592,Z702⟩,⟨(R Z1894 u38 38),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2624 113),Z6011,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,Z7020,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R (R Z7177 u82 82) u94 94),(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4579 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2125,(R (R Z5237 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2859,Z6603,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3816,(R Z7277 u82 82),(R u79 Z328 79)⟩,⟨Z1183,Z4765,Z1183,Z1183⟩,⟨Z2258,Z5413,Z2258,Z2258⟩,⟨(R u63 Z3037 63),Z6769,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7499 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R (R Z4911 u36 36) u76 76) u100 100),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2510 49),(R (R Z5770 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3225 u94 94),(R Z6912 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4275 u36 36) u100 100),(R Z7703 u94 94),(R u15 Z739 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5052 u76 76),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2678,Z6095,Z2678,Z2678⟩,⟨Z3399,(R Z7047 u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3462,(R Z7093 u88 88),(R u1 Z7 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4340,Z7749,(R u96 (R u79 Z792 79) 96)⟩,⟨Z2004,Z5089,Z2004,Z2004⟩,⟨(R u113 Z2739 113),(R Z6215 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3697,(R (R Z7205 u82 82) u88 88),(R Z188 u76 76)⟩,⟨Z1075,Z4676,Z1075,Z1075⟩,⟨(R u110 Z2163 110),Z5308,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R Z2908 u88 88),Z6687,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z375,Z3874,(R Z7321 u94 94),Z375⟩,⟨(R Z1282 u90 90),Z4796,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2318 u46 46),Z5484,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3105,(R Z6804 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z569,Z4138,(R Z7534 u88 88),Z569⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z5819,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),(R Z6952 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R Z7127 u94 94),(R u65 Z30 65)⟩,⟨Z940,Z4456,Z7796,Z940⟩,⟨Z2050,(R (R Z5154 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2781,(R Z6371 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3732,(R Z7226 u82 82),(R u65 Z232 65)⟩,⟨Z1091,Z4724,Z1091,Z1091⟩,⟨(R u110 Z2180 110),Z5350,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u113 Z2956 113),Z6729,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3998,Z7396,(R Z405 u88 88)⟩,⟨Z1341,Z4845,Z1341,Z1341⟩,⟨(R u110 Z2387 110),(R (R Z5588 u36 36) u100 100),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u63 Z3128 63),Z6846,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4190,(R Z7556 u88 88),(R u79 Z648 79)⟩,⟨(R Z1787 u36 36),(R Z4963 u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2572 113),Z5869,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6994,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,Z7157,(R u65 Z63 65)⟩,⟨Z976,Z4508,Z7848,Z976⟩,⟨Z2084,Z5200,Z2084,Z2084⟩,⟨(R u63 Z2824 63),Z6551,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z285,Z3773,(R Z7256 u82 82),Z285⟩,⟨Z1150,(R Z4747 u76 76),Z1150,Z1150⟩,⟨Z2238,Z5395,Z2238,Z2238⟩,⟨Z3005,(R (R Z6753 u82 82) u94 94),Z3005,Z3005⟩⟩,⟨⟨Z455,(R Z4049 u76 76),Z7451,Z455⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),Z4894,(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5671 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3198 u46 46),(R Z6890 u94 94),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u110 Z715 110),Z4238,Z7613,(R u110 Z715 110)⟩,⟨(R u102 Z1900 102),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2635 113),Z6027,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3363,Z7029,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R Z7182 u82 82),(R u65 Z128 65)⟩,⟨Z1044,(R (R Z4585 u36 36) u100 100),Z1044,Z1044⟩,⟨Z2134,(R (R Z5269 u36 36) u100 100),Z2134,Z2134⟩,⟨Z2875,Z6623,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z340 79),Z3827,(R Z7284 u82 82),(R u79 Z340 79)⟩,⟨Z1189,Z4772,Z1189,Z1189⟩,⟨(R Z2266 u36 36),Z5417,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u127 Z3051 127),Z6777,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4092 u76 76),(R (R Z7514 u88 88) u94 94),(R Z510 u90 90)⟩,⟨(R u26 Z1506 26),(R Z4917 u76 76),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2518 49),(R (R Z5774 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),(R Z6918 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4287,(R Z7716 u94 94),(R u79 Z744 79)⟩,⟨(R u102 Z1963 102),Z5057,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2691,(R Z6115 u88 88),Z2691,Z2691⟩,⟨Z3410,(R Z7052 u82 82),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z7098,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4354,Z7754,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,Z5096,Z2015,Z2015⟩,⟨Z2750,Z6255,Z2750,Z2750⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3704,(R (R Z7209 u82 82) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1079,Z4690,Z1079,Z1079⟩,⟨(R u110 Z2168 110),Z5315,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z2912,Z6713,Z2912,Z2912⟩⟩,⟨⟨Z379,Z3879,(R Z7350 u94 94),Z379⟩,⟨Z1287,(R (R Z4803 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u110 Z2329 110),Z5492,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3109,Z6813,Z3109,Z3109⟩⟩,⟨⟨(R Z588 u28 28),(R (R Z4152 u36 36) u100 100),(R Z7539 u88 88),(R Z588 u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4947 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z5843,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R Z6958 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3542,Z7131,Z35⟩,⟨Z950,Z4466,Z7811,Z950⟩,⟨(R u102 Z2058 102),Z5175,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2792,(R Z6399 u88 88),Z2792,Z2792⟩⟩,⟨⟨Z249,Z3741,(R (R Z7241 u82 82) u94 94),Z249⟩,⟨Z1095,Z4732,Z1095,Z1095⟩,⟨Z2189,Z5359,Z2189,Z2189⟩,⟨(R u26 Z2969 26),(R Z6734 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4012 u36 36) u100 100),(R Z7404 u88 88),(R u1 Z421 1)⟩,⟨(R Z1366 u28 28),(R (R Z4863 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u110 (R u102 Z2391 102) 110),(R (R Z5614 u36 36) u100 100),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u127 Z3153 127),Z6862,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4206,(R Z7564 u88 88),Z671⟩,⟨Z1808,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1808,Z1808⟩,⟨Z2594,(R Z5963 u82 82),Z2594,Z2594⟩,⟨Z3320,Z6999,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7165,(R u65 Z70 65)⟩,⟨Z983,(R (R Z4560 u36 36) u100 100),Z983,Z983⟩,⟨Z2109,Z5205,Z2109,Z2109⟩,⟨(R u127 Z2840 127),Z6571,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3793,(R Z7264 u82 82),(R u102 Z289 102)⟩,⟨Z1167,Z4751,Z1167,Z1167⟩,⟨Z2243,Z5401,Z2243,Z2243⟩,⟨(R Z3014 u90 90),(R Z6757 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4058 u76 76),Z7481,(R u26 Z471 26)⟩,⟨Z1469,Z4900,Z1469,Z1469⟩,⟨(R Z2477 u46 46),(R (R Z5762 u36 36) u100 100),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R Z3203 u46 46),(R Z6901 u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z728 15),Z4248,Z7626,(R u15 Z728 15)⟩,⟨(R u102 Z1951 102),(R Z5034 u76 76),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2652,(R Z6059 u94 94),Z2652,Z2652⟩,⟨Z3373,Z7036,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3668,(R Z7187 u82 82),Z141⟩,⟨Z1051,Z4624,Z1051,Z1051⟩,⟨Z2139,(R (R Z5273 u36 36) u100 100),Z2139,Z2139⟩,⟨Z2882,Z6635,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z346 79),Z3832,(R Z7291 u82 82),(R u79 Z346 79)⟩,⟨Z1198,Z4781,Z1198,Z1198⟩,⟨Z2271,Z5441,Z2271,Z2271⟩,⟨(R u127 Z3062 127),Z6786,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4104 u76 76),(R (R Z7519 u88 88) u94 94),(R u15 Z518 15)⟩,⟨Z1510,(R Z4921 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R (R Z5778 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3242 63),Z6929,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4296,(R Z7724 u94 94),(R u79 Z750 79)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5066,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R Z2697 u100 100),Z6139,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3433,Z7067,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7106,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4424,Z7766,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2025,(R (R Z5117 u36 36) u100 100),Z2025,Z2025⟩,⟨Z2762,Z6283,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z201 1),Z3716,(R (R Z7214 u82 82) u88 88),(R u1 Z201 1)⟩,⟨Z1083,Z4700,Z1083,Z1083⟩,⟨Z2172,Z5323,Z2172,Z2172⟩,⟨(R u49 Z2932 49),Z6718,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z390,Z3883,Z7359,Z390⟩,⟨(R u26 Z1296 26),Z4812,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5499,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u92 Z3113 92),(R Z6832 u94 94),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z618,Z4174,(R Z7545 u88 88),Z618⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z4951 u76 76),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),Z5850,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),Z6969,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7136,(R u1 Z39 1)⟩,⟨Z965,Z4488,Z7824,Z965⟩,⟨Z2065,Z5183,Z2065,Z2065⟩,⟨(R u102 Z2796 102),(R Z6495 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3760,(R (R Z7246 u82 82) u94 94),(R Z270 u38 38)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z4736 u76 76),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2214,(R (R Z5375 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u26 Z2981 26),Z6741,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4030,(R Z7410 u88 88),(R u65 Z437 65)⟩,⟨(R u92 Z1375 92),(R (R Z4867 u36 36) u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2401,Z5640,Z2401,Z2401⟩,⟨(R u127 Z3164 127),Z6868,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4215 u36 36) u100 100),(R Z7583 u94 94),(R Z694 u46 46)⟩,⟨(R Z1815 u100 100),(R Z4994 u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2619,Z5995,Z2619,Z2619⟩,⟨Z3326,Z7013,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7172,(R u1 Z92 1)⟩,⟨(R u92 Z1005 92),(R (R Z4574 u36 36) u100 100),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2115,Z5218,Z2115,Z2115⟩,⟨(R u127 Z2849 127),Z6591,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3800,(R Z7270 u82 82),Z300⟩,⟨(R (R Z1176 u88 88) u95 95),Z4756,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2249,Z5408,Z2249,Z2249⟩,⟨Z3018,(R Z6763 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u26 Z478 26),(R Z4069 u76 76),(R Z7493 u88 88),(R u26 Z478 26)⟩,⟨Z1491,(R Z4904 u76 76),Z1491,Z1491⟩,⟨Z2497,(R (R Z5766 u36 36) u100 100),Z2497,Z2497⟩,⟨Z3214,(R (R Z6906 u82 82) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z734 15),Z4266,(R Z7691 u94 94),(R u15 Z734 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5045 u76 76),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R Z2670 u36 36),Z6075,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3392,(R (R Z7042 u82 82) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z158,Z3686,(R Z7193 u82 82),Z158⟩,⟨Z1058,Z4640,Z1058,Z1058⟩,⟨Z2146,Z5289,Z2146,Z2146⟩,⟨Z2886,Z6651,Z2886,Z2886⟩⟩,⟨⟨Z359,Z3858,(R Z7310 u88 88),Z359⟩,⟨(R Z1207 u32 32),Z4786,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5452,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3092,(R (R Z6795 u88 88) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z531 15),(R Z4112 u76 76),(R Z7524 u88 88),(R u15 Z531 15)⟩,⟨Z1520,(R Z4930 u76 76),Z1520,Z1520⟩,⟨(R u113 Z2530 113),(R (R Z5782 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),Z6941,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4304,(R Z7732 u94 94),(R u15 Z759 15)⟩,⟨(R u102 Z1973 102),Z5073,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2705 49),Z6163,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3445,(R (R Z7084 u88 88) u94 94),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R Z7089 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z4320,Z7743,(R u15 Z767 15)⟩,⟨Z1989,Z5084,Z1989,Z1989⟩,⟨(R u113 Z2731 113),(R Z6203 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3692,(R Z7200 u82 82),(R Z167 u36 36)⟩,⟨Z1071,Z4664,Z1071,Z1071⟩,⟨(R Z2157 u46 46),Z5299,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2899,Z6679,Z2899,Z2899⟩⟩,⟨⟨Z372,Z3866,(R Z7317 u88 88),Z372⟩,⟨Z1273,Z4793,Z1273,Z1273⟩,⟨Z2295,(R (R Z5470 u36 36) u100 100),Z2295,Z2295⟩,⟨(R Z3097 u28 28),(R Z6800 u88 88),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 Z556 79),Z4124,(R Z7530 u88 88),(R u79 Z556 79)⟩,⟨Z1659,(R Z4936 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R (R Z5787 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),(R Z6949 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,(R Z7123 u94 94),(R u65 Z27 65)⟩,⟨Z922,Z4450,Z7782,Z922⟩,⟨Z2038,(R (R Z5151 u36 36) u100 100),Z2038,Z2038⟩,⟨(R Z2777 u38 38),Z6343,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3726,(R Z7222 u82 82),(R u65 Z225 65)⟩,⟨Z1088,Z4718,Z1088,Z1088⟩,⟨Z2177,Z5345,Z2177,Z2177⟩,⟨(R u113 Z2952 113),Z6724,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z401,Z3982,Z7385,Z401⟩,⟨(R u26 Z1307 26),Z4837,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5506,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3118,Z6841,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z645 79),Z4184,(R Z7551 u88 88),(R u79 Z645 79)⟩,⟨(R Z1762 u100 100),(R Z4959 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2568 113),Z5859,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),(R Z6989 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,Z7153,(R u1 Z44 1)⟩,⟨Z971,Z4502,Z7836,Z971⟩,⟨Z2076,Z5195,Z2076,Z2076⟩,⟨(R u63 Z2814 63),Z6539,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3765,(R Z7252 u82 82),(R u102 Z277 102)⟩,⟨Z1129,(R Z4744 u76 76),Z1129,Z1129⟩,⟨Z2229,(R (R Z5381 u36 36) u100 100),Z2229,Z2229⟩,⟨Z2997,(R Z6749 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),Z4042,(R Z7441 u94 94),(R u65 Z449 65)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z4887,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5668 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3188,Z6882,Z3188,Z3188⟩⟩,⟨⟨(R u110 Z704 110),Z4227,Z7596,(R u110 Z704 110)⟩,⟨(R Z1896 u38 38),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2632 113),Z6019,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3353,Z7021,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R Z7178 u82 82),(R u65 Z118 65)⟩,⟨Z1025,(R (R Z4580 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2130,(R (R Z5248 u36 36) u100 100),Z2130,Z2130⟩,⟨Z2871,Z6607,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z331 79),Z3817,(R Z7278 u82 82),(R u79 Z331 79)⟩,⟨Z1185,Z4766,Z1185,Z1185⟩,⟨Z2261,Z5414,Z2261,Z2261⟩,⟨(R u127 Z3045 127),Z6772,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7500 u88 88),(R Z507 u76 76)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z4913 u76 76),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2511 49),(R (R Z5771 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),(R Z6914 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4276 u36 36) u100 100),(R Z7707 u94 94),(R u15 Z741 15)⟩,⟨(R u102 Z1960 102),(R Z5054 u76 76),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2680,Z6099,Z2680,Z2680⟩,⟨Z3401,(R Z7048 u82 82),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R Z7094 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),Z4344,Z7751,(R u79 Z793 79)⟩,⟨Z2006,(R (R Z5092 u36 36) u100 100),Z2006,Z2006⟩,⟨(R u113 Z2743 113),(R Z6223 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3699,(R (R Z7206 u82 82) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,Z4678,Z1076,Z1076⟩,⟨Z2164,Z5310,Z2164,Z2164⟩,⟨(R Z2909 u88 88),Z6703,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z376,Z3875,Z7331,Z376⟩,⟨(R Z1283 u90 90),Z4797,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2319 u46 46),Z5486,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u92 Z3106 92),(R Z6805 u88 88),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z574,Z4140,(R Z7536 u88 88),Z574⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4944 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),Z5828,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6954 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,Z7128,(R u65 Z31 65)⟩,⟨Z941,Z4458,Z7800,Z941⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5155 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2782 102),(R Z6375 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R (R Z7238 u82 82) u94 94),(R u65 Z237 65)⟩,⟨Z1092,Z4726,Z1092,Z1092⟩,⟨(R u110 Z2181 110),Z5351,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u113 Z2958 113),Z6730,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4000,Z7397,Z406⟩,⟨(R Z1362 u28 28),(R (R Z4860 u36 36) u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z5609 u36 36) u100 100),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u63 Z3140 63),Z6847,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4192,(R Z7558 u88 88),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),(R Z4964 u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),Z5870,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6995,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7158,(R u65 Z65 65)⟩,⟨Z977,Z4510,Z7852,Z977⟩,⟨Z2104,Z5201,Z2104,Z2104⟩,⟨(R u63 Z2826 63),Z6559,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3787,(R Z7258 u82 82),(R u102 Z286 102)⟩,⟨Z1153,(R Z4748 u76 76),Z1153,Z1153⟩,⟨Z2240,Z5397,Z2240,Z2240⟩,⟨Z3008,(R Z6754 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z459,(R Z4051 u76 76),Z7465,Z459⟩,⟨Z1447,Z4896,Z1447,Z1447⟩,⟨Z2454,Z5700,Z2454,Z2454⟩,⟨Z3199,Z6898,Z3199,Z3199⟩⟩,⟨⟨(R Z718 u94 94),Z4240,Z7617,(R Z718 u94 94)⟩,⟨(R u102 Z1901 102),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2636 113),Z6031,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3365,Z7030,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R Z7183 u82 82),(R u65 Z129 65)⟩,⟨Z1045,(R (R Z4586 u36 36) u100 100),Z1045,Z1045⟩,⟨Z2135,(R (R Z5270 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2878,Z6625,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z341 79),Z3829,(R Z7285 u82 82),(R u79 Z341 79)⟩,⟨Z1192,(R (R Z4774 u36 36) u100 100),Z1192,Z1192⟩,⟨(R Z2267 u36 36),(R (R Z5433 u36 36) u100 100),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3056 127),Z6778,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4096 u76 76),(R (R Z7515 u88 88) u94 94),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1507 26),(R Z4918 u76 76),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2519 49),(R (R Z5775 u36 36) u100 100),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3238 63),(R Z6921 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4288,(R Z7717 u94 94),(R u79 Z746 79)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z5058,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R Z2694 u100 100),Z6119,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3420,(R Z7054 u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z7100,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4356,Z7758,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,Z5098,Z2016,Z2016⟩,⟨Z2753,Z6259,Z2753,Z2753⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3706,(R (R Z7210 u82 82) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1080,Z4692,Z1080,Z1080⟩,⟨(R u110 Z2169 110),(R (R Z5317 u36 36) u100 100),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u49 Z2917 49),(R Z6714 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z380,Z3880,(R Z7351 u94 94),Z380⟩,⟨(R u26 Z1293 26),Z4809,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2340,Z5495,Z2340,Z2340⟩,⟨(R u92 Z3110 92),Z6815,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R Z589 u28 28),Z4160,(R Z7541 u88 88),(R Z589 u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4948 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z5847,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3267 63),(R Z6960 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,Z7132,(R u1 Z36 1)⟩,⟨Z960,Z4468,Z7817,Z960⟩,⟨(R u102 Z2059 102),Z5176,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u102 Z2793 102),Z6411,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z258,Z3756,(R (R Z7242 u82 82) u94 94),Z258⟩,⟨Z1096,(R Z4733 u76 76),Z1096,Z1096⟩,⟨Z2191,Z5360,Z2191,Z2191⟩,⟨(R u26 Z2972 26),Z6735,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4022,(R Z7406 u88 88),(R u1 Z426 1)⟩,⟨(R u92 Z1369 92),(R (R Z4864 u36 36) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R (R Z5615 u36 36) u100 100),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u127 Z3154 127),Z6864,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,Z4208,(R Z7565 u88 88),Z688⟩,⟨(R Z1812 u100 100),(R Z4988 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),Z5967,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3321,Z7000,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3633,Z7166,(R Z87 u82 82)⟩,⟨Z986,(R (R Z4564 u36 36) u100 100),Z986,Z986⟩,⟨Z2110,Z5206,Z2110,Z2110⟩,⟨(R u127 Z2841 127),Z6575,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3794,(R Z7265 u82 82),(R u102 Z292 102)⟩,⟨Z1168,Z4752,Z1168,Z1168⟩,⟨Z2245,Z5402,Z2245,Z2245⟩,⟨(R Z3015 u90 90),(R Z6759 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z472,(R Z4060 u76 76),Z7486,Z472⟩,⟨Z1470,Z4901,Z1470,Z1470⟩,⟨(R Z2478 u46 46),(R (R Z5763 u36 36) u100 100),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3208,(R Z6902 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z730 15),Z4252,Z7631,(R u15 Z730 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z5039 u76 76),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2658,Z6063,Z2658,Z2658⟩,⟨Z3375,(R Z7037 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z146,Z3670,(R (R Z7188 u82 82) u88 88),Z146⟩,⟨Z1052,Z4628,Z1052,Z1052⟩,⟨Z2140,(R (R Z5274 u36 36) u100 100),Z2140,Z2140⟩,⟨Z2883,Z6643,Z2883,Z2883⟩⟩,⟨⟨Z353,Z3847,(R Z7292 u82 82),Z353⟩,⟨Z1201,Z4782,Z1201,Z1201⟩,⟨Z2274,Z5442,Z2274,Z2274⟩,⟨(R u127 Z3063 127),Z6790,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4106 u76 76),(R (R Z7520 u88 88) u94 94),(R u15 Z519 15)⟩,⟨(R u26 Z1517 26),(R Z4922 u76 76),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2527 113),(R (R Z5779 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),Z6930,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4298,(R Z7725 u94 94),(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5069,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R Z2698 u100 100),Z6143,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3434,(R Z7068 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z7118 u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4432 u36 36) u100 100),Z7768,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2027,Z5124,Z2027,Z2027⟩,⟨Z2768,Z6287,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z212 1),Z3718,(R (R Z7216 u82 82) u94 94),(R u1 Z212 1)⟩,⟨Z1084,Z4708,Z1084,Z1084⟩,⟨(R u110 Z2173 110),Z5324,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u113 Z2940 113),(R Z6720 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z392,Z3885,Z7360,Z392⟩,⟨(R u26 Z1297 26),(R (R Z4828 u36 36) u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u110 Z2378 110),Z5501,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3114,(R Z6834 u94 94),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z621 15),Z4176,(R Z7546 u88 88),(R u15 Z621 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z4953 u76 76),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2548 49),Z5851,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),Z6970,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,Z7144,(R u1 Z40 1)⟩,⟨Z966,Z4492,Z7825,Z966⟩,⟨Z2066,Z5187,Z2066,Z2066⟩,⟨(R u102 Z2798 102),(R Z6507 u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3761,(R (R Z7247 u82 82) u94 94),(R Z271 u38 38)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4738 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2217,(R (R Z5376 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u26 Z2984 26),Z6743,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R Z7412 u94 94),(R u65 Z440 65)⟩,⟨(R u92 Z1376 92),Z4879,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5647,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3165 127),Z6875,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4216 u36 36) u100 100),(R Z7585 u94 94),(R Z695 u46 46)⟩,⟨Z1871,(R Z5000 u76 76),Z1871,Z1871⟩,⟨(R u113 Z2621 113),Z5999,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,Z7016,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R Z7173 u82 82),(R u1 Z104 1)⟩,⟨Z1006,(R (R Z4576 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2119,Z5219,Z2119,Z2119⟩,⟨(R u127 Z2850 127),Z6595,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3810,(R Z7273 u82 82),(R u15 Z308 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4758 u36 36) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2252,Z5409,Z2252,Z2252⟩,⟨(R u63 Z3024 63),(R Z6765 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z481,(R Z4071 u76 76),(R Z7494 u88 88),Z481⟩,⟨Z1492,(R Z4905 u76 76),Z1492,Z1492⟩,⟨Z2498,(R (R Z5767 u36 36) u100 100),Z2498,Z2498⟩,⟨(R u110 Z3215 110),(R Z6907 u82 82),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z735 15),Z4268,(R Z7692 u94 94),(R u15 Z735 15)⟩,⟨(R u102 Z1956 102),(R Z5046 u76 76),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2671 u36 36),Z6079,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3393,(R Z7043 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z162,Z3688,(R Z7194 u82 82),Z162⟩,⟨Z1059,Z4648,Z1059,Z1059⟩,⟨Z2150,Z5292,Z2150,Z2150⟩,⟨Z2888,Z6655,Z2888,Z2888⟩⟩,⟨⟨Z365,Z3859,(R Z7311 u88 88),Z365⟩,⟨(R Z1208 u32 32),Z4787,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2291 u76 76),(R (R Z5465 u36 36) u100 100),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3093 u28 28),(R Z6796 u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z536,(R Z4114 u76 76),(R Z7525 u88 88),Z536⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4931 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z5783 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),Z6943,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4306,Z7736,(R u15 Z760 15)⟩,⟨Z1977,Z5075,Z1977,Z1977⟩,⟨(R u49 Z2706 49),Z6167,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3451,(R Z7085 u88 88),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R Z7090 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R (R Z4330 u36 36) u100 100),Z7746,(R u79 Z786 79)⟩,⟨Z2001,Z5085,Z2001,Z2001⟩,⟨(R u113 Z2733 113),(R Z6207 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z173,Z3694,(R (R Z7202 u82 82) u88 88),Z173⟩,⟨Z1072,Z4668,Z1072,Z1072⟩,⟨(R Z2159 u46 46),Z5301,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2902,Z6683,Z2902,Z2902⟩⟩,⟨⟨Z373,Z3868,(R Z7318 u88 88),Z373⟩,⟨Z1274,Z4794,Z1274,Z1274⟩,⟨Z2312,(R (R Z5471 u36 36) u100 100),Z2312,Z2312⟩,⟨Z3099,(R Z6801 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z557 79),Z4126,(R Z7531 u88 88),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4937 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z5788 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3257 127),(R Z6950 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,(R Z7125 u94 94),(R u65 Z28 65)⟩,⟨Z935,Z4452,Z7786,Z935⟩,⟨Z2039,(R (R Z5152 u36 36) u100 100),Z2039,Z2039⟩,⟨(R Z2778 u38 38),(R Z6363 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R Z7224 u82 82),(R u65 Z226 65)⟩,⟨Z1089,Z4720,Z1089,Z1089⟩,⟨Z2178,Z5348,Z2178,Z2178⟩,⟨(R u113 Z2953 113),Z6726,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3986,Z7389,(R Z403 u88 88)⟩,⟨(R u26 Z1308 26),(R (R Z4839 u36 36) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5507,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3124,Z6842,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R Z7554 u88 88),(R u79 Z646 79)⟩,⟨Z1765,(R Z4961 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2569 113),Z5863,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6990 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7155,(R u1 Z45 1)⟩,⟨Z973,Z4504,Z7846,Z973⟩,⟨(R Z2081 u100 100),Z5196,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2815 63),Z6543,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3769,(R Z7254 u82 82),(R u102 Z283 102)⟩,⟨Z1130,(R Z4745 u76 76),Z1130,Z1130⟩,⟨Z2236,Z5393,Z2236,Z2236⟩,⟨Z3002,(R (R Z6750 u82 82) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z4044,(R Z7442 u94 94),(R u65 Z450 65)⟩,⟨(R u92 Z1429 92),Z4890,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5669 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3190,(R Z6884 u82 82),Z3190,Z3190⟩⟩,⟨⟨Z708,Z4228,Z7604,Z708⟩,⟨Z1897,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2633 113),Z6023,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,Z7022,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R Z7180 u82 82),(R u65 Z126 65)⟩,⟨Z1026,(R (R Z4582 u36 36) u100 100),Z1026,Z1026⟩,⟨Z2131,Z5251,Z2131,Z2131⟩,⟨Z2872,Z6611,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R Z7280 u82 82),(R u79 Z334 79)⟩,⟨Z1186,Z4768,Z1186,Z1186⟩,⟨(R Z2263 u36 36),Z5415,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3049 127),Z6774,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4089 u76 76),(R (R Z7512 u88 88) u94 94),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1499 u95 95),(R Z4915 u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2514 49),(R (R Z5772 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),(R Z6915 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4284,(R Z7710 u94 94),(R u79 Z742 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z5055 u76 76),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z2684,(R Z6103 u82 82),Z2684,Z2684⟩,⟨Z3405,(R Z7050 u82 82),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R Z7096 u94 94),(R u1 Z9 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4348,Z7752,(R u96 (R u79 Z794 79) 96)⟩,⟨Z2009,Z5094,Z2009,Z2009⟩,⟨(R u113 Z2744 113),(R Z6227 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3701,(R (R Z7207 u82 82) u88 88),(R Z190 u100 100)⟩,⟨Z1077,Z4680,Z1077,Z1077⟩,⟨Z2165,Z5312,Z2165,Z2165⟩,⟨(R Z2910 u88 88),Z6707,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z377,Z3876,(R Z7343 u94 94),Z377⟩,⟨(R Z1285 u90 90),Z4798,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u110 Z2326 110),Z5487,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u92 Z3107 92),(R Z6807 u94 94),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z580,Z4142,(R Z7537 u88 88),Z580⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4945 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z5834,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R Z6956 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,Z7129,(R u65 Z32 65)⟩,⟨Z948,Z4460,Z7802,Z948⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5156 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2789 102),(R Z6383 u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R (R Z7239 u82 82) u94 94),(R u65 Z239 65)⟩,⟨Z1093,Z4728,Z1093,Z1093⟩,⟨Z2182,(R (R Z5353 u36 36) u100 100),Z2182,Z2182⟩,⟨Z2961,(R Z6731 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z411 1),Z4002,(R (R Z7400 u88 88) u94 94),(R u1 Z411 1)⟩,⟨(R Z1363 u28 28),(R (R Z4861 u36 36) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R (R Z5611 u36 36) u100 100),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3151 127),Z6855,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4202,(R Z7559 u88 88),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),(R Z4965 u76 76),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2575 113),Z5872,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z6996,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,Z7162,(R u65 Z66 65)⟩,⟨Z980,Z4512,Z980,Z980⟩,⟨Z2105,Z5202,Z2105,Z2105⟩,⟨(R u127 Z2834 127),Z6563,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z287,Z3791,(R Z7260 u82 82),Z287⟩,⟨Z1154,(R Z4749 u76 76),Z1154,Z1154⟩,⟨Z2241,Z5399,Z2241,Z2241⟩,⟨Z3012,(R Z6755 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u26 Z462 26),(R Z4052 u76 76),Z7471,(R u26 Z462 26)⟩,⟨Z1452,Z4898,Z1452,Z1452⟩,⟨(R Z2475 u46 46),Z5702,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R Z3200 u46 46),Z6899,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z726 15),Z4242,Z7624,(R u15 Z726 15)⟩,⟨Z1911,(R Z5032 u76 76),Z1911,Z1911⟩,⟨Z2645,(R Z6035 u82 82),Z2645,Z2645⟩,⟨Z3368,Z7034,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R Z7185 u82 82),(R u65 Z130 65)⟩,⟨Z1046,(R (R Z4587 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2136,(R (R Z5271 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2880,Z6627,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R Z7286 u82 82),(R u79 Z343 79)⟩,⟨Z1194,Z4778,Z1194,Z1194⟩,⟨(R Z2268 u36 36),Z5436,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u127 Z3057 127),(R Z6779 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4098 u76 76),(R (R Z7516 u88 88) u94 94),Z512⟩,⟨Z1508,(R Z4919 u76 76),Z1508,Z1508⟩,⟨(R u49 Z2524 49),(R (R Z5776 u36 36) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3239 63),Z6925,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4290,(R Z7718 u94 94),(R u79 Z747 79)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z5061,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z2695,Z6131,Z2695,Z2695⟩,⟨Z3430,(R Z7057 u94 94),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z7102,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4360,Z7761,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,Z5099,Z2022,Z2022⟩,⟨Z2755,Z6267,Z2755,Z2755⟩⟩,⟨⟨Z194,Z3708,(R (R Z7212 u82 82) u88 88),Z194⟩,⟨Z1081,Z4696,Z1081,Z1081⟩,⟨Z2170,Z5319,Z2170,Z2170⟩,⟨(R u49 Z2920 49),Z6716,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z383,Z3881,(R Z7352 u94 94),Z383⟩,⟨(R u26 Z1294 26),Z4810,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2347,Z5496,Z2347,Z2347⟩,⟨Z3111,Z6817,Z3111,Z3111⟩⟩,⟨⟨(R Z590 u28 28),Z4164,(R Z7543 u88 88),(R Z590 u28 28)⟩,⟨Z1712,(R Z4949 u76 76),Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z5848,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),Z6964,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,Z7134,(R u1 Z37 1)⟩,⟨Z961,(R (R Z4476 u36 36) u100 100),Z7818,Z961⟩,⟨(R u102 Z2060 102),Z5179,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2794,Z6423,Z2794,Z2794⟩⟩,⟨⟨Z261,Z3758,(R (R Z7243 u82 82) u94 94),Z261⟩,⟨Z1112,(R Z4734 u76 76),Z1112,Z1112⟩,⟨Z2193,Z5361,Z2193,Z2193⟩,⟨Z2977,(R Z6737 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z429,Z4024,(R Z7408 u88 88),Z429⟩,⟨(R u92 Z1370 92),(R (R Z4865 u36 36) u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z5616 u36 36) u100 100),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3162 127),Z6866,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z692,(R (R Z4213 u36 36) u100 100),(R Z7566 u88 88),Z692⟩,⟨(R Z1813 u100 100),(R Z4990 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),(R Z5975 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,Z7002,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7170,Z88⟩,⟨Z989,(R (R Z4568 u36 36) u100 100),Z989,Z989⟩,⟨Z2112,Z5207,Z2112,Z2112⟩,⟨(R u127 Z2846 127),Z6579,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3795,(R Z7267 u82 82),(R u102 Z293 102)⟩,⟨Z1171,Z4753,Z1171,Z1171⟩,⟨Z2246,Z5404,Z2246,Z2246⟩,⟨(R Z3016 u90 90),(R Z6761 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4062 u76 76),(R (R Z7490 u88 88) u94 94),(R u26 Z473 26)⟩,⟨Z1471,Z4902,Z1471,Z1471⟩,⟨Z2479,(R (R Z5764 u36 36) u100 100),Z2479,Z2479⟩,⟨(R u110 Z3209 110),(R (R Z6903 u82 82) u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z731 15),Z4262,Z7632,(R u15 Z731 15)⟩,⟨(R u102 Z1953 102),(R Z5043 u76 76),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2665,Z6067,Z2665,Z2665⟩,⟨Z3378,(R (R Z7039 u82 82) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z147,Z3680,(R (R Z7191 u82 82) u94 94),Z147⟩,⟨Z1053,Z4632,Z1053,Z1053⟩,⟨Z2144,(R (R Z5275 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2884,Z6647,Z2884,Z2884⟩⟩,⟨⟨Z356,Z3848,(R Z7307 u88 88),Z356⟩,⟨(R Z1203 u32 32),Z4783,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2280,(R (R Z5444 u36 36) u100 100),Z2280,Z2280⟩,⟨Z3071,Z6791,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z524 15),(R Z4108 u76 76),(R (R Z7521 u88 88) u94 94),(R u15 Z524 15)⟩,⟨(R u26 Z1518 26),(R Z4925 u76 76),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2528 113),(R (R Z5780 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3245 63),(R Z6932 u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4300,(R Z7726 u94 94),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1969 102),Z5070,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2699 u100 100),Z6147,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3436,(R Z7071 u94 94),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7119 u94 94),(R u65 Z24 65)⟩,⟨(R u26 Z875 26),Z4440,Z7775,(R u26 Z875 26)⟩,⟨Z2028,(R (R Z5128 u36 36) u100 100),Z2028,Z2028⟩,⟨Z2771,Z6291,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z213 1),Z3719,(R Z7217 u82 82),(R u1 Z213 1)⟩,⟨Z1085,Z4710,Z1085,Z1085⟩,⟨(R u110 Z2174 110),Z5325,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u113 Z2943 113),Z6721,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z394,(R Z3974 u76 76),Z7374,Z394⟩,⟨(R u26 Z1298 26),Z4834,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5503,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u92 Z3115 92),(R Z6836 u94 94),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z622 15),Z4178,(R Z7547 u88 88),(R u15 Z622 15)⟩,⟨(R Z1736 u36 36),(R Z4954 u76 76),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2549 49),Z5853,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R Z6982 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,Z7147,(R u1 Z41 1)⟩,⟨Z967,Z4496,Z7826,Z967⟩,⟨(R u102 Z2070 102),Z5190,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u102 Z2799 102),(R Z6515 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3762,(R Z7249 u82 82),(R Z272 u38 38)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4739 u76 76),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2218,(R (R Z5378 u36 36) u100 100),Z2218,Z2218⟩,⟨Z2986,Z6745,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R Z7435 u94 94),(R u65 Z441 65)⟩,⟨Z1381,Z4880,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5649,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3166 127),Z6876,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4222,(R Z7586 u94 94),(R Z696 u46 46)⟩,⟨(R Z1892 u38 38),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2622 113),Z6003,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3328,Z7017,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R (R Z7174 u82 82) u88 88),(R u65 Z115 65)⟩,⟨(R u92 Z1016 92),(R (R Z4577 u36 36) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2121,Z5220,Z2121,Z2121⟩,⟨(R u127 Z2852 127),Z6597,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3811,(R Z7275 u82 82),(R u15 Z309 15)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4761,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2254,Z5410,Z2254,Z2254⟩,⟨(R u63 Z3025 63),Z6766,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z492,(R Z4072 u76 76),(R Z7496 u88 88),Z492⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z4906 u76 76),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2505,(R (R Z5768 u36 36) u100 100),Z2505,Z2505⟩,⟨(R u110 Z3217 110),(R Z6909 u82 82),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4273 u36 36) u100 100),(R Z7695 u94 94),(R u15 Z736 15)⟩,⟨(R u102 Z1957 102),(R Z5049 u76 76),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2672 u36 36),Z6083,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3394,(R Z7044 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3689,(R Z7195 u82 82),(R Z164 u36 36)⟩,⟨Z1063,Z4652,Z1063,Z1063⟩,⟨Z2151,Z5294,Z2151,Z2151⟩,⟨Z2891,Z6663,Z2891,Z2891⟩⟩,⟨⟨Z366,Z3860,(R Z7313 u88 88),Z366⟩,⟨Z1235,(R (R Z4789 u36 36) u100 100),Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5466 u36 36) u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3094 u28 28),(R Z6797 u88 88),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4116 u76 76),(R Z7526 u88 88),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4933 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z5784 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),Z6944,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4308,Z7739,(R u15 Z762 15)⟩,⟨Z1978,(R (R Z5078 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u49 Z2707 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3452,(R Z7086 u88 88),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,(R Z7092 u88 88),(R u1 Z6 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4332 u36 36) u100 100),Z7747,(R u96 (R u79 Z787 79) 96)⟩,⟨Z2002,Z5086,Z2002,Z2002⟩,⟨(R u113 Z2738 113),(R Z6211 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z179,Z3696,(R (R (R Z7204 u82 82) u88 88) u94 94),Z179⟩,⟨Z1074,Z4672,Z1074,Z1074⟩,⟨(R Z2162 u46 46),Z5307,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2907 u88 88),Z6685,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z374,Z3873,(R Z7319 u88 88),Z374⟩,⟨Z1280,Z4795,Z1280,Z1280⟩,⟨Z2315,(R (R Z5472 u36 36) u100 100),Z2315,Z2315⟩,⟨(R u92 Z3101 92),(R Z6803 u88 88),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R Z562 u76 76),Z4128,(R Z7532 u88 88),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4939 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z5818,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3258 127),(R Z6951 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7126 u94 94),(R u65 Z29 65)⟩,⟨Z938,Z4454,Z7790,Z938⟩,⟨Z2040,(R (R Z5153 u36 36) u100 100),Z2040,Z2040⟩,⟨(R Z2779 u38 38),(R Z6367 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3730,(R Z7225 u82 82),(R u65 Z227 65)⟩,⟨Z1090,Z4722,Z1090,Z1090⟩,⟨(R u110 Z2179 110),Z5349,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u113 Z2955 113),Z6728,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3988,Z7395,(R Z404 u88 88)⟩,⟨(R (R u26 Z1311 26) u28 28),Z4842,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z5508,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u63 Z3127 63),Z6843,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4188,(R Z7555 u88 88),(R u79 Z647 79)⟩,⟨(R Z1786 u36 36),(R Z4962 u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2570 113),Z5864,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3298 127),(R Z6991 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7156,(R u65 Z62 65)⟩,⟨Z974,Z4506,Z7847,Z974⟩,⟨Z2083,(R (R Z5198 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u63 Z2821 63),Z6547,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z284,Z3771,(R Z7255 u82 82),Z284⟩,⟨Z1132,(R Z4746 u76 76),Z1132,Z1132⟩,⟨Z2237,Z5394,Z2237,Z2237⟩,⟨Z3003,(R Z6751 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z452 65),Z4046,Z7446,(R u65 Z452 65)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z4892,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5670 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3195,(R Z6887 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u110 Z710 110),Z4232,Z7611,(R u110 Z710 110)⟩,⟨(R u102 Z1899 102),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2634 113),Z6025,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,Z7026,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R Z7181 u82 82),(R u65 Z127 65)⟩,⟨Z1027,(R (R Z4584 u36 36) u100 100),Z1027,Z1027⟩,⟨Z2133,Z5254,Z2133,Z2133⟩,⟨Z2874,Z6619,Z2874,Z2874⟩⟩,⟨⟨(R u79 Z335 79),Z3826,(R Z7282 u82 82),(R u79 Z335 79)⟩,⟨Z1188,Z4769,Z1188,Z1188⟩,⟨(R Z2264 u36 36),Z5416,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3050 127),Z6776,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4091 u76 76),(R (R Z7513 u88 88) u94 94),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1505 26),(R Z4916 u76 76),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2515 49),(R (R Z5773 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),(R Z6916 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4285,(R Z7715 u94 94),(R u79 Z743 79)⟩,⟨(R u102 Z1962 102),(R Z5056 u76 76),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2686,Z6107,Z2686,Z2686⟩,⟨Z3408,(R Z7051 u82 82),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,Z7097,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4352,Z7753,(R u49 (R u1 Z821 1) 49)⟩,⟨Z2010,Z5095,Z2010,Z2010⟩,⟨(R u113 Z2745 113),(R Z6231 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3703,(R (R Z7208 u82 82) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1078,Z4684,Z1078,Z1078⟩,⟨Z2166,Z5314,Z2166,Z2166⟩,⟨(R Z2911 u88 88),Z6711,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z378,Z3878,(R Z7348 u94 94),Z378⟩,⟨(R Z1286 u90 90),Z4800,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u110 Z2327 110),Z5490,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3108,Z6811,Z3108,Z3108⟩⟩,⟨⟨(R Z586 u28 28),Z4144,(R Z7538 u88 88),(R Z586 u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4946 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z5839,Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R Z6957 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,Z7130,(R u65 Z34 65)⟩,⟨Z949,Z4464,Z7807,Z949⟩,⟨(R (R Z2053 u36 36) u38 38),Z5167,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),(R Z6395 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z247,Z3739,(R (R Z7240 u82 82) u94 94),Z247⟩,⟨Z1094,Z4730,Z1094,Z1094⟩,⟨Z2186,Z5356,Z2186,Z2186⟩,⟨Z2965,Z6732,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4010 u36 36) u100 100),(R Z7401 u88 88),(R u1 Z415 1)⟩,⟨(R Z1364 u28 28),(R (R Z4862 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2390 110),(R (R Z5613 u36 36) u100 100),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3152 127),Z6856,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4204,(R Z7560 u88 88),(R u79 Z660 79)⟩,⟨Z1791,(R Z4979 u76 76),Z1791,Z1791⟩,⟨(R Z2593 u82 82),Z5959,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3318,Z6998,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7164,(R u65 Z68 65)⟩,⟨Z982,(R (R Z4558 u36 36) u100 100),Z982,Z982⟩,⟨Z2107,Z5204,Z2107,Z2107⟩,⟨(R u127 Z2837 127),Z6567,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3792,(R Z7263 u82 82),(R u102 Z288 102)⟩,⟨Z1155,(R Z4750 u76 76),Z1155,Z1155⟩,⟨Z2242,Z5400,Z2242,Z2242⟩,⟨(R Z3013 u90 90),(R Z6756 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4056 u76 76),Z7472,(R u26 Z465 26)⟩,⟨Z1468,Z4899,Z1468,Z1468⟩,⟨(R Z2476 u46 46),(R (R Z5761 u36 36) u100 100),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R Z3201 u46 46),Z6900,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z727 15),Z4244,Z7625,(R u15 Z727 15)⟩,⟨Z1923,(R Z5033 u76 76),Z1923,Z1923⟩,⟨Z2647,(R Z6047 u88 88),Z2647,Z2647⟩,⟨Z3372,Z7035,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3666,(R Z7186 u82 82),Z139⟩,⟨Z1048,(R (R Z4588 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2138,(R (R Z5272 u36 36) u100 100),Z2138,Z2138⟩,⟨Z2881,Z6631,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z344 79),Z3831,(R Z7290 u82 82),(R u79 Z344 79)⟩,⟨Z1195,Z4780,Z1195,Z1195⟩,⟨Z2269,Z5439,Z2269,Z2269⟩,⟨(R u127 Z3061 127),(R Z6782 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4100 u76 76),(R (R Z7517 u88 88) u94 94),(R u15 Z517 15)⟩,⟨Z1509,(R Z4920 u76 76),Z1509,Z1509⟩,⟨(R u113 Z2525 113),(R (R Z5777 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),Z6927,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4292,(R Z7722 u94 94),(R u79 Z748 79)⟩,⟨(R u102 Z1966 102),(R (R Z5063 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2696 u100 100),Z6135,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3432,Z7063,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7104,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4422,Z7762,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2024,Z5100,Z2024,Z2024⟩,⟨Z2757,Z6275,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z200 1),Z3710,(R (R Z7213 u82 82) u88 88),(R u1 Z200 1)⟩,⟨Z1082,Z4698,Z1082,Z1082⟩,⟨Z2171,Z5322,Z2171,Z2171⟩,⟨(R u49 Z2921 49),(R Z6717 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z386,Z3882,Z7355,Z386⟩,⟨(R u26 Z1295 26),Z4811,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u110 Z2375 110),Z5497,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u92 Z3112 92),(R Z6829 u94 94),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R Z591 u28 28),Z4168,(R Z7544 u88 88),(R Z591 u28 28)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z4950 u76 76),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2546 49),Z5849,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z6968,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3551,Z7135,(R u1 Z38 1)⟩,⟨Z964,Z4484,Z7822,Z964⟩,⟨Z2064,Z5181,Z2064,Z2064⟩,⟨(R u102 Z2795 102),Z6447,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3759,(R (R Z7245 u82 82) u94 94),(R Z269 u38 38)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4735 u76 76),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2212,(R (R Z5374 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u26 Z2978 26),Z6738,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4028,(R Z7409 u88 88),(R u65 Z434 65)⟩,⟨(R u92 Z1371 92),(R (R Z4866 u36 36) u100 100),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u110 Z2397 110),Z5635,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u127 Z3163 127),Z6867,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4214 u36 36) u100 100),(R Z7581 u94 94),(R Z693 u46 46)⟩,⟨(R Z1814 u100 100),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),Z5991,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,Z7009,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z7171,(R u1 Z91 1)⟩,⟨(R u92 Z1004 92),(R (R Z4572 u36 36) u100 100),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2113,(R (R Z5212 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u127 Z2847 127),Z6583,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z294,Z3799,(R Z7269 u82 82),Z294⟩,⟨Z1174,Z4755,Z1174,Z1174⟩,⟨Z2248,Z5406,Z2248,Z2248⟩,⟨(R Z3017 u90 90),(R Z6762 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4064 u76 76),(R Z7491 u88 88),(R u26 Z475 26)⟩,⟨Z1490,Z4903,Z1490,Z1490⟩,⟨(R u110 Z2491 110),(R (R Z5765 u36 36) u100 100),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u110 Z3211 110),(R Z6904 u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z732 15),Z4264,(R Z7688 u94 94),(R u15 Z732 15)⟩,⟨(R u102 Z1954 102),(R Z5044 u76 76),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2668 u36 36),Z6071,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3380,(R Z7040 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z152,Z3684,(R Z7192 u82 82),Z152⟩,⟨Z1057,Z4636,Z1057,Z1057⟩,⟨Z2145,(R (R Z5276 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2885,Z6649,Z2885,Z2885⟩⟩,⟨⟨Z357,Z3854,(R (R Z7309 u88 88) u94 94),Z357⟩,⟨Z1205,Z4784,Z1205,Z1205⟩,⟨(R Z2289 u100 100),Z5450,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3085,(R Z6793 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z529 15),(R Z4110 u76 76),(R Z7522 u88 88),(R u15 Z529 15)⟩,⟨(R u26 Z1519 26),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2529 113),(R (R Z5781 u36 36) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3247 63),(R Z6935 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z758,Z4302,(R Z7730 u94 94),Z758⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5072,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2700,Z6159,Z2700,Z2700⟩,⟨Z3437,(R Z7082 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7120 u94 94),(R u65 Z25 65)⟩,⟨Z887,Z4444,Z7779,Z887⟩,⟨Z2029,(R (R Z5149 u36 36) u100 100),Z2029,Z2029⟩,⟨(R Z2774 u38 38),Z6319,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z218,Z3722,(R Z7218 u82 82),Z218⟩,⟨Z1086,Z4712,Z1086,Z1086⟩,⟨(R u110 Z2175 110),Z5326,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u113 Z2946 113),Z6722,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z397,(R Z3976 u76 76),Z7380,Z397⟩,⟨(R u26 Z1305 26),Z4835,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u110 Z2380 110),Z5504,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u92 Z3116 92),(R Z6837 u94 94),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z634 15),Z4180,(R Z7549 u88 88),(R u15 Z634 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2550 49),Z5857,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6985 u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7151,(R u1 Z42 1)⟩,⟨Z969,Z4498,Z7830,Z969⟩,⟨(R u102 Z2071 102),Z5191,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2801,(R Z6531 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R Z273 u38 38),Z3763,(R Z7250 u82 82),(R Z273 u38 38)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2219,(R (R Z5379 u36 36) u100 100),Z2219,Z2219⟩,⟨Z2992,Z6747,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R Z7436 u94 94),(R u65 Z446 65)⟩,⟨(R Z1393 u95 95),Z4881,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5651,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3175,Z6877,Z3175,Z3175⟩⟩,⟨⟨(R Z697 u46 46),Z4224,(R Z7587 u94 94),(R Z697 u46 46)⟩,⟨(R Z1893 u38 38),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2623 113),Z6007,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,Z7019,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z7175 u82 82),(R u65 Z116 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4578 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2122,Z5221,Z2122,Z2122⟩,⟨Z2855,Z6599,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R Z7276 u82 82),(R u15 Z320 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4764,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2255,Z5412,Z2255,Z2255⟩,⟨(R u63 Z3031 63),(R Z6768 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z503,(R Z4076 u76 76),(R Z7498 u88 88),Z503⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z4908 u76 76),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2509 49),(R (R Z5769 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u110 Z3220 110),(R Z6910 u82 82),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4274 u36 36) u100 100),(R Z7696 u94 94),(R u15 Z737 15)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5051 u76 76),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R Z2673 u36 36),Z6091,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3395,(R Z7046 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3690,(R Z7197 u82 82),(R Z165 u36 36)⟩,⟨Z1064,Z4656,Z1064,Z1064⟩,⟨Z2152,Z5296,Z2152,Z2152⟩,⟨Z2896,Z6667,Z2896,Z2896⟩⟩,⟨⟨Z367,Z3861,(R Z7314 u88 88),Z367⟩,⟨(R u26 Z1236 26),Z4791,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5467 u36 36) u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R Z3095 u28 28),(R Z6798 u88 88),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4118 u76 76),(R Z7528 u88 88),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4934 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z5785 u36 36) u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3251 127),(R Z6946 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4310,Z7740,(R u15 Z763 15)⟩,⟨Z1980,Z5080,Z1980,Z1980⟩,⟨(R u49 Z2719 49),(R Z6195 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3454,(R Z7087 u88 88),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36464 ok36464)
