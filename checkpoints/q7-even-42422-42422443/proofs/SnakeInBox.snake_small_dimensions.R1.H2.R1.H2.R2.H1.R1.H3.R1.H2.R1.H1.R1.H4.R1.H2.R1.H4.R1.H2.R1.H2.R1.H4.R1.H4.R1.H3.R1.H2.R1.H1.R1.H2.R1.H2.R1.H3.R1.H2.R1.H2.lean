import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s14491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1720402) (lf 57349) (lf 57349)) (lf 116561655931074) (lf 17248952553) (lf 7895891089861657165840)) (node (lf 9887580933094851559428) (lf 13893197967) (lf 8658067577) (lf 981870486713860124)) (node (lf 6107389979) (lf 1126020867820241050) (lf 3342661) (lf 954863182198439990)) (node (lf 12550758539) (lf 66528037642281) (lf 1135014318145765392) (lf 7453250292487068925960))) (node (node (node (lf 1105927) (lf 120959567364166) (lf 1105927) (lf 1105927)) (lf 8486430125394151096454) (lf 16712130791) (lf 9297978747454954586128)) (node (lf 13892722831) (lf 120410953392339) (lf 3162371) (lf 9150449837458353291292)) (node (lf 121506572230797) (lf 68725718556701) (lf 3391835) (lf 900825483691229248)) (node (lf 2506810) (lf 16846266603) (lf 107212853313564) (lf 115457848393736))) (node (node (lf 40133852209159) (lf 13490495625) (lf 8255135803) (lf 7084252369413516525592)) (node (lf 720655664502898824) (lf 5704933445) (lf 3227925) (lf 9298140883638609985564)) (node (lf 1318945) (lf 876647) (lf 3178861) (lf 9150539929242110165056)) (node (lf 483371) (lf 13429788193594314358860) (lf 927848737836482614) (lf 108861046964236))) (node (node (lf 2885787659) (lf 51132458688525) (lf 141304224653533) (lf 9298023787849274884120)) (node (lf 14429659287) (lf 118211594469526) (lf 3227955) (lf 954873077803057192)) (node (lf 864779649611399312) (lf 1892455) (lf 3449251) (lf 1135026961187029068)) (node (lf 565315) (lf 16040943823) (lf 1080971125838446656) (lf 129753781469226)))) (node (node (node (node (lf 1204359) (lf 1933420) (lf 1204359) (lf 1204359)) (lf 47834058006599) (lf 137455464243410) (lf 6862891436130552741904)) (node (lf 10537246859) (lf 16174932169) (lf 1056889) (lf 819740899189112860)) (node (lf 14698127515) (lf 6241869909) (lf 3424585) (lf 7822284280641524072506)) (node (lf 1400973) (lf 136905372803303) (lf 878304192119652376) (lf 8707628889501600137224))) (node (node (node (lf 9597689991) (lf 8707809069770579001418) (lf 9597689991) (lf 9597689991)) (lf 57729259987013) (lf 16577880247) (lf 9297996761853464100880)) (node (lf 13892706439) (lf 120410819158163) (lf 3293443) (lf 9298059818845317169180)) (node (lf 990879889489084556) (lf 139103053766813) (lf 3318163) (lf 8855337980866691924032)) (node (lf 16577388711) (lf 16040943787) (lf 1135014318951071772) (lf 8707854069482969071624))) (node (node (lf 40134926016521) (lf 1663051) (lf 16980598971) (lf 9297861658262689251352)) (node (lf 5704491033) (lf 696389) (lf 3424537) (lf 864793387331960872)) (node (lf 2214797329) (lf 1990887) (lf 3285391) (lf 9298276011418640646208)) (node (lf 16778748074) (lf 138554573168874) (lf 878307492936286266) (lf 120955675049996))) (node (node (lf 9597722763) (lf 59928551661581) (lf 140754468831452) (lf 7822347312344609701912)) (node (lf 14429642887) (lf 1794139) (lf 3424567) (lf 136347495530536)) (node (lf 127005875364007) (lf 16040927463) (lf 3383707) (lf 9298276022413756923988)) (node (lf 1614019) (lf 16040714415) (lf 113262784528460) (lf 127554758180906)))) (node (node (node (node (lf 1597587) (lf 111063828348996) (lf 1597587) (lf 1597587)) (lf 118211393167559) (lf 204517485084756) (lf 9150287701274697891856)) (node (lf 3154255887) (lf 16107815112) (lf 1056833) (lf 7822257242551085383708)) (node (lf 14698111115) (lf 6241820749) (lf 3457357) (lf 9298059835337991585850)) (node (lf 1360147563759878158) (lf 136355549880550) (lf 954870333587488792) (lf 7453367386077380771848))) (node (node (node (lf 11208351879) (lf 8707908148962381332554) (lf 11208351879) (lf 11208351879)) (lf 1477220814650114056) (lf 9150697582724241866934) (lf 7822320286348798918672)) (node (lf 1224996691971784716) (lf 8929206034056162730178) (lf 3178765) (lf 981870486714155036)) (node (lf 1288047087359016974) (lf 138553297944732) (lf 3473761) (lf 954868679756578880)) (node (lf 2039991) (lf 9224444023324234301610) (lf 113262784528424) (lf 1146892))) (node (node (lf 110511187370119) (lf 1053962173398212802) (lf 16846250171) (lf 7822239225953552613400)) (node (lf 151738241974276) (lf 14295908548) (lf 3522847) (lf 1135009369000722472)) (node (lf 270353) (lf 1990851) (lf 3506545) (lf 8855392028460266979400)) (node (lf 8389140539) (lf 7584211023) (lf 1135014320964337722) (lf 8707908114877520871436))) (node (node (lf 11476885643) (lf 12249124504285601103884) (lf 2105595) (lf 9298113859841822457880)) (node (lf 1677910025) (lf 138003542139091) (lf 3473729) (lf 1135023662652096552)) (node (lf 126455515504774) (lf 16040911047) (lf 878304191582781456) (lf 7453115184498247565320)) (node (lf 1613893) (lf 1657386792662171752) (lf 136352529055820) (lf 120959433146436)))) (node (node (node (node (lf 4630585349) (lf 129755526299716) (lf 4630585349) (lf 4630585349)) (lf 118210990497927) (lf 8121147479) (lf 6862972500923845558288)) (node (lf 5301985295) (lf 16107765904) (lf 17249018097) (lf 864776895462899740)) (node (lf 237595) (lf 6241755165) (lf 3162451) (lf 1135009369000869946)) (node (lf 130853629149326) (lf 7315742795) (lf 107212853018652) (lf 8707745983091911983112))) (node (node (node (lf 13356032135) (lf 127558113624156) (lf 13356032135) (lf 13356032135)) (lf 128106595147973) (lf 17249018089) (lf 9298113855443775946768)) (node (lf 9731956873) (lf 8929206034056095482002) (lf 3375377) (lf 8043735265026314502172)) (node (lf 1269911) (lf 193522637176864) (lf 3162467) (lf 1116998268757835840)) (node (lf 2039961) (lf 13429788193594314408036) (lf 131954482479144) (lf 7453367388276404027404))) (node (node (lf 109961364447366) (lf 51132458688581) (lf 8389501021) (lf 9297996766251510611992)) (node (lf 5838675991) (lf 1540295949585793046) (lf 3260715) (lf 1080969471201902632)) (node (lf 12953329821) (lf 7047258181) (lf 3277173) (lf 981901273039798348)) (node (lf 175930450911264) (lf 16175194347) (lf 927848738507571264) (lf 111062083518506))) (node (node (lf 1155085) (lf 1504262753983479822) (lf 2056431) (lf 85767007567900)) (node (lf 87971199107208) (lf 138003407855819) (lf 3178821) (lf 954858784151928878)) (node (lf 1342130966965346314) (lf 15503777959) (lf 963877532305375248) (lf 8559919828922833928200)) (node (lf 97926090784102505085681668) (lf 16175194349) (lf 1135043458626453624) (lf 120959567364166))))) (node (node (node (node (node (lf 548875) (lf 127557442535506) (lf 548875) (lf 548875)) (lf 13423386818) (lf 1153054011731837160) (lf 702640709391581200)) (node (lf 9887797105876965343236) (lf 16040714439) (lf 8658067569) (lf 1080949679992406044)) (node (lf 10537361555) (lf 1126020867820175514) (lf 3162439) (lf 7379562422871689527354)) (node (lf 15772115115) (lf 62129453998121) (lf 878287699444989976) (lf 7748398197666958622728))) (node (node (node (lf 2617319431) (lf 127556637229126) (lf 2617319431) (lf 2617319431)) (lf 8486466154191170060422) (lf 16712130775) (lf 7084387473004291375120)) (node (lf 11745222795) (lf 133605092925651) (lf 3187075) (lf 9298023790048298139676)) (node (lf 121506840682637) (lf 68725718491165) (lf 3440987) (lf 7600959383852160712768)) (node (lf 1499191) (lf 15906726091) (lf 927848736091652124) (lf 8707809033486695284744))) (node (node (lf 22541129293829) (lf 128106595131529) (lf 16980599027) (lf 702645109854011416)) (node (lf 14161207443) (lf 696403) (lf 3277077) (lf 9298239962830412316700)) (node (lf 2214830097) (lf 876611) (lf 3244397) (lf 9298113881832055013440)) (node (lf 1007675) (lf 16175177963) (lf 1080971125167358006) (lf 111060070252556))) (node (node (lf 5033271307) (lf 59928551710733) (lf 140754468946156) (lf 7822320290746845429784)) (node (lf 12282159251) (lf 135254360342678) (lf 3277107) (lf 116553870311464)) (node (lf 30239724216359) (lf 7047274567) (lf 3187075) (lf 1117024657037197388)) (node (lf 581699) (lf 16040943791) (lf 1116999922857476160) (lf 107763548586026)))) (node (node (node (node (lf 1597575) (lf 129757136912476) (lf 1597575) (lf 1597575)) (lf 43435608825863) (lf 8389599317) (lf 7084252365015470014480)) (node (lf 10537279629) (lf 13893181585) (lf 8658034753) (lf 9150404801462079504412)) (node (lf 12550627475) (lf 6241869901) (lf 3162443) (lf 8855301948771138011194)) (node (lf 1941675) (lf 132506789404873) (lf 878307490654584856) (lf 107761266884616))) (node (node (node (lf 10134560903) (lf 120959835799626) (lf 10134560903) (lf 10134560903)) (lf 40136939708425) (lf 16577781975) (lf 864770298393133072)) (node (lf 13892968591) (lf 133605361377491) (lf 3482023) (lf 927827290380402716)) (node (lf 120956816408716) (lf 139103053717661) (lf 3375457) (lf 9150485886046581620800)) (node (lf 135252212498582) (lf 16846250187) (lf 107214597963816) (lf 93467883945996))) (node (node (lf 40134926082057) (lf 50033081294923) (lf 16846315739) (lf 83567984312344)) (node (lf 151734483877892) (lf 121510330785989) (lf 3522841) (lf 102259682132008)) (node (lf 4362346521) (lf 1892547) (lf 3375473) (lf 954873077803089992)) (node (lf 16778748058) (lf 1957999) (lf 107214866579514) (lf 127552744914956))) (node (node (lf 10403029131) (lf 12249124504285601153092) (lf 1056879) (lf 7896161310237346398232)) (node (lf 14429905047) (lf 50033349713947) (lf 3178813) (lf 138546787221544)) (node (lf 127005875298439) (lf 16577798375) (lf 3506559) (lf 6272523563778688778248)) (node (lf 1630403) (lf 8855513644349823500462) (lf 116561319460940) (lf 8707908131370195288106)))) (node (node (node (node (lf 106662426919046) (lf 115461874925636) (lf 106662426919046) (lf 106662426919046)) (lf 127007486189767) (lf 1675407239156629588) (lf 9297861653864642740240)) (node (lf 5301739535) (lf 13826064528) (lf 17249050873) (lf 8855274910680699322396)) (node (lf 14698373275) (lf 8389369941) (lf 3359055) (lf 954865381221695546)) (node (lf 1360147563759845390) (lf 131957033582792) (lf 1080971123154092056) (lf 7748515291257270468616))) (node (node (node (lf 13355835527) (lf 120960372670546) (lf 13355835527) (lf 13355835527)) (lf 1477237857281687560) (lf 2039929) (lf 954842291477512208)) (node (lf 1224996691971784712) (lf 8043744303020015894674) (lf 3244301) (lf 1080949679992700956)) (node (lf 1319067) (lf 138553297895580) (lf 3490145) (lf 963875879145537600)) (node (lf 16711688375) (lf 1941613) (lf 116561319460904) (lf 120955675049996))) (node (node (lf 110511187435657) (lf 981897982089117834) (lf 16846119099) (lf 7084387477402337886232)) (node (lf 151738242007044) (lf 14765695172) (lf 3309863) (lf 900825483422728232)) (node (lf 532513) (lf 133056612319426) (lf 3539313) (lf 9150539933640156676168)) (node (lf 8389091357) (lf 7584210991) (lf 900827140743299136) (lf 8707628905994274553894))) (node (node (lf 13624369291) (lf 1695823) (lf 2105591) (lf 783712100156768284)) (node (lf 1261025489527685128) (lf 121510733439131) (lf 3506497) (lf 1135043453861691432)) (node (lf 126456052375686) (lf 16040911015) (lf 878307490117713936) (lf 7748263089678137262088)) (node (lf 46734412161093) (lf 1657395039200723052) (lf 138551552344140) (lf 127556503011396)))) (node (node (node (node (lf 106501) (lf 8560280149878373056580) (lf 106501) (lf 106501)) (lf 127007083520135) (lf 8121147447) (lf 9297942718657935556624)) (node (lf 9731956875) (lf 1728595) (lf 17249018049) (lf 7600923335263932383260)) (node (lf 270365) (lf 8389369885) (lf 3359063) (lf 9298113878533520130106)) (node (lf 130853629116558) (lf 7315742763) (lf 878301993364799516) (lf 108860778528776))) (node (node (node (lf 7305658333200028598407) (lf 129757136912476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15638012103) (lf 140754200477928) (lf 9150548910053085855760)) (node (lf 9731940489) (lf 1744981) (lf 3457297) (lf 8855392004271011168284)) (node (lf 1269903) (lf 193522637176864) (lf 3309923) (lf 1135012667535753280)) (node (lf 16711688345) (lf 13429734148749317144652) (lf 136352529055784) (lf 107761535320076))) (node (node (lf 109961364504713) (lf 59928551710789) (lf 1024109) (lf 7379562404179991855128)) (node (lf 5838921751) (lf 135804116164807) (lf 3326251) (lf 1116998268757737512)) (node (lf 10805780625) (lf 893029) (lf 3309941) (lf 1080980466318344268)) (node (lf 17248559265) (lf 16175194343) (lf 954870336271843392) (lf 1392682))) (node (node (lf 42332338626571) (lf 1504262753983447054) (lf 2023663) (lf 927827290380107804)) (node (lf 1269787) (lf 120410684874907) (lf 3227973) (lf 837769591349788726)) (node (lf 12550791339) (lf 9076870068535266164902) (lf 981891930814890000) (lf 8707493781512778776584)) (node (lf 97926681079912863791333380) (lf 16175194345) (lf 5756068777307456864272) (lf 1654858))))) (node (node (node (node (node (lf 1161964988416442372) (lf 1802332) (lf 1161964988416442372) (lf 1161964988416442372)) (lf 14228693186) (lf 16577880275) (lf 6420169578360718196752)) (node (lf 9887797112474035109892) (lf 13893165199) (lf 1056893) (lf 1116978477548240924)) (node (lf 10537361547) (lf 1126020317460381850) (lf 3260743) (lf 864793388137316410)) (node (lf 15771984011) (lf 66527500509225) (lf 107212584583192) (lf 93467615510536))) (node (node (node (lf 4764803079) (lf 8707854103567829532742) (lf 4764803079) (lf 4764803079)) (lf 8486466157489704943750) (lf 16712130743) (lf 837748700628860944)) (node (lf 13892706443) (lf 118211795902611) (lf 3260675) (lf 900805692481929244)) (node (lf 87971467575436) (lf 139103053766869) (lf 3473755) (lf 7822320312737077985344)) (node (lf 1396180759362191382) (lf 15906726059) (lf 1080971123422527516) (lf 127552476479496))) (node (node (lf 22541666230281) (lf 15638012041) (lf 16980599019) (lf 7822122132363240767512)) (node (lf 14161240211) (lf 6241820741) (lf 3293461) (lf 9298275991627431346204)) (node (lf 4362346525) (lf 1594332549051351106) (lf 3260781) (lf 9150666030031676768320)) (node (lf 138001260044443) (lf 16980484331) (lf 1116999922186387510) (lf 8117477196528920117260))) (node (node (lf 5033517067) (lf 59929625468997) (lf 140754468946140) (lf 954846689524023320)) (node (lf 14429642899) (lf 135254360244374) (lf 3309875) (lf 117653516156968)) (node (lf 10847144912192706764806) (lf 7047274535) (lf 3416479) (lf 9150666041026793046100)) (node (lf 614467) (lf 16040911055) (lf 1135014321366990912) (lf 108863060230186)))) (node (node (node (node (lf 1204363) (lf 129757942218856) (lf 1204363) (lf 1204363)) (lf 47834057990151) (lf 204517485248612) (lf 702640711807500304)) (node (lf 85771571798154) (lf 16174932113) (lf 1056881) (lf 7379535384781250838556)) (node (lf 14698111123) (lf 8389369947) (lf 3375437) (lf 9150449853951027707962)) (node (lf 1941645) (lf 136904835915977) (lf 107212584878104) (lf 1114120))) (node (node (node (lf 11208302727) (lf 127556905664586) (lf 11208302727) (lf 11208302727)) (lf 57729259986953) (lf 16577781943) (lf 7822284257551779889168)) (node (lf 1187857) (lf 133605092909203) (lf 3383707) (lf 954848888547278876)) (node (lf 120957017759884) (lf 138553297944788) (lf 3408225) (lf 9298059838636526469184)) (node (lf 1581239) (lf 16846250155) (lf 107214866432040) (lf 107761535320076))) (node (node (lf 84122371432583) (lf 99740291179273090748661770) (lf 16846315707) (lf 954846689523728408)) (node (lf 1243039678521868292) (lf 120960574963908) (lf 3359007) (lf 954865381221548072)) (node (lf 270361) (lf 1990891) (lf 3457393) (lf 1080973869248512072)) (node (lf 137451504222362) (lf 7584211051) (lf 927848738104918074) (lf 129751768203276))) (node (node (lf 13624254603) (lf 12249052438445024641036) (lf 974959) (lf 8855392002071987912728)) (node (lf 7896026202252887867526) (lf 12765696388745191309338) (lf 3277117) (lf 1080980466318344232)) (node (lf 100067236438150) (lf 15638257863) (lf 878287698908119056) (lf 7231754255613330292744)) (node (lf 1663171) (lf 1974385) (lf 117660831105100) (lf 111063828348996)))) (node (node (node (node (lf 872488965) (lf 120959433146436) (lf 872488965) (lf 872488965)) (lf 113812943986823) (lf 2023543) (lf 837748699420753936)) (node (lf 5301723147) (lf 131955221397648) (lf 17249050865) (lf 9150422815860589019164)) (node (lf 8043618171440365453450) (lf 6241820701) (lf 3408207) (lf 1080966172667117626)) (node (lf 96218677297294) (lf 136355080093896) (lf 1116999920173121560) (lf 107761266884616))) (node (node (node (lf 11208417415) (lf 127557442535506) (lf 11208417415) (lf 11208417415)) (lf 1477237857281671176) (lf 1693423836756623464) (lf 963849490866470928)) (node (lf 79724190736521) (lf 8929188018558074372242) (lf 3293453) (lf 1116978477548535836)) (node (lf 1319063) (lf 23623368796) (lf 3514795) (lf 981890277923455040)) (node (lf 1581209) (lf 62129722712141) (lf 117660831105064) (lf 127552744914956))) (node (node (lf 83572548509830) (lf 1053955576127045770) (lf 9298289549712696230074) (lf 837753098675372056)) (node (lf 1237015) (lf 47834326425623) (lf 3162411) (lf 105558217064488)) (node (lf 10805813401) (lf 7315726437) (lf 3178869) (lf 954876376337989708)) (node (lf 8389140509) (lf 7449960527) (lf 105558217089088) (lf 108862791794726))) (node (node (lf 13624500363) (lf 61028197556295) (lf 2105583) (lf 837755296490520604)) (node (lf 10268893321) (lf 121510733373595) (lf 3522881) (lf 864786791067549742)) (node (lf 57727112241161) (lf 16577781959) (lf 107212048007184) (lf 76974940848136)) (node (lf 55531042086981) (lf 1657395039200723048) (lf 1135020368882270286) (lf 129755526299716)))) (node (node (node (node (lf 4630618117) (lf 8707854102468317904964) (lf 4630618117) (lf 4630618117)) (lf 8486466157489772093634) (lf 7986667575) (lf 6863008529720864587792)) (node (lf 9731956871) (lf 1522263958689046594) (lf 17248952513) (lf 7822284264148849655836)) (node (lf 237581) (lf 68725718556749) (lf 3424599) (lf 9298239979323086733370)) (node (lf 20535787574) (lf 7181262891) (lf 878307490923020316) (lf 111059801817096))) (node (node (node (lf 1122313) (lf 129757942218856) (lf 1122313) (lf 1122313)) (lf 13490512009) (lf 2056315) (lf 702645107438092312)) (node (lf 10805715085) (lf 6241820755) (lf 3522833) (lf 9150539909450900865052)) (node (lf 1237135) (lf 23623368736) (lf 3342691) (lf 9298086860234290741312)) (node (lf 136352328237208) (lf 13429788193594314408012) (lf 878307492130979886) (lf 8117450174931155845132))) (node (node (lf 1138699) (lf 42336231399437) (lf 1024093) (lf 864774696439644184)) (node (lf 10268893331) (lf 118211661586583) (lf 3359023) (lf 1135012667535654952)) (node (lf 12953329817) (lf 7315693637) (lf 3252619) (lf 1117009263874179148)) (node (lf 17181450400) (lf 16175194319) (lf 963877535526600768) (lf 120957688315946))) (node (node (lf 42332338626565) (lf 13893198023) (lf 140754267586798) (lf 954848888546983964)) (node (lf 3959660571) (lf 1126020867820241098) (lf 3260741) (lf 864791189114060854)) (node (lf 11745452171) (lf 1908841) (lf 1080971122617221136) (lf 93467615510536)) (node (lf 97926681115941660810297348) (lf 16175177961) (lf 684626313297985552) (lf 120959835799626))))) (node (node (node (node (node (lf 1138823) (lf 1900648) (lf 1138823) (lf 1138823)) (lf 1630279) (lf 16846315731) (lf 6715317483540607893520)) (node (lf 9731940491) (lf 1071970524325265550) (lf 8658034801) (lf 1134992876326158364)) (node (lf 12550643867) (lf 1810525) (lf 3293511) (lf 7600923351756606799930)) (node (lf 1053944579064422538) (lf 108807751488355205487820872) (lf 878301993096364056) (lf 8117333079141820743688))) (node (node (node (lf 4765048839) (lf 8560235117180634153034) (lf 4765048839) (lf 4765048839)) (lf 1646665) (lf 16577880279) (lf 7822257235954015617040)) (node (lf 11745222791) (lf 133605361361107) (lf 3285391) (lf 7822320292945868685340)) (node (lf 120957017759898) (lf 121510733455517) (lf 3539291) (lf 8043681241621995257920)) (node (lf 12282290327) (lf 16040943819) (lf 1116999920441557020) (lf 129751499767816))) (node (node (lf 40133852274697) (lf 1044945627757707400) (lf 16980599003) (lf 9150287705672744402968)) (node (lf 115459056910483) (lf 761941) (lf 3326229) (lf 95662612267048)) (node (lf 270365) (lf 1925351) (lf 3342701) (lf 9298239982621621616704)) (node (lf 12550750362) (lf 16980517101) (lf 1135014320695902262) (lf 8707773006888699510796))) (node (node (lf 80396297311661228071944203) (lf 51132458639373) (lf 139105000063196) (lf 1134990677303197720)) (node (lf 12282159239) (lf 1108003719927611542) (lf 3326259) (lf 131948912148520)) (node (lf 100617059360903) (lf 7449927751) (lf 3359103) (lf 9298239993616737894484)) (node (lf 680003) (lf 16040911023) (lf 954873085252239432) (lf 8707755008982864412714)))) (node (node (node (node (lf 1597579) (lf 108864805060676) (lf 1597579) (lf 1597579)) (lf 98531217785703672605851654) (lf 204517216649300) (lf 7895909104260166680592)) (node (lf 1171471) (lf 16174882961) (lf 8657969217) (lf 837755297698627612)) (node (lf 12550627467) (lf 6241869853) (lf 3391821) (lf 900822185156345914)) (node (lf 15839084684) (lf 136905372803273) (lf 927848735823216664) (lf 129751499767816))) (node (node (node (lf 13355786375) (lf 129755928952906) (lf 13355786375) (lf 13355786375)) (lf 57729259970569) (lf 16577650871) (lf 9298023783451228373008)) (node (lf 10035172900632860393480) (lf 133605361344659) (lf 3457291) (lf 963856087936237596)) (node (lf 270351) (lf 121510666338460) (lf 3440993) (lf 927847081589702720)) (node (lf 1499289) (lf 15772246187) (lf 107215269134376) (lf 111060070252556))) (node (node (lf 110510650499207) (lf 129207314768011) (lf 16846250203) (lf 7822203197156533583896)) (node (lf 151738242007064) (lf 14765695186) (lf 3473695) (lf 1080966172666970152)) (node (lf 4362346513) (lf 1925315) (lf 3482023) (lf 1117002666804346952)) (node (lf 4362559517) (lf 7584211047) (lf 981891933633462330) (lf 8707854071681992327180))) (node (node (lf 13624270987) (lf 12249124504285601153036) (lf 1720445434587955310) (lf 9150539907251877609496)) (node (lf 1253401) (lf 121510733439179) (lf 3350935) (lf 1117009263874179112)) (node (lf 126456052433063) (lf 15638257831) (lf 878301992559493136) (lf 7305541231908302716936)) (node (lf 1728707) (lf 13577380161132323242088) (lf 131954482479180) (lf 1605700)))) (node (node (node (node (lf 73733) (lf 127556503011396) (lf 73733) (lf 73733)) (lf 127008023060679) (lf 8121147495) (lf 1134986279256391696)) (node (lf 5301723143) (lf 16107815056) (lf 17249050817) (lf 7379562406379015110684)) (node (lf 1286173) (lf 8389369933) (lf 3457359) (lf 1116994970222952506)) (node (lf 130853629149350) (lf 136355549880520) (lf 1135014318682636312) (lf 8117450172732132589576))) (node (node (node (lf 13355901063) (lf 129756465823826) (lf 13355901063) (lf 13355901063)) (lf 13490512069) (lf 16712130793) (lf 1116971880478769168)) (node (lf 9731956877) (lf 8929206032956583854226) (lf 3326221) (lf 1134992876326453276)) (node (lf 1319055) (lf 23623073824) (lf 3539297) (lf 1080969471202000960)) (node (lf 2040001) (lf 68727060930637) (lf 119859854393384) (lf 129751768203276))) (node (node (lf 109960827576454) (lf 1053962173196812426) (lf 2072701) (lf 7822257240352062128152)) (node (lf 3691192343) (lf 1540295949585891350) (lf 3244331) (lf 954868679756480552)) (node (lf 10805813393) (lf 860261) (lf 3228021) (lf 963886874261880908)) (node (lf 173731159162908) (lf 7449731119) (lf 107215269232704) (lf 1359910))) (node (node (lf 7453250302387237781643) (lf 1504245711217672206) (lf 2056439) (lf 864776894657396764)) (node (lf 10805780617) (lf 138003542139035) (lf 3547567) (lf 7822320302841473335342)) (node (lf 1400875) (lf 16577781927) (lf 927848735286345744) (lf 8117197971152999383048)) (node (lf 97926681115943860034904130) (lf 1657395039200706664) (lf 1117024662070427760) (lf 1622086)))) (node (node (node (node (lf 565253) (lf 8707908145663846449220) (lf 565253) (lf 565253)) (lf 7896134315035445444742) (lf 16712130803) (lf 9150404794865009737744)) (node (lf 11745239183) (lf 1522266157712302146) (lf 1157563659344281792) (lf 8855301932278463594524)) (node (lf 761885) (lf 51132995575837) (lf 3359067) (lf 9298276008120105762874)) (node (lf 2506806) (lf 16040960235) (lf 900827138327379996) (lf 8707773004689676255240))) (node (node (lf 13745036271623) (lf 15638012101) (lf 8389615675) (lf 6862891440528599253016)) (node (lf 10805715081) (lf 5704933445) (lf 3178773) (lf 9298113862040845713436)) (node (lf 87971266216078) (lf 876645) (lf 3178857) (lf 8855392024062220468288)) (node (lf 1531963) (lf 13429788191944845590604) (lf 878307492667850806) (lf 8707745985290935238668))) (node (node (lf 1812045835) (lf 59929625469003) (lf 139105067180253) (lf 7822284261949826400280)) (node (lf 10268893319) (lf 135254360342726) (lf 3162419) (lf 109956263641128)) (node (lf 12953329809) (lf 827461) (lf 3424633) (lf 1135023662652096588)) (node (lf 1597507) (lf 16175194287) (lf 981891934036115520) (lf 127554758180906))) (node (node (lf 42333143965709) (lf 16040714443) (lf 2105473) (lf 963856087935942684)) (node (lf 6107144219) (lf 990912328639266970) (lf 3293509) (lf 7822320307239519846454)) (node (lf 15772016811) (lf 66528037642313) (lf 1116999919636250640) (lf 7231889363602151653384)) (node (lf 97926681115943859833552900) (lf 17248952557) (lf 7822104113566684741648) (lf 129755928952906))))))
set_option maxRecDepth 524288 in
private def p14491 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7740998137120d146e28d852b0679248e0ab80131243040c092491f893a226a48ec17b101d246e08181050025246607082e4913f057c44f45158a4214523d7c107101d151e0aa88a7024912de25b854684b31ecc3d682590f5d245e12e87f4922b109c23e491384960f5e1eb8278922311340e5490f82b2243624e81dc921311d40cd44f389e614cc19e47fd820e2422133c7fd04ce09843f647fd8fe209743fe490b88a207322b4c09107a615a247bc17b08e211d40e6813b11ed24260bd890791ee11e40e6490582a2011c474c33d11d203ca481c85306792406220824b05d923fe229830491fb021c00942d981b60b6247dc15b018123e604f88f782f6066247ac10105d923ce09b813d01f123c6084830291df0f4413c452786f2088a265c47b05c90fde265852687e30fdc23583f091b3027c0cc48a9813e21f22a9c53b07e913be2778552911b15ac02b45518a66154243ec3df033121e61f4819886df0dbc45644bd816612f41fa486f91da217642980b289b7136c267484b894a14aa2b5c029005604fa2b4c0b107e612f625e85528acf001c02a456586be23622b1c21105c91586242831b067115761ef81968ab3078443744ad861612b22a7c26311510076134801c8a03078428041fb83c207ea2a6c1e310b915260f6888c8a7b007c43c4529884221f227bc49308c913d60a7884a849b079412641f783c207da0ffc1e103fd0a760f3829c841f078c10744af89ee12ba277c4f709e9132e27b84ca897b13dc25e44b789de12da273c4ef09cd12d629484b480cf153c033453b8a9e153228bc54f0a2d14762b0851c8a13158428445218aca1482287c5650a1d13462b484d0894b15a4252451f8ad2147a28dc5690a35144e2b485128a7315242ac44ed8a9213b2259c55d09650d162b183448943158c25045198ac61462237c56b08dd13462b3846e868b14e41a244cf8a7a0d12266c53b068904c62678130895f134409844a5899a04c2033c4af00cd0016252800489431284002429f83ce0a7a476c151113922062488880914b0e74452489383da224a442c1ed110921ae0f0886a909b0ca4426420383d2080a102c1e9040908060f4820084a707b4129425183da0942158c1ef05610ae60f782b8856707bc159422383d6088a112c1eb044908860f58220843b07ac10e421f83d6087a12ac1ed04a9095e0f68256856f07bc15b484383da210a469c1eb11a523ae0ac889e91d314bc264c5610991239e0b6817306e60662472c195014e027c02a48e3803e07f2470c0d311bf131c0fe44e98ac213a246ec031027d236e1ef840291b3103c0fe88d789fe156a0aec15d03b92356262855a91a700e41bc82248147029c051801283fb07840fe48d1823a1eca467c2c30592204a466c09f10c9232e07088b89193044404d813e918f11240e443db86de0e521ecc3db07b20d4a462c52f0abf15842af48c3823e04743bb48c186de0e4245fc1e1003e034426381fc917b07bc0f482d0811304140448124917712541e38462917310ac10b82e4916f10ac17248b58696002c0b948b3805a015226dc4ef09b522c60058054915f208c456c02d02e5208e1bb837308f91ce622481ca8e2f1ce435a81cf0e2d0ad60f782b48a170f141a944dd8a1613720c9c0910325203e22481cc8f9f065c1f1c3e707c60d4a0fcc1e103f11f1e03081788f7b1ef440b822d101d1ef6117822b10451ee63dc87c70f7a096c3e747c78f721f1c12c87be8f8f097c3dcc7c70f8a09943dc48ab81c20b8a454c26104ba207200ec01d0a01229e099813901f1229603281788a030d740ff44ff8a5213fa262c5290989131e28084ef098d228e1a3834908a921261bc8848914320ec12d8205102912a629484a9000906461e980910321227e24b81dc913b123419d489b82be0772439c35b10e5226626f84be912f223c249847c912b10dc21c847c89bf158c26f41fb803207ea449c06d04a522462b484dc911f11142218352911b0eac128844b06a5222e07f82ec91130f4c1fa488787a6058c0c9488580da095a441c881067614d627985338a6a14ca440c15303b121fe22883d908f921f61c6843a90f7027c096c15f018104ae0958133025921c61a28871077d21e616480d290ef01c41a58347030e042c00948758176091402b487388b60efa438c5410ac614e2437c1fb077e13ee27d85438aba150a436c45b0821129e253855908210a561f6829490d70d7c00f82c903fd21a616180d290cf10bc07582e289871524261486587be066a431c1ed10c50f061b783bd834e00d40b9433f87820cfc1de4863875e01d412a486188a20722234c3e9050d119e233847108d1141e01b801289a7134c29485068a1715a42a545038ac6142a251c4a30a0514462a7851089ab158c26a485f81c204fa42ec363041d138e25384e290b721643ef44ab87e615342558531067921660f4823f0405215e0f48203047e1f2a42ac4e109af157426b48538a6212ee2a784ba81d30394074801290a3039c0718012909f037c06e8012909b111c0848300909702440594849807205ca423c15903b912b61e9848d0122054419d852b0a6212b4255851f0976153417680b104c60fca422c17d0331210e082810904ad04a609b813b02511e6e114822f0f35210608381ca907f20fc3e68267107520fe13482650f91) (q (ReplayFast.packedGroup 6 0x1a0a4fbc47908ea118a4fac8830e511d8e1c283830ec520de15f883693e7007c4f8c2c90ac91f5601280230fa927be3fb87ef0452201a3acc30f0eb127b606182b293d711e423a8464936b11e423d84089103123c0ec43f3891e0fca2a8c47908ea26d21f8c55107e113ce279888089571234255497d92fa0cda4f4c1eb03d2091a4f3c17b12712796287852c93a724c4198471f821a274a317c62f03a2075434a462f8d8a073c38f4623854e0cca305c62f0c13182430581d30c4518260e881d50c11278e1cf83c8936f05444db406980d202324f0c47908ea0634231485390a60cea4efc4791175272e24489ca84f7121413d499382a2264a0c0c18100ed2776187873493b3276435b89db83a21a3a4ecc1d5039e1c624ebc47908ea0c94232468d83a21a324eac3710449274e182830305520cca4e8c153028e053432049cf82ae022c060499986e208723a3c135133100ee04e80e700751c2e3a3869f03a61c2a41fc9c3107d266e0c781cb030d0e9e1d3825480d301ac034813e806700cc11049899312266a4e6c22f0ee9272e4db8419118927261b4839285570aac20444eb89d6075a4e3c13303b90f961b4839087c30f941f049c588f211ec1518408938707bc0f582de93830aac19748ab854622aa4dfc2a305bd219e1a982a310cd26f624283170669145648085151225228606b88a0915b035c24288ac93770c744dcc1f304e123c619488f0936f122419e40eb81d606aa2acc0450ab126d619584649367123419e47bd891a0cd23cdc7bd0f3526c624888ac935f1234456479d8f3a1e7c12e877a8f3b096c3ce49ad84b61402429c853015d26ae06182b69353147c48049a7840e0b924d2c7bd0f09264e24489928f4b00e40b8479b8f4a1e6c3ca49a3800e01621e0c3c1027d2686016802b0355267e244814d067907ee12d81fa933b035c456499b81ea0b924ccc13d0181265e06182b8932b11d423d843a9327231419e4991848a016a4c7c283052114ee04f819487df14c429d83ee931b04cc09d80c09317055c0924989805e08824c3c103018d136e0f284da8433109c10c43f786b60fda133c25b04cd24d60a88934877f0d741df49138132244a480c101120105960ba816492ab109c4aa4561828e158200ec1e100392616177825684330d44074801304320b92496c42f125924be1b4836b08f909ee19d892f04f5260e0aa80f89143012c4504037806e087a13bc09304ed26060d8816e87c30f841a94935812224d4476497f892610ea464c15b1192249c4a6451b8596081216bc489029a146c16b488382a61244441497d8aa20fca4bdc1c111490ce60a6848906722316462843492f3129c27e49778482080a0f3c34d0571033600d81e70582033400e409788d60cea04ac095012e12824bac0d111ab235420843f587ea0cea066c4c70199154e2a981d892e7123447683f58aa20fd22a9c55309e125c61d1825092df00bc10f465388a6044c0e644fb83aa074c329426787320d7427d425984ce0962293c0390a4d22660688869913206821ddc44705f90ebe1d18254852b0ebc12b40838732098c4348083052a0eea041c06304c6020a02fc1e700be12824b6c32d0666245e084830490d3018c1cc891686c70d8c1168025041d0fde1fb811d0ab61314434416586ca059248bc263049921b621789168df7060408781c68a73068429e81d308210efe12d8399077d139e29c8544899f068427384ce89d7137c27541318d121bf40e786fa80cf019c09844fb83fe13ec1dd43f7858621b2079c3f701e51416253850489b70e7426d88a492d70d1c1e44969869a0f224b3c2ef056122fe16488be896312c4040496584e615324b1c3af00ea061a256c101088212b214ac273015a0a524b0c38f0875257e13e8862910b0bbc4424223805e088a4aec3a30791256e0e0839b0f8d090e121820292b300b40b64957887e13424aac2ad05cd211600980a310890f5e04c83d692a7038407c495188e611ec2014507827e030c283494f813602740094105820a040c4a6c04d0025252e21681aa92931214186833a9287054419e41a5883a036c0d243e782be027c1f3894303310b5e06c841905ad251e29785310abe14ec21a846d07dd250e23a81dc87cf06241f3483f81d20b923dcc0d7083606922a7c7b90a9e20fc408493b805a016248bc0eb05cd22860a680f28ab3035c47443e790f6226c24d849d127a027c23a819b005a057c1f3889f02fe05f40da81ad128622d41e480590026089c14588631242245c1998313107620ac41c87c9102a22841cc83570036116c2ac43139276047c35683130d6d030e06280c3027d245e16882d3105f0aa419847cd905e245c3e64945870608ca360c31706320c2c3604943848201624a0c2a105bd199e33383170636190a333c6670632192249fc287052124f6122839692770c5c18c83110d7d23a624488ad829a23a21f3c199032a0f9c0d688ac9273041c0e648f5888223d22b4c143090601fc2b4493780fe050c2b0893590a602c248ec107123924ce05381670335240e48180b292630a84171416580460592494c3e91251011e02380f2925f145c298492d81d60b92495c1ef03da0bfa494c0ab0335249e086813e90bb011442e492581c2158a43cc0ab10f11486290852c920f01140594569876e15a247bc8f702f6) (ReplayFast.packedGroup 6 0x20aa17ec30b117e176423f84710676279c29589a90b9104a645f85d903d207b42a782fd0bbe0c2c12587c500fe16740c5812910f90bf60f681ef11fe1d9c17e85c90b3a111c0e985e491bf22fc2ec81ef109a24742ef85c906160402433c8670bb9231614b88bf87d207ac0f680ab050d22262b9858b008a16ba433c42313850f760f581ed07ba0a1a420c833057e2052417c1eb03de03841704767821224aa234c0ab08d11cfe0aa81268e3b0d241c48a0e8d77056409342f988fa0be435d470b88c2117c23e46c393a60cca35dc405056d1ae633c81d50dd50606087818086230c2c18c83110d7119be17884548cdb00bc02c423183e608c2335c39f074211f2334c135027a24240ee466387c60d4c1d281988cbf1aec39f81d50ecd19461cf83a511b1193e385864f0d26075438e464f839e1b0a0cbc929074e218c0cb433f8a860cfa326c3330662191617782d08bff20bc19945918e3e0cc22a5c35f117d04be1a6812e8a4b07ac10b88668a4304dc0cd451792e201da257c1eb042e039417182ad06a505f60be865e885f07040d0442788b620f21fac09f03350fc64d9852f0a122512119c8df019d03ae21780ea825f05fc3e7410184961104080890104661494097851704f10bb6169898505a10b9606b84ae84670cec29082ec82fb0b940be86450ca219c424b83f50cda287c244890d026e04d41e3864d07e217fc0a18591067614bc29885090976152c32788db06fa272c33584270465152e0be864507e217fc0a180910a9602c2213c3c707be236c0cc817f1156109a119c6630092264c1198415134d0fd6326817d0c8a0fc42ff8143090e0e0450f83f5067611b4462465187e217fc0be86450cd21944327466982fa191447b81d30cad194604889370cc9152e03f866487e30fc448f866c87e319340db866f07020f9c32783d3113e19c41f8817d07ea19121f8c17d0c8a0c8c332417d82fa0b960db866e84f70fc4476417d82b22434336817d0bfe0f9c32783d3113611c44758671090219341c081ad1082194432b841b12ae152c444417d82b2243433688eb0ce2211c2398475144205f40d6865082fb05443268381139619ac0d1817d011e04ec09e80ab05ca049c3348207060e0f4413d417d8332066c0be8849107d28860ac890d0cda193c1e988eb0ce219341c08973062e19924d5c4051355287e18c8664943b175c009458d8b1a004a50dc3a304ad28661e48a17868e0e4250ac34b0721284e1a783c89423246c0924a0f87b2100a042c01b023a0212506c1d30e0920de41b881894170184250488785860a7a440c49d080514d644385351101114e07089828227044c22981ca8cb704440868012849f0a8432d894105c211dc215813901d20d4c12783049413111c18248ff822623fa227c44b089e0d4a503c07304ad109e23e836b084e0d4a502c06d01192466036801285670bcc15b82b3084e2462501c45b06b60ee2500c02d00ad1096212847c93ff0f0c1a9429580ea0a5201cc03906f208824fac347072927c60b981a908f90f061e0886493d305cc4324405880e101423e49e1884e11f420382e68eab1d2c3aa82090ead13ce24884f293ab108420f8352938306e41cb49bf884610ea023c149008d26be1c6888e9287012c4d74887891a250a26ec381090e024444484dd110d26661578304931f0d7c46a853c92ab1e34403822f0fdd1bb637686e086eb0dd423e45278a4e066c1f489988147004c051802d033500ce1a4803292470b1c16487f08ddf00bc02b46ed8dde0dfc37648f1826e04ec0458124915f11e4238840291570e2c44747a588e211dc21d448b891613ce0a984f28e7b0e244474707868e0e8444a839087eb12340a383f48dbb074433a469b8d361c1c0e9873c8d9319dc36e81d30d911b0e0e886c28e2b056c082812487ef006c1fb465b884e26fa2a8c44711e1141e21388aa87d70de43d243e581ca25521b4c1eb0a0d0ca60048058802b277c00a89f68113022433c419d8e6e1c540e786b281131b2c0e786d4802b06744e4820307d60da404589eb06520c1c2a88157033a0054101889f08f60ecc1f2804d124202244c7891912460acc46785e687cb0f2c1f24369833a080c4e4836907d7263c4f7436986d2067400a8203017609fc3f787b10ff6047412e86a486d3067414842fb81ea04fa0cec89f051600540c58053073e11e423a847b033a22bc0de853b12fe0da41f5419d8316063405681a30f621f6c00d81c1033a0474030808109661382116c07305f6045200ac9df002905160a283f2802b270400a40c1813e030200ac47908ea118c44f801513920ecc23c847507961194183898f045a0f9632d89f5029a25f200ac47908ea0054231437386e605ba00ac3e50866089c4f0847b12fe1e343d8823f002a27c43f743e593c226341458747073e227c4f5898b07c925f6246897c9383056c4f089d487cb11e423d83e5037a27a40d5837307d60d4c0b384091382146c12343f387e622021f7c48d07de0cea341c6830db10a0e1b8828307d527f60ad89d58e8e03e23b2c153028e19da277c38507061d921f9c4ef07e5271606182b4938311e423d83e907c6275420489c5138127ee16482c30f2527e616487ee8cb7220c32d46cf8fee1fbc115878c845b1fdc3c6822d100d05d63c6880702ea1f5a341c6cf039e))) (q (ReplayFast.packedGroup 6 0xedc2b983ef0516174c0e985c911fe0cc44128229103901ee03d80b301fe0f9c2f2859d03a6172447c817b08f2072207fc07b07ce0044005800f143a22fc08080ff0286178207fc0b30b3a0c640a3807b01fe172445f85d9066e14ac28f89010bbe111c45d414387da0a42080c8bf0bb202cc2ce831900f603fc2e4809f00160d2c14785e107a2123408085df02520c942ed8015033605cc06481af0b1503fe00a88f8816701ec04f88bf03da055c1f385d9011603043fe85c9016615442ef80ff012e175c18389010a3e14ac0a1828f00a617842c5814d1139050e03d83e7013e1ff42e481ed016615442ef80ff0bae22fc2ec808b012e0c1c48085230a120cac2ed8157018200f42e9829103e6125446d837d046903fe45f807b07ce176405983c70bc20f442eb848d11bd02ce03d83e70bca02cc509807b07ce03fc2ef85e50166178424188bf0bb20f4404f87fd0b92022c04b83070202175a07fc07b02ae027c1a581ed03de245c084813f08f20ef40cd40b380f60f9c04f87fd0b92055c04580c1007a22fc2ec81ed03de0a3c2eb85d3062e26f4297852b0a12147c48085df0ece245c19384770bb608c410489c30bb9025e0f481ed0a9e175a03dc07b012e03fc0a181a303660c1c0fa80b3121e16a40a88485067614bc264859904da03bc0f481eb0ab2228445885a70b3e0e3c12340b3834607d40d98307117e092c0a485a30b52169424180b30b3105260d98307036e035c0a481a3117e002c1a581eb03da07bc423820b08e611c423a8173122e19a40cd82e7011e0cec29585310a26129425d82750b7215642fb427584ea16c42da85b70b7623bc17582d684eb0524483424b83660c1c45f81b7036a163c2c9859507a209d42c241f5836a07d4475824b0b0507d624b800b069607d40ee424b83660c1c45f849704f207720a1c0ff00f6025c0d9824b04ee06b40a14277835a09da059c0930292011405984bb0a620cea13cc14902b2168c2cc85a5012601144374277829222fc2cd85c10b8e05640db85c5090216ac0228277121a170a13bc09307a20e0425e424b80f6092c0da858684eb0e044b9426d836a160a125c1ad00f5050e475859a81ff01ec04b81b3049609b407f8143035a171a0a1c1d311ee050c45f85cd012616b442e856081ff09b447b81b3028622fc005834b03da07bc0d180d704ea074c2e680930ac214ac25280fb01fe173c182847108f207740b9852084eb050c2fa85d1012603f41728537133e06dc2fc426d91ee06d42cb81d30b11092e03d849703ba04dc4628865035a22d20d9c00b069607ac0f7824b0ada051c136857d093a23dc2b8827511b60df4486813710ca05cc43681b30af2272c2bf4275878e074c2c0426d849615b40a388bf0aee0c1c1e8848d067614cc13a857f093607ac0f788f70ae209b42378415036607742b78135083a0b9c2bc4275891a0c1c125856d028e22fc2bb833b0a660f440f581ef11ee15c4136846f083610642b7886d0af109b60f681ef087a10fc22085810af6125c4e38304849722fc2bb8307035a15bc0db857f0912106c487857d07a209b429584d1049623dc2b8426d89120cd2125c1ed03de10f422089170af507d609b89e8812f01ec0fa80968417122424685f683eb243c462409780f6003c0468096824711c40ee4097812e22fc09183c7052d04a60f681ef0775048e509849d07be23dc1a8800b069e0d2c4868133026e24ac432845513e1025e0f481ed0a9e16840f481ed0a9e23dc2e5846703a617ca03ec497138e1ce203dc07b07be231203dc1ed03de04a403d85df11fe172404b85e500fa178c0e9859d064e102c2ed407d80fa22fc2ec812304ea11b409483070ae6054404b85e5090a0cec297851d036216fc16c8866824704a4183857302a2025c2f28485067614ac0f781ed00f6177c47f85c912ae048c2f181f50bba10740d885be83eb10544e1412383d607bc20d84190b7e21b42ee409783de07b403d85df11fe172409483070ae6054445f85d90bae23140498495109a111c192859d08fa0c142ed807f01fa04cc09c80970bc61224429803d019203e42c54097884a108c2df85dd01b6212c19b407d82520c1c2b98151117e1764049807d08d609e4289852b066d01f62b988bf0bb2175c09483070126054404b807d04de0ecc136807b0bbe231400781ed03de0cec429852b0a2609dc11585d302461794426808d0f85048e0f781ed11fe17240e9859d064e245c2ed847111b60e3c20585e280fb22fc2ec85730126175c0a88129060e025c03d85df118a07a40f6807f0b3a154419385e50bb6121419d852b0a2609dc13c836707aa01f413487ec80fb0fb40ef81ed03de09ac0f981f5057e102c1a288290a7e0ff41c3882680f704a4183857302a222fc2ec85d7118a024c0ef82e90496048c1d9809704de09ac03d807d078e17941968949057614ac289827704f20d9c1ea835f099a13fc254820b03f9025e28685110a2614c404b8278824722fc2eb8129060e15cc0a888c502460a4c1e0833b05fa14aa1e0c47f0912236c1c785e285fb22fc2ec851f120217240bd818e824704a4183857302a222fc2ec85d7118a024c0078079011a048c09082fd11b60a4c1c782450bc61224429888901f204f41e041298ae622fc2ec85d7118a003c0f68129011a1d9c2ef830b0496) (q (ReplayFast.packedGroup 6 0x1eea1dbc98d13150eae431801083f312540fc8462874f12544fb8402870f124c231437590f20a5a0aec49d02b90dc6076813e86cf0a1c14b419183f600540c8435d80ee004a1a9c01b098a034a1a8c3f710010d3e1268302861b07b4186434b8216004a19ac0e3018d05360a6804b07e100d601a88dc8647252c07182b8862b0d7c471430f859214f426380a08603095412983ab06010c36202899685ff1b0417f40f381b203ca0bec17d0ce2074432b4277881209da066c11d019908ce00f823285f70bec354430993ba1a6217fc2ff0d6e0c3435842ff861e0c6c3b042fd85fa0c543ac42fd8d620c2435642fb8d1a1a5a175c4fb0c7e074432042e79202147c29589bc85cb03dc17d42d987d624b216ac35b08b610442aa82bf89be10ba132c35f058a099422c89790a0109e60a980f884ef0e340a740a98152004a13ac183029d09c61b883748017002c331426d80161c72097c00b025d093e0058918849b002c227424b8016093a11ac00b0cb508c60058a108147002c051420d8016246a105c00b0e7907ee00589d483f3002c45541f5801627fa0f9c00b0e2907be00583e083db002c46441eb80162532082c00b020907a6005884483bf002c4a741d980160f8a0ddc00b11f906ce00583d88337002c3e741938016142a0c8c00b112d05ee005888e82af002c42841538016213a074c00b01d1004e0058012829f002c1a9414981b226c20a1c40705e20ae2086c10d133104a620f897e8247053c25c84bb112213c40c9846b03b1041e0e3813302460722080c3e9074d03fe0058477135e25fa057c15307a202ba07dc42106f5036e08f88d081670c1417f8447066502c633e86d703aa1bc2057c48f0aa502861af81fc813312644b0409788ee1192049c015080501e61ab85050a99017e0b187b8801701e400581ed0ff5002e005825d0286024a007c1c103422154452400b8016003c3d888750f62063402f81e903da07bc40b882d106a20f4213835f077e0afc253854480cb041c0e3405f8f6201e41be81df03d207ac0f681ef031a06240a189ef0fee20043fd88090fb60e6412d8065003e017a049c8bd0bd501e60f487ee80231f34008881104c61eea02fc1f909f2140c28c84a1049a083414e401184b609a43e1400f801e07a40f586cf0021006612e87b0802307a40f788cf05a2179a007c1e903d6089c123800f0f1a1fbc00c8011142a10cc0f781e90fde233c2b24011851e0ff42ba80991011003e04b878d008a07a43f7801903d61fdc01281ed0ff607bc40080a1048e089c008800b001e163441785ed05aa01e4144838f07fa17a42f8880902a226dc049835d0a5614c40fd84a5097613e402f80b080f3002c0508011012e1e34022800f0b1a07ac0f48247142a17bc0dd8079029e14d2050c1e903da1fbc3fd809904ba20240c687b0813307a40f687ef04b61fea04bc1e903de0b440a185b280f711dc23140798022002c0078a1d013216740a380790166179403d85bd03d607b418c83370a56144c04b85df122602842ec4097812e089c03c80b30bca07ac0f68447036604ec00a8287015d02660f58079013217640f680b30bca02860508015050d026605985e5012e089c13980990b921124057c8bb0521026603d85bd03da02cc2f285510bbe0044005800f143a0c2c28a409780f20044005800f0ba60a2c50e80b30bca01ec2de81ef0bb2026404b85df109a04a40d9859d060e03ec0a383370a56129405785dd01b2036c2c581af0b7d02be0f581ef10da20bc07f40978bb201e403d85bd0616244c289852b051e1ef42f040798166179408081290bbe025c03c807b015e17842de85730022002c007893506162872080c09700f202bc2f0857300f616f41838934812f02bc2f0857300f616f404b8307126a15cc05985e503de05242ef884d020105262b9814905d201ec2de80af0bc215cc18388ed0a5622440c88177016617942eb832f095a1ebc2e441498166179419581018bae01fc2ce40978ae6054403d85bd015e17841e98097076612aa057c0110016003c50e80b30bca01ec2de8573012205240ab830702a205ec2ec83dd051204ec09b85d3066e14c425d81b30336176c195859d00fe040405741b383da07bc504419b85760494197417b82ae0c1c0a480b30bca125403d85bd078e05ec2ef85150b921124231417b816617941e3807b001e0d3c0f681ef11fe061c0c74157829202cc2f283c7012d052605985e5001e02341e381430bb60cac233414383d207bc46740b388b602ca080c0490b5d02ce2eb81010bc202cc2ce807b0b7a050c3b385df137a14ac28989130bb20f7409d8137024d050e22b814305d222f419641438bae0c5c24280b30b3a177c19381090bb6050c19d852d0a1e102c0a48079137227cc13841498166167400581e903de262c092815500aa22244fd4143862e04042f08485028205442b9828f0ba60cd4296850f137601e4059859d02120492080c45707da284c45e85db03d207bc41b40ff8b7e035c2c540b388ae02cc50985d701fe0a341ee8573011e24da059c10101fe02cc14685e081ff051c24285d7064601ec2de81ed03de176419d852b0a26244c07f85de8203175c08b8457001e07a40f681ef011a153c19880ff91fe074c2e440b3828e175c191811708ae01ec2de81e903d607b40f783d30ad2) (ReplayFast.packedGroup 6 0x1f444f818b07ce06b44bb895904a225740f2446f8f6a047418787f288d7006c3d6407d8316042c1288055005e00a423588eb00fa1ec43ed811d03821a3a235c9e312ba0d9a226c6df0e9e0e043a643d187a21a6a225c65111b200541e441e9926607a21c1c38306fe1b6a222c2c7103510ee35983810d6910a623b81aa805b00b44ac809f11cd05a60b4814e8217094449e810a86cb0e0434a410b837a09441b283c507c6062c08588c7002a1c2c0958807073b1c5c0ce838101110d960de8251093e062c1e4895d0cd606a43eb88070fb61fec1b283570382136a128c037073a2644268803713220e7445782510ace10a424e888111b60ea44868133133510a601b8991073a2544085439d831609420a4c7310eae05243324251806e10a402d8289048226442b3818f075e07963fd87d70fde1f6c40381e5073a0d7c1b28250885727e404940198ff600643f74429806e22ca19dc1350249052e0a5833a861f007c18744198592263a1f9c44d03910436225810c873f121c4a3439587460bb219dc3d307e50b9e01b829085670314159428f873e1c1a146c1f503660dea128c1c1099d042e0de85671166120c0d541058fc60b5440c409390120b543ed408b85a20b4c19382b8806f00dc0d88104806f09440c6828f006d00ee16482d4806f0414128808702ae00dc1ca8092806f0944082808702ae1094146833b05ce0b6401b808b021606ec01d818903920f6c457408b820a094448f808702ae1094045827909e22014101834e85cf0b9c12843b98e760c6c34c433b8176094619d828f051a1d1c4c683b9020a10641e383c307f20ffc101818b07c6247c1db81c7035611f401c879b08de094427883891009106619d8747131a0ee40828951115e06ac20c849d02be21ec41184ac88330cec1478203051a0ee4457898d0126106c0c781cb10c60f96008827886070c1418182cb06650cee19d81af02090cee1dc828f020a268c02c893b02ae26844a58951085207d2135c26b13ca0cea1ecc4a109f207f21dcc10507721d1c147839588d60e521dcc105035e0a3c4fa810500b20f8c4d043ad89ce0ee21b5c34f05a60d661898804869f0ccc19882f305a1098640287b104c21fea186c30505960d3a173c18911510b8e1b8813e81c30384253427993b209e2166c2cd0d9207540e786d0859b1a1c36e8676858308a44fe42a5869a0eb41b5847c84db073c38841ed83660f92082c10504da0b0404381ed02a7054c15242c184da04144fe81ec84db02ec08283c703da056c02680f5031e0d644578443088a0dbc05c814f119a0f620f6c3c7113e06f4049820b06b104160f6826d010e054c08282a582b603e20f6c1ed020b02ec082836f119a09b407a804d08760a3c0ad83fd0172063c1ec839484f31c1434c81d30e75094617f888305cd080606181ba820b09b4082815b040208a60438278840304140f6c9fd04d9041605c80bb051a09b407a805302b609444a881ed027e041419882ff0402080c169420181ea080411482e31312030c1a482b6845325bc4f68821107620e440a87c9106609a411482c10e95094605c80bb051a09b407a805307860ffc1fc820308320b3428381f5085624c41718251054a07ac0c088a308f90b3607a815b03da04fc186810506620b3220cc26d00a6080c1fc83ff078602e405d828d01ea106424782e302b607b44d5448f80a6056c4b781ed027e0c34128832d020a096417f8821119e1d5220cc26d00a6080c1fc83ff078602e405d828d01ea056c23b841903da04fc1868251065a0414467891f04b2123a21dc1b904d9050e0a182d284db09b448f81bc87130ccc17882d084db247c24c843b04da0e2420d828f051a274426683fb112a1524126833105fe20ec41583370a5e132424d825b04062052268c49909a110ee1e181fb07fa126421d44f189e60c5a24dc49b11061bf439088a10cb90c5e18b83190d45106e47889ce87130a3c24c80bb134613341c4843707f60ff41b7841b119a063c0c383ad1129133624c84cd09a3265420144cd89320f0c22044bd817e02e409f44bb883211f225cc1fb12fd01ce0398252895b00d40b842f7888e11f210ec82302dd00de01b83eb1296087216cc2d901d5043e1a4810f05ee004c08588a2861704e403b815682230c2c18c8680821f0444087845486e308d450343118ad60dc217ec31105f9129e4f088b7029d0fc61f8874085c30394170449b8d721b52247c75f0e620754356448581860b42241c15702a606f2240c4f30da511fe27986d48287050c168436b86d610c2231c2eb0c910d6624a846285cf1c8c39687210e060b9c393435586b20d543fa446f89e61c82125c2d304960cc21f2c3b1029d0b8615282e08433086425783e488db188c198446b87b6252a21ac4870869113e20282d088930db445b441b88fa21fc20d443f88ee10fa220c1fb087510fe1d883e2887b07ec04c442f880a0ad2049c495012510b61b48246884f00d40b64425817a02dc09f442387c611f2210c849048d107e0b081bd034e04fa20ec3a1083711340a74419922a10ac0a7440b848e0a2446942e7862e0b9a1f8c6bd03aa1da2155c24d05550fbe20289c487c710b4214814e87c3093411a830287bb091c108829687b321dc09f43d582aa04921e0c8d501a50ef63c287e9045e1f8a1ddc7cb139a)))) (q (q (ReplayFast.packedGroup 6 0x29c055821e839b20fc15c4031832a0a3c018419b83160c2c0d54197816e24fa09dc13b050d06560c6819682e71a2c30886470d8a0114456410d8c7a0b5c33f40ed8c1e0b5c2fd40658de60c6c342403180ca00c444f889b08e2063409683b712ba077c2c8871f05a60732019c03307d500c614c8065036a01940d68030816719cc03f86c68063091c14b821504fa0844142803112d20194076884702b211c40598159138a245c196820d0d7503b6018896b052e091c108896900ca06dc21888491252085413e8285021a0b4c16883310bfe0bcc1c480ed027e076c24c410d92d225ac199818d04b20f8413482b1119d02ce242808a80630a5c0188065092e077409988eb0166091c0328497078a0a0c109844f032502ce24b8247052e0f14141821104fa084c18e819301660434197403180ca06b414b84211251002e0b98031001505f643c829508d1055e1a4832280cb062c0c6806480730c5c1dc403390f200e40cd80330329052e279833d0cee1a7c1cf86a0817f1bec0ab40a9865604aa032c19700ca263405483b7094d02a61d78065076e27444c6819707660b4c18383c9121600b4327828b07a1019605483af032e01943d2814b022e24e44fc817d017e0d8c02281d10c590d8e187878a8297072424f406581520ebc0cb836302560c1c03289f9029605f405f8383808a1e321b1c9f90706201a054c0a9093a065c1d9895d12d20d8c1ee829886c70b4c183808b1242050400c888306c502a60cb82d105a60d3c05444ab827604dc0924285850a091a1d7c197114e0f541d788a7094f071c24fc9f907090ebe45383d511e623ec0cb82d305a202a614c824701520a5a037c06f075d065e22b87b1032e1fba24ec44b06e90bee43c82fb02b60a5a24cc499048d0bee060837484db194c37d8256805b0bec136802d037e074c17d437387d605b41b98031050d0f4644183d112f9126e424852511a50d760528286815317fc1ae40a5814a02a224cc66b050611f2247c98307120cc21e9c4f306c71cdc1e986f482cb0594269836288cb11d41bd409788e6025a203c45f080e19ba074c07701d10d7610a828504fa0d72190c9b503b1051633c86d5028a1b9a18fc92f07210c76247817b82f611920abc15703550b161628321063e1baa162c687063a19e215ec2bd108109b6136872c857b0b1415e447b88e611ea1cfc381073d123e1238213052d08b6062822c883b06e4014428f851e0f22087c1c9038e043c20e447b88ee11ec25d44878746281a237c1af00510af615e881285c70e8c14082e284d31be431987010eba1d6c26e86e284bb0974134883088db0cc4329827888d719f437881d30d9910ae1268304860304fc217806f060109d64888275122210aa231c6030c2e074c30a417f80ea05fa226c6eb0cf2074c365430b827a0c2a19cc2eb06720dfa16ec2d105ba0b6a224c17b11750f7e3568731039e1c4a17ec3df03d1073617e88048307060c0e6444580da06141d842a385460b42059c32f085e02ca175c2eb08c619840e7865886ff18bc1bf4035801200d221fc037052510ae485814e85b70b4416982db0d85045623e8271086100d6003811500690f4e1e984aa86db0db41c94395859a193c1ca838106ff0dfc38681d30e91104e37d834b038d0fd639583810e510fc638c873b039e1ada1c2c385090e1d0c0e98708872b0b3432783810c5d0e1624381d5039e1c6a1c1c3f10cbe0e04058437f8c5e1a821b7c49f0cd50cee09c833a86230b4c18882d080530bb401480bb00b5074631c81d10c4d0bb612082ec86ab11ec21f43538576024a1a8c01f11c10bb601480fb831a0624215407d81f601f20f3c2d105a60bb417781e6865311343b186e706fe1ba2188c2f305710bde164844484ff125c17b42518c8a0b4a125c01f08d5090e23682d0838b01641f541298996129a014c977005103ee1c283830e8901f61c186d8805303ec09489a304a200a41d183af143609fc03e895d03f6124c17b4197823a10620c3c89b037900a600c802881f703ec014417f832e07920b4c3c507c6052600a870a8217193414340fb8fde1ec4134880880b305fc0b4404f868e0e4a015c7b50fe6047422d8418805300a40c78149036210cc128810b086e10e41b7824313f2013c113805b134601644e4839300560fd41a3818708fa071425e404f809e0d6c22d80fb0ab6104a027c7b7009e1fd20fbc3510f61042e01481490866042c1018149086600a4120810b93f2042c113866d13dd042e23783550215079614a811312c505260a4820300fb052402c802f04a20e5c4f7807c82930904094c22700f9042e07d855b081d03ee27f81f70f5a04741a9407d8f621fbc027c11d061d00a602780290652268c03e8251007a062c02c88e5005e00ac10181b701f60e4c1a38349089227e40a482d105a60ae419283c881f706c407d89f913de1bdc37086ff02c61f5a07dc18b072a079205fc6cd0dae0744378404f805224ea016c1d50e0500a64bb824513f201f40d88029031600b4472804f036e0ecc128823d017e02e4118810b05a60b4402a80c3069e092c1884055878a12e2014c245047a01f412889951166015407d8029091e0d3409483c8891f053c1d18366890f1a4435f81d10d39052e441862c82171be43ad87310296199203ec10b00fa227c1288a190216) (q (ReplayFast.packedGroup 6 0xa6c1f682bb017e243c0de892d002201bc05987fb0fde20243c6804304cd02fe0c7837d05a60c1c1688019069e0cc40a7827502220a8407481ad08fa105419c404591960a842248330801b0a24169800b074e22bc071800d008a06244318035069e02fa01ac54702aa00d205fc1cb07c9011615d800b0125003600582d3074e038c4a88099051200a40de824701da0624073800d129602fc06a833b0089039e0de80e7038a053c0d58185090503b6014824700160b4c1d380e312a202640de88af05120b440c781c901da039c0d9814f03da1114128825281cf0d34151849b044a039c0d540ed8052091c00682171296055c06a8327008b011416640e3921e220400c81b2808b0dfc175804511d1031e1d5818e8167192c37282d70dd101fe3cc879104c61db203bc47d0286038c0d5406f8c6a17f416b863680cb0b74169810d05a1017e17f8804807311cc232400d87160de4123400b829600341e3800a801b062c01c802900a2104c006401984860cca006c0390052063407b80f502b20f0c0148051046205741ff83f90512090411e80e100320b4c02f825506e20034180405f84b209e200cc64d003209e201cc1590316017c0c688a707aa05740a5806500de071c1d983ff07f200e4227406582b2062c02f83c3031a229c1ea81c702ba052c0fa806500df0ccc1ac406587160ecc1ff80ed007304bc1bf84f30912019401c880480cb05440f8830708da076c124826a80bf05641e1818d0316052c02f847b00ca24340de892d05b212bc17e4065878611ec0998135026e22e42b181f50556145c10c405f82b2017c0a5806507fa0f0c0de83e3040a063420581ab03360cec326835880cb017c0ac82050316243c083816107fa102c0ba405f8316017c1f9834902b20f0c0a583b307fe0fe41fe8289080a0b3c03284230a92076a032c307037a24344878141026604dc198887d085605bc03f405f82b20f0c0c6818b03ea017c23d82171172250403c828912e1017e0ac83c303ea0e2c0d9818d0316052c1d983ff051203b411b805f07c606b4211828d015205ac22a8145046a107c03781da80bf06f4486890f020e05040998135026e21f403b82cf0536017c22680651009017e02f88050706199a02fc05f023e02ca03bc3070596031c08788e7002601dc03fc24902ea118c226807f066d043e003825503b503b616982d1048e09c410d810f027102ce076817280bf0cdc29784e900be05ec05981630c32074c30d40b381661ee40d2860082f718740e98620816718ec0d2861e80bf05cc30385fb00be181203fc52d0a1e14ac289826f016601fc1eb867a82c30ccc491846a822b11f41bd824c821b0cc4178811480cb019418c810c82b3002c0a5c14b078610f20a5c1b7004101161758045025d0516193812a82730e84203412588a2060a088c44707110426126830c81d30ea41524097861e1fc203cc139027a03a2005c18d001600840ac8031024a04ac0848487108e23ac238847500f100d60288230804f0144009400b804e062c0c68021036a00c40d6800b12d60f241d089e312ba2864083816f05da04440ba82610899009e0108031004e08144f5849703ba04dc09a813302f60d2404b827f078a0b3c45c82b9006a07ca013c0310a36008424b845f063e06b4018818b03ba04dc0a282050576117c22b821d044e08dc0138296828b0c840cc412f8c16182431481cf0c2501e603c84ab025d00860188021028a0a3c21c814b02f60e34101414b8042051421b8031078a117c101851b04ed0516010805507920e944ae81da825f080c088c591043d002e1e4896b12d2002c097407983e60a62010c03112ee0082013c273004d00d600680c70552095a013c7d70fee009c03c4021804200d4018811112ba278c0b0411190b2062c45381c7031a08141d98175052e0f540f8868301121d94088848d02c20924135811f029504463b283cb13ae07bc0a28111122225f434140218062230410982bb006a06bc0c6818b040625dc113884911e6239c01082fb052e05bc139896b08ae01e640380790fed0596424846906e50586101823711e60d9a054c3f3082605ac0a74035806200d411f8396806b00c41018031037a00d401481a3044206a40b240358062080c1098029037a088c01881a3031a062c4638165034e02a41e283e307660a5c0b089d1006a064c0f7816b0e160b8c13083d2806b0d242218409054e00d2111c18b06e9059611b829704e60592110c36f0791087e11b835d052d084e102803082cb1e3440387d702ca1fda0f9c23706cd076e3ed800f0ff500c60c08031005209144e04181806200a40da8031005207cc02680f703b606040ca818d03160f24430823113de00b20f9c1db0531077e0da802883b700c420e81950062089c0c6818b079200a41d081b501de03dc02881c904620e5410f418183be00c40ed8195044602ec10980f5030207cc16d418183be00c410981b5005e06540ed8223017202ec07b896b044209f40c089f903e60e12111c96b0445077e10981b903be084c018822701ee03bc0178195036a06340c58231043e0e5443083c8843f152c3f9418183020d2c42f42158ea20e043a94213805200c20efc6ef0061076e0298028806300c436781db12aa00c20edc031044e0db20e8c87905cd05c621481c8806b00d40b840a78a4e) (ReplayFast.packedGroup 6 0x40c013404386be104201cc3c5113e1184021844102d206f2019c0610036047450584b08043010c15b82b10012254a00ac0150042073c01c40218042195401981b90e2d00ce2458704804303bc00a805f07e200cc0de84930042073c024870f011614a41e28191001501260778033037a00842488015039e04c406b8071120a067401b8624806713cc0d88032802b012c30680430c8601cc35780d900be0fc402486b5006e067400a807700e21a9203bc08b01fe0f1444a84b880e7017c1f8804b0c1a012435a84930086190c01b819d0d3226fc1be81b10d12022406b8943015e1a9414586aa80971a64056805f07e2001c233830711050126245869880730084019c0390e2d008602f83f100660e1c45d84f7078a07ec0a480208067017c1f884470e6a11e434c870501fa051c18480490e42012c39981b90cba036419b852b0a3e129447a808f049200cc0ce8089029a081c10482870e5d01c64a180888067017c1f8844706120124390804b0e661a640a383370a5e13240dc865d006e00cc315404b80be0fc40248721092606e44df865d041602240ce81b1009612344ce81308093017c07f83f080731a640a3805f07e210cc0388037078e12544ef862b0112100c0fc872100720f6c49486f501221224024890280e3067421986990e0a175402f83f101120e7403880430cba267c1cf852f0a560ecc1ad855f0a3e119c21a8307082e21c41cc88f50e6a0c9406483de80e310cc1ce819d0baa017c1f8862b0532002c233830712e609ec1e683cf06b621c202fc05f13b61a6202fc1d51419016e164831480b310ac198405785de0a52029c73f005101364ad81c109b213b40eb404788e601ea01dc21105c20292006c037001900e621f829080670364023402d873605e2015c043005100664af8010800f002c00383fd0175001e0c680068013002402b4007800e25dc0ca800712ee00c41fc83ff001611bc00c884700660554016812a8033001c01c80f7036a25dc01883c307f20ffc005829308de062c01680570dde0b4c004802b003210bc0264039800e00ce005805a805b0f0c01e8a010316015c377888d0aba0024070802d0566233c4f786e10dee18c437f872502c6048c27a402d889e0c42015c26d0276071a003c18d000e06d401083c70016229c1ea818b0406071c4aa802c803311ec09482df00f2039417c400780560ffc1e1844107f20f1c0058035031600e4019829310f2001c0d684230152029c095830702720b440384007837a05940b6816f121e0a04326800700120d241bb801901b620fc15a879b119e1a9a01cc441052600e40d680eb07c606ac03b8135027a0cec0ba80b9016100e60de890f121a041c09b8019066605d423582c5100900661698019021500d600582028057002c14c4013883600ec11380350072004c0d6828b006e263401580c708fe10ec06d80bf0739004e0218187037a11c424b815f025a03040c7809b013a05fc009871f0b220bfc06d8096807300d401d8237007206b4404805308ce146c0fb4053931a014c05f811300bd014e01b8395100d00e60218187037a11c424b815f0182063c4c6820502fe0c0c01c805e806b00ec05b80bd010e014c44f8059031201cc1998923006901ce169834f016900d6189803480cb01943f0897b0ffd019612d82d50fb1014e02181bd013e0b640c48043037a00ec0438483084a016404f828b006e091c1f5805302e2030c004807303ce033202cc18906a6081201dc03b0406016401b818f03ca02ca01dc203017a021c032889f03ba11c423a8189006e0a4405e80b7007609f4062836b06d10316168896d06b100ee01b81970c9a0b4c01d4065810e080c02c8043037a120c0c48037052201943cd83eb04fa030a032c0650901029e3cd802c80b3010c1f381bd013e07444c682e712520fa402c81e9066a0ab415780a6813f027c05e81890a7623640d4847901be0762061c355035502fe39c8113066102ee101803081730fbc46740b5885a0b4201cc33105960424181803908ee02d2038c9f912aa01c2026c2bd0709010e021804c80e3220c392405381d6252c112404d806e014c4e080e30172056c01b8031017603d409f818f00e207ac06181b900a6013407788cf017e0312071c15b0581033623380cc80a7056c029822900a627f203fc79d00fd037e0b3820108110306060898d084d03361ca82f7070900ee1cb8923017e1f7c3f9803b101902fe37684ef042902d618284790229029e053817c80cb0194403404d808602fc06680b5009a056c24281ba80df01bc3c740d586be0d5c1ad881e819b02fc0438152818b1fcc3da880d019a200a05fc9fd01ea12f44fe804305a203140f58071006e010c02989c10302063a059c011065200aa039c2f500e5022e07f838680fb0d7c4bc406589e601f41fa40459222203c092896b029d010e0ad804301f2037c06e81bb13fa010e0298202806b202c16a87dc805700ac4064019889e0192006c00b001a010c0d7838b08920e3c16882d3048a0fec200844f029e022c00c818901d200d4022408b84a202ca00cc2d307620064247845301ba022a021c04304a2002c059c28910c6224c0c7406f85aa1df2021c00d071611241c782d30576002c11383fb080208ec02181890032045c187810480330064198811103d9010e014844905a2))) (q (q (ReplayFast.packedGroup 5 0x1dc414a805705d2221c3b9402b8002080c00480070f3200bc3c4802b083214f422e84bf09861ea428c84fd10d6062403f829500ae0ba444387a2805f001c004800104061e64164835f038200c40d0877b09ca137c26285550a7a103c08b8433001e1e7c036808d006e0e5c009402b823a06243bd4001800e00243d382270012001c015835b08b600cc01780010eda047400d804d058e1dfc3cb803d80ae01fc01087908003116c1ad8227040a146c15d8467118604ac16a841100360f0435b85550ed61ddc000825f09461dc411f823710c61de44b2876e805f089c22d8033005600240178117023e062401e82050a360aec16a8786807b00f43cb4033803e0b24019403d83121dfc16a800f05761e4401dc2ef065d00be22d822700120c3c01781890efe00e60e08028806b00243cb82c705aa06243bf402f8012001c1028189057601ba015c0090f420b0c1fb82d50eea06243c2401b803604741e0402989d60682013c4df034100861cc806310e612dc042401585920052006c45b08220cfc2ab400b858e002c22c83c08017006c00b801f0ed900264bb8007001600d401c802b140a1074014811701de27e40048121041a210c013802f13ea03544f78233020900260158a05005227e40aa841d08de014c004805f0ad6093a004c029005628140aa811700da26141778347069a224c010803b001a1bbc00481cc801b089c0068a17020a03541a8403b8862223401d82e480430bbc0108967124a011c1964039801600d4003818e806b00a414a886300ea079407a80f7020202ac49380a28063047400d81c110d2034a00ac35f0a710046408800f0fc5002e01480f701ea03bc015800713f2002c0088189020a01a408b80cf097e1354032400b93f200a407b80ef03be001c07d824b001606fc00a81170462033c02884bf0982130c28184b30a8613f443587f50f5a1fb41ad80828017092c44c40078016001c015878c8017002c0188037000d00ce03e80a0801700fc1be818d007a00d4101898d076e002c01b805902ee011406d8033038201ca019c03f06fa063401e8035040626341db800b009608dc01b80ad00b200e402a87a512d60c0c4c082ff0ff21f543d981e3006501660c587da807f00fc0c5885a807f07040d084e509c2135c01f818d10ad00fe25a84c5002e047403087c70102032c1a1803f095100e61d181fb040612e404c895c801700dc01c851b12ba002c02c40738cea0d94349401d86b6104446b801c80e30d6c1d6841080d70d141b08392809700dc025405f81ba261a025c18b0895002e1a3800b006e0f22024c01f01a6131c0ff402782aa049c09588a700d6) (ReplayFast.packedGroup 4 0x540d084e509be13142aa853d081e045c21980130119005600f8001000e07040c487eb045e00ac0e9830e800b0b240008017000e00bc0028023002a137c0cf81a1034607040c487e710921f4a00ac2c9002e12fc27c80d10082016a002c1e10942001425f855509c60052017c1e1004a08ac1ec4027800e206200fc007005e0024000801f01aa2064013811d05920d4402480310f3608bc12e895f0fd5009e00b87d10f7e0b24117835103fa00ac27c81d3004d00be003801f01aa002422d8021077600cc3dd402188b6047400d804d0042106449188cf1022015c3f1402b845e00ca010c263004100a62a08a02803f003c00ec35b040a0aec22d801b0f61003e003880880170aec01d400180120004015800b04060d6c22d800f003e0b24132803308320b5400d89750086045c08d87870ed615542ad84df0a3213fc0d089ad037e070c3c0806d011a00dc05b80bd003a1e0c14f829d01e6222a00ec06d045a22141b4804f1349003e22d877f05aa070400782bb058e27ec01487910f2e0bbc08b832e801700ac0008203001200741ad845b005e106401a800b0f2d00be0c488c2803b00ac000820300120d6c22d801d0aaa10441648794803b00ac00082030012001c28c8189003a1db41fb803d0f25007622d82c9008600742ab8543077e)) (q (ReplayFast.packedGroup 3 0x41cd82bf00510006000835b08b6001c0058009059200cc00d800d045600443d580190f8100460c487da801700041ad845b000a005c10182050472089c15d801b078225d4208807102360464078855506820d0c1cc800b0f8206243f2400b8946009410784a1012a019a004c7e303120d6c01087ba800b004c000800508b6002401580170046007c40a80150016045c0c480390fc5002e46781890016004200ac2d503121f8a004c013000a116c00f8009002a0b2401982d503120ef2011c45b06b60b1c08f83c0802b004c3f94005800a004e10282bb003e06240038092800b007c004800701aa009c164800500ba) (ReplayFast.packedGroup 2 0x7800506b6116c00083ed001215542ad84ff0006001c0f0803310d6089c1da806a8007001400083ed0006004400e400986b6116c20882bb040a0b24003c00500020fb4004800388b60d6c0e0839b03420afc270855509ae1034016843300060e441b084ce8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14491 : (runProg 6 (evenMask 217) (s14491,get4 s14491 0) p14491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h40 h44 h48 h82 h86 h88 h90 h92 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u82 Z1316 82) 90) 92)
  have u94 := (R u92 (R u90 (R u82 Z1325 82) 90) 92)
  have u74 := (R u92 (R u90 (R u82 Z1328 82) 90) 92)
  have u122 := (R u92 (R u90 (R u82 Z1329 82) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u10 := (R (R (R (R (R Z7090 u24 24) u44 44) u74 74) u88 88) u108 108)
  have u25 := (R (R (R (R (R Z7496 u24 24) u44 44) u88 88) u89 89) u108 108)
  have u30 := (R (R (R (R (R Z7517 u24 24) u44 44) u88 88) u94 94) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have u58 := (R (R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108) u122 122)
  have u9 := (R u25 (R u10 (R u1 Z414 1) 10) 25)
  have u17 := (R u49 (R u25 (R u1 Z831 1) 25) 49)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u57 := (R u58 (R u49 (R u25 Z2921 25) 49) 58)
  have good : Claims4 f s14491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1759 u102 102) u114 114),(R u104 Z2902 104),Z4745⟩,⟨(R Z268 u22 22),(R u104 Z2007 104),(R u63 Z3265 63),(R Z5068 u84 84)⟩,⟨(R u15 Z634 15),(R Z2344 u111 111),Z3641,(R Z5618 u102 102)⟩,⟨(R u86 Z1057 86),Z2665,Z4048,Z6785⟩⟩,⟨⟨⟨Z88,(R (R Z7787 u44 44) u108 108),Z88,Z88⟩,Z1814,(R u127 Z3049 127),Z4837⟩,⟨(R u79 Z335 79),Z2110,Z3317,Z5146⟩,⟨Z706,Z2367,Z3735,(R Z5708 u102 102)⟩,⟨(R (R (R u25 (R (R Z1260 u9 9) u17 17) 25) u26 26) u57 57),(R u113 Z2731 113),(R Z4156 u102 102),(R (R Z6869 u44 44) u108 108)⟩⟩,⟨⟨Z150,(R u104 Z1857 104),(R u63 Z3140 63),Z4910⟩,⟨(R Z400 u88 88),(R u10 Z2145 10),Z3415,Z5186⟩,⟨Z758,(R u49 Z2514 49),Z3810,Z5736⟩,⟨(R u30 (R u25 Z1452 25) 30),(R Z2779 u22 22),Z4440,(R (R Z7004 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z200 1),Z1933,Z3217,Z5011⟩,⟨(R u79 Z545 79),(R (R Z2237 u108 108) u111 111),Z3557,(R Z5270 u84 84)⟩,⟨(R Z810 u112 112),Z2594,Z3861,(R Z5810 u102 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u127 Z2846 127),Z4544,(R (R Z7409 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1770,(R (R Z2961 u89 89) u122 122),Z4756⟩,⟨(R u86 Z281 86),(R u104 Z2062 104),(R u63 (R u48 Z3270 48) 63),(R Z5118 u102 102)⟩,⟨(R u79 Z648 79),(R u48 Z2349 48),Z3654,Z5656⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2678,Z4076,Z6791⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7806,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1821,(R u127 Z3057 127),Z4848⟩,⟨(R u79 Z344 79),Z2116,Z3325,Z5156⟩,⟨(R Z721 u94 94),Z2384,Z3756,Z5714⟩,⟨(R u92 Z1376 92),(R u113 Z2739 113),Z4188,Z6879⟩⟩,⟨⟨Z160,Z1871,(R u127 Z3154 127),Z4920⟩,⟨(R u10 Z472 10),(R u58 (R u10 Z2156 10) 58),Z3434,(R Z5247 u84 84)⟩,⟨(R u15 Z763 15),(R u113 Z2531 113),Z3823,Z5752⟩,⟨(R (R (R Z1495 u89 89) u94 94) u95 95),(R (R Z2800 u102 102) u114 114),Z4472,(R (R Z7027 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z1943,(R (R Z3229 u94 94) u122 122),Z5029⟩,⟨(R u79 Z556 79),Z2295,Z3575,(R (R Z5283 u84 84) u102 102)⟩,⟨Z961,(R u113 Z2621 113),Z3881,Z5852⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u127 Z2852 127),(R Z4592 u102 102),(R (R Z7480 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7743 u44 44) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1796,(R u58 (R (R Z2990 u26 26) u57 57) 58),Z4766⟩,⟨(R u15 Z308 15),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R u63 (R u48 Z3274 48) 63),Z5131⟩,⟨(R u79 Z659 79),(R u48 Z2359 48),Z3675,Z5671⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z2695 u84 84) u114 114),Z4096,Z6840⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7815,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1840 u40 40) u44 44),Z3068,Z4861⟩,⟨(R (R Z377 u24 24) u40 40),Z2130,Z3372,(R Z5160 u102 102)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z2398 u102 102) u112 112),Z3761,(R Z5718 u102 102)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z2750,(R Z4224 u84 84),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108)⟩⟩,⟨⟨Z176,(R Z1918 u102 102),(R u127 Z3165 127),Z4984⟩,⟨(R (R u10 (R Z483 u9 9) 10) u26 26),(R (R (R Z2186 u74 74) u108 108) u122 122),Z3467,(R Z5257 u84 84)⟩,⟨(R u48 (R u15 Z767 15) 48),(R u113 Z2537 113),Z3831,Z5771⟩,⟨(R u30 Z1504 30),(R u63 Z2814 63),Z4512,Z7034⟩⟩,⟨⟨(R u65 Z237 65),(R Z1950 u40 40),(R u127 Z3248 127),Z5041⟩,⟨(R u10 Z567 10),Z2327,Z3617,(R Z5297 u84 84)⟩,⟨(R (R Z966 u81 81) u84 84),(R u113 Z2632 113),Z4004,Z6723⟩,⟨Z1712,(R (R Z2882 u24 24) u40 40),(R Z4616 u102 102),(R (R Z7527 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7761 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1800,(R u63 Z3024 63),Z4801⟩,⟨(R u15 Z320 15),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R u127 Z3295 127),(R Z5139 u102 102)⟩,⟨(R u30 (R u10 Z677 10) 30),(R u48 Z2363 48),Z3697,(R Z5679 u102 102)⟩,⟨(R (R Z1179 u88 88) u95 95),(R u49 Z2706 49),(R Z4124 u84 84),Z6846⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7843 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1847,(R u92 Z3115 92),Z4888⟩,⟨(R u104 Z386 104),Z2135,Z3392,Z5173⟩,⟨(R u79 Z747 79),(R u48 (R (R Z2477 u44 44) u47 47) 48),Z3765,(R Z5723 u102 102)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z2775 u22 22),(R Z4244 u84 84),Z6993⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1929,(R u58 Z3194 58),Z5001⟩,⟨(R u15 Z519 15),(R (R Z2214 u44 44) u47 47),Z3522,(R Z5265 u84 84)⟩,⟨(R u79 Z787 79),(R u49 Z2544 49),Z3847,(R Z5797 u102 102)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R u127 Z2834 127),Z4524,(R (R Z7403 u24 24) u88 88)⟩⟩,⟨⟨Z247,(R (R Z2001 u40 40) u47 47),(R u127 Z3254 127),(R (R Z5064 u84 84) u102 102)⟩,⟨(R (R Z613 u74 74) u108 108),Z2338,Z3632,(R Z5474 u102 102)⟩,⟨(R (R Z1048 u17 17) u22 22),(R u113 Z2636 113),Z4028,Z6728⟩,⟨Z1734,(R u104 Z2888 104),Z4732,(R (R Z7535 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7554 u24 24) u88 88),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R (R Z1761 u66 66) u102 102) u114 114),(R Z2907 u88 88),(R Z4751 u84 84)⟩,⟨(R Z270 u22 22),(R u104 Z2009 104),(R u63 Z3266 63),(R Z5070 u84 84)⟩,⟨(R u79 Z645 79),(R Z2345 u111 111),Z3642,Z5653⟩,⟨(R u86 Z1058 86),Z2666,Z4052,Z6787⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7788 u44 44) u108 108),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1815,(R u127 Z3050 127),Z4838⟩,⟨(R u79 Z340 79),Z2112,Z3318,Z5147⟩,⟨Z712,Z2368,Z3737,Z5709⟩,⟨Z1341,(R u113 Z2732 113),Z4160,Z6872⟩⟩,⟨⟨Z153,Z1860,(R u127 Z3151 127),(R Z4912 u102 102)⟩,⟨(R u65 Z447 65),(R u58 (R u10 Z2146 10) 58),Z3417,Z5191⟩,⟨(R u15 Z760 15),(R u49 Z2519 49),Z3813,Z5737⟩,⟨(R u30 (R u25 Z1454 25) 30),(R u86 Z2783 86),Z4460,(R (R Z7011 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z201 1),Z1934,(R (R Z3225 u94 94) u122 122),Z5014⟩,⟨(R u79 Z550 79),(R (R Z2238 u108 108) u111 111),Z3559,(R (R Z5278 u84 84) u102 102)⟩,⟨Z922,(R u49 Z2597 49),Z3866,(R Z5814 u102 102)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u127 Z2847 127),Z4548,(R (R Z7448 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7562 u24 24) u88 88),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1772,(R u58 Z2977 58),Z4757⟩,⟨(R u86 Z287 86),(R u104 Z2063 104),(R u63 Z3271 63),Z5125⟩,⟨(R u79 Z656 79),(R u48 Z2350 48),Z3661,Z5660⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2679,Z4080,(R (R Z6796 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7808 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1822,(R u127 Z3061 127),(R Z4850 u102 102)⟩,⟨(R u79 Z346 79),Z2121,Z3335,(R Z5157 u102 102)⟩,⟨(R (R Z722 u74 74) u94 94),Z2393,Z3758,Z5715⟩,⟨(R (R Z1393 u89 89) u95 95),(R u113 Z2743 113),(R Z4204 u84 84),(R (R Z6941 u44 44) u108 108)⟩⟩,⟨⟨Z161,Z1873,(R u127 Z3162 127),(R (R Z4928 u84 84) u102 102)⟩,⟨(R (R u10 (R Z480 u9 9) 10) u26 26),Z2167,Z3439,(R (R Z5249 u84 84) u102 102)⟩,⟨(R u15 Z764 15),(R u113 Z2532 113),Z3826,(R Z5754 u102 102)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u95 95),Z2806,(R Z4480 u102 102),(R (R Z7028 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1945 u40 40),(R u63 Z3234 63),Z5036⟩,⟨(R u79 Z557 79),Z2313,Z3598,(R (R Z5284 u84 84) u102 102)⟩,⟨Z963,(R u113 Z2622 113),Z3885,Z6716⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2855,(R Z4596 u102 102),Z7486⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z7754 u44 44) u108 108),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1797,(R u58 (R Z2991 u26 26) 58),Z4767⟩,⟨(R u15 Z309 15),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R u127 Z3291 127),Z5135⟩,⟨(R u79 Z660 79),(R u48 Z2360 48),Z3680,(R Z5673 u102 102)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z2696 u84 84) u114 114),Z4112,Z6842⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7833 u44 44) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1843 u40 40) u44 44),Z3071,(R Z4869 u102 102)⟩,⟨(R (R Z378 u24 24) u40 40),Z2131,Z3375,(R Z5162 u102 102)⟩,⟨(R u79 Z742 79),(R (R Z2400 u102 102) u112 112),Z3762,(R Z5719 u102 102)⟩,⟨(R u92 Z1427 92),Z2753,(R Z4228 u84 84),(R (R Z6955 u24 24) u88 88)⟩⟩,⟨⟨Z185,(R Z1919 u102 102),(R u127 Z3166 127),Z4991⟩,⟨(R (R u10 (R Z484 u9 9) 10) u26 26),(R (R (R Z2188 u74 74) u108 108) u122 122),Z3505,(R Z5258 u84 84)⟩,⟨(R u48 (R u15 Z768 15) 48),(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3832,Z5772⟩,⟨(R u30 Z1510 30),(R u63 Z2815 63),Z4516,Z7305⟩⟩,⟨⟨(R u65 Z238 65),Z1977,(R u127 Z3249 127),(R Z5058 u84 84)⟩,⟨(R (R Z590 u28 28) u44 44),Z2328,Z3618,(R Z5312 u84 84)⟩,⟨(R (R Z967 u81 81) u84 84),(R u113 Z2633 113),Z4008,Z6725⟩,⟨Z1723,(R (R Z2883 u24 24) u40 40),(R Z4620 u102 102),(R (R Z7528 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z7763,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1801,(R u63 Z3025 63),Z4812⟩,⟨(R u79 Z328 79),Z2083,(R u127 Z3297 127),Z5140⟩,⟨(R u30 (R u10 Z683 10) 30),(R u48 Z2364 48),Z3716,Z5692⟩,⟨(R (R Z1180 u88 88) u95 95),(R u49 Z2707 49),Z4140,(R (R Z6851 u44 44) u108 108)⟩⟩,⟨⟨⟨Z139,(R (R Z7844 u44 44) u108 108),Z139,Z139⟩,(R u104 Z1850 104),(R (R Z3118 u108 108) u122 122),Z4892⟩,⟨(R u104 Z392 104),Z2136,Z3395,Z5175⟩,⟨(R u79 Z748 79),(R u48 (R (R Z2478 u40 40) u47 47) 48),Z3773,(R Z5724 u102 102)⟩,⟨(R u92 Z1439 92),(R Z2776 u22 22),(R Z4248 u84 84),(R (R Z6996 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1930,(R u58 (R u30 Z3195 30) 58),Z5002⟩,⟨(R u15 Z531 15),Z2229,Z3525,(R Z5266 u84 84)⟩,⟨(R u79 Z789 79),(R u58 (R u49 Z2546 49) 58),Z3848,(R Z5799 u102 102)⟩,⟨(R u92 Z1651 92),(R u127 Z2837 127),Z4528,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108)⟩⟩,⟨⟨Z251,(R (R Z2002 u40 40) u47 47),(R u127 Z3257 127),(R Z5065 u84 84)⟩,⟨Z618,Z2339,Z3635,(R Z5589 u102 102)⟩,⟨(R u86 Z1051 86),Z2645,Z4032,Z6729⟩,⟨Z1735,(R u104 Z2891 104),Z4733,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u9 9) u17 17),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R (R (R u1 Z18 1) u9 9) u17 17),(R (R (R u1 Z18 1) u9 9) u17 17)⟩,(R (R (R Z1763 u66 66) u102 102) u114 114),(R u113 Z2952 113),Z4753⟩,⟨(R Z272 u22 22),(R u104 Z2010 104),(R u63 (R u48 Z3267 48) 63),(R Z5071 u84 84)⟩,⟨(R u79 Z646 79),(R Z2347 u111 111),Z3647,(R Z5654 u102 102)⟩,⟨(R u86 Z1059 86),Z2667,(R Z4056 u84 84),(R (R Z6788 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7792,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1817,(R u127 Z3051 127),(R Z4840 u102 102)⟩,⟨(R u79 Z341 79),Z2113,Z3323,(R Z5148 u102 102)⟩,⟨(R (R Z718 u74 74) u94 94),Z2380,Z3738,Z5710⟩,⟨(R (R Z1366 u28 28) u31 31),(R u113 Z2733 113),Z4180,(R (R Z6875 u44 44) u108 108)⟩⟩,⟨⟨Z158,(R u104 Z1863 104),(R u127 Z3152 127),Z4914⟩,⟨(R u65 Z450 65),(R u58 Z2153 58),Z3418,Z5192⟩,⟨(R u15 Z761 15),(R (R u49 (R Z2524 u17 17) 49) u57 57),Z3814,Z5750⟩,⟨Z1493,(R u86 Z2788 86),Z4464,Z7012⟩⟩,⟨⟨(R u1 Z213 1),Z1941,(R (R Z3226 u94 94) u122 122),(R Z5022 u102 102)⟩,⟨(R u79 Z551 79),(R (R Z2240 u108 108) u111 111),Z3560,(R (R Z5279 u84 84) u102 102)⟩,⟨(R Z941 u17 17),(R u49 Z2598 49),Z3875,Z5850⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u127 Z2849 127),Z4552,(R (R Z7456 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7564 u24 24) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1783,(R u58 (R (R Z2987 u26 26) u57 57) 58),(R Z4759 u102 102)⟩,⟨(R (R Z295 u66 66) u102 102),(R u104 Z2066 104),(R u63 (R u48 Z3272 48) 63),Z5128⟩,⟨(R u79 Z657 79),(R u48 Z2351 48),Z3671,Z5661⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2681,(R Z4088 u102 102),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7809 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1828,(R u127 Z3062 127),Z4852⟩,⟨Z353,Z2125,Z3341,(R Z5158 u102 102)⟩,⟨(R (R Z723 u74 74) u94 94),(R (R Z2395 u102 102) u112 112),Z3759,Z5716⟩,⟨(R u92 (R u90 Z1421 90) 92),(R u113 Z2744 113),(R Z4208 u84 84),(R (R Z6949 u24 24) u88 88)⟩⟩,⟨⟨Z172,Z1894,(R u127 Z3163 127),(R Z4930 u84 84)⟩,⟨(R u10 (R Z481 u9 9) 10),(R (R Z2184 u74 74) u108 108),Z3460,(R Z5251 u84 84)⟩,⟨(R u48 (R u15 Z765 15) 48),(R u113 Z2534 113),Z3829,(R Z5758 u102 102)⟩,⟨(R (R Z1497 u94 94) u95 95),(R u63 Z2808 63),Z4484,(R (R Z7029 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1946 u40 40),(R u63 Z3241 63),Z5039⟩,⟨Z562,(R Z2319 u47 47),Z3602,(R Z5295 u84 84)⟩,⟨(R (R Z964 u81 81) u84 84),(R u113 Z2623 113),Z3980,Z6721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z2859,(R Z4600 u102 102),(R (R Z7523 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7759 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1798,Z3018,(R Z4772 u84 84)⟩,⟨(R u15 Z315 15),(R u104 (R Z2079 u102 102) 104),(R u127 Z3292 127),Z5136⟩,⟨Z669,(R u48 Z2361 48),Z3682,(R Z5677 u102 102)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z2697 u84 84) u114 114),Z4116,(R (R Z6843 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7834 u44 44) u108 108),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1844 u40 40) u44 44),(R (R Z3096 u28 28) u44 44),(R Z4870 u102 102)⟩,⟨Z380,Z2133,Z3378,(R Z5163 u102 102)⟩,⟨(R u79 Z743 79),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z3763,(R Z5720 u102 102)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z2756,(R Z4232 u84 84),(R (R Z6956 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R Z1920 u102 102),Z3175,(R Z4993 u102 102)⟩,⟨Z512,Z2204,Z3517,(R (R Z5259 u84 84) u102 102)⟩,⟨(R u79 Z785 79),(R u49 Z2542 49),Z3842,(R Z5789 u102 102)⟩,⟨(R u30 Z1516 30),(R u63 Z2820 63),(R Z4519 u102 102),(R (R Z7311 u24 24) u88 88)⟩⟩,⟨⟨(R u65 Z239 65),Z1989,(R u127 Z3250 127),(R Z5061 u84 84)⟩,⟨(R u92 Z599 92),Z2330,Z3619,(R Z5455 u102 102)⟩,⟨Z980,(R u113 Z2634 113),(R Z4016 u102 102),(R (R Z6726 u44 44) u108 108)⟩,⟨Z1729,(R (R Z2884 u24 24) u40 40),Z4648,(R (R Z7529 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7764,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1812,(R u63 Z3037 63),Z4826⟩,⟨(R u79 Z331 79),(R (R Z2107 u9 9) u57 57),(R u127 Z3299 127),Z5141⟩,⟨(R u30 (R u10 Z688 10) 30),Z2365,Z3719,Z5706⟩,⟨(R (R (R u25 (R Z1257 u17 17) 25) u26 26) u57 57),(R u49 Z2719 49),Z4148,(R (R Z6858 u44 44) u108 108)⟩⟩,⟨⟨⟨Z141,(R (R Z7846 u44 44) u108 108),Z141,Z141⟩,(R u104 Z1851 104),Z3124,(R Z4904 u84 84)⟩,⟨(R u104 Z394 104),(R u58 Z2142 58),Z3399,Z5176⟩,⟨(R u79 Z751 79),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z3774,Z5731⟩,⟨(R u92 (R Z1445 u84 84) 92),(R Z2777 u22 22),Z4328,Z6997⟩⟩,⟨⟨Z194,Z1931,(R u58 (R u30 Z3196 30) 58),(R Z5003 u102 102)⟩,⟨(R u79 Z539 79),Z2230,Z3536,(R Z5267 u84 84)⟩,⟨(R u79 Z790 79),(R u49 Z2547 49),Z3854,(R Z5800 u102 102)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u95 95),(R u127 Z2840 127),Z4532,(R (R Z7407 u24 24) u88 88)⟩⟩,⟨⟨Z260,(R u104 Z2004 104),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z5066 u84 84)⟩,⟨(R u15 Z621 15),(R Z2342 u111 111),Z3637,(R Z5599 u102 102)⟩,⟨(R u86 Z1052 86),Z2647,Z4040,(R (R Z6779 u24 24) u88 88)⟩,⟨Z1736,(R u104 Z2897 104),(R Z4742 u102 102),(R (R Z7542 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1765,(R u113 Z2955 113),Z4755⟩,⟨(R u86 Z276 86),(R Z2029 u111 111),(R u63 Z3269 63),(R Z5072 u84 84)⟩,⟨(R u79 Z647 79),Z2348,Z3649,Z5655⟩,⟨(R Z1075 u81 81),Z2668,Z4072,Z6789⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7805,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1818,(R u127 Z3056 127),Z4842⟩,⟨(R u79 Z343 79),Z2115,Z3324,Z5150⟩,⟨(R (R Z720 u74 74) u94 94),Z2381,Z3741,Z5712⟩,⟨(R u92 Z1375 92),(R u113 Z2738 113),Z4184,(R (R Z6876 u44 44) u108 108)⟩⟩,⟨⟨Z159,(R Z1868 u108 108),(R u127 Z3153 127),Z4919⟩,⟨(R (R Z455 u74 74) u89 89),(R u58 (R u10 Z2155 10) 58),Z3420,(R (R Z5213 u84 84) u102 102)⟩,⟨(R u48 (R u15 Z762 15) 48),(R u113 Z2530 113),Z3817,Z5751⟩,⟨(R (R (R Z1494 u89 89) u94 94) u95 95),(R u86 Z2794 86),Z4468,Z7014⟩⟩,⟨⟨Z218,Z1942,(R (R Z3228 u94 94) u122 122),(R Z5028 u102 102)⟩,⟨(R u79 Z555 79),(R Z2241 u111 111),Z3561,(R (R Z5282 u84 84) u102 102)⟩,⟨Z960,(R u49 Z2606 49),Z3880,Z5851⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u127 Z2850 127),Z4564,Z7459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7736 u44 44) u108 108),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1788,(R u58 (R (R Z2989 u26 26) u57 57) 58),Z4762⟩,⟨Z300,(R u104 Z2075 104),(R u63 Z3273 63),(R Z5129 u102 102)⟩,⟨(R u79 Z658 79),(R u48 Z2352 48),Z3672,(R Z5663 u102 102)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z2690,Z4092,(R (R Z6804 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7810 u44 44) u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1834,(R u127 Z3063 127),Z4858⟩,⟨(R Z375 u40 40),Z2128,Z3366,(R Z5159 u102 102)⟩,⟨(R u15 Z728 15),(R (R Z2396 u102 102) u112 112),Z3760,(R Z5717 u102 102)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R u113 Z2745 113),(R Z4212 u84 84),(R (R Z6951 u24 24) u88 88)⟩⟩,⟨⟨Z174,Z1917,(R u127 Z3164 127),Z4959⟩,⟨(R (R u10 (R Z482 u9 9) 10) u26 26),(R (R (R Z2185 u74 74) u108 108) u122 122),Z3464,(R Z5255 u84 84)⟩,⟨(R u15 Z766 15),(R u113 Z2535 113),Z3830,(R Z5759 u102 102)⟩,⟨(R u30 Z1503 30),(R u63 Z2811 63),Z4496,Z7032⟩⟩,⟨⟨(R u65 Z233 65),(R Z1948 u40 40),(R u63 (R (R Z3247 u31 31) u47 47) 63),Z5040⟩,⟨Z565,Z2326,Z3613,(R Z5296 u84 84)⟩,⟨(R (R Z965 u81 81) u84 84),(R u113 Z2624 113),Z4000,Z6722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z2880 u40 40),(R Z4612 u102 102),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z7760 u44 44) u108 108),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1799,(R u63 Z3023 63),(R Z4783 u84 84)⟩,⟨(R u15 Z318 15),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R u127 Z3294 127),Z5138⟩,⟨Z671,(R u48 Z2362 48),Z3684,(R Z5678 u102 102)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z2699 u84 84) u114 114),Z4120,Z6844⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7835 u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u104 Z1845 104),(R u92 Z3106 92),(R Z4874 u102 102)⟩,⟨(R u104 Z383 104),Z2134,Z3380,(R Z5164 u102 102)⟩,⟨(R u79 Z744 79),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z3764,(R Z5722 u102 102)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z2767,(R Z4236 u84 84),(R (R Z6957 u24 24) u88 88)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1922 u102 102),Z3177,Z4995⟩,⟨(R u15 Z518 15),(R (R Z2212 u44 44) u47 47),Z3521,(R Z5261 u84 84)⟩,⟨(R u79 Z786 79),(R u58 (R u49 Z2543 49) 58),Z3845,(R Z5796 u102 102)⟩,⟨(R u30 (R (R Z1525 u22 22) u26 26) 30),(R u63 Z2826 63),(R Z4520 u102 102),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108)⟩⟩,⟨⟨Z244,(R (R Z1999 u40 40) u47 47),(R u127 Z3253 127),(R Z5062 u84 84)⟩,⟨(R u92 Z608 92),Z2331,Z3620,Z5466⟩,⟨Z1023,(R u113 Z2635 113),Z4020,Z6727⟩,⟨Z1733,(R (R Z2885 u24 24) u40 40),Z4724,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z7766,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1813,(R u127 Z3045 127),Z4836⟩,⟨(R u79 Z334 79),(R (R Z2108 u9 9) u57 57),(R Z3316 u112 112),Z5145⟩,⟨(R u30 (R u10 Z690 10) 30),Z2366,Z3733,Z5707⟩,⟨(R (R (R u25 (R (R Z1259 u9 9) u17 17) 25) u26 26) u57 57),(R u113 Z2727 113),Z4152,Z6861⟩⟩,⟨⟨Z146,(R u104 Z1856 104),(R u63 Z3128 63),Z4909⟩,⟨(R u104 Z397 104),(R u58 Z2144 58),Z3412,Z5177⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R u49 Z2510 49),Z3793,Z5735⟩,⟨Z1447,(R Z2778 u22 22),Z4428,Z6999⟩⟩,⟨⟨(R u1 Z199 1),Z1932,Z3211,Z5005⟩,⟨(R u79 Z543 79),(R (R Z2236 u108 108) u111 111),Z3553,(R (R Z5268 u84 84) u102 102)⟩,⟨(R u79 Z792 79),(R u58 (R u49 Z2549 49) 58),Z3860,(R Z5801 u102 102)⟩,⟨Z1659,(R u127 Z2841 127),Z4536,(R (R Z7408 u24 24) u88 88)⟩⟩,⟨⟨Z262,(R u104 Z2006 104),Z3264,(R Z5067 u84 84)⟩,⟨(R u15 Z622 15),(R Z2343 u111 111),Z3639,Z5610⟩,⟨(R u86 Z1053 86),Z2664,Z4044,Z6783⟩,⟨Z1737,(R u104 Z2899 104),Z4744,(R (R Z7544 u24 24) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14491 ok14491)
