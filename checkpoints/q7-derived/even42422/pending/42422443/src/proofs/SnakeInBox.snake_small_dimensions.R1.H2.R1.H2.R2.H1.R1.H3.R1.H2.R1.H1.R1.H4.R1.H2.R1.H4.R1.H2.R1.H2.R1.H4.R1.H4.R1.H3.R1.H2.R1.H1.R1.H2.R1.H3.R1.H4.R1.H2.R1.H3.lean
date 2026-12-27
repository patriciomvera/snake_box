import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s20662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951865233436) (lf 57349) (lf 57349)) (node (lf 1941675) (lf 129757338238996) (lf 1941675) (lf 1941675)) (lf 1843423) (lf 3522875)) (node (node (lf 5301739535) (lf 7822284274044454305838) (lf 5301739535) (lf 5301739535)) (node (lf 516155) (lf 1044957722653294666) (lf 516155) (lf 516155)) (lf 13429788193594314408036) (lf 3383707)) (node (node (lf 31337759285257) (lf 8855446067257749012544) (lf 31337759285257) (lf 31337759285257)) (node (lf 8781650092566125297806) (lf 8707754992490189996044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712130775) (lf 1134986279256391696)) (node (node (lf 1826959) (lf 860278797419986952) (lf 1826959) (lf 1826959)) (node (lf 6510256153) (lf 120952453529648) (lf 6510256153) (lf 6510256153)) (lf 9445859000902036996286) (lf 7822284261949826400280))) (node (node (node (lf 1543577607) (lf 819750793317302312) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622097) (lf 1044940128319766570) (lf 35737416622097) (lf 35737416622097)) (lf 942183) (lf 3162439)) (node (node (lf 44531361882121) (lf 9150566940944269787182) (lf 44531361882121) (lf 44531361882121)) (node (lf 140750441922720) (lf 1062970465587028060) (lf 140750441922720) (lf 140750441922720)) (lf 16040911055) (lf 107214061027368)) (node (node (lf 10537361547) (lf 136353669906516) (lf 10537361547) (lf 10537361547)) (node (lf 131956429430990) (lf 120952453464084) (lf 131956429430990) (lf 131956429430990)) (lf 8389615675) (lf 131951059927056)) (node (node (lf 15100813469) (lf 1044940126038065160) (lf 15100813469) (lf 15100813469)) (node (lf 120410684874907) (lf 1062977062656868400) (lf 120410684874907) (lf 120410684874907)) (lf 17248952545) (lf 9298086838244058185752))) (node (node (node (lf 9739988966106397196292) (lf 1008908577555300392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 93696104730989123407757334) (lf 108864469516338) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040927463) (lf 3359067)) (node (node (lf 7674566190327676371080) (lf 7896134305132256542774) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8486466157489704943750) (lf 936823494652854280) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192107217) (lf 13826023502)) (node (node (lf 85837127537679366701088780) (lf 138555109113976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410819158163) (lf 129749620326420) (lf 120410819158163) (lf 120410819158163)) (lf 14020102025499227422780) (lf 8264843990133075312664)) (node (node (lf 127005875364007) (lf 909832137485139980) (lf 127005875364007) (lf 127005875364007)) (node (lf 68725718605853) (lf 1044946171204288572) (lf 68725718605853) (lf 68725718605853)) (lf 3457297) (lf 9298239960631389061144))) (node (node (node (lf 13624254603) (lf 1008919572671741992) (lf 13624254603) (lf 13624254603)) (node (lf 11511308765289750265880) (lf 127556167467068) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 136355549880550) (lf 3285391)) (node (node (lf 10182981046451145187332) (lf 9298239979323086733370) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 663565) (lf 747674507715854348) (lf 663565) (lf 663565)) (lf 1990867) (lf 5756068777307456864272)) (node (node (lf 778267) (lf 9298239993616737894484) (lf 778267) (lf 778267)) (node (lf 5839151175) (lf 990883183661088806) (lf 5839151175) (lf 5839151175)) (lf 974943) (lf 8855220865286147522584)) (node (node (lf 57727649128457) (lf 6375735316) (lf 57727649128457) (lf 57727649128457)) (lf 139103053766813) (lf 3227943) (lf 9297942725255005323292)))) (node (node (node (node (lf 1138823) (lf 8855364982673246896156) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 122606686978086) (lf 26941189349415) (lf 26941189349415)) (lf 1843297) (lf 3408193)) (node (node (lf 11745239183) (lf 9298023799943902789678) (lf 11745239183) (lf 11745239183)) (node (lf 1564859) (lf 945870277333106768) (lf 1564859) (lf 1564859)) (lf 16980517101) (lf 954870333050617872)) (node (node (lf 84626873552489231146975240) (lf 9298276011418640646208) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 6510223439) (lf 8560199054298754662412) (lf 6510223439) (lf 6510223439)) (lf 16577781975) (lf 100065222246416)) (node (node (lf 2214830097) (lf 74773166424072) (lf 2214830097) (lf 2214830097)) (node (lf 1549304248956256280) (lf 111055640952880) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8658034801) (lf 9298023787849274884120))) (node (node (node (lf 9597689991) (lf 954858784151683112) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446953) (lf 122608834625584) (lf 62126769446953) (lf 62126769446953)) (lf 1892547) (lf 3359055)) (node (node (lf 82209907429028706310520840) (lf 7084387493895012302902) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 178127595274244) (lf 1062977070374420584) (lf 178127595274244) (lf 178127595274244)) (lf 1974385) (lf 878307492130979886)) (node (node (lf 14698111123) (lf 131955757547606) (lf 14698111123) (lf 14698111123)) (node (lf 1080987069898670224) (lf 108856349229076) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16980599003) (lf 8043735258429244735504)) (node (node (lf 12953329809) (lf 76972189450252) (lf 12953329809) (lf 12953329809)) (node (lf 9224371956933029609626) (lf 936859778536783928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3187075) (lf 9150539907251877609496))) (node (node (node (lf 9740061028098951421956) (lf 1008911876090232872) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 135252682399894) (lf 108858027065400) (lf 135252682399894) (lf 135252682399894)) (lf 16040911047) (lf 3375457)) (node (node (lf 936836693155217544) (lf 7822284280641524072506) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 129206509461643) (lf 74770817679368) (lf 129206509461643) (lf 129206509461643)) (lf 141303419347153) (lf 15033983072)) (node (node (lf 85837127663781805736230924) (lf 8265105228598277226574) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8929188018558074372242) (lf 1062964968028782612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980599005) (lf 783709901133512728)) (node (node (lf 126456052433063) (lf 945832893937762316) (lf 126456052433063) (lf 126456052433063)) (node (lf 8389402717) (lf 8560226109981379395658) (lf 8389402717) (lf 8389402717)) (lf 3277077) (lf 864776894657396764))) (node (node (node (lf 13624369291) (lf 1135026961187029032) (lf 13624369291) (lf 13624369291)) (node (lf 67624059232299) (lf 990900776048754758) (lf 67624059232299) (lf 67624059232299)) (lf 7315742763) (lf 3506545)) (node (node (lf 5838921751) (lf 119859653066816) (lf 5838921751) (lf 5838921751)) (node (lf 1695823) (lf 936825693676109836) (lf 1695823) (lf 1695823)) (lf 2040051) (lf 8264825971336519286800)) (node (node (lf 1319063) (lf 9298167937122211463254) (lf 1319063) (lf 1319063)) (node (lf 1108007568553951430) (lf 8560199068592405823526) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105591) (lf 7084369463003828371480)) (node (node (lf 32438747488267) (lf 6375833620) (lf 32438747488267) (lf 32438747488267)) (lf 139103053717661) (lf 3359023) (lf 7822257242551085383708)))) (node (node (node (node (lf 1597579) (lf 8265105201110486532124) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 1004411579695415334) (lf 855780147877691534) (lf 855780147877691534)) (lf 141302345474209) (lf 3522881)) (node (node (lf 11745222791) (lf 119858445107246) (lf 11745222791) (lf 11745222791)) (node (lf 35738222010417) (lf 1062963868517261392) (lf 35738222010417) (lf 35738222010417)) (lf 7584210991) (lf 13087473688)) (node (node (lf 10268885128) (lf 123159127523406) (lf 10268885128) (lf 10268885128)) (node (lf 7584096337) (lf 8707854071681992327180) (lf 7584096337) (lf 7584096337)) (lf 66528440295481) (lf 7896071233846752313360)) (node (node (lf 4362346521) (lf 105012487749640) (lf 4362346521) (lf 4362346521)) (node (lf 104576584825608357357961242) (lf 936859778536783920) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8657969217) (lf 119856968712216))) (node (node (node (lf 11208351879) (lf 864791188308672552) (lf 11208351879) (lf 11208351879)) (node (lf 32439284424723) (lf 120959097602096) (lf 32439284424723) (lf 32439284424723)) (lf 133056612319426) (lf 3162451)) (node (node (lf 79724190736521) (lf 8855301946572114755638) (lf 79724190736521) (lf 79724190736521)) (node (lf 1468229558850871302) (lf 74770012078088) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 62129722499121) (lf 13087719478)) (node (node (lf 8043618171440365453450) (lf 131956025983066) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12470512453668972429395) (lf 120952453529620) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 16846250203) (lf 9298239956233342550032)) (node (node (lf 352291) (lf 105012756086796) (lf 352291) (lf 352291)) (node (lf 6510321755) (lf 990906273405468728) (lf 6510321755) (lf 6510321755)) (lf 3211529) (lf 8855401009271242670104))) (node (node (node (lf 9664798854) (lf 13825065000) (lf 9664798854) (lf 9664798854)) (node (lf 66524816023607) (lf 127550328922168) (lf 66524816023607) (lf 66524816023607)) (lf 15503777959) (lf 3514795)) (node (node (lf 14161207443) (lf 119859250413626) (lf 14161207443) (lf 14161207443)) (node (lf 1053962173196812426) (lf 1044909887320424456) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1085498367919587536) (lf 1135020368882270286)) (node (node (lf 990879889489084556) (lf 8043744303011894837332) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 696403) (lf 936839987327270950) (lf 696403) (lf 696403)) (lf 141304224653533) (lf 10200875032)) (node (node (lf 31339370061863) (lf 1044912086343999500) (lf 31339370061863) (lf 31339370061863)) (node (lf 6241820701) (lf 8707854105766852788298) (lf 6241820701) (lf 6241820701)) (lf 3391773) (lf 1080949679992406044))) (node (node (node (lf 1946296333) (lf 1135039055815114792) (lf 1946296333) (lf 1946296333)) (node (lf 137451705688218) (lf 1062958370959122502) (lf 137451705688218) (lf 137451705688218)) (lf 16040943819) (lf 3539321)) (node (node (lf 14429659287) (lf 138551351017536) (lf 14429659287) (lf 14429659287)) (node (lf 131405666967755) (lf 76969840934924) (lf 131405666967755) (lf 131405666967755)) (lf 2072825) (lf 85771570872336)) (node (node (lf 1269911) (lf 12818571314) (lf 1269911) (lf 1269911)) (node (lf 9076798001593970114710) (lf 3758506032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056439) (lf 8855256894083166552088)) (node (node (lf 11745452171) (lf 114355585286164) (lf 11745452171) (lf 11745452171)) (lf 1135030266232520860) (lf 3309875) (lf 7822284264148849655836)))) (node (node (node (node (lf 106501) (lf 9150593952646429409308) (lf 106501) (lf 106501)) (node (lf 8781505959233624260750) (lf 105014769352746) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9445746397716005126304) (lf 3227973)) (node (node (lf 1187857) (lf 138550143057966) (lf 1187857) (lf 1187857)) (node (lf 96718788228421268019740704) (lf 1062964968028889170) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16175194319) (lf 1116999920173121560)) (node (node (lf 3959660571) (lf 117661971955796) (lf 3959660571) (lf 3959660571)) (node (lf 132506252353743) (lf 93462515236884) (lf 132506252353743) (lf 132506252353743)) (lf 17249018089) (lf 116557896908816)) (node (node (lf 6510092321) (lf 1004413776705437704) (lf 6510092321) (lf 6510092321)) (node (lf 121510733439131) (lf 1044949469739221040) (lf 121510733439131) (lf 121510733439131)) (lf 17249050817) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 1116992771199516712) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 129755190755376) (lf 31339772796967) (lf 31339772796967)) (lf 1892455) (lf 3178841)) (node (node (lf 114908697043081) (lf 117659958689846) (lf 114908697043081) (lf 114908697043081)) (node (lf 1035945575865442498) (lf 747672308692598792) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 111225898279995991998988336) (lf 981891933633462330)) (node (node (lf 51129237020685) (lf 136354475212896) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410953392339) (lf 111055640952852) (lf 120410953392339) (lf 120410953392339)) (lf 2072701) (lf 7084252369413516525592)) (node (node (lf 56628540203047) (lf 122604942196748) (lf 56628540203047) (lf 56628540203047)) (node (lf 68725718605909) (lf 1062977062656868408) (lf 68725718605909) (lf 68725718605909)) (lf 3326217) (lf 9298140881439586730008))) (node (node (node (lf 2885787659) (lf 15033172008) (lf 2885787659) (lf 2885787659)) (node (lf 35737953443865) (lf 122608834625596) (lf 35737953443865) (lf 35737953443865)) (lf 13282160193960349040680) (lf 3211625)) (node (node (lf 83418980732527781374738436) (lf 9298113878533520130106) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 614413) (lf 76969035333644) (lf 614413) (lf 614413)) (lf 1990771) (lf 981902379597906006)) (node (node (lf 270363) (lf 9298140914424935563348) (lf 270363) (lf 270363)) (node (lf 6241820693) (lf 1062940778772693030) (lf 6241820693) (lf 6241820693)) (lf 1056863) (lf 1116976278524985368)) (node (node (lf 57728185999399) (lf 1062972117002059788) (lf 57728185999399) (lf 57728185999399)) (lf 139103322218715) (lf 3473695) (lf 7084333436405832597532))) (node (node (node (lf 10537246859) (lf 102266258800686) (lf 10537246859) (lf 10537246859)) (node (lf 68723570860061) (lf 945866978798223434) (lf 68723570860061) (lf 68723570860061)) (lf 15772246187) (lf 3391869)) (node (node (lf 14429642887) (lf 9150539929242110165056) (lf 14429642887) (lf 14429642887)) (node (lf 113813078204559) (lf 1062926485121597452) (lf 113813078204559) (lf 113813078204559)) (lf 2023543) (lf 9664004112)) (node (node (lf 1237135) (lf 120959097626716) (lf 1237135) (lf 1237135)) (node (lf 8120967255) (lf 108856349229104) (lf 8120967255) (lf 8120967255)) (lf 2023615) (lf 102264782405656)) (node (node (lf 15771984011) (lf 127556167467028) (lf 15771984011) (lf 15771984011)) (lf 794719) (lf 3178809) (lf 116558702215196))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (node (lf 15906201741) (lf 860280998456541222) (lf 15906201741) (lf 15906201741)) (lf 1827035) (lf 3277117)) (node (node (lf 5301985295) (lf 7896071250339426730030) (lf 5301985295) (lf 5301985295)) (node (lf 516151) (lf 1062960575552520266) (lf 516151) (lf 516151)) (lf 139104396091627) (lf 3506559)) (node (node (lf 1677893641) (lf 9150593972437638709312) (lf 1677893641) (lf 1677893641)) (node (lf 8781650092566125265038) (lf 7674755338759085572108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16712130743) (lf 6862972500923845558288)) (node (node (lf 8191210140627507527822) (lf 1004393985495842824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8120868889) (lf 127550328602672) (lf 8120868889) (lf 8120868889)) (lf 8658067569) (lf 8265006119719660945432))) (node (node (node (lf 2617319431) (lf 837765192095219752) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446959) (lf 12818202672) (lf 62126769446959) (lf 62126769446959)) (lf 13060808272824844976162) (lf 3211591)) (node (node (lf 44533509398541) (lf 8855446057362144362542) (lf 44533509398541) (lf 44533509398541)) (node (lf 1630403) (lf 1062972122370768988) (lf 1630403) (lf 1630403)) (lf 16040911023) (lf 107215269134376)) (node (node (lf 12550643867) (lf 138552693194836) (lf 12550643867) (lf 12550643867)) (node (lf 123159329751184) (lf 127550328537108) (lf 123159329751184) (lf 123159329751184)) (lf 8255135803) (lf 136349106503696)) (node (node (lf 10805780625) (lf 1044909887320743944) (lf 10805780625) (lf 10805780625)) (node (lf 9224371956933029675210) (lf 111055640952888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17248952513) (lf 7896161310237346398232))) (node (node (node (lf 9740061023700435124228) (lf 1135009369000722472) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135801968320663) (lf 122608834625586) (lf 135801968320663) (lf 135801968320663)) (lf 16577798375) (lf 3391835)) (node (node (lf 936828446616682632) (lf 9150539923744552026166) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6107553867) (lf 990866690986606600) (lf 6107553867) (lf 6107553867)) (lf 132507192074449) (lf 14228676692)) (node (node (lf 85837127663781805736280084) (lf 7896161339924160348238) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 133605361377491) (lf 945866977925742612) (lf 133605361377491) (lf 133605361377491)) (lf 114852675792889672121417788) (lf 8855139800492854706200)) (node (node (lf 127005338427527) (lf 909804096918732812) (lf 127005338427527) (lf 127005338427527)) (node (lf 6510321749) (lf 1062960569982206012) (lf 6510321749) (lf 6510321749)) (lf 3490065) (lf 9298275989428408090648))) (node (node (node (lf 11476787339) (lf 1080980466318344232) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 129755190755388) (lf 1531963) (lf 1531963)) (lf 16108036326) (lf 3375473)) (node (node (lf 1237015) (lf 113262583201856) (lf 1237015) (lf 1237015)) (node (lf 893021) (lf 76969572433932) (lf 893021) (lf 893021)) (lf 16846315731) (lf 7084234350616960499728)) (node (node (lf 778255) (lf 8265123247394833252438) (lf 778255) (lf 778255)) (node (lf 135804116164807) (lf 1044926379994841126) (lf 135804116164807) (lf 135804116164807)) (lf 909407) (lf 9150368770466037219352)) (node (node (lf 57728185999369) (lf 12818202644) (lf 57728185999369) (lf 57728185999369)) (lf 139103322218709) (lf 3424553) (lf 7084369465202851627036)))) (node (node (node (node (lf 1204359) (lf 8043735265026314502172) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 105014500982822) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 106390194929471084095471648) (lf 3440961)) (node (node (lf 13892722831) (lf 113261375242286) (lf 13892722831) (lf 13892722831)) (node (lf 1564855) (lf 990906273606893648) (lf 1564855) (lf 1564855)) (lf 138554573168874) (lf 878287699444989976)) (node (node (lf 87971199107208) (lf 116562057658446) (lf 87971199107208) (lf 87971199107208)) (node (lf 7583965263) (lf 8707773006888699510796) (lf 7583965263) (lf 7583965263)) (lf 16577781943) (lf 7084387473004291375120)) (node (node (lf 4362346525) (lf 105012487667720) (lf 4362346525) (lf 4362346525)) (node (lf 1794139) (lf 120952453562416) (lf 1794139) (lf 1794139)) (lf 8658034785) (lf 113259898847256))) (node (node (node (lf 10134560903) (lf 1008901980485435432) (lf 10134560903) (lf 10134560903)) (node (lf 62125695639569) (lf 111063492804656) (lf 62125695639569) (lf 62125695639569)) (lf 1990891) (lf 3408207)) (node (node (lf 82209907429036952849072140) (lf 105565330604086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1630279) (lf 630578717843881992) (lf 1630279) (lf 1630279)) (lf 62129856946281) (lf 13087653934)) (node (node (lf 12550627467) (lf 136353804124246) (lf 12550627467) (lf 12550627467)) (node (lf 131956429430928) (lf 111055640920084) (lf 131956429430928) (lf 131956429430928)) (lf 16980598971) (lf 8265105194513416765456)) (node (node (lf 15100813457) (lf 122604941901836) (lf 15100813457) (lf 15100813457)) (node (lf 9224371956382669815962) (lf 990902974870536248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3219847) (lf 9298113859841822457880))) (node (node (node (lf 84122371432583) (lf 1080969471201902632) (lf 84122371432583) (lf 84122371432583)) (node (lf 1107989974220062870) (lf 122608834625592) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16040911015) (lf 3408225)) (node (node (lf 3422724115) (lf 8265006138411358617658) (lf 3422724115) (lf 3422724115)) (node (lf 1053962173398212802) (lf 909801896486043656) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 141303419314385) (lf 16107724912)) (node (node (lf 121506572230797) (lf 8855401038958056620110) (lf 121506572230797) (lf 121506572230797)) (node (lf 8929206032956583854226) (lf 91263223595046) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139105067180253) (lf 819738698689347608)) (node (node (lf 126455515504774) (lf 990868890211549196) (lf 126455515504774) (lf 126455515504774)) (node (lf 6510321693) (lf 8707800062571324244042) (lf 6510321693) (lf 6510321693)) (lf 3326229) (lf 10469310492))) (node (node (node (lf 13624500363) (lf 1080987063388209192) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 1044943978019749958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040960235) (lf 3539313)) (node (node (lf 10268893331) (lf 123158187999296) (lf 10268893331) (lf 10268893331)) (node (lf 100949364644900102929465358) (lf 990868890009862156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2072819) (lf 8855121781696298680336)) (node (node (lf 1319055) (lf 9298239994716249522262) (lf 1319055) (lf 1319055)) (node (lf 999917328870719638) (lf 8560226090190170095654) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105583) (lf 100065759117336)) (node (node (lf 10994736874783047434250) (lf 108858027065364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1135030266232520916) (lf 3506479) (lf 8264979100320919928860)))) (node (node (node (node (lf 106662426919046) (lf 8855401011470265925660) (lf 106662426919046) (lf 106662426919046)) (node (lf 1071961176664260774) (lf 1004418176765280294) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1153045214564942032) (lf 3547567)) (node (node (lf 13892706439) (lf 123156980039726) (lf 13892706439) (lf 13892706439)) (node (lf 96718788228421268288241712) (lf 990907373118521426) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7449731119) (lf 954870333587488792)) (node (node (lf 87971199107208) (lf 131955220676686) (lf 87971199107208) (lf 87971199107208)) (node (lf 6510223377) (lf 91262686642196) (lf 6510223377) (lf 6510223377)) (lf 8121032761) (lf 8265006115321614434320)) (node (node (lf 6509830169) (lf 74773166522376) (lf 6509830169) (lf 6509830169)) (node (lf 104576584825608357357895706) (lf 1044946171204288560) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8657838145) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 12214255656) (lf 13355835527) (lf 13355835527)) (node (lf 11289920813158002606098) (lf 127556167467056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7315726437) (lf 3195219)) (node (node (lf 114908697059469) (lf 9150449851752004452406) (lf 114908697059469) (lf 114908697059469)) (node (lf 1468229559387742214) (lf 74770548949000) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 62129454063665) (lf 1116999922186387510)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (node (lf 12470404365078758055954) (lf 127550328602644) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16846250171) (lf 702645107438092312)) (node (node (lf 417827) (lf 122604942131212) (lf 417827) (lf 417827)) (node (lf 68725987057755) (lf 1044949469739221048) (lf 68725987057755) (lf 68725987057755)) (lf 3227913) (lf 9150548914451132366872))) (node (node (node (lf 10201669766) (lf 14227767336) (lf 10201669766) (lf 10201669766)) (node (lf 31339772715033) (lf 129755190755384) (lf 31339772715033) (lf 31339772715033)) (lf 9076870068535266164902) (lf 3539297)) (node (node (lf 14161240211) (lf 131953878499386) (lf 14161240211) (lf 14161240211)) (node (lf 663627) (lf 1062924286098341896) (lf 663627) (lf 663627)) (lf 1153054011731837136) (lf 963886881576763476)) (node (node (lf 120957017759898) (lf 8265105231896812109908) (lf 120957017759898) (lf 120957017759898)) (node (lf 5704933397) (lf 945847186716229670) (lf 5704933397) (lf 5704933397)) (lf 16980484317) (lf 954846689523728408)) (node (node (lf 26940786663433) (lf 1044957718492545036) (lf 26940786663433) (lf 26940786663433)) (node (lf 68725718556701) (lf 8707908148962381332554) (lf 68725718556701) (lf 68725718556701)) (lf 3490077) (lf 1116978477548240924))) (node (node (node (lf 9887580933094851559428) (lf 1135043453861691432) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1126004372998013082) (lf 1062972120894373958) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16040943787) (lf 3187075)) (node (node (lf 12282159251) (lf 7896134310629814681664) (lf 12282159251) (lf 12282159251)) (node (lf 114912858300559) (lf 909804095509299212) (lf 114912858300559) (lf 114912858300559)) (lf 2040021) (lf 7600761199080276983824)) (node (node (lf 1269903) (lf 12818571320) (lf 1269903) (lf 1269903)) (node (lf 6510272597) (lf 114354578407472) (lf 6510272597) (lf 6510272597)) (lf 2056431) (lf 9150404799263056248856)) (node (node (lf 15772016811) (lf 115455096930324) (lf 15772016811) (lf 15772016811)) (lf 1135028616763703452) (lf 3326259) (lf 8265006121918684200988)))) (node (node (node (node (lf 172037) (lf 9298167905236374257692) (lf 172037) (lf 172037)) (node (lf 35737416622121) (lf 105014769369130) (lf 35737416622121) (lf 35737416622121)) (lf 1153045214564843680) (lf 3260741)) (node (node (lf 44531361898509) (lf 9150512897748741242926) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953567392) (lf 1044956072647655516) (lf 12953567392) (lf 12953567392)) (lf 16175194287) (lf 878304192388087836)) (node (node (lf 6107144219) (lf 119860995244116) (lf 6107144219) (lf 6107144219)) (node (lf 123709085573265) (lf 3758489620) (lf 123709085573265) (lf 123709085573265)) (lf 140754200477928) (lf 117657408552976)) (node (node (lf 10805813401) (lf 936823495659749384) (lf 10805813401) (lf 10805813401)) (node (lf 138003542139083) (lf 1062963868517138480) (lf 138003542139083) (lf 138003542139083)) (lf 17249018097) (lf 7896134288639582126104))) (node (node (node (lf 7305658333200028598407) (lf 1135007169977434152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772698647) (lf 129749620613168) (lf 31339772698647) (lf 31339772698647)) (lf 7047274567) (lf 3211609)) (node (node (lf 114909770817677) (lf 131953610063926) (lf 114909770817677) (lf 114909770817677)) (node (lf 963883583311200390) (lf 8560036922513145774088) (lf 963883583311200390) (lf 963883583311200390)) (lf 111225898279995991730552880) (lf 13087801408)) (node (node (lf 51131384569877) (lf 138553498501216) (lf 51131384569877) (lf 51131384569877)) (node (lf 133605092925651) (lf 114354578489364) (lf 133605092925651) (lf 133605092925651)) (lf 68726792364093) (lf 85772107743256)) (node (node (lf 88859811084653856798556166) (lf 105012756185100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51133398294557) (lf 909835981346619452) (lf 51133398294557) (lf 51133398294557)) (lf 3244301) (lf 8855446045267516456984))) (node (node (node (lf 9597722763) (lf 16107044904) (lf 9597722763) (lf 9597722763)) (node (lf 66524816023593) (lf 111057050353724) (lf 66524816023593) (lf 66524816023593)) (lf 13282196222757368004648) (lf 3309929)) (node (node (lf 10182981046451145187346) (lf 8265105217603160948794) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315480589) (lf 76969572204556) (lf 7315480589) (lf 7315480589)) (lf 7718199347) (lf 1008923977362178134)) (node (node (lf 270351) (lf 8855446078252865290324) (lf 270351) (lf 270351)) (node (lf 696341) (lf 91263492096038) (lf 696341) (lf 696341)) (lf 1007727) (lf 1134990677302902808)) (node (node (lf 57727112241161) (lf 105014500835348) (lf 57727112241161) (lf 57727112241161)) (lf 123709890977949) (lf 3490079) (lf 95667980976156))) (node (node (node (lf 10537279629) (lf 9150422825756193669166) (lf 10537279629) (lf 10537279629)) (node (lf 68723839311901) (lf 990902975072010314) (lf 68723839311901) (lf 68723839311901)) (lf 9224444023324234301610) (lf 3416479)) (node (node (lf 14429905047) (lf 9298113881832055013440) (lf 14429905047) (lf 14429905047)) (node (lf 131405532684431) (lf 891789696731414540) (lf 131405532684431) (lf 131405532684431)) (lf 7986667575) (lf 927820693310341136)) (node (node (lf 1564823) (lf 129755190755423) (lf 1564823) (lf 1564823)) (node (lf 6510272537) (lf 111055640920112) (lf 6510272537) (lf 6510272537)) (lf 1958111) (lf 7822257240352062128152)) (node (node (lf 129204361715851) (lf 127550328922132) (lf 129204361715851) (lf 129204361715851)) (lf 778331) (lf 3359035) (lf 117658213859356))))) (node (node (node (node (node (lf 155655) (lf 138548935098396) (lf 155655) (lf 155655)) (node (lf 1941645) (lf 105014500917286) (lf 1941645) (lf 1941645)) (lf 1827031) (lf 3350935)) (node (node (lf 9731956875) (lf 8265006131814288850990) (lf 9731956875) (lf 9731956875)) (node (lf 516143) (lf 1062960569982378058) (lf 516143) (lf 516143)) (lf 16175177963) (lf 3539327)) (node (node (lf 3825410069) (lf 9298167925027583557696) (lf 3825410069) (lf 3825410069)) (node (lf 8781650092016033906830) (lf 7748542315054057996300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880279) (lf 95667175669776)) (node (node (lf 1318945) (lf 860280996443275272) (lf 1318945) (lf 1318945)) (node (lf 8120967193) (lf 129749620293680) (lf 8120967193) (lf 8120967193)) (lf 8658067553) (lf 8855301930079440338968))) (node (node (node (lf 4764803079) (lf 864786790262095912) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688721) (lf 12818251824) (lf 62125695688721) (lf 62125695688721)) (lf 1925351) (lf 3260743)) (node (node (lf 44533509398537) (lf 9150593962542034059310) (lf 44533509398537) (lf 44533509398537)) (node (lf 1663171) (lf 1062977068226936936) (lf 1663171) (lf 1663171)) (lf 16040714415) (lf 1597480)) (node (node (lf 14698127515) (lf 119861129461846) (lf 14698127515) (lf 14698127515)) (node (lf 131955422773392) (lf 129749620228116) (lf 131955422773392) (lf 131955422773392)) (lf 16980599027) (lf 138548129792016)) (node (node (lf 12953329817) (lf 1044957718224109576) (lf 12953329817) (lf 12953329817)) (node (lf 8191345281055680184474) (lf 127550328635448) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17248821441) (lf 8043735262827291246616))) (node (node (node (lf 9740061028098481635332) (lf 12885426216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 104465886920854) (lf 127556167467058) (lf 104465886920854) (lf 104465886920854)) (lf 15638257863) (lf 3490139)) (node (node (lf 936836693155233932) (lf 8265105215404137693238) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 129207314800843) (lf 1044909887320358920) (lf 129207314800843) (lf 129207314800843)) (lf 141303419347177) (lf 14362894422)) (node (node (lf 85837127663781805736280076) (lf 8043735292514105196622) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410953375891) (lf 1044946171204288532) (lf 120410953375891) (lf 120410953375891)) (lf 14020102025498287898684) (lf 9150287705672744402968)) (node (node (lf 127005875298439) (lf 1004413776973873164) (lf 127005875298439) (lf 127005875298439)) (node (lf 68725987057749) (lf 1062963868517138492) (lf 68725987057749) (lf 68725987057749)) (lf 3522833) (lf 783712100156768284))) (node (node (node (lf 13624270987) (lf 1117009263874179112) (lf 13624270987) (lf 13624270987)) (node (lf 33539064487979) (lf 1004417079401119814) (lf 33539064487979) (lf 33539064487979)) (lf 16644907238) (lf 3457393)) (node (node (lf 3691192343) (lf 116561118134336) (lf 3691192343) (lf 3691192343)) (node (lf 761869) (lf 76969840869388) (lf 761869) (lf 761869)) (lf 16980582643) (lf 83572547584016)) (node (node (lf 86441664369572614215221262) (lf 8855446079352376918102) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211661586583) (lf 1062940778772758566) (lf 118211661586583) (lf 118211661586583)) (lf 115457138689183988937637950) (lf 9297942723055982067736)) (node (node (lf 89464347826477860678582280) (lf 12818251796) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 123709890928797) (lf 3162411) (lf 7822239228152575868956)))) (node (node (node (node (lf 1597575) (lf 8265096193911231774748) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 122606687027238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 141302345474257) (lf 3473729)) (node (node (lf 11745222795) (lf 116559910174766) (lf 11745222795) (lf 11745222795)) (node (lf 1564847) (lf 1044949469739343952) (lf 1564847) (lf 1564847)) (lf 1957999) (lf 878301993096364056)) (node (node (lf 87971199107208) (lf 117661569302606) (lf 87971199107208) (lf 87971199107208)) (node (lf 5436465169) (lf 8707800028486463782924) (lf 5436465169) (lf 5436465169)) (lf 16577650871) (lf 102264245534736)) (node (node (lf 6509830173) (lf 105012487716872) (lf 6509830173) (lf 6509830173)) (node (lf 51133398278219) (lf 127550328635440) (lf 51133398278219) (lf 51133398278219)) (lf 8658034753) (lf 116558433779736))) (node (node (node (lf 11208302727) (lf 1135002771930857512) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446929) (lf 122609103093808) (lf 62126769446929) (lf 62126769446929)) (lf 1925315) (lf 3457359)) (node (node (lf 82209907429036952849072136) (lf 7822284278442500816950) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1468229559387799623) (lf 630578718380752904) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 62129722695761) (lf 1080971124630487086)) (node (node (lf 14698111115) (lf 138552827412566) (lf 14698111115) (lf 14698111115)) (node (lf 1728595) (lf 114354578456596) (lf 1728595) (lf 1728595)) (lf 16846315739) (lf 8855401004873196158992)) (node (node (lf 15101075617) (lf 860278797688422412) (lf 15101075617) (lf 15101075617)) (node (lf 1810525) (lf 1044946171204288568) (lf 1810525) (lf 1810525)) (lf 3285391) (lf 8043744270026546003992))) (node (node (node (lf 83572548509830) (lf 1116998268757737512) (lf 83572548509830) (lf 83572548509830)) (node (lf 35737953558569) (lf 111057050353720) (lf 35737953558569) (lf 35737953558569)) (lf 16577781959) (lf 3473761)) (node (node (lf 5570207763) (lf 8855301948771138011194) (lf 5570207763) (lf 5570207763)) (node (lf 981897982089117834) (lf 936823494652919816) (lf 981897982089117834) (lf 981897982089117834)) (lf 9445818464107210014928) (lf 16644595832)) (node (node (lf 121506840682637) (lf 9150548944137946316878) (lf 121506840682637) (lf 121506840682637)) (node (lf 1744981) (lf 91263492030502) (lf 1744981) (lf 1744981)) (lf 17249050861) (lf 837753097467265048)) (node (node (lf 126456052375686) (lf 1004423672578670604) (lf 126456052375686) (lf 126456052375686)) (node (lf 68725987057693) (lf 8707809069770579001418) (lf 68725987057693) (lf 68725987057693)) (lf 3424537) (lf 954848888546983964))) (node (node (node (lf 7453250302387237781643) (lf 1117015860944044072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 104466155389082) (lf 1044943972181205062) (lf 104466155389082) (lf 104466155389082)) (lf 16846266603) (lf 3252619)) (node (node (lf 10268893319) (lf 131954281152576) (lf 10268893319) (lf 10268893319)) (node (lf 100949364644900102929432590) (lf 1044912086343614476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1990869) (lf 702640709391581200)) (node (node (lf 1564833) (lf 9298167939321234718810) (lf 1564833) (lf 1564833)) (node (lf 1108007568553951382) (lf 93462246850602) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105567) (lf 7822239225953552613400)) (node (node (lf 10994736881380117200906) (lf 111057050353684) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1008927827197329564) (lf 3522863) (lf 8855274910680699322396)))) (node (node (node (node (lf 1409359877) (lf 8265123215508996046876) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260750) (lf 990883183862710310) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1013431976714698912) (lf 3178821)) (node (node (lf 13892968591) (lf 131953073193006) (lf 13892968591) (lf 13892968591)) (node (lf 96718788228421268288241696) (lf 1044950575089516626) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16175194347) (lf 963877532842246168)) (node (node (lf 10738671752) (lf 136353267253326) (lf 10738671752) (lf 10738671752)) (node (lf 7583965201) (lf 91263223513108) (lf 7583965201) (lf 7583965201)) (lf 13872528070710259417144) (lf 9298023783451228373008)) (node (node (lf 4362346513) (lf 1004411577682149384) (lf 4362346513) (lf 4362346513)) (node (lf 121510733439179) (lf 1062960569982206000) (lf 121510733439179) (lf 121510733439179)) (lf 17249050865) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 954863182198259752) (lf 11208417415) (lf 11208417415)) (node (lf 11289920815357025861650) (lf 127550328922160) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 860261) (lf 3277139)) (node (node (lf 114908697059465) (lf 9298023804341949300790) (lf 114908697059465) (lf 114908697059465)) (node (lf 12027736550504854511622) (lf 74770817384456) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 111225898279995991999184976) (lf 13087752250)) (node (node (lf 33537051025429) (lf 138553095848026) (lf 33537051025429) (lf 33537051025429)) (node (lf 12470512451469814947858) (lf 129749620293652) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16846119099) (lf 6420169582758764707864)) (node (node (lf 1368103) (lf 105012756152332) (lf 1368103) (lf 1368103)) (node (lf 53332555816989) (lf 1062963868517138488) (lf 53332555816989) (lf 53332555816989)) (lf 3260681) (lf 8265123213309972791320))) (node (node (node (lf 10201727113) (lf 14362001448) (lf 10201727113) (lf 10201727113)) (node (lf 66524279136297) (lf 129749620613176) (lf 66524279136297) (lf 66524279136297)) (lf 1908841) (lf 3195235)) (node (node (lf 115459056910483) (lf 136351925076026) (lf 115459056910483) (lf 115459056910483)) (node (lf 761931) (lf 8560199052099731406856) (lf 761931) (lf 761931)) (lf 1153054011731804368) (lf 1008922877850550356)) (node (node (lf 120956816408716) (lf 9150548947436481200212) (lf 120956816408716) (lf 120956816408716)) (node (lf 5704933397) (lf 990883183661023270) (lf 5704933397) (lf 5704933397)) (lf 1153060609606910172) (lf 1008889885857480728)) (node (node (lf 57727649128487) (lf 1062954524816015372) (lf 57727649128487) (lf 57727649128487)) (node (lf 8389369885) (lf 8707908152260916215888) (lf 8389369885) (lf 8389369885)) (lf 3522845) (lf 1134992876326158364))) (node (node (node (lf 86321394720907) (lf 7084369475098456277038) (lf 86321394720907) (lf 86321394720907)) (node (lf 35738222026781) (lf 936859779543466058) (lf 35738222026781) (lf 35738222026781)) (lf 16846250187) (lf 3219847)) (node (node (lf 14429642899) (lf 8265096213702441074752) (lf 14429642899) (lf 14429642899)) (node (lf 131405666967751) (lf 936825693676175372) (lf 131405666967751) (lf 131405666967751)) (lf 2072789) (lf 819734300642836496)) (node (node (lf 1564827) (lf 12818571324) (lf 1564827) (lf 1564827)) (node (lf 8120885333) (lf 120952453480496) (lf 8120885333) (lf 8120885333)) (lf 2023663) (lf 9297978751853001097240)) (node (node (lf 12550758539) (lf 122609640030228) (lf 12550758539) (lf 12550758539)) (lf 1135030266232471708) (lf 3424567) (lf 8855301932278463594524)))) (node (node (node (node (lf 1105927) (lf 9298239962830412316700) (lf 1105927) (lf 1105927)) (node (lf 26941189333009) (lf 105014769418282) (lf 26941189333009) (lf 26941189333009)) (lf 843877) (lf 3293509)) (node (node (lf 44533509398543) (lf 8855392014166615818286) (lf 44533509398543) (lf 44533509398543)) (node (lf 17181450430) (lf 1044956066809110620) (lf 17181450430) (lf 17181450430)) (lf 16040943823) (lf 13087506460)) (node (node (lf 6107389979) (lf 123159530176596) (lf 6107389979) (lf 6107389979)) (node (lf 132505178595473) (lf 4026925076) (lf 132505178595473) (lf 132505178595473)) (lf 2056315) (lf 119856431841296)) (node (node (lf 10805813393) (lf 945830694914506760) (lf 10805813393) (lf 10805813393)) (node (lf 121510733373595) (lf 1044950569250865200) (lf 121510733373595) (lf 121510733373595)) (lf 17249018081) (lf 8265069170114444247064))) (node (node (node (lf 1122313) (lf 864793387331960872) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 12818251826) (lf 65424767508519) (lf 65424767508519)) (lf 7047274535) (lf 3277145)) (node (node (lf 114909770817673) (lf 136351656640566) (lf 114909770817673) (lf 114909770817673)) (node (lf 1035941177349128326) (lf 74770549178376) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 111225898279994892218925104) (lf 1080971125838446656)) (node (node (lf 51131384569869) (lf 136355548954736) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211795902611) (lf 120952453562388) (lf 118211795902611) (lf 118211795902611)) (lf 14020102025499227553884) (lf 7822122132363240767512)) (node (node (lf 88859811120682653817520134) (lf 891789698409218060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8389369947) (lf 936859778536783932) (lf 8389369947) (lf 8389369947)) (lf 3375377) (lf 9150593950447406153752))) (node (node (node (lf 10403029131) (lf 16643981352) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023577) (lf 114362027737148) (lf 66524816023577) (lf 66524816023577)) (lf 136905372803303) (lf 3342697)) (node (node (lf 10182981044251920580612) (lf 9150593969139103825978) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 761937) (lf 76969840640012) (lf 761937) (lf 761937)) (lf 2023667) (lf 1117010368419266646)) (node (node (lf 778273) (lf 9150593983432754987092) (lf 778273) (lf 778273)) (node (lf 14832804051) (lf 909818389160460326) (lf 14832804051) (lf 14832804051)) (lf 1007711) (lf 7084333434206809341976)) (node (node (lf 31339370061833) (lf 105014769303572) (lf 31339370061833) (lf 31339370061833)) (lf 139103053766869) (lf 3522847) (lf 7822203199355556839452))) (node (node (node (lf 85771571798154) (lf 9297996778346138517550) (lf 85771571798154) (lf 85771571798154)) (node (lf 1423205656064114716) (lf 1004423676739420234) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 1941613) (lf 3506557)) (node (node (lf 1253401) (lf 8265105220901695832128) (lf 1253401) (lf 1253401)) (node (lf 8781650092566125297862) (lf 945832893065166860) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130803) (lf 1008885487810969616)) (node (node (lf 1826967) (lf 630578720997998600) (lf 1826967) (lf 1826967)) (node (lf 8120885273) (lf 114354578456624) (lf 8120885273) (lf 8120885273)) (lf 1958079) (lf 9297996766251510611992)) (node (node (lf 1053944579064422538) (lf 127558314950676) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 778327) (lf 3391803) (lf 119857237147676))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 7896134290838605381660) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15839084684) (lf 105014500933670) (lf 15839084684) (lf 15839084684)) (lf 1827023) (lf 3375425)) (node (node (lf 9731956871) (lf 9150449847353957941294) (lf 9731956871) (lf 9731956871)) (node (lf 1581247) (lf 1062972121162809418) (lf 1581247) (lf 1581247)) (lf 16980484331) (lf 13087408144)) (node (node (lf 3825410057) (lf 9298239982621621616704) (lf 3825410057) (lf 3825410057)) (node (lf 1712209) (lf 8117477196528920117260) (lf 1712209) (lf 1712209)) (lf 16577880247) (lf 7895990169053459496976)) (node (node (lf 2214830105) (lf 105012487651336) (lf 2214830105) (lf 2214830105)) (node (lf 1549291054145634328) (lf 108856349261872) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8658067521) (lf 9150449835259330035736))) (node (node (node (lf 4765048839) (lf 11677319208) (lf 4765048839) (lf 4765048839)) (node (lf 35737416572945) (lf 12818284592) (lf 35737416572945) (lf 35737416572945)) (lf 1990887) (lf 3342663)) (node (node (lf 82208726765350394861289480) (lf 9298276001523035996206) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1728707) (lf 1062977062656868447) (lf 1728707) (lf 1728707)) (lf 8855513644349823500462) (lf 131954482479144)) (node (node (lf 12550627475) (lf 123159664394326) (lf 12550627475) (lf 12550627475)) (node (lf 1080987069898670224) (lf 4026990612) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16980599019) (lf 7896161305839299887120)) (node (node (lf 15100813465) (lf 1062924286098661384) (lf 15100813465) (lf 15100813465)) (node (lf 9224371956933029675162) (lf 129749620326456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162371) (lf 8265096191712208519192))) (node (node (node (lf 9740061028098951421958) (lf 954868679756480552) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 135252682399910) (lf 12818284600) (lf 135252682399910) (lf 135252682399910)) (lf 15638257831) (lf 3318163)) (node (node (lf 936836693155233928) (lf 105565599039546) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 120410416439435) (lf 1062924286098276360) (lf 120410416439435) (lf 120410416439435)) (lf 132507057856721) (lf 14631329882)) (node (node (lf 85837127663780156267462668) (lf 8265096221399022469198) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8929206034056162730178) (lf 990907372917112852) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980599021) (lf 9297861658262689251352)) (node (node (lf 100067236438150) (lf 936825694683004940) (lf 100067236438150) (lf 100067236438150)) (node (lf 53332555767837) (lf 8707773038774536716358) (lf 53332555767837) (lf 53332555767837)) (lf 3178773) (lf 837755296490520604))) (node (node (node (lf 11476885643) (lf 1008923970718318632) (lf 11476885643) (lf 11476885643)) (node (lf 33539064422427) (lf 1004418178912763974) (lf 33539064422427) (lf 33539064422427)) (lf 16644964585) (lf 3482023)) (node (node (lf 5838675991) (lf 117660629778496) (lf 5838675991) (lf 5838675991)) (node (lf 892941) (lf 909804095509233676) (lf 892941) (lf 892941)) (lf 16712098005) (lf 7895891089861657165840)) (node (node (lf 1319067) (lf 9150593984532266614870) (lf 1319067) (lf 1319067)) (node (lf 135804116066455) (lf 1044926379994873894) (lf 135804116066455) (lf 135804116066455)) (lf 2105595) (lf 6863008534118911098904)) (node (node (lf 1400875) (lf 6375800852) (lf 1400875) (lf 1400875)) (lf 139103322218653) (lf 3260715) (lf 102265050841116)))) (node (node (node (node (lf 1204363) (lf 9298113862040845713436) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 105014501015590) (lf 96218744414351) (lf 96218744414351)) (lf 123709890896033) (lf 3506497)) (node (node (lf 13892706443) (lf 117659421818926) (lf 13892706443) (lf 13892706443)) (node (lf 1581121) (lf 1044957723055947856) (lf 1581121) (lf 1581121)) (lf 7584211023) (lf 878307490654584856)) (node (node (lf 10738671766) (lf 119860592590926) (lf 10738671766) (lf 10738671766)) (node (lf 62127843434513) (lf 8707809035685718540300) (lf 62127843434513) (lf 62127843434513)) (lf 2039929) (lf 105562780467216)) (node (node (lf 2214797329) (lf 74773166489608) (lf 2214797329) (lf 2214797329)) (node (lf 104576584825608357357961290) (lf 129749620326448) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8657969249) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 837769590141796392) (lf 13355786375) (lf 13355786375)) (node (lf 11216124826914795094032) (lf 114362027737136) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1990851) (lf 3490127)) (node (node (lf 82209907429036952849055752) (lf 8265006136212335362102) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1468220762757849094) (lf 747672307484491784) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 62129722695729) (lf 878307492667850806)) (node (node (lf 14698373275) (lf 123159932829786) (lf 14698373275) (lf 14698373275)) (node (lf 50033618231379) (lf 115454224302100) (lf 50033618231379) (lf 50033618231379)) (lf 16846315707) (lf 9298122862643030704144)) (node (node (lf 319523) (lf 1004393985764278284) (lf 319523) (lf 319523)) (node (lf 53332555817045) (lf 1062960569982206008) (lf 53332555817045) (lf 53332555817045)) (lf 3178761) (lf 8265105198911463276568))) (node (node (node (lf 83572548509830) (lf 1135012667535654952) (lf 83572548509830) (lf 83572548509830)) (node (lf 35737953558553) (lf 127556167467064) (lf 35737953558553) (lf 35737953558553)) (lf 16577781927) (lf 3490145)) (node (node (lf 5570453523) (lf 116560715481146) (lf 5570453523) (lf 5570453523)) (node (lf 1053955576127045770) (lf 990866690986672136) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1153054011731837160) (lf 16913031292)) (node (node (lf 87971467575436) (lf 9298122896727891165262) (lf 87971467575436) (lf 87971467575436)) (node (lf 6241820755) (lf 891803990382477350) (lf 6241820755) (lf 6241820755)) (lf 17249050845) (lf 864774695634141208)) (node (node (lf 1035927981531652230) (lf 1044940126306500620) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8389369941) (lf 8560280153176907939914) (lf 8389369941) (lf 8389369941)) (lf 3375389) (lf 1008892084880736284))) (node (node (node (lf 1155085) (lf 1135030259721961512) (lf 1155085) (lf 1155085)) (node (lf 137451705688234) (lf 1044957722384859206) (lf 137451705688234) (lf 137451705688234)) (lf 15906726091) (lf 3449251)) (node (node (lf 12282175639) (lf 136352327729216) (lf 12282175639) (lf 12282175639)) (node (lf 114912858300615) (lf 1062926485121531916) (lf 114912858300615) (lf 114912858300615)) (lf 16980582613) (lf 7084252365015470014480)) (node (node (lf 1826977) (lf 9298276029010826690656) (lf 1826977) (lf 1826977)) (node (lf 1108007568553853078) (lf 8560199070791429079082) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105535) (lf 8264961083723387158552)) (node (node (lf 12550791339) (lf 122609103093780) (lf 12550791339) (lf 12550791339)) (lf 9298167940976811344028) (lf 3244337) (lf 105563585773596)))) (node (node (node (node (lf 73733) (lf 9298140883638609985564) (lf 73733) (lf 73733)) (node (lf 1071961176664227982) (lf 1062940778773078054) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1153045214564941984) (lf 3195205)) (node (node (lf 7600842263877932630150) (lf 136351119769646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96718788228421268288176160) (lf 1044957723190165586) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16175194343) (lf 1008913529116033048)) (node (node (lf 1269787) (lf 138552290541646) (lf 1269787) (lf 1269787)) (node (lf 62128917192721) (lf 91263491948564) (lf 62128917192721) (lf 62128917192721)) (lf 16712130793) (lf 113259361976336)) (node (node (lf 6509830161) (lf 909801897895477256) (lf 6509830161) (lf 6509830161)) (node (lf 138003542139091) (lf 990906273405468720) (lf 138003542139091) (lf 138003542139091)) (lf 17249050849) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 1008906378532012072) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 129749620351024) (lf 1499191) (lf 1499191)) (lf 893029) (lf 3342675)) (node (node (lf 88520417976457) (lf 116560447045686) (lf 88520417976457) (lf 88520417976457)) (node (lf 127008023109831) (lf 747672308155727880) (lf 127008023109831) (lf 127008023109831)) (lf 111225344864161882050265136) (lf 954870335869190202)) (node (node (lf 33537050976269) (lf 131956428636256) (lf 33537050976269) (lf 33537050976269)) (node (lf 12470512453668972421138) (lf 108856349261844) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 9298289549712696230074) (lf 6862891440528599253016)) (node (node (lf 30239724216359) (lf 76972189745164) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241869909) (lf 1062970465587003448) (lf 6241869909) (lf 6241869909)) (lf 3293449) (lf 9150566928849641881624))) (node (node (node (lf 1138699) (lf 14630469672) (lf 1138699) (lf 1138699)) (node (lf 66524279136281) (lf 108858027065404) (lf 66524279136281) (lf 66524279136281)) (lf 66528037642281) (lf 3178857)) (node (node (lf 46731190542357) (lf 138550948364346) (lf 46731190542357) (lf 46731190542357)) (node (lf 893003) (lf 8707908112678497615880) (lf 893003) (lf 893003)) (lf 1153054011597586640) (lf 1117009268907638868)) (node (node (lf 120957017759884) (lf 8265123246295321624660) (lf 120957017759884) (lf 120957017759884)) (node (lf 761941) (lf 1044926379994775590) (lf 761941) (lf 761941)) (lf 1056879) (lf 1080947480969150488)) (node (node (lf 31338833174537) (lf 1062926485121916940) (lf 31338833174537) (lf 31338833174537)) (lf 123709890978005) (lf 3408159) (lf 6862972507520915324956))) (node (node (node (lf 9731940491) (lf 7084387489496965791790) (lf 9731940491) (lf 9731940491)) (node (lf 68723839311931) (lf 1004417079669555274) (lf 68723839311931) (lf 68723839311931)) (lf 16846250155) (lf 3375485)) (node (node (lf 12282159239) (lf 8855392024062220468288) (lf 12282159239) (lf 12282159239)) (node (lf 131405532717255) (lf 990868890009927692) (lf 131405532717255) (lf 131405532717255)) (lf 138555110080724) (lf 864770297587630096)) (node (node (lf 1826971) (lf 115461539487826) (lf 1826971) (lf 1826971)) (node (lf 5839167513) (lf 4026990640) (lf 5839167513) (lf 5839167513)) (lf 2023647) (lf 7084387477402337886232)) (node (node (lf 15772115115) (lf 120952655151124) (lf 15772115115) (lf 15772115115)) (lf 1826911) (lf 3506487) (lf 113260167282716)))) (node (node (node (node (lf 1006706695) (lf 9298275991627431346204) (lf 1006706695) (lf 1006706695)) (node (lf 62125695688745) (lf 105014769451050) (lf 62125695688745) (lf 62125695688745)) (lf 942181) (lf 3342661)) (node (node (lf 26939175837705) (lf 8855401021365870575662) (lf 26939175837705) (lf 26939175837705)) (node (lf 140750441922720) (lf 1044957723861254236) (lf 140750441922720) (lf 140750441922720)) (lf 16040943791) (lf 963877533110681628)) (node (node (lf 10537361555) (lf 131955623329876) (lf 10537361555) (lf 10537361555)) (node (lf 132506252353681) (lf 114354578391060) (lf 132506252353681) (lf 132506252353681)) (lf 8389615707) (lf 123154966773776)) (node (node (lf 12953329821) (lf 990866691188293640) (lf 12953329821) (lf 12953329821)) (node (lf 138003407855819) (lf 1062970465587003440) (lf 138003407855819) (lf 138003407855819)) (lf 17249018049) (lf 9150512885654113337368))) (node (node (node (lf 22541666230281) (lf 12482723880) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424767508503) (lf 12818284594) (lf 65424767508503) (lf 65424767508503)) (lf 6912794663) (lf 3342681)) (node (node (lf 720655664502898824) (lf 138550679928886) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1035945575395639430) (lf 74770817613832) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192107241) (lf 1116999922857476160)) (node (node (lf 85835946946058649289785356) (lf 138554572243056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 133605361361107) (lf 127550328635412) (lf 133605361361107) (lf 133605361361107)) (lf 14020102025499227553852) (lf 8043483061248158040088)) (node (node (lf 100617059360903) (lf 1004411577950584844) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241869853) (lf 945866977925742652) (lf 6241869853) (lf 6241869853)) (lf 3408145) (lf 9298167903037351002136))) (node (node (node (lf 11476770955) (lf 16912449576) (lf 11476770955) (lf 11476770955)) (node (lf 66524279021593) (lf 120952655151164) (lf 66524279021593) (lf 66524279021593)) (lf 136355549880550) (lf 3244397)) (node (node (lf 10182981046450943836164) (lf 9298167921729048674362) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 893009) (lf 945832893064839180) (lf 893009) (lf 893009)) (lf 2056435) (lf 1117015865977405536)) (node (node (lf 221199) (lf 9298167936022699835476) (lf 221199) (lf 221199)) (node (lf 14765695186) (lf 936839987327336486) (lf 14765695186) (lf 14765695186)) (lf 974959) (lf 95667712540696)) (node (node (lf 57728186064937) (lf 12818186260) (lf 57728186064937) (lf 57728186064937)) (lf 121510733455517) (lf 3162407) (lf 8855220867485170778140))) (node (node (node (lf 3154255887) (lf 105564793733166) (lf 3154255887) (lf 3154255887)) (node (lf 532543) (lf 1044946177043005514) (lf 532543) (lf 532543)) (lf 8389533805) (lf 3539325)) (node (node (lf 31337759301641) (lf 8855401031261475225664) (lf 31337759301641) (lf 31337759301641)) (node (lf 8191291231262545068174) (lf 7453376395475658784780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712130791) (lf 1080943082922639376)) (node (node (lf 1564815) (lf 74773166194696) (lf 1564815) (lf 1564815)) (node (lf 8120967253) (lf 115454224302128) (lf 8120967253) (lf 8120967253)) (lf 1827007) (lf 105563317338136)) (node (node (lf 1400973) (lf 129749620613140) (lf 1400973) (lf 1400973)) (lf 778319) (lf 3506491) (lf 123155772080156))))))
set_option maxRecDepth 524288 in
private def p20662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x317a332c28d18d919863a587588cab09fc61e465187f6308a322c2a518510a6613f829883db06c40f641eb836207aa205c3f9081509061418240837b06bc0de41bb835e06ea106c285041908d60d982348c2709fc5eb429584fe0a52149c27f05250e4e1fd839285d70ffc175438f87f60e3a140c6130501184630986108c03184c30045ed8c2617b22e2c6130b89059632881648ba719442e9462f8ca218ba302c6510c89170e32885c28b7318142dc45f38c0a17ca321c6670cc918b6333862c8c8319ec33c463d8cf6190a2fec67b0bf918ee34086408c531a0431446318cc218f2301c6610c0517be33685ee8b7719b42dd45dd8cea18ea003c673000d176e33986308acb1a142b245d98d061592211c655084505962ed81648b4f17640b242818bba0592003c5a7000d09ae140826a87230fec1c842ed87fe0bb25a3c35b168d32562018c94990b0a246424bf988062fe241cc401107131262028c4898d30a246344c3b832e30ea60cc593183130ce1528c32983f0a9460f4c1583423052615c2a518550cfe201833e97f70a345fd4be587c22f92109c28d042508661468218860b101c18243a388060e8a166c2a505990b2e15282ca85ff101c17f42fd880e0bf2181c4070605091e145824684970a2c125426f851209ba136c28904d90afe15182be86e310141b8436f880a0dba1b6c40506d90916145824484930a2c12442c185460b0215ec2a305790ae615182b885770a8c15d42cf854a0b3a168c2a505a10d2e153834a86d310141b4436b880a0daa14ec28705390a6e143829a882f100420b43ab88060eaa1d3c403074d0e9620183a48753100c1d4441588021052209c40108251066200841899270a8c6494347854e0d1a601c4051805301e1458c068cdf126c26a45cd8cde173210ac1c7039a112c10a45d78bae0592651c01b0551037e3b980de8bc719bc2f145f58cde17d2650c49b099d327e0f7826c993b00fc55e4c9b8346031a64cc123029d325e0658c7a992b04b45fc4c93807211441604c91812202340094c8f8516140c0778248991b0f8c20b4c8b96422e2c09b8aea98cf322c6338751049e20ca633c25918cd322e3bf88ab04a62112644c28d01122fea643c12d010a060a2eac6130ba93216295826e9907111c2324c8187060dfc1ba87ae98ff125c24a84308ed30a2c07782448e971da463f874f04a21d2a63fc25d04ae20c23b4c25f04aa096c3b44c7d80f60552230c44708c131ee00d80dd0ee7311415447598ee61d6263cc12100f2053a63bc1a7021d31d63cb803f0e4531ce1528479086122ce20081a70b2e105a138c28904e12136016804c9073069c20b47738ee6096412788388ee7213412988b28eb31dcc3ac824d0f0d31c601681cc868f100c202834698df113c225858098db07bc1374233836608ca635c19b021531a62958270982f165460b4349854e0d22633c76b049a1dfa632c4870861318e21d802508b6318602286478cb616de32385b68c43111c0e4429f850e069414f45e98c4217a262fc07f041909ce144827298bb0a24295827298b7067403d80c4842f0a3410b4c59850e067c14d4c57886a116a62ac21318a7128c24f843096230df41bd8938960f2c1c62982d71621314e16a8b0698a310d41544b0796160b8c58340a381462af40508ae28147028c0528aac989f2c6c0818abc989b15c42b3851a9897160c2a04c4981e20db230ec6470c39311e0b381710225311630f85cb8c0a172a621c425084e14da5f1c45117c531062d281ad0541082e2488285044a01fc1054c3f8b320a8261ec587052930ee1fc858f062e102a616c1a90541106e0d58c2c8193169420d40c3819205ac061441b880206b420d4c398116030208ac43109ca122a088c11102d204522d8c5b10c2d306613f8c18986f0a8c0198095058130d65f48248986701841664c318d0217a2617c64b0ba319ec2e845258a4e14942184c2d8112031a615c061059d2f2e5cd82d717212c0e58182d905ae2c32581cbcb05ce2c0a614c475059614b42184c2782be02aa612c52907c21552611c11b07253086248821f09750c0620380950601307e03082d0867f14b419f83a6983b0fe40cc8c190816306e307864f8ca2193a60cc1990531305e24a8580982b10041f2841682af100c14485350b0105560aa816702ad304e0d181129823049c00945b18cea16c2607c0b900a1303624d84d2981702e403e4c098b52185232fc19b021d186630c866d0cbd301e28680fb0491301626284bf0b01300e28680fb06d9172633085c898030594321867b0bad2ffe28b85190b012ff624c84d297f7126c10b4bf98a520e9a5fbc40108352fd61528bf489af00d40e644d189a215ac26b4bf588f201ac1674301894a0c025f9c28d04292fc620384a50609198e01b80128cb3101c18046218d02198a2d4c5a90c41179633985e48c6b03c40c145ad8b5a18d22d5c5ab0cb1188e2d5862284230a3410845df8ce6177a2fcc5df0ce617e25f7c43d08b52fb632685c18cce17025f5c0f501f2004a5f4c0f701e6004a5f3c0ed01d6004a150c28705412f962948125074d2f8e01c81cc8bf717ec3408676852f09fc14b4be187020dfc1b987b297570b9416c8baa97bf0b641738bae97bb2f645edc93706261c825ecc311061624425a3c35106ae2d1a5ebc1990529) (ReplayFast.packedGroup 6 0x28f4003c073046a367c6d2828b051a071c0e4801d0012109421c80071482262c00b81e30362318c08089e2836305ec0b6828b050e0ac2003c289051a07f40bd816d05160a1c0d8801703c6108c17481e3002e06cc144828d050e040412b824f18ae209441e86570462001c0f489dc88470a2c41942e9808a16e432e8c570563042c3a541b1930a0a24143898703be26441488265107901ce2f88a211b4a29ac6cf89a1004a005c0d88aa5040a29844e78a3300b2027c15880430b6616ec039813713f10ac66cf89a103ba293a0d8c2350be228840d88da514d6367c4d0802505160a3423481c7039200242128439148a0b5c53f82cf05a20ba415886230846136c1718a95072a2a6a2f8cdab14fe080416b8aa4846b10d421b8aa5046a08045104235886a36945358d9f1342005c20f8a4f134205ec144816d05160a1c5228a6113f2042c132810101961ddc3b38235049a17c42db8dac9b6310942454d5589ee10ac24545e9844a35542f48666918709344614daf8aa613da6d6c025008936ae144828d084311e403581fc866b12bc22c42b38566108419a4da98b260ec43404da7820601126b0cd6112220c3438f4da585160a342288039039d283e16582cd084a00240e74a0b88de307a503c04f140b002403e4a03820e01124edc43b055926b61ca8c1e930300bc15f484b820a03723f1c4af10951c2e237848a82eb282c0ba8a0f03fe280c5028205051215f42b7828d050e0a44503826510ee20f410e821f03ba1c2c46689810172134a0baca0f141628144ed89ad02f605b40ba828b050e04dc148814f0f921f8c129810f0e71368e21d80250565368621d8c569b3f0a2c1468d9d805a071a6aac4911aa9348e18c8d229b3714842a14d3f8026324469f4d9980e206240a24d978ad62fda6cac1ab063e348a6c9c0070b8e03726c8c0f10219363e2b48575099d36360d2829a8cc7060c06886629b1704bc29a83a69b130214043801282430f942ce8cae823f048408f8d878096004a660ccc105313616285824a89f713ec074824098ab0f340a2454598aa15126c1c59f0541335613c8cd49b032fac1b74d7f87820eec4af4d7d86ba0eaa6bdc37d0706254a588c7931622249a6b5cd6b0f2d35e607d83709aef0ecc3a34d759aea24ac1c2878e9aeb0de41bd879697a306a414d40d3960e0b641738bd081a3034c06881829ae70f241e583b1102d35c619c83689adf0f241e587469adb0e044904d6b86fe1e326b4c3c907960f0c4074d678012014a6b2c1a107ca10526b1c3db083117f62528095060509ae13585fd0c11358618483130e2d34960c4858300e23492613c1890b86174c6134bed97da02aa6afc091037e085a2d3c5a70155357619c836c837b008c0de4d4b894a352a6adc5a5082d35660c683111a01355e28f85429aab089425c4cd588fe33526a9c3c907aa2062316c62d0c99354607d836e98bf161462f4d4f9922085a6a6c2a7054a0e926a5c095042d352609181529a8f04a40c14d458ace15ac1d48d4382e619622eac5d5028917fe2e985fe99ab04642908cd5028935062ea85409a7f07c45f94d3d8672300a69dc1ef194b02546524d398b56185a67bc1a119ed34de29981f704e50136614804c9a6b05cc0634d33889a0afa698c48909a532ee0cc8cba9a5f02140624d2d8c7a192a695c2971a5305142e9860e9a4f02040554d2588fe3422691c5a117ed33ee67f81ef0542059c0b58cfa9a4315cc66b43e78b2e0f9a67cc11919f1347e08f812100253476078836e99f309e467c4d1b835230fa2d3c5c10b4d18ae31e862a9a3315a42b885549a2f14142c04d158586124c1754d13833e34462d182a09a1f11dc0fe4d0d86720e9c2b8836c9a1714a41ec85549a1301fc24885c49a0f046413a81449a0b09ec2c3829699bf0624680827919bd340e03f8221015534061e68585081533fe0f785670ad609cc0b98cd699fb193432185c10c9230c4115807f0922308433381db015933ee66b857304e533e6290826a99ef168420c4635880a18d267ac58719e133ce2d184d499e30a5c677c54319db19043044ceb82be336a291c52305860e4a674cbe90495339e04182ec99cb0c1c2094ce38a6a0eaa670c0770025337e08c83cd031a192c2e8807102893376077824899b70a5c66080aa99b3022466bc1ef17e5175e2e885d699ab150c2eac5d50cfd31b60b58c6c99a703bc1254c5f98be102a613cc270289334622381ca999f06845fb4ccd88a20afa665c11b0782332628f8392998f181433e4557833605420a1c0d7028512f62ba836e896f12f42ab84b6998b062c661c591052d33062e1860e997f02245f943e787ce32ba65ec089194d32ee2c982971837306c2054cb981de043a65bc643097532d61708aea8cd718443354cb38356105a658c1ab17ed32be0d08416995b30a40284cab881632a63278668994f126c5f94ca5894a2fca64fc493041931c62238c70991b11142324c878b5a186a1c8c51f072131b60bc811298bf150c62ac6410c9530f661d8bed015930d60cf82a0985300a40158182984705942ec45c5815612e42e2866a983b00240264c17893213325ebc51f0ca11d6624d82128c0318043294685851630d2341c28d18a91a0613f8c1c8cf70a2464f46798802323233ac403190d19ce00b8c508cdb149c60b4667850a)) (q (ReplayFast.packedGroup 6 0xd2a6ddc3850e9d306e1d483a302520d22309c5931836184a6dcc8ef11d60e143bf4db7804a365e6ac81b293bb0c6c658443f97be2be416b8af2856b10fc15a45df8cae177c4ee40fb81f6092a4eec43f13b935fe0c5827b0ca930de05f8d7f018518f631e86088bab046c2ea8d5682b32ed405c8ad2829306ac6cb4147828e05640a44b63860e2fda568cc93186e084255ccb6315a2075455c4b6383c2074c5b14db587ae06b26d9c929126e0dec3ca4dad86f624a26d5c039039536963ca893d070a24da6b5ccb71ad5368625283209aff06ac1904d7b8ad615d428d4d79805a00ac1254d6d863603222fac2db05d513ee30585f509f5358e0d38bf69ab705e405f4d598c8e010a6a8c02f13a9351e09182709a4b0bd41904d158112084225ac64d0c8612d22d7c16702e602fa0ddc017004606ec2d780429a1306740a74d0785e230aa682c02f057916c601186150c3e185c2ef85b90b5616c2158c4350561340e1128d0899b7065466d4d01885e1a1219ac433066917a624885e898ab063462a4cf7862a3492508c441142126e664089b8932b065c4ca4ca3886a328a4fcc43d13f133c61da8d7e996f0e146b645238106345208ec11d0a4532a60ca8d02837b076c0de4c5d8342358a622c18b1a0930ee0c68d009817165c33c46138b26184a5f6c599053d2f962018be497c3059c0b980c495530d6c1544a9f872a0b4254bc50d1aa12a3e22084430b012a060f78ccc8c5b0f6c67b405f80be016c5f942ed881618b417645458b1e11fc2a28d5894df003c05d814d00f9296609283a69487068420a4a298852117a509c037057505460b8816902a128462358430941b112415e4a098afa15d420280f906de2806019818293fb24ec49183810f3127be203808b03051a5634a84308dc3062c0ca81910dc1274e1fc83fd12cd26e65f087bd17c20ddc4b3447988f201ac1f082d09357127421849a58ae619624cac22500fe0c5c5f68c3a8d03164c34041ad835a356a3f1c069073a0b4233ac1a30cea361c3dfc4031a8d1ee62cf829e8f6f062c68347a599e220322bfc001055115de0f78c5c830310d42bb834d03021edc22a879f0afe040c63d457788aa1e942bb879e8f4b11543cf81810f6e05f40b7810d02061e322bfc0cb0f7d15de1a683530f7106061a78a11005a05f42b6816f0aee1e94150824914b228a40e3857f030215b422a81df052208541008a7319421f8a4c1c05f181508d606682348f7f101420387be8f7335e43dc47b388aa1e7c21e843b080a101c3d980cb0f7f290c6498a088f6705f40b7810f087610f43d281050aee11542b6851b0a2610043de84050f660dcc20e8c7a8f7310142038a131926299a3dbc405080e265464989828f4b10142038a4b192628322d7c5df0b5d189e2dc86268f3f1e7c2018407186627bc10282d714011e7e4d5879f1aee1e923dac35d1af11e961738a00845f082411747a1864229da0ddc43d0046076c0dd479f85b227ba1a3c02d00a505de0bb834713a51e762018407186505de0bb84010806101c4fe8103134a30cc54082d3071a2a3a39fc3851af51cf648c837b12390e3605c832282ef26e454082d702ed0d3e202840717dd05de1a789b9150205dc654817d02de04341c6835d05aa2a7a1c6c405080e1cf454b434f869e35e454b434f955226e454084030e7e2a7c1c6834f12351cfe20084031b411cf61b08bef14dd0d1e4dc82d9150105de201817708021cfc29c83eb19521e746bb8a8109e61004201873d05860d1a39ec401080e1cf239fc73f0f3b2aa44dc82d715011cfe20184071aee2a0439f87b905861e8239fc55302ed1cf63ce83790f3d14fe676853e868f1ed41bc87b682ef2a7c200840302ee0d1c39f873d0f6a0f343dc473d876a0f043df43478802100c27a84eb068e2a5c1a787a50f4e0ed439e417782de05dc0a944bb8976102a06ccc4501b117761c385dd0c2d32a66548407080a2432654c9b91502101420182c3124926e62018407186635dc4e982e7155126ce4d98298897732a425d49b3996e18324d7cced0a8126ae4e989ab003610d41ad82a90c2e16ac6d289af136626e26d2c513137136862a983ea9af313841a349b383be26ca2d8c4590b62010a6bbc403080e34ae23782ca97df00bc15d49af886a10142038da1137e324c5f789ae99d70f5418a80710312160c13d822d19d634aa678c80f0766202a666c535025e09ca552c27b04f21dda54dc41d05512a562c3851f19e129ae01c8ccc8e7f1cfc6bb87409483166c28d49f9886a278e28981d908b50cd60f0833493bb009c0dd49d5888a0af22e3c5db0b8d268629483a2932311bc167498b884a072a4c2c47905a1212e1f5812507e9209609283aa837b10f40de46718876116a32ec47f123d17c62868d788bdf002416745e183ea04ac136422f837608bc2f785e08b770b5c4ea45b3831634aa2d8c2250375136e30886708873163414c442380c20e5416642e9885613da158c10118f507a6148800703a20a3414381e8846b0d4c4254231801e01f20f4c209104906ce21d845882eb13841a4400782ea0a2c1468621000d06c62d882a880e7005c15485b100850076145828d0c41001e0ba80071b3e2634144828d0516072421281c7001207f4003801d00e628744f28a4704ca040c3bc40739b3e05ec0b6810a803b) (q (ReplayFast.packedGroup 6 0x11446d54d0788e2341a331c2a30cc537ee278810d0aea359c27a8053005e36046fc4dd383461abc087492b9ba637ec49c8373125528262ba8cdc917b282445e825504b622aa45ec8bd049a23ba714c2f51419389e25f8de096172e141738ae296072c0c16f8b0a9c4b389416f82e715e938965da82e115f138861528e110841386e17282dd15e9385605c84d092bb002c029495592aa25726fdcdd306fe38a26e9c91d12420de448c45e38bc6182a6b5c47105952c2e17082d31615349642d831110b1330e0178a0c9957389c6558895043623b2655c21f045221fa640c02d0d7922760b883a68fcb0efc1e589568fbb1f940db87dc83fb04ac1394149843608a444e410d8ae60524086849509361d3c2d78dc9002207f23decb83157a2d2c0ed8e1e8e9f130406144a784b61ef2086c1490e9e06ac086857502921d3c0d588b11902129c27a856b19660f6470d8dbd09e237e264ac251106904366ad810c990306ac18d8c389163022405f444b88960722457c8af04a61e0a451c8b104a61e12353c6a7043608a445147578b1e32ac25c474f829215f43ab874e9413211442e8251106527be422885d04ba1d423abc1a3018616bc6ad89ee8e9f13c40a480c31ab6349464046a38d4621223a4c7570e9e088c3a4466b8cd61a3225ac58f096a102a480cabd1706076c5a548859ab6304a431ccc30cd719ac70a482b992a26420ddc209037520a641488470446218a35ec44b039506ee0ed81ba8d5b001463d41498292110622084f108c9052610285730ad6052424a84d1063e02cc05d8d0700f6155471284f507da13d42788cb71bf637b46e441499056346c2758149093e128c71084310d4a08a435d4149840a20ac0a480bb0d5a346c03b856b0ae6155427884f509d615d43508e1906420f646de86bc90570524415832109ea38640888d6a905715cc2b5820509e213ac2aa807702920c6c1ec8de51056384471086c70d821a9436682c308ae2e4a415c575040a052405d86ad0ae615ac27a855507b213ac6de8077063613c46e986bd9b8e37e20a4c4f109ea376c0a48c13196d1ab62b9856b0546112417a84f51c2215542538a088d53087c3ae46a79202087c44246a390d6088c41546a18d421a8c35e821f0d511a8e114821b0d591a8635386a104461a8a714c375124d389e41388450446216a712c2a31b91388e49383770f25385e13a8e168977163c25d449d90ba21641bc885485ff127460f82fe9c431b2c62943098612244a70fc85d10b20e143a84e1d87c610626b5c6910d920e043614a09857228346b58e1b0732282270dca0d1ad6002c1a54b4f804a008c5a74dc1886e31ea46fcdc11279064e46f81929c3313ac4d54e17823216ca6fdc57d0c6a0e6435f4def89ea0fb2468c11b023223420c9c1931bdd37e66fc8dfb12420ddc4954d6b8aea11246e68df097b313d465b46b397b224da12bc2570d6532de6b58cb70f251a362c8829884af1a3412e82569b8337043ca4e158b2212e26ecc6cd070a1b22640c4bd117125564aa837b0f511cfe39f8c811bb21e9a060c16902f2030246fc1930322062c3a047eb91be09dc13d87ea91bf237c13a881a998f0ef46634e1383de3212708c4eb18a5180661d860119f10d0609483408d671acc34c4e0f85b22ea2036c17102f201b45f34b0788e20bc416540d3960e0b940694e0d87b632ba663c58704ee04746638d9a9c172bd404f8acc82870f4c0a145fb8bf633e25d3c169082d2e8e5d382d7174538261f185548ddf06440c386ee9c0f11ac2454dc989d631fa6e3cbe70225227e2b98575056b371c1384027804e0ad2441ce071b911c463878e090e411c1e44187110e0d220e4418225044223fa441c883045a227a388c71104461cb2704c2230e0932de07e8d6b196e0e0c48e4e07845a089443f4dc9912a088447646bf8ae615d46e445d584f61752346c25704a21a32359c6bf049e1aca43cc27510f138162a98d549c0707d40364e018b220a52482c58d0529232e1518e008fe71fcc465827912091f9e13b87e686830d041d54e01854a374c17fc08b05fd0d061d4834107e90cd621d83349bff23b449e825d0f29064e0cc818d03261ce26fec36f117137ee1c1837d123137e63c6878f06ea1e5a4f7c9ef064137de54b88b89beb067403d80be9be732cc1904df188920ae26adc1691ab500ee04380f7007535d648387f504f22332588cd81117335d458840e781ce039445c4d819b9636026edc1691bb537be3c181870fe537b636686c906f21b126f5c58d0b2224f26f4c8e711de0dd447241fd840e09c40fe4de786f2239a6e9c4291ba5379623882ce9bc7017402d81828df70c4c18486fa806700cc15e4dd986f21e8a69ac1671a69371e0b88248996f32dc49c4da19b8e23aa357c1691bb117ee2fd8d9a8d1f126c6d042578d1e095c3574de18882118a253c4270856129a6efc16906d93776124824701ee072a6edc179018d37660bc80c49baf0cec1b64dd582e22fe26e9c42d094d37461eb8416935712844d54b4986a22d226e7c33b1b9b0db41b480f90579372e15382a306d136f61b78dbd06d121ce437838510e518ae08e862b0a4537261d5817106e1371e18488e285db0c241764dc5870a221a6d1c0d7028d189e0128da30c4e010a6e1c167074d37061c1891e9b7f06744f74dbd81ea) (ReplayFast.packedGroup 6 0x22c17c8e5d069208c458144cd87fa0fe436d8e1887470fec1fc83fd05f6258c162830702ae143c1b885530a521b6c2758e1908620fec1fc83fd12c60fdc183897b1d5e2a3c22684cd0606259404583150e550dc61fd83f907fa258c29486db069a0fdc1b882c5074620441e88a5f10ce362c46d827511fa2fb44dc486794be0fec1fc83fd12c614a41d089f704e2035c46d87af04ea2fb447e43a38a5204945f284e1086226ac0a9816b02da391c1814371983613841d1412f825e14d4138415786e20ff417d83f902ae204443387af13a613c44b489e904f60a7c47e49e985f60dc44e983f907fa055c40884f112d20f4c1a683f514bd055e1b883f905f60ff44e986db09e213a461a89ab11fa055c1ad89e898bb0d5454c486785f60dc44e983fd07f2317440886db0aba05742ac84f109d230d44b489ab11fa055c6a0867f0c22195412c88669a830f3c2a0415787fa0fe436d83fb12c6055c72d4c5d87fa0fe436d83fb12c615740b0815d0ab213c427489691356350413c88db02af33340fb84fd02ad0dc617d8371060e31742ae816102ba15641fe8bf70192104c0d383d911ce1fec3c7892d1d0709ec6a04b63888a26021b8c92505f70bec1fd83f9125e3a0c0b58b6285f73a0c0bf83f705f639741838371073e0bf41528e9c8a2b0a6426dc4db0a293a7e74f871e873f15c41b182f886e305fc0bc83f7060e16041b882a3056e14b21b8c371073e0bf217dce8302f215d417d836e9d530b747544eaf87ee0b744bd858107363aa616f8aa092f70b7c4bd4d4187a635040a14ea587ee3a5672e84f68943128415b83029d070fec1fc83071d4a3a0c2ba8ea909c20db40b48bf7125d3a0e75283f7060e19641818ea7056e3a0c23e83fb060e350c6588bfd1d293a0e1528e8306b627fa756c2a51d053a9e72e84e11d5d3a96753830706060adc32c82c5054a0fdc75684311d4a3abe26e817b06d93ab615284e108613aae1a8835715320e545504ea7860e3a9c2708ea98aea372c4d54e8185be3a02753c5751bbe0db417b89a48d131a247518ea50aea26ac1a1836c9d4b14b42c086590a0a3a6a2a1c55d02c2156413d8d990ba619f42a1847d17fa247a751c427056e3a7232ec65d124504a609480129d430d0c2828dcc9d3f0c5449b4e9d93560bf418182c502f2399421849a582e205e44d283aa9d370b1421842f982e60be41d54ddf86d60da40bc8575060533be07085011bbd0a566778294924b0fec1fe89249cb3165c72c4e999d2a0ffc1fd81610ab2243c47489350ffa1c7424c827b00e219642d9806b044232944484e9787f6246c49983830f213a5674a89309d270ffc1fd8e93121e022c74ac3150e393a4e1fd89309a870fec1fc892e99c705e41b843a387460e942b98d428d7f04bc67145318d7e0bf2296c52d0a6210c2748c47f15413a3e04583029d1b0ff4745c3f9124d3a26221850508613a1e030807c92930ffc1fe83f9129a2524742c59d08253a0e23784309d030b4c5424e7f8b2e104a73ec02f00a5290e1ed8a42990f321c15449db87fe0ff44ed4e7b8c620e1a73cc3fb07fa03341994e778b42104a73ac501189139ce01282ae8b33166414e4e718096304a737c59d107139b62c7840a8c2706643094e6b805a014227cc28b0a061602120c4f90aea09040da8216930b1214218406b80d62612733c0391ccd39a622e84308833168424c841902d60c0a733c45105793996284836e99f3109423245ff823233e42ff8d989cc71f2c01f873a9cc32fd404682ce89c714142c084e306e127564c88bf5011b02345f9403393aa1114019803917f5397e22381cc9cbb137c26e8580981b166c6064e5b92d209dc46d4c9f8106327a27ec4ff09fa10c261ac59f186939560ca8e549cb30f8c2094e57832a00fc1138e55998202b2729c22d0d19394618c84991c9f168426a4e4d8b3e30b2163c2c70609392e01b82be809314041b74047809200040234e49884a10ac1a5800b0579391e226858091072a3c22f471191061c426f8ca6b042e12946f84e458b3a105a721c013192200b410b4e41998202aa085c0ef021538fe2ba824a9c7b109c22f4e3b884e00ca71cc051005200bc1814e31805e01425cecb9d06aa2c8a710c16b02e601ec0a74e1188ea0b2a6fdc5730ace133a6cbc5730ace134a68dc45d0a4934260d380e18b3a2fda06dc0e10006036a5b3c44508c510ce01284af086607846cb47d182d62fea3e2c7c50fa2088c3e447c784ee1f1a504c84b1a120fd209cc139027a2c72465c83f0f9609d4422476f84b209343b7481d8f92213c13c883c8fe709dc40e47eb8fd61fca353c58f0b0a241a351c6a70d4515f60e881df16cd04360868e31040e37ec0d1810f02e231a47108a0909e2346c45e843e821b15ac2b98e3109ea15542208dfb021a15f40588e1500f601dc05c8cb107da38444658e3597ce19d2708cdfb09e215ac08680b91c6a32c42ba8d1d1bda384271ac10d054638646614e319bf6068c2b58e310aa6105a718c10d1c6237ec0258e2909e215d471a4e378346047c0a74e359a3a13d44954e3395da0b645c94e319bf608146e94e2f83a2077c5b54aa9802a2aa267bc22519ed07f60fa81fc9c3b165c70e46ef831e1bba6ebc5051bad19e60d3867899cf124c6734e2d8a0e3372715c52f1a8d03ee28680fa9b57)))) (q (q (ReplayFast.packedGroup 6 0x1eb603282f305991ea61cd8e108f370734310803117e51cbe270839506951cb62818cd28e5706240388d028e53093c111866a8e4f046413c81448e2b1c54380822d109d1c56114822b0e291c1e2028d168de7109c232415b863a2fd2057cb6d16e209945bb40a98152056c05746e782e209c2344c58702360f042d9439387620b0c1c946378a0e092a1c9c40b1a5a0e4a135c275198a046413545f38be61ea42cfc59f053917ce2878c41196d16962d1829c8ac3168c61644a3811234545f981830946135a2aec5030a35150e2a18af505a62bca2a1c2e11c1d150603582068a7f10b42454531884a117a28aca971b5603ea273c28d0b42126c2c044d98a060922266cd1f029d12ce63f84ce835f06bc01181011b2512b61ad8b48827304e456c813b15c90fde1fb8a7d0f3a27346bb82e715450fde1fb82d913990fde10282d715450e36200840707190e9e1888e6c8747168c267439f9b56025473342fb824a06841ed815285f314041b442f789ce10c2128c28d094616020b0cc7f09a9055e7108c5a825b111415c40cf819e0ffc1fd890f060e0be452180cf0aba0ffc0b0815d0ab20ff40ab8427025a0e8c0d387f7060e0be41f080c9019e15741ff816102ba156412883391216245c4718e830f15094618382f907c20324067855d07fe05840ae855907fa23cc4a7879b04f63a0c4a183d7082625242d0825d073e252a0abc30705f2290c1f080c9019e15741ff816102ba15641fe82f709be13841d388f3100e09441eb815684a3253c4a183d31d0609ec3cd8d09129a38b417d825111810e9e0678ea085ef0c1c1fe855902ba05841ff855d019e0be41d182a7025a059c1f0852d08620e9c1eb82f71d510f862cb83d908250e9e18383fd0ab205740b083ff0aba033c17c83a3025a069c0b680c907ee13dc2ce8413072a0e9c740846b0b0214044a188f3129e3a0c3cd43a785f216740d081ab02da033c1ff83f707fa201c3798501062a160424a8808874704b40d081a702ce03241b883a307ae13dc677894311e6253c3cd8e83100d0e8e1d3856708250dc61ec8bf8825b2fdc20a80e10a9e0e8a094c12d02510be61fc83ff019e244217bc52d1d5a0ea208ac5a90559033e067856907c2372c183837105ee04542b583f91d460be421882c50cb2022c74f42f9860e033c2b483e11b960bdc75181150ad6159c20883391d360be2208c59b0b2a13da1f0c3fd06e23a2a1d1c3d709ed0e7e1cf853f12090dc617b80cf0b2e1684183837107ae3514162848b1d510dc606785970b3a0f8217bc0cf07f60bdc1b88d43074624921f0c11509ed0e8e2d283370f220974474437187f60fe449780cf0b420fec1b88930873f15840ae8559095a12c428a4371819e165c1fd8307126a16842b58e9308fe19643858a54866f03c463b42f79a86033c1fd859d1265045608a82f712490bee2a08ced12090bde06782f70b3a04542708569189213b474b42f787f20bec08ac4e1019e159c2b483fd07f204541d38a5902e213b417b836d12a620441e8835115250bde06783070ace138408a8157874e059c20a411589da033c2a785670aba05742ac83fd07f204540ab83f505ee25a44a9859b0b46259c47e8e2b1cb6350433f8611120a097412887af1c5a231217cc2fd05f2196217bc3fd07f225944b4895309c210ac425848b08fe3aac1d54157822a033c2a783ad085615ac0b0855907fa0c1c2d085a507b6122c0ab85fd05fa0c0c045870705ee0cdc47f88130e5a09ec03885b2866f0ff418a847f1d561c9a17bc72f062a25aa0abc0cf0822045427084270ade15ac2b383f7060e0be432c839d1c96060a08ac0cf0a9e0eb427084270ad6159c2b4855d02ba0c1c0ab82f90cb2312408a859d0b4216941ed870b08be0bdc48f87f91246239416f827b154e12cc67a42f785be3aaa08ac54f085e10ac21383f9196e166c08a891d126e0e8c49d415799c60c0a067c307019e055c19b84e109ba0bdc6a189a506d90bde19b84e102ae0fdc1838ea705ee377a19bc30702ae0cdc1cf83f706e10e7e15382a5054614c21b8c9ab1d463a742968431058a19640bf839f0b010cde0678d4285f70fec49742338a5a10c416283a882af3a34067cce502ae033c1eb8924819f0ff4067891902af055c04c8ce5075a0fec1838bf70192333c0b5823307ae396474c4233860e333c064815719ca0eb406783fb0ff2246c47283d912460c542a1415799ca0fec183815707ae32c438e4157819e0fec1fb830717ee32c40b4816b02da1a2439440cf82ae0c1c17d8371019e0fec1fe838317ee104c0d383d90f59033e1a681570a1e13dc26e84e109be13641fd83f707fa0f842c0800712ee25c406783370c6e17cc119823912e50f861b8815705f60ff4183849917ee32c40d383830f620c54373437182ae143c17d834d07f60ff41fc896306e20f84266881109ee137c2708a58899b0ff41fc8969069a0fdc1e98979099a126474a44cd87fa0fe44b489651aaa3a421f0c2fb06e2055c287834d07c236bc1fa83f907fa0fdc7158d55093239744ba82871cb623f21f0c34d06e2055c28784f707ea0fec1fc83fd05f6258c27084df104a0dc44b481570a1e0d344bd8ea5093225941d1c47f1d550dc61fd83f907fa0bec4b181570a1e0d341fb83070a520dc41f085530746133432c82fd02fe) (q (ReplayFast.packedGroup 6 0xa9c151836b02e20eac12b8169071e10240a784f507e10e3e12b838f0cfe10b443d86590d0f0e0434c46598cb21a4a33fc37306f21b5a216c6d306fe1b721c7c25711021b141b986c284af25a4364838f12c60f8c27986cf18821aec1c783d707ca0eb415182a5054e161c21685f11b960dac12b857102e209c421f847d0d7219fc35f442d885e10b421486950d3e1a2c36e438f87ae0f8c4b8838f0d56069c21686db0916253c3438d110db21aec13d86d092d31b0c1a8835b054a0a9c5a182d915bd258e43d86c49143161c72a46b98a7a148428f86b88db71b6c15182a712e60b64587836116011b6e17382d70db51a1e6ca8686895b1adc34e86c107ce253c25686ce8db301c436d82c30d8d1aae355837707ae0d346ca894f0d8e1adc3608687058601c436d46ab8db21b342ce8377069a0f8c1eb853f0d8e1b3c36586b708fe25cc16186c1114227743558cf70d0d0dde1bb86908db70a8c15282a715fe0d8458246d986fa1a4236ac6590da91a661bf86988d7f1a6c35bc9750d851a6e440896910f61a42345c27b031616341d6838504ba1b6c6bf83d70c1e182436c85d30c0a190408d814517ae0b6c6ab438f871e0f9c34e438f871e1b3a33bc3750d850e3e4ba842f09ee25c44ba8377075a0a94153838f0d160fcc3dc86bf0d7609dc34d438f92e20a9415387f303422094363851f12ee36544a786b7065e1a444b18b05071e1ee431d82e70d7619dc2c3853c8d6f1a4c3dc86bb04ee326435b49778d8612b629f82a70d9611fc256497385460a94153897286ef0ddc361497587ca1a724b9cbcd06c22f1a4b8c97105b225ca395c3150e5525ce15182a715f60d8457e497185460a941538bbb06c22efa4b5c2c317ad1ac615182a70be21ac24b4c3830d9919fe33f86111afd259e281824692cb048c13642a18542095a4b1c6c106460b0c3f986c68dcf043465f4245848e09142b886e692a73024154494f85460a9424c831905f924461ec8910929b0a9415386b50d7e1b1a4a5c2a706bd067e0cf8c3e8bf709e42fd4911854a0a9c4d048a780e21c9a3f9c3db0fe5228625282a3054a0254182489b8a062902448c17102d2054a440c5011b9521ee15182a710d303c41b547f3824a353232cc38506f6196436b85010da519661bd8dcb0da5180604a8bf08b47109c22e84b28adf0c4423f87568aa32f8c6a544b184be096c3c4408389621802033c06701050b06116884880cf0d3c01782a31c62014c0448df101e20b040338e668583352c506821680cf32942528be300ce0b041b6454b8aa2152c2c04067851a068c0c180d100ce390a28ec37f126d11ae10f8704810700bc04180508763211411088268727323426a4083805e020c029431f863a1342160c44d0a1a2602095c12b1c05020e6c68cab01060a7c1608844853f168c14f42c1805e0b0418e82bd089a109c5f7831f016a0c1c2358083034624441a782ab054623ac471887f19ce18a432483b1072612ca1d8c56f0b2a18d44788d1f18761fba1c9c4890726001c0e88868872703c40d185810c6a19d462187f318210b060d1891109a20b04045820501890b06235891109aa168467980831b5621146d0888081072444041894b08d60c7c7274083929a00bc4a5846b0cb2244426a831d057a11345f780f1099e02d418381a305820d3c15181990b26020c10d83b104b621a431a86750b02045c28e888b07262242434c00703aa293a1d8c593033211f444d8489114e0f24205864b0c820ec4144887b04ee366a1d8c0f1034618d433a8581022e228428e8392810700bc235891109aa0c7415e844d17de133c155894f01e2214c4138851010612246ae83b1079221a24a7c3c3104e020c428480b87620f2c1e1880a8cb319644a5c28f1955196648881a30cb2134418e8bef129303c4087465983460b044888659099203140458bef05463624357856906da0cf44a4894b129b224c10d885892970dfc42e821b112d2526429821b1119196670a80b10ade15a40d1834f005e0a8c4a4865917de03c46f1801301a231224a4c0b10ade0a8c0308e35141524461608c8c91c30b9c16c8a82858300bc160805287430f340c68c5e85830b043dc8caa858300bc1d0831d1aa20b0452047f38c6a16040958c4287430e84249ce4d19550e8601782a30b3611ac26a84d3088a35444c0808b074111ae24c8cc2874319642378053034639d40628a0b135a0d0c1d0823281c306ac07042ed88d611b42c040838106124c17647318e62089c48345fb8b0a0f342fd47ed9aea1fcc3f6827b11c11fce13a87f2893f352c6f2891083f707ec24f8cbe928705ac2b58bf2924b0b5c5d4491197ea084a412c59d199d03d619e80f5104923fe270834a80c7018c032847a89cb139421848fd82d6043a47bcd4b17e91f4e3e787d3070a1cca160c44d0a020b02440c88103be236a440cb6b03a22eca0a4c1491102087c47b434186820fc2409c42b10252186186886091e7022c04282ce91b707545af478189c23ab22f9c5f30f0123162b4857509a923062a9848a90cf1674280851a9097022410b46598116126418e8658904b14041b643b5831a0ed420547738ee6036a409c1f30d05204621e89e29013008c0eb8a028e5f0d74397480785a21ec44c5439b88ea0e6c16847f785de399a3d8c06b194a0b323d7ce7b0c49) (ReplayFast.packedGroup 6 0x5de0b782e105be35dc3ce89d882df15b41fb8177125a0d843da89f502fa1004202816f06b60d3c279810f11710d3e200891d13c6100a0c0c489099d05de1c68177086a06041a789dd0f3e006c203434f869e0faa203c2a90c2e16ac4fc8a4a871b0fac2038d5114ca101c1f58d51071a26fc2008321098e0b9c539438d871a0faa4eec56d07ee0d444ee492d880210144938405080224b44f188b8925b278c202892d09e624624f8c02d19a127a613d861293c705f40b7810e8f57109c231477b8be61eac13b877a93bb1ed453349999c4624b61b983810f1d1cfe473837b0efd100e1bd878c87d724b42b683f702fa1004202816f0806044c1f5873e925b05bc0be810f0802101427988b89187041463d47a192761e843cc477380361dca3f3c37912591ece3f388048f430dec49645b784b6230a2bdc00900a115b62bd82d50ad915ee6bb89dc8adb15b4200840705ba1e822b6c9e90af615b426a82d5080e100c4f182cb145a27a40bb87b3095210041728435138a0c8c04c80b91332005c0f084590cb616dc0218023004a06024f4c2d5080e100c4f182cb05c62a1c16e84c714ed278e4f18425085625324f1c9dd05c60b5454349dd8806101c61982e305ca27624e9c3c90d0127362ca8d30938f046c1fd808118021b2a3f3c7e70fdd1cde552873704ee1ce24dcc3c90c2526ce2748430935f1654244888109a50ace2b08660819b0d8408180cd070e18e42d485db056526ae1e48cba934b00f408848a783120f54453495586720daa39fc73f137225524d0c0371401266e0388c2693170f241d3498594160b4423a8554829f066c623814e92f7024c00941f783ee10c21eec0790da1065e19c8d5d07ba375206ec317032e30f2000c001000a03724bcc3c70a5a04c24bbc3d7082e05a46ae456f879215ba28cc4470a322ffc72e8477086125d6223846289cb00546d344498892391a006c00d09c9168e00685a292e700346a74813801a204a17bc00d05ed08ce00682328a5b00342964971801a3a22259c00d096504a60068128899b00342664161801a05824b6c00d1c8525ae0068d1e92d3003468d44fd801a13f24b1c00d19d1253e0068e68929b00344c2494b801a371a488c00d1c6d01b6006806c910300346e4487b801a26aa33ac00d0ce91fce0068a108fcb00346c3411f801a047a3dbc00d1a7d1b7e0068d888d0b003434246dd801a314a36dc00d19c11b660068c7e8d07003434146d7801a3192292c00d0a491b560068be88da700345f346d1801a2faa009c00d002510c60068430811b2fd43d88d6b01191b3e2808a408d9b15cc26a4699832a1a62365c3bd12d51a2613d86888d93101475346a58a0a1a92363c0ed1ce11b160ca8e5289cf1004273441986321062353c5930d4d1b0e06789f08d83033c4cd46bf819e2a3235dc0cf15151ae606789c68d6f033c54846b5819e29d2358c0cf15111aae0068c9085ff0bfc7474143830e050a352c4271b9d15161e485448d43141c680469f87a21f9234ecca515a11a6e01f80a68d33088414c46978b2e342a34ac5a11ac5155e09283df0aad1a4e07880488d23020472a468b879a32ea2fbc0810bed1a1e12d8457085119e612c8e568cef0f2c65d4109831e00fc084465986a20d6c59745f78b1a3952043c00d0346021c0258d8719c234ba043c00d0186326c0438ce08be323dc68a45d5894a379229fc93b07aa1ffa06cc01b01b112b627f845281b3036415442938b0e26bc14943c7801a14bc2998e6887770eec1e983c712d904e609c8c8a885f0c6468443ab87560e9429483f4885b2b9c1738b94885316444d943eb89e20faa1e1c3c30d010e3e44f8cd88717088464f43778a06092a197cbab15ed0a9e62c8bd100f90a9608684d2854709740c88e528543043426740118b2e19e2006c2a7001a004443d82a105460d7c32c42a38542004443d88810d0d0a8600682a7002221ec151836b02d2372c2b484170d2e220436f838306be1b52008c2a1001a00441528e6f0d910a96362832f001a252a150c6c5001a0a9c1b9837905420d7c36b42a185421b1212bc2290d01004600682a706be004400682a7168e1b4a008c01109e60dda008c69106fa1b32006c00d002237b4362825705430dcc27986c284af1b24008c257054a36544a7800d0d8a004403e81330fe61b1c35b82a10d810a9600686c5054a0cbc1f1853f069a004412b842900fa0e3c03783ad0d961b3c35b847f12e60e2c16186bb1ada1b02214c2a5085e0f941f384f6871f0a9400686c50d8e0f5c197c6770d990a9600686c504ae00442ce82a507c60f5c1f2807d13ba1b04363853f065e1b2a1c5c18b0b221752197c2c312e611fc36742a5801a1b14152869d06ee095c3dc86bb031601bc1d686cb0b220cbc363894d12223354367432f871613c41f942a5801a1b1409987f30d8e1b0c25682a1854a0a9c19782c306b62d0a006c00d02661afc1c7424196f60b5c5c240e385a62dea006c38f04ae372c2b4801100fa30b435d82a3054e0dac0b4887b0be22204150817901c615d4358806f17ee365405c869b001a335c12085f70ba60eb435b87b70d69003615182a70be2003421481cf110228a43508b83157a2d2c0ed86a4871f21ec4408dd90d21095e216825708120e3c6f6467f82e2043a1c7c4f3071d10b66e58571054a))) (q (ReplayFast.packedGroup 6 0x15843f54835800e075c0e889868fd7252c633476d8fca0f1c2b08ddb1826319a1e3c59b0eda1ed409580c500f615843f281ff078e210a23dc007144a074c4c643c789860c1c310845d063e1fac41a87c7078e09cc666806908f51fae45a887908f614cc29687eb07e235cc0ad4879916a30cc666887892031cdc3cc48b596ee2b240e98b5a908704ac2cd876d0fc120d61838bc710b2184c42247e58b361db409580c501721f862698495063d1db6159812a82b72b3c5c081d316c103160ad8561110a319c062434183e632f20adc3410ac222f4062c0c502b6081a3a9c8350ea50d06062820702560c7c23b81f902b6166c3da8bf50ac2034c63387e512220d0218fc45d1365031609584c7018a131425f848516da0c7a366ca3905ce26c22d7c259049a1db218fc6af1ba62d220adce2502b610fa159c45d036f12144d94157843606da095c15702560acc6fd81ff04dd0ace102812b856604ac2d78dfb04e2055a159c12b0b5e055c100826c83eb1f2c42f827b108904ae0ab812b09a2363c10381f511aa02f45b587e0825712141008ccd05660c7405e80b509821324695812b103a2dac45a42b38d9a2f8413941578566055c03b88430ac20c7c26880bb1202252c330490182ae0c7c26880bb060e363c159807700f6210c2b0890117c626e64a58b108e9f2e945bb81e115910c7e10281568567055c1028e14845f008c21e822e82af158442188bd02ae0c7c1038bf5087d055e2428201197a055c3a780c315a2356c18384c917d60aca480c7bd0f8e26e23decab912010ace421856118260acc70f87bd17c62ffa3dec7bd17661f5c3f58bfd10fb0f24478457d8afa2d340ec8b8c82af158442188bd0402210c65e81570ac2304418380bd183221f470f4c199b3a2ecc43cc7eb0f660f2c43c47c981e21f2468e4c11918a1abc3f08bbb8346043a3f0c053005e2eea3ebc7e10fad2ece5ad8b7703aa2e9246dcbb311b62df2602cb7d05c22b8a0abc48502ae244426084c91ace22d6029802f005622e458887c98af2138a3e3c7c90f8d21f64a4849c9087207446a4789916a1e223a3c2590e8e1df241dc83b0eb520762428a0c8fc3086c13d827510f91f5e10d87d704ee1f823e4c81d04f609d442147c78faa1f1c3e442958b0e0a52600c95f07aa20324bcc97915492a2654488ee97ff138c45c4bfd881236e430987b304f62fe613a88d697e3320c64442a189120a8243cc8790f6623c413c88c68e8f09d43a34beb9c4237d243cc28f0c261a043d9821b10f12cbe59780fa8e0f1c1c0c145a38b36168a225c49b089501a603482cc97d316c40e54ad98ae22b625f3c0d106952f9624a849713652f5e0da81c9071b001c1c64b95972a1dfc12d8796978f217c1e48bc6916b213c12988b4906f1d54424824f106d20d6423824f10692f362c68e16979713e427b4bc787aa1f3a271c4e31cca10c2284c50908a52efe70d8bb105c22bda40bc49b19010ebe1d788169777359c5884ba980c20e7416645b38b1a16ca5cac25f04b223ba5b6c4f9129d2dae369810e969322e457a84648f070b3c58144a7894e1e0a1b9c85510a60dcc42c4b4390b21d441bd8854965f399c54b4ae7917237dc73380fa937322f4422885f137221623a3c7370e8d23566c78a408a7f35cc29f42a58b2a0a9244bc2e105a62b9a315c8d5112e24cc3158914961f04140838ab0960b29d41244b0194ea337247ec17911f92bfe53a824a95fb320c6c24afb80c20c1257ac4451cc92b962bc817b06dd2b6623d8970823f15c456c40b1816202dc08f807514e52b7e3a888590702214a56cc47b14e90a862ca82a095a305b40bf80be8d9b159c3664aa78b62071a552c0bb016605f2551ca7503052a4601881cc94b3002452c4a8f851a060c10b8a75089e0732546c49b051a166c27e81829077093c41d487390e61d6a545c38d03992a261bf88e4950f331c38e4a8388da14bc21847078e0e14242184a7d81a20d2253bc449057929d62858507086129ce369817c8e7f11d40c143678e7e23aa01bc03706cd299e00b84351b6d29962ca8881099d25ae0e6896b0daa05f252cc00b12d9054e0b9816b02a529560a6814b02f9292e18988ea8c6b066c31a40478206011a516c54d09f128a639183850dc928462cd8d7b09a9283627e8a408cbf1b4c32f40c582da05fc0624a039c9a15842334a018ad215d426949f98e36088447349f58da20daa4f1c5011b992776114821f1111276623387b90e212716382870f04361be24dfc44308c925e6005800908ba25e20f2c72d08ca110c66941b7849a06dc0f241318a5204c24d0c3cd07661ff2496c12700250d9e1b38d3291872f2c441c2df05a62e523dac31d17f9178e14580ef02f907960f285e318311e7e7478e388f3b25c46c0466d86ae0e1a331c2ef192516c601a803102f916060f0843d0b61137627b858109ba137c26184cb0305160671e84f682df05bc4d0404d82de013228cc16f0a3111260b7844885db05bc176454b82de152a251c16f094509460b7825089c705bc271456d82de220a27cc16f1cb9101e0b78cac880b05bc27c440382de2a3a200c16f0cc503460b780d087ef05bc61443eb82de19b21c6c16f18dd0d860b78bfe869f05bc602418382de16020bec16f030505de1ad88c282df05bc16f82e105a605dc54382051389) (q (ReplayFast.packedGroup 6 0xd0621b8341055126665bd8b5d03a62b2a4b9c685001e1eda430c49b12e520ee56681d316bd1e265698b6503a62e122f8c9990be11cfe15c8e4913c51bee37d88610df90d8e19c83630e7d1dd63c48775107526fe4298751070621724dac00d08cd092e733824a806f00dc182498d81e22a5c73281cc92bb11cc4d94955801a3582488c00d064523ee68e849c91b30c0c464c09319a1028e0518e0b16f91fa62018430849703ec15c8a13089a092a10cc4a504311e7e37c831310b1086604a82188f372c3c6274761888e1e6a3a4cd6f19751a7e53a82468a2b37743104041802e010225ec435086e2ee223bc01700362aca239c47308ee0d82227c5b119a10f166018be306d20dac22784d6876714540e38dab039203e473243af87760f141d7434791de115c47640bd817a1fa447d827911910bfe42f884504ee20fa070c8f111d60ecc47440bd8fd209ec13a88d8816f1a7c406405380aa003405b8053050e0a3465540b780a60a2c1438c671449014e17f80bd00aa02e407082ff068e02f402a8053005e00ac02480b71b06015400684bc868f0bfc02a80bd00a600ac05c8347040a39341bb8c6701890bfe17f8bd100a90bfe17f8761017a014c02a800d017202dc3a4476180aa0034029802f1ace32ac52c857516211d266558bf70ad629621fbc46f0fc50bfe02a80bd016e014c1fb802b005e02e443682ff17ee10542b5879f1752038a17fc86d196e22e44aa82ff00d208142db411f8aea047a354cc5900f9037e00d80de84371d24354876104361e1243cc52d0305212624b84528abb16742ae46a984521aa2197cbab065e0b54579473f88e20b2a10ac2151a291cf639e82e305ca2bba39ecb9f05ce2baa216c84908591b7e1ad8b1a88e311c439f45f18e7a1e32271c405151512f65a18367045236ca249c4bd09c502f63b180550be202f44ae83470dbe244424945f18be21d8c02a80bd17a232aa2f8c3471ace01545e888790be234543308201087d20a61e58804821b215442e837d0ea102f602a810d017a26346c189b500a60d1c0158829161526e62ad8cf4936b015408680bd131a360c3b18053068e00ac1bb89b509e21c2a4dacc670e5126366b3805500a600bc4c68b0b10da310461685691621263602a810d1ace1d8c5e8898d08de264418d8bd9091526364368728821b359c02a87630c32197c4c8846f1cfa0434747498795ca1c1a4bcc28b15451dd612c824d0ee9212616b82d915dd1f7e2a885fc8f8b1f7c42482290f8920ee41d8788908707cc42149258a061a12488c4e9112d240e2128462915b2fd465f482986ee319a389c22b0e2505260a48828905b247c429822911c91f7e3ef87f4901f213c111882c8ea736c423145af8ea616bc45682530be51fc613d88c68fbb1f743f881d917391fc6589835516a51f7658d835516fd1c4e11487128f9b1f743e647e98fd2203c13b87f091f321ec18148978dba085a086c10d091521e64ae86d5068e38fc4b6486d972a27ba432cd5f0f6d1f7e3e2821b0fbd21263e2821f0fb1211e1e687c081c7038c5be42159b3e00b46ce80890429210e0e08430906b29d44b147eb85da122a34ecdab08a21a723f2c5870d211ed64a68d8e8e532dec16c8ae28bff0644394452f87aa17fa23dc83508f50e36297826e835f06d41c64015802a06ba251c28d09451ca624887288edb003461b45ff84f217fa3b1c00d00a91d1e4a686d908a51abe6b48c008cbf225c5c882d915d116de2db82df124916de5d782d3176915860cd8c790cbd0a96152874684ab16dc456825511f1137e32f807c863b271410e822710fd04ae2bd807c81ef089c4e2400d9b2a003418e80f701e61b6c006831d025603dc64780531ab50c7609584d9001904ae18e800d051604ac0778763001a04ac26f84851601137e095800d14023372095c00d0256145445c412b82560c72240c2e3172d0f1e24083c6863b00342b08d5b063a1214582431d89be0c742b0c5610d5e1214580800c8d5f158426fc00d09be363c66e456189be00346b38053068e1b546bc8d851b1e141c4a644df801a137c6ad8afd08c90c76061831d15ce003226fc00d09be2fc44f881e489bf137c006831d0ac1137e3b684850d5e003426f89f115fd137e3b684c5097e12140068d5f191202240e08a8f09be10c23b6c6af001a28041244763954a02e462346198c322bbc16f8ae88c330b841738b9a818b03145be42a585ba0a922b0cd511bed129e12d82590ec51206253825904be240a1e3c84910da09743aa43418c321202152cbb505c62ec2062c2df170900362b0800d018a22f2150c865192a211a006c00d00ee0a9415081a312950a8615080c5001a01dc232844508862c42152c00d01720a92062c4f10189003615080c5091216543da800d19f20a9426189bf078e060c29482cb087d0a9606284890549003615080c50912165422e8969001a130c1a08183078f294c17389b48683145c150400d939a125400642a185420312095c1ff197903160958341018a01dc1e380bb01721194222844313710f1e0628077078e068c5b543c7825603141e38a01068201dc232844516211d1e5db82df17610f1e10280c48683031403d812b0b3611741e3828d197a126c64483410406134c72f84d712f22a3239bc2590e6e1d1a1e3c0c50eda02ec1e387e500ee) (ReplayFast.packedGroup 6 0x24b2457c2211041207e6a9881f079625ba3b7c76f115d08be0e9822e91ef15d456c422f895e08ba3d2c189138d15f60308984877315f45d943af8f4a0ebc1dc48f5853a250c14d4507884e141c6ee46dd8dba2fca1edc56907b515e62bc86ae894f129c44348b5950609ca454c569174d21e6385806c90e3062418a80710b89017e02f8bf302a601f2432c7ff0ff60dec39d4731834e364238ac7150e6221c2425c5971ac520ee03d84cc90573634029473f8e7e0c0a355c1f10d5520760178e289037247c22b8920902b0224652876c857737c404880950575204e1008ca4901b05ac20b456d8a8e15342b6480b91ee1082355c6ab04211fc65ed831506221c7a3f5c6831b551f864fa8df88faf06ac45847b3881a1faa359cd4b10960c921dbc3b70f661c84114870e86131acc18883088fab01e400946bd8a8e153427586bc876f1be4422822d10b502de40583b7016d1ece115822711d91a0e6528e670d0638ec10847898f1232d45cb478985ca0b7457447778d562fca29bc0651321098e3d985370fe2098c13c87b28ecf23b449f827b10011d163e183cd0e89176624885d88e7f023c4bd46f79be60c92376c82b1a551af60d786d68d4b0f6c1b6429384ee0a4a34cc7870f8609ec3a245ef8e4a0c5449f457987a20f3c3ea453797f223c2295c17911f102de40580b6892b15a424a450991ea203413d895e86df06d45f1800706de15a424944e788ae12da250c45718410ede1db83d110290e9609283a48773206c1dc8814892b15c42ba870688b301c405443dd95ba0b6459c43db8ae215d42bc87068763112421842a185b20b9c5e9426f99ba15c413741b988ea30aa098c1c9035e14ac0da80070392071c55381af0012002c098414f8372053a12ac255054101260888048873f2ddc564809f15e10056065801487270b141f6410b834e042a1b1c01b002e2ad2159ca7519a506e603c80cd8da631aa024c2b3009212145068049090a06e40668c410d3e198215cc2b9057610942f7433d95c60b945c041b9819a06e4159800d00921ef437c833b09820c6424285a1141a04344df86a5067a253420b832f0a1211340b4816d06c60db219ec851182a0f5c3e58d2b10ae01c41618af28567012415980cd188221b402484c70373003419d8c05014606e437c433b840a012218ec6d909a50bde210820685970b2c12c825311510b2e3bb824d0ecd09465de82d71789091e02d8afa837306e4170883a83732ab40e98ae082b71bdc376827b0e0104b639d87ff070a200a07dc0fb05ca0b9c5db40fb95f20b8c57b40cd8092033407bc2b31039033607b80fb0092131c26284bf117232dc67c846507262d244b88179040a35c425082cb0a850126088815b0092363c5208dfb019a04b42d08c4109ce06bc6ee866082b704440248d8f148237ec066800d025a168462084e7099e0af41d986bd1bf22c2c60a8a04825b01246c78a41019a22e465b83b3078a126c19d833d025a0dbc01a87b6825b0e7c17b8be2819b01246c78a41019a0a7c66988bd019a31b45fd80491b1e334c14f80fd0f7a003425482bd104e20cc55e8b4b170606e425e80170046318422c40cd8092363c520812d188203341238660819b01246c78dfb025a139c6208a410f7a168402489bf182a0332096c0491b1e290409680f781ee22e2096c0491b1e290407dc7bd1c3d03de07d85a50cc10336006885d108a1be441387cb00e2163434c860f0b8632a4183830d182e2142024c15b08ba1254088804902b603dc4b38c4118cd01260ad80f70b4201240da83dd000e130c28c84f90ec2033417b817909b103360ad804907ba130c22e8517036a001c28c8ddd0ec101260ad804910260c7a024c25101ee07f418c8c4102b610240068049025a0af45c28b0b05ae2dec61985370dbe0e5406642bd863a0ec2024c319098611742d0800d13c613844a780490e7e0af4296841702da0d82024c501009236f40bd8878857b0af439f8009072a0f6c03e843e8a6f0b8c5c0425189e6056a0fec0f702b616843f040cd957a2de45bf8b1b169e03320adc15b01ee31040fe8c4718da069c2f188bc83fb03dc620886d02b703dc3eb86f319f2130c2d0846502b607f40888df883fb11142218af51b7a0da44c38169072e105a0adc11101ee1f5c2618cf90de61194641844303fa168460a8319001a21940ad41fd8b421d64128821703de05ac20b8c0b07ae14da0adc1fd021a056c3c441fd98820f5c1f182cb17be07f442b87cb108a217c1d8868890cb03dc2d08c150fae11942218c8319f20c64620897715ea0b2c0b48c0b03fa07d45d141fd83fa1e223ebc0f70b422fdc0b68d970806119207bc11101ed17c624d886485ef210c65340f781ee168c17b8495836a0f7400384c312ba145c3b089731bb90bde17b80f70b3e259c63343dd8b463034500851485ef0f7407b82f7098606d4003851909e61d8460385f085ef168c2cd8c0d09a60ecc2f8849505ed0ec61d886f887bb03dc1ee84f315bd0f763c480f708f60c7c2cd851708e207f616b899881ef169407b86611172320c07d40f78b4a1bcc70f88b91b7211946418b490db211140bc86d103fa2fec2d2800d06460c1403080f7161507f645c86d10b4a36e470f8d97135e07f40bc8bfb1c4a0f7403088b50fae230a4b9c49b1abe25ca0adc2e302b5))))) (q (q (q (ReplayFast.packedGroup 6 0x29fc09982c684fb09f456a42c784fa00ac56a404185be2f2405c8ad5168a0264081804084db012c4ec41b3886a06ca0bfc1910ce102c60bf80b0806f15d401b408f811e0b1a093c12704d9071e0e684270dba071a230c28f0e6d0fa6572849280830d6c21b86ad00810f6e18a830d12250af615e800d19550eae26a803309a50e860d38dd085d7020408d82c30282173c314863b05d6156c3284187830e06240c586e2872f012c32343178f261b9418b8794869f0d3c2c5858d11d50d3e49c859311dd08763908895043a216a1a5c29b0e210d0e4d6839508561eb41a58a6f01a10cfe1778d0484670cfc11942fd8da236b2176c1e30a26041c631419f85de1ea40cf42bb94b2116a027c0530096013c15e427f80a6012c13f882b057909fe415804f80a6012c735800b10c20eda01ac03507aa0f243ff4035905224ea015c04f140e00a40158a54806306d40038a05006200d452a422182f2092454841f988c214c434f41cb925a02440b04185890615b20b8c2bb0bf90586690866481cf31346bd84e2813b03dc04e40c98066283204ec5a117ee05b40b48ccf0d2a003404e8489090a1a941ed849301920fcc6eb894d08a21c5a064c343072e0bb204ec3e907ae0eb42d0803309aa125c04e8bf702ce080445a409d806616841f48e5917ee05a40c28ccf0d2a0324006866f057a11f426a8161092e12646b5809d0c6e072c502865e813b098c10a80e701d607e4468817104420eac04e837d0c5505c6038827f0b6605c204ec0cf013a175c6cc4065892a0da2019c3a1098a12fc019844509f22532019c205074212141a78033098e149426384bf06060bf4032839b0f11149632f87a90f1100ce263857d090a12fc29283a1098a2db400682bd190600ca2bec57d074212141a78571098e032468881690b3e37f22bec1110a4b003402a829f097e00342bd800b12da0af223cc7230e360de438f43e992561a546fc434f898a0d3c20184fd08c90e8600684c7098a05b45fb817f051a0a1c25f83a10606358415e8a2e87430e8400381b516c601221d0c4c502f612fc57a86c9129904ee1ac813b01b50c8e2338c83009100b6016845a857f07c43508842842f23f410b427d82060d6c3b9419f8e0e0afa0b9c52104f20e820a9c5e70c0609f2053c0a707d2054a053c0a700a2299463e83e70656029c4488d1909e2067c12486610549054e27883e7196d029e102855302a90146278805108cd025e2a7854909f21fa2049c195014d014600683e700a20c8c4d74051801a025c0b9816b02fe0254049844f00a2012204bc499012e13c42448595184a119467c8445060a11e460f8206812f12642448595184a15540aa85250afa11140a98304809b00340a6814b00f22fa4024804d012e29ca3b5c00d19061c5e02a80488d8f25a46fd409b82be026c0a2403782f200da241c5950a8e120c25f8a2d0fd119d62a18e3080670edc6a5803317f605e433a8465088631b46fe4675801a16840648bf70fa20af220ac415082e1684192432192220c82338c22904b20a62317c319182d17d6335860f0b8618bc2fa80aa8c8f014c06145bb850e0a2c330454b88d207b22a1c04b00a5141647085bb13811336004845b80a6012c028444981a21cba1f6c3d7067225dc20b85711b85002e0058050812f00a404b43ab93f2223a1b9c83f0f961be4297885e8507068c40242218ebe1b94110877e84ff1fbc47488e30f4a23c210ac28304fe22aa0fcc7170e1a1c3c54387248283062403881408087010c3238670836306ac70e41a387aa0ef43fe40c78e7609ec3bf408b8356022c18d80c682e3200c47789330d1225020abc8ed100224c4344893e81d7200c3fd837d0e75039e073878f01d21daa05ac04b196d02c623888f2810f356422d404b816a012a036c4671206389c3a984fd0a95012e036844901621124025806d03461332036c06d0346021c075810e816f247444688b702ae2392036c06d016b05ec5dd406d889202d40d1800d00da2dac4818467017237845b3846309fa13c41b085e118860b1c05b83211cde1ecc3d4842c816f1124006806d0f5602d44ba8897140632aa036c06d03462522036c1f908922fbc17780b50346260405c81b1084e29f418d8a6b00ce043c0b8806d0756080405b83ed12e62d545c081d906e507e622480b503f203c468e88690a0a19d20fcc449017206c45e881a316d6003c0878cb9042a36740ba85431af613a4256843103f201b423782068a87003412a88bd0cb108560f8821488931b1c0d1811301d61b6c44242bf88920afa29bce250a6e150a40dc8db1c5e2e640ec8b5084ab119c40d825502922e0a43cc7cb1006115c400481b9036214a33ac1b1034619d45f3483b8072004a0d8c1a3036221e4025883a90f3068c0d8888500ea252a0d8c879034601dc5b540418082005c0d84879834632e40d1800d021e13d44c2820110f126166c681a3021e1b4c27984f50bc2081c0f888bd001a32ac1318b7692f707a4527497395da0b9c5d0486f90b221bc49c4971873a01a24b7c00d060e30e4184411f823e3372437c457126d21ae36d8d5a8e03216c23f885e8dff21ac23f886e87631bfc23f870085db0bb41d84777994e2a44109473980161dda370c6e10e71257e1ad8b1e839f06bc0e7494f82ce043a4a1c1951982029a496c26d0bc2) (q (ReplayFast.packedGroup 6 0xd02219c0071b7d061600381848057001c015404d800e013204bc007012d0196003806481cf001c0734411800e1122203c0070f65100e003895c8803001c23943eb800e11c21eec00717950eee0038aa48773001c53b43af800e28b21d0c0070c690dd600385b086c7001c4b54361800e13720b7c00702dd0d2e0038518868f001c27c4337800e101a194c00708050c26003840081a3001c06842f7800e0faa146c00706c1060e003818282fb001c0be428b9aba0ce444e4289875e33c41dd8959079a255a0c6c3cd031a30ec6178726850f0654116848f010217d4362427f84fe01dc492804b17a2319a13fcbd1009621b20e8c9dd101d011e0e88047156107460ee81d1155d09961a3884484ab2554184423989d610c2117c00f0d5508761008ca084130f344f442038a0235720ecc1ff197d06062ca8180836f16841d0414d8f361e32014c0291a960534029804b036e002c4308208836f00a40a681b700a6012c0058860836f053402980291a96012c1928029029a014c6b1856b042d00a60a680531b1a080c01483b904c6053406fc56100a500a60db814d00a61da46c680df09ea13c40a68053009638c4005845b04aa00a40ec8175066e082419588f884130534029804b06522f7440d41d983b21f72101c203029a06dc029804b0ae215cc29984311c62114a101c14d00a61784369894f04e106de0a680530ed2363406f81d909c213a427687dd04a9037e0a6805301be08146c78cd303b203f446a8203036e2c6c5b884bd192d06de0a68053053e22f206fc14d00a60a7c0ec876904060ee406f8675117a23545f284ad036d037e5c18ae316362dc421a81370196037a101c1d9040613843ee4203869a0534029804b1c6210442598489129a1d1c27f84f683f70874115846a83b309fc0a6c14d03b2077c3de41d983b2053455d81d10f7907660a681dd0f7905360a687bd03c6075c5ab414d956e2b140ec87bc80db001c03640d5800e00cc036404388560c7c37940258f56225c388401d893217f446c401380262ad4415804f1639004e0128043007a2c7400e8b4105ce2b741718b3d05ae2ce416f8b3b1a0e0184153800700c201f40a5814d03fe07ec0188013100e0e5406a8711154e363c34240d597e605e406a401d963a00f4021802516820b8c16b82df05ce2cf459c8b3b15ba018468381ff00fa01440a6814b054e07ec00e87610f621a8449283df09ed07ee24f80490e21010e02181fb136a2cfa0fdc007013200945a08543156a0d8c0fd8add00ee07fc58e8b19086608bc16b82df166e2c5c59c8b3b1076198c1778c33016602ec36887be83f700941738b408087143c0128b41086e02645938203167e150c55a836303c6010c0438b37162e11446d58be3136607ec49242039c9a012c006897503ab240c34f8c66837712bc0f0885a830f0af41008e6b0eb1017e2a1832a804b009455a818700be2cf417282d505ba2b7459c8b3b0172282c74382fb0655017e2a9805e833f2c1c17883d90641061e244805f804a2ad458e8187167a0b9416a82dd15ba2ce459d820300c2282c68380b900be01f417d832b1a260af20c3c205000e061c59f8025156a2c7456e83dd05c211bc3858b3b0952003426084c9040239ac58c8b1703aa08240dd8b37005e067a0ddc5df0365061e0038025156a150c102867500da389c2bd800b07ba131c39f8990804b00f41b18b1d0402081458c8add07ba027c17082e516762cf40c381e9167e10d40dd8b170fee2cdc012862700860dd403941e9800e131c03641cb8baa32fa0c3cb1d03ba2c9a0bdc2850bb105b60f781ca8293061c37786e0800f05245128a23000e10d44ef80cb02ed052614682870579001e144828d069605245198007139e0b6453f842112f62882003c14914660d2c0038289051a0a1c0ff8a21148a082413288770522293a0a4c34b000e05ec144816d05160a1c0a481e903fe28645118265144a08e4417810f059507a60a486cd13620b9416c82e1146228ac517846f098e23020a4c289051a05240f482f70a0907a60a4843d02da0a3424a41498696001c144828d050e07fc0a48493041207a451e8265104621dc113870282930a241468287001a012c2a1807b08f61f1c27a84f10f8a086c0a485bb01ae27921a5c00705160a34513834b03fe287c51f8209148e074411c882086972984513816d051a10f44dd82e705c2298c52e84c706951256019834a8927286c50e800705160a3414381d1047220c445786f4887b150c56840878046005c21a843d010d113e0068716803b00742274483888e1452234c6d90936141c22543418806146a050caef01422e6a052c09f014a2c32163c3c50d390a864728853044e1c6213ec18b087108665c782d7171107b673186f08087009402141eb89220832076c1eb040225d410281ed057a289407641ed84320844192853683d7150c1008975040a345456882bd01db01b419e404783ae2c4a020c2d708fa01041508b0880830104023810f01da116c08840478222012c0cd812a808301041638437168a006c1ad82a90c3e16e430a85e504fa07fc03e8b6f17822e4c02b846903d607b4104827916d20d044268225043e011c56a427d886e2d1400d835b055218542f2843703fe01f45b78b9300ae11a40f5820916d2213413e42c780820b8c5e78b45086e) (ReplayFast.packedGroup 6 0xffc1fe83f906b60e745288105070e0454224400380a2000c27080270d6e033e01980cf0fe604f2067cdb1019d04f60c285470519009e00184e1004e00cc3f980cf084a110c6d883590a8e060a067c7f308be11b4218402780a20ff41fc80cf134e00b450b80270c4a18c44ff835b08a20e1a067c05113fe0d6c249400380a2000c0678a9880a3000c032813d00a21ac416b8a7905c600ac5494051827a13840ae82d70d6a01441ae846a80a301942a18e8700a2018415584f70a2e20946c08e8c82bb138409e854308fa0aac032815d02c608c47438983140e0d2447b8d1c82c7150c0b1800b02e9058e2a1806502c6016c02e83a11839058e1558d810f3a014428082e882bb04f40168003069a0d7421b82e302c6285400d8953004d04f60ae813d086e0b8c1a6800308f60aa430a85a907ea26741ae899e82c727cc1ae89f682bb1b0421b83f50b52185455486c2827b11f400182d705c610dc0b183f50b5218540ae8003027a058e032899d133e001c4cb415d955227ca09ec3f50b52185455489f700ca001c23840cf840a0192001c3ff07f60ff41a880cf06660cc4001815c819f0ffc1fe86330b5a188c30d82ad055e10742bf406580ca05bc0f480cf00320ffc1fd83fd06a204f4199833102bb001420f8953055d04f60b781e900ca0d44067801907fe0ff431985ad0c46186c54d82ac80cb05bc178813d02ba019420782f902c627ca0b7c2f1027a0574032840f081a0bbc4b887a902dd0be61ca87ad082107a64f5816386b60194178815d081a033c1fd8163123630540f4416380ca057409e83fd07ae0f641ca816312310ae606a8a7082bb033c0ae82e513ed05760aa813d00ca0bc41ff815d05f211bc1ac8357153a0e7453482ef057234ac1f6890a86af0b94067415d827a0bc40ae82f886ab32944ea415586b60d5c4fb413d86be033c16c80cf027a0b9c542413d80ca04f40aa83d707fe242c032815507b20bc409e89ed07ae103c1fe83191aaa101c52680370a02041408787a282ab0bc403280cf07fe0fec1fe815505b20b9c542855306aa25444a283691aaa14042034355819e0bc403283e503d1055606782d9027b0d6c4f6406587f60fe449782f1064205541fe83f9027a0194493413d819e0b644f6813714b5019609e82f1072a01920aac15507f21ffa09ec15507f21ffc09e80cf05ca297a09ec0cf026e04f44fb415582aa0fec1fc892f06c20d5417883df1d1a0da42a98a0906550da62a984c9093200cc36783dc86c3350c1ef80cf07f20b641738a8513fe0e5462e891c86bf033c16c82e514f50a2e1f6856905150b161b488a906d5019617782c500c90d662a684c909150d5619082f0867f25c43d4840f081a05be0b783b885f3033c17382e515410bc636180cf08a60bc43588441019e0be416c86b485f311bc54f800f0e5d0bc6067801906aa39e42d6861b05ce1adc220855305b21ad4385803318a21afa0aec4c702b90a2e2b3828a85ab132c146822d865211920f4c3ff07f60f5c3fe890f063601c438e416380ca0be4174415d88de1c2c46085470a9a0ca43c08ead0dda0bc41d74115883a045431c40cf9352033c30d863102c6272c1fe83f902b9033e0b189cb07fa0fe4067863102bb19b408289b6819f05744e1862502c6272c00d80cf069a0ffc1fe8c5106be274427082a905c610744eb82ad1d5a11144de41638036033c1a6835d139239e42d6861b18a2274406a89d7086e0aa20aec01b019e0d3416b89d705aa272c06a835d13a2272421a8c871cf1033e0f489cb06b2033c2b183ff02ba058c2ac83f9067e150c33a891d12161c6420c81ad05c6247c472822d0b890cfe0f489cb06b20ff41fc897d0206247448c87310f1907a61ad86b903d225f419f89bd06e2275c2a98361073a27421b0c4c71c0e0d821cec43d19450dc616b89c30d720ffc1fd83f91216246c48e8395073a103c69183710cb90cfe35c881d07fe0fe424a89d705ae270c19f82ef089a251c3d4840d0305125635c83fd07f2154c1b08919123a103443383dc86c3131c1b0848b08db11b414641e98d720ff41fc8103070e18c430d8aa90ce610dc4e881e913ad124e1fe83f902061ebc1fa448f933e0b8c4d3447188e227fa23dc017003625fa224c3ff07fa0fe41c386390c6216a430d844888e719d44f5402b817200ac2b08e8688e30b5c4f6446b85c61aea229c2e70d6d009e1ff83fd004d114607e8052889315fc15744418d720b9435d443d9812276a1fac3ff07fa39ca1d5ccf90de613dc220809686871e6412c88f084df012c0298bea8423012c00688a30096003412c824d0ee107de0208bd483330654720417f8b42133a0a2ce2d03ee09ba094c4990b420eaa05ec88d017a04a4373804b00a60512094c04b09e232da05ec0890096014c6fa88530686003405e81990252247c3c6859302fe183c327898b124504a6147800d12b6142411483f50d5e2e2a05ec28f0252012c0298089035637d405e8a8119fe10f2094c04b00a602246fa814502521fe20a2c1ff0fad04a6025808900a606ac3eb807700de2fcc108856b089232cc1d681450daa06fc094817c828b062c147804b001a16bc2518117028a17443048e010caa2582224c08917e615ac0258053035637d421ec3f3082d06660cc81910f4d0d0e5e888e4800f001c1a14341800e))) (q (ReplayFast.packedGroup 6 0xa1a0edc5890941021e0ed8086842f13fc1a041e5861a0792109c00f0d0907961df82ea8137062404d41d79372218a0a2c50b0289074e0bd88568383048c33d41978a02065a0c3c32b01a9027604e8e7682cb0bbc19f832080d310d40344155884a070434f41398596059441e409f83a6150c0c384f30a8601540e987ab001605542788de112ea2d9c396869306921d4c3dc81d7105a150c02a81850af6027c1038561066e343c0d3853507de0a2409c87cd16a9075e2a18055030a05542bd809f168e081c2b083371a1e069c29a83ee83a700cc18f8401040d068e27f845d1091061e2ce832a82fb140c44f8245056a33642418c4c807700ec1bb417796ee144c5c64101805a00a206ac95f01aa04045cc40d581aa2c7c5be8b73019608140bb84371735035630c80d50f1102360468a0e82032c7c21a8b7d16e6032c63d82b101fa0402034c8111a723142031c64500d20b346b5806302f905ee1eb828a8203014c56040f181e23432079c4991c7103b607683bf050503b60d1893481c71684317403b807602de079886a804b00942cd803309d20c72012c0ed01c634240258de11c722f7415d803d0f7200940f2845509e6257c05b885281db04440714025809637841368025057631b2071c463088a378448180e30b3e03b43888d4b045e084c10081ff0f0503b61cb8e8f04fe081461585b681c7118c2228de1120603b41cb8e8f04fe30ac07140ed920613f40768101040a167c062820518ce258c03088828203014c23184450f5630143cd83170f2a1b94620830f18ce1e2c295837681db014c5be8ac116a2075c3a88101163d027e10b88fd02f631c2039c49b05760c8c015c02b08ba01cc2818403194e08843ac40738056117424d84030eed00ae2cd80f71941008e13d868a800f074c5968007166a008c263802b15b60b64595870b0b3203b2011cb330046001c59a802b15b6091c16c8b2b08de2302011c02b15b6001c59a80231566074c59684a900922c6c04f81e105b2299c59587f71651011e039832a8057061c003c02b08ee2acc0038b33046a185c2d5824703a62cb41738adb086e2c6c2c0833505ae2c5459481ff16560bbc21182c6800f00ac1738adb03a62cb40038975005e0c8a003c02b15660b5c59582e715b62c6c0308b15093e011c00382bd01321aa2015c2e715b6074c596824705ae00ac5954247848e2b6c1728b30848f081459882e31669074e1708adb05be061e1028b348047014c0118b1b0096074c039cc41076d008e0258b1b053e061a003c023086e001c0394235886e001c15441d386561fc45964007869a0b9c16b82e305be2b6c5958b31165a001c32c4047808e2acc0e98b148393000c0e488d501ee0726689886c8007000c3b5406589621d6c12e884e800707240298049088e000c11a8247037e093c0f88064849f140c223822117e5091e2818482846b014c2348048839305a426c80038b36014c02484470392112c3b081f3000508c63b78836830715242a78182841f025466b41e988ce2e820d2c071033106160b3867e82f727c415f8bf282eb080465f416f838e00a20b2c74d049e20ba026c5730ad600340aa404380aa15ec26f402f805e03dc2cd800d0b462354261804d048e0c7c021816509be113a0b2c16507d611d41798c730a062fcc5eb4165860a1804464404d81ee235419084c309e2168c279859b08060b54296816500f232bc02689250eed059619084c3001a28141f98c0f082a01240b58bf319a1058e2818bd6807316340cc402f805e38a401c8c0f014900e62cd802f1c5203dc267402f805e00e402440a580920d2c3f540a1814a028204bc033012e346427a84f10755025e27a84f11102165417b8097000620e422287c9125505762cb8e0882ab0ca42314001800205ea09ec001184504ee00085a6822b00040b2410780020a02068c0010ac9033e1f58c2a817713ac43d40b981722e6c16e8b9e81730b7c24040b38ac2029a032c20f06c501463638404804f35a449d87ff07a62472001c347086100060008027016604441ad801b0006263c4c48993020a0a442f98051133a39e42e3823480a302cc270835d019e123a001c02706b6006c03283fd07f2040c1c386310c360aa421b8003040a28ea001c0510005000605c80b3004e0d6c1fe83f91346294451a810303ba0e1c31f85cb0b72000427240b98166009c05c8103020a263a05cc02706b6006c1fe83f90bba3142059c6750007000c013835b00360ff41fc8a57149204141c3863f0c62172c30d813b18a20aa45348a6d086e0ae2028c06500a20af40ff868280a3009c081803d07fa0fe462089270f2606946c84027804e000c03286c313d6014405d80b301a202e4083834d02aa05d447f839906ca0eea083c3fb07fa0fe4493892f0672247205cc065016602ec05c83ff07f60ff4045890d121e01dc19c830912160e640aa405180a204544fd897f07fa0fe408889e7020e144c3c7879310ce1e5a028c11512fe000c4f586c307fe0fec1fc84450222279c08387910f261e2c29682f506320a340284115800638c44f54027804e000c239402792fe11ec4f98027020e279a028c44508bd009e1fe83f906a20e1c1fd83fd0c7218c42ed861b0662107c15440038006014401389fa80a3276c2d486570876009c4f3851318ae077c4f040278006) (q (ReplayFast.packedGroup 6 0xc1c43e847f096a156c2468c5f19b2098a045c08904de00ec183804b0116163c05e80bf17a2064c05b822904ae0a2408cc03b103d02de2c7803b060e012c0c9887d081619343218119016e087c6e240b7860e04e40258119070a02dc44341399212076c44440bf817a022c044826f060e012c5e880bf10fa012c183826f0112022c05e8bd1017e00ec0c9858f08161934321811904be129c484821f016d04663ae81db0f0d02fe114825b04b21a643a28cba817b022c044826f060e012c05f80bd0452096408c876500461cd208cc0bf017a0964045822904de012c01d8e4d0326022418384911ade15bc65d877502fa118205ec119017a02fc726808b011209bc0258343009600ec0c980b6823302fc137804b1c9a022c04483070fb222243ae825310ea04640be8876823330ec3258641079a046205ec0bf04de012c726808b01120c1c006821f03a2086c3e280bd04a630ec43a864b0c8205f443b811984f2039e2908c4a817f09bc726808901160c1c05f82bd0d0223c4183804b0076064c34080b710fd02fe1e48828817b07441e687c4816f12442b740b184b2211c3a1408b811639342a1804b001a0af43cd8794814b012c00687430f8208243c2408997a200ec475803b1276039c137803b017e1f3c05b8d7f0c1e09ec05282230076003435180890ba6012c3aa826f0f9e02c40b088410232050c27980bc8013140c00440b78076012c0588543001a08c428180e70d46002600480b709b1039e025803b04de02fc3e7827b016202940c9800d0dfe09bc01d830703ae13cc2bc40bf814a09bc025803b03260c1c11480e7027209643a0827b017d04e6114803b060e19ac2468491112605d45c240e788fe0292058c0b10076012c6dc40b184de0294025803b016208a470f40b1809600ec1e38193060e0034058886f085102c6025803b03260f1c346855b091a124405888a519b232fc46e81e704d62062058c0b1009600ec70f860d0c860c1c23f84e6816300ec49d40a5801a00ec49b408b80760a42043c77504ee04e2042c96703f101b60368ba103c62b1a036c1df03ba2b5a026c03b00961e84025803b06ce0c1c4e9800d0326219402683d504f6075c49b404d80760c1c006847f041224da01dcc41010a00ec0d5804b001a21b46338e4500da1572023c1b910d900ee0238c41009a0af401d8728808f021401d800d08de230402340859882013415e803b0636150c0258087081a02143b68b0b085a02c42818c66810b310402682bd0076012c0428661161502160438c41009a0af401d831b0a86012c1258a970eda10b4042808b1bf1021e620804d057a00ec39e404d807606ac2a188b0808311fc0eb403b840a010462081590076115415e8d7b03b1010602585431882056401d845503722af42ce850f0132021c5a58c4d1af6157407381ff0e722f5a01dc15902ca013401d8041174100ee026815902ca09042a18159014a0034620804b18ce25d401d404d82b20594620804b001a06ec02682bd12ea1aca0ddc041177206e62ae8c6682cb1674620831b00960034683806103720b3c165840512060af46338b8282b301dc0ac82cb1882012c0b282bd10da2e120b2c2cb18820c6c02582bd059a21b41718b8102ca0f5c1ca87e082b33104025886d0a863104169800d08ce05645d78acb03762eb20acc31b18820b4c006846708120c1c02582d702b22ee40f08851058606a2169c04b10da0902165c31b1a0e22b204ec2931281016602c809c83a70c3469340dd80fe089406e40bf87aa075a023c0bf01f60cbc5df833d008e130410085a506aa0af205fc0bf067906a60e989be817f0cbc07d846f11e608041658815017e06a415e42cb8a8603ec1978bbf05960b5407d8bbf05a60cba16acbbf065e0bcc0168bfb0b4a0af419e42d3865611bc24588b300a90b2e4c8832506423074264883883d7017c0884115822a17ac0f542af831e0aba052c44508ca118c26180a4858f01cc15e4051898e130c2ca802f00a200ac04f862100910aee01e810a857313ec6bf42b1865a0e42157c07f0d350a8612c885a853f132406a4153860e019a051c79f001a349204ec47f02a6152a033c09d118a284405181010d2a00343cf80d500ce23ea051c09d053e134402480a309aa0ab46368303055e0ac415e40a380921b64716844a813b2314520805309a21224006809d040a169443680a30e9e1b9439187250e1e09ec1c28383180a2efc378871f07ca0a8204ec09d1c3d0ad61c2885c856308045f942af8b42095406a42ad97c6301c535405f8a86015402f8543034e061419b405f9056017c15680d50a86116c3888de114b10ab62a187f0855701e4492428185023112149c8ef04f6200a0dfc3830b4230544914009801206fc4b1401d9b560072079c3071a4a03cc37d408b87ae022c1664291809600346d2428d8a420a4a145c3d51335094612882df05a62f0a144c25b08ae1a1c14c855f09b50a1e14380b310be0f2442c885f077a0a1c17d8856850f1f2c14383d510bd0a1e144828710b10a263e583d110a61f2c1df8011050e13bc0e9428787961f2a0e9c85903a60432141c42b084e135c1b742818c7a332a0e4c14f039109b61ea8d7f04f634a2127ccf9190622f4159886c848f00ac15e42358a262172078c12501e108be3f880d4828b051466e42218616) (ReplayFast.packedGroup 6 0x6141388420813b00640fe40958096024e0058186811f012c147800b011e24dc3f88677079609d434088d3028a22f2047cdeb00961c84038828f0016024c04a827511a6051445e808f033102560498deb00961c84038800b19b6023e040808f1225024e025872107b6023e42d804b0e42069c6f5893d051e096c0478095013a057c08b80930bc6154204ec04b0e4201c40c5800b04da24fc008891f07a2385c70988d2813701c40e94093801617f418381a4811f24f447684671bd62254476818b0016096c21c86071862012c390807f005206d4106848d0716244c6d58133011e01c402580290e42225403f81a711da002c0ab89430b2e0aec098408f8e4204cc005808f00e201f4571408b9bfe013e45e8c070116024c027825b0939013e436809b117a03bc049808b009e0c1c49c810f0336022427a8940813724ac049c8bd10da069c65c408b917a21b40778c7711d623bc6f388bd10da2a5c33a8110809f0034027808b0e1e292c34a886c8117024c436804b0116026c18989388137024c12d80a2812721b42b0804b013a22f4005808b014a096c42f87cb03ea311430785d30b860f54038809b0576024a052c9410ac2200c1838ceb061a24f40948914813b0c1c425886c81171be412d87228113002c149868b1005020e03f80d1027a17b411d8666806711f439540198066054c00c403b831206543f740198032126401d8083060a23f404180f7009e132400c849900760c140bc8319090a0fa445c408388de013c264803b001a0064041805509321f240648319098e040424e4083809211bc00c804f063203241008ca50766044445c40198032020c00580d5053e131c00581c900920814100803b01122afc5c38b8d002e10d41764089898e002c2d2848904c633341c68d2b129a38cc0d78513189a0272041c20500321214027804909821324190800b067a103c39483f71cc21ea41ba8979039d006602784c1099200b4044800d090a020c1028321188222f400c40898076068c1a3894c81070acc60e88348033002c2638029007612a45c18b7915c610d40d980190cb6187436f82a880ef01fc040888a809f002c06a403b8cea0ab4024400b801600241cb804f00760af2027c00b0012012c0298ddb072e01dc026841b04aa352c65283010bfa05c43ef81f3183e20ec286834506d9002e04185a501060af4005875903ce07bc044808b00520dcc17f86f9009e07fc0e4839e81170b1c0414089857a020c24d80730301002e044808b0016029451480890016029470f82271b71022e045871e814b091c041408b90b2089c475408981060af401582bd01061684204800b00aa126c436807303023284728808908fa399c0458417075a024437c8845137e06a40ca8c150a3e07d414a40918b4201cc65084850936060410e8ca70e9e05e404883e91bf2305413181270f6d022e039816b043a329a044c85f11e2089c392400b8116022400581108117020c15e849b00e6060401581b50b4205fc7288561090a399c3e48b01042a022c38788f111c61fbc47388ab1bd203a40db87a511d1022e45e80b501161c9437882b90e35022e113819510ba07d442a84fb1209022615e8083005601cc04580b10112029424e408997c6022205ac833044e1c22058c5f1010502961138478811700ac47788eb011617c4455408b80e608dc5f18de7011326341418d1d03861ed2041c3b70b3e36340418c411c3d020e044822b03f633ec3868c410b32316438f87250de223d40f380830bf50226044872111da216c0fd8cfb11a6022c6528599127e310462c893717ba337c400408b811223b42cf808b127e31045f68da481171c8404488ed10b607ec67d88d303ce3164297880081130a3c1db406d8f3225041c2893a809b0024026803d0186013401e8205007607fc00480d51a6a01dc03d800d057a345465f81cb12ea15cc0fb825104e60784465404d8a860024061800904fe2b3201dc077054d002600484f109ea00ec05a400984de00243e5800910be0224036827b0a8a0132036c00900da3934422406d81120024036885d17a2012c6dd406d801200ec0258873001209bc01d804b00da09ec3e9406d851e0024044885d04de0c1c025800d070a1ccc10483cd0e9632ec10d808b071e01b2045c3070112012c137800910ba0e143998c3b0c9619041e680e7009901b615a874c809b0024006885a801302241378307001a022c5e8804d0012241c3fa806d02da2332036c17305ce0632004c0a5009a02240458543060e01b40048612814b01340458bd104de00ec00687ed0d1e3362004cbd10096003410880091bfd01b6026808904de012c00680b1009a2f44006826f01120c1c052838507020464279891e809b02dc137804b0076022c5e881930112150c1838321094a05d466c804d08aa01b413184ab006a15bc65d88f0809b022c01d83211a9602dc5e8808904de0c1c05f80bd04ae013429f802706720f1205ec03b016e02240068bd10d4e09bc0258193060e02f205fc08b00760c842528cd9016e02240068bd10d4e09bc0258193060e02fc05ec87d0816193432184b708fe02f205fc25908c21d22036c06d170902de0458bd1011209bc11480b7095e00ec183832111e21fbc252817319b2231a05bc229016e02f65e888f0816f08a4137804b0076022c5e881930112)))) (q (q (ReplayFast.packedGroup 6 0xc3bf87ef11d600c42e0864d18760e14478802311dd000e001828f0062003401a850f009e012c04e802700a2168418c800b00322c2c067824080a3002c02680508097003466e80030016013402a804b00a32164044871e809700c418c824b006a0a3c287804f001601340a484390c1e170c02a8abd03da2cbc086806d012201c40254035801a013401a80510e45022603b879280f700645854035801a000c0058031009a00d402a807b10ba01dc3cb407b801a014203bc259193901462cd851b08ba01cc6ee4035806a00be017859b0a36027c08840438086042a01ac0ef00690036001804d0a060034077807700a200d601a893880ef03bc01a871e80a30034013828f0a06013c001800b0062065402884390632183c3ff85c300cf269422c4051801a03bc0338035834e010c089400d851e140c027850d0ad2002c018804d11720c6401a80510b1a00346fc8c15029203ac21c827b0c1e0a2c036c6e506fa1c6a028c00b009a2174391894118ea1f9448a40358a06143445c8571003205746fc400380a200c40018023014e002c01a868108120f2c0964051801600d434083ad0006006468c8cdc806b000c1478031009e008e028889a8007008c001802781de02746354003809a164c006828f0016000c02789d28007008c28180031481008e005804d0b2600340118409051e02940138c8f0e7609644e94027801601342c9800d00461024147804f01121a041bc8027134234f43fd400d8e4a00c4036885f032a0a3c006800b060e00d43cc8343007e0a64348860f122e170c18c845900ee1e844fe8805126a140419c8d7107be0bbc1d2403580da217c01a824d191e22fa01ac06d005e0c1c0ca800d00160a6430785c300f624ec03b83c30d0224d44918557006901ee005842f0ac2245c04d880480db0a3c0278941001a01ec036893500ee15840df879880ef002c49d80771b5101b603d8941051e013c006800b011624ec036807706fe1a043f38923075a03c2045c85f0c5a158418383190f3219e4040891680f70654005828f009e0a6430785c30032201404d891700f60eb401a8419191a038a03dc00b100a01c470b88d7025e002c0ca828f009e0a6430785c3100a026c48b849900e203b470b88d700f6083c44c407b90be003400582af19521e64183869500ef1c94189893a8097002c03b80aa8077063c01d85610efd004604a893f01163104476804b0f2a023c008891f00160f3c06081a109d2026414688d3024634dc21884fd10b601ec45d8245042607143ea8c9880f7012c3ca808b00f6023a04cc04b0f2a022c62082a111d9012e04787b90116023c68483070ac220040258721001623b404a893f01923114145860e812b13c4047408b926e004448f808b00961fc404a408f813202dc40080bd011e23b205ecc41127a004428e891e816f158404cc01111bd022e1c0879480f703941f3893f0ac21e542ce8caf075a16740c8800b0b0e0a6430786050c161734008891f104a3834183800912621c84084867906a6057c1c840118022022c005801100f6024e3f8818680f723b4025879500f6030427a893e80f701342a18011033a01ec4b7408b81163934148408b8022002c1178011065501d6004832a8023026449f83e3013224fc2cb8413012631044768075126202dc40083bf127a002c04c893f0022022c13e860f0b86174c08d830700121c846cc807104ea302c65488d302ce15dc44a4099988223b405b880100ea24c400583c1013102de1f280b718fa1c8205bc093127a310447685610f2a0644005808b0872183c30285c307ce24fc1f2807512620df44948c151aca15a418380b7114202a40af806f02a20ef4158836c816f15843ca8103188223b41f3893f07ca06846a488d304ee004a049c0751262002c090880101260eb41f1893f01323104476409983161a24140827b05b62a52049c1211cde06b43ca88ed09de030449f407580ea0f5c049893f0a52165c04c8e451cb2059c37b82170465026603a80990f2a05ec05f89288127026403a817b1252024c09080bf0f29024e04c879501260304476409980ea0f5c7378db50ac202dc47640939b6a01d603a89370626026404940758e4200245e888ed00ea24fc0d880d080eb1c840258795009a002405e8125148606740258795009a150c49b825512de10cc03a82fc81a3012c3ca893705220dec0cb892881931ee43b340c18016200405e81910b0e14e41478767052e183c026828b0e4102f60c88587001614e41478767052e183c2e98801060e02f40ab80d1123e032449b8385079a315449e837b028e057c4948105020603d4101894301f21c842a186db018103461e98da28193002c05e828f0a72055c183817b07ae24a474280bf86fa24f205ec06f060e200403883970e4102de0478800816b002c5c640a590b221145e381f5197502762b08762811323bc044893880cf0c8401840438086003434a80548087019c620800d0086027404f804e813b019c62080191b1e29040274067863200640068067008615ec04f8cf9059e10fa033c319060e31042d080191b1e133c520800b001a00f440b802910ba214442285f70df100c6033809d001a019c052812b00ce029406f8019140201e400681c900920a9422380310d0a0732058c019040d029600c8d9700e6081c04e80531606) (q (ReplayFast.packedGroup 6 0x760818140802f007406a40019cda1924618864f0ca612443ab84bb0b1e265406e8cfd0416199c02c826704d20294000805701fe144413085f90379004602980c0801f003c008801709e2154c620840f09ea007c05d8183006e043c6fc850d117a003421f400f801e1a5c006820700d6034a007c4f109ea00442cb8487005200cc04982d1001e23fc41c82c51bf100ce0228011003e00cc36b82b709ea165c27888391bf10116008801f006621ec2cb880d060900ce2438427047100a62cb84f10a5208b402e83e70d7a02ac01480030f96012c42280450066209a02ec01100ba204c00f405d801a165c2aa85270472310427880fb02aa22cc330405b801a081a008c01109e239fc1f180be802339fc1f08011001a2c0a02bc49100fe089414280b70105013655881e31645008602d879900ae23c4010804d191e22fc126885e809b015c47880211282096c42f40218042015c478804d00061b1430785c300b61e642b088050016019a02dc05b01fa015c1a1885e80b700bc49d8c41005e24ec00a800311e2013402d8221122d016e402804d000623c4362860f0b86174c2c8818f001601c4010845919520664081889902be04fc69d826280af00bc620893a805f1024004c00b00110066155820703e607c415f8834802b15840298c41002a02cc478885f009a01dc3cc4015988202cc0174011803200441ec806b07ce154c030801480230f642a985408007000c008405580060212027c00310b501260018700808f000c04c4045800637aa021c00312e900be0018094805b000c43c402b80060992013c0030dfd009600180908043000c047401f800600b200ec00300e900660598dee802f000c01680b300fa154c00c84250fc6081c00b854904e2202a00cc0b30a9e067c1a38553086231cc00e40178a9e067c1a381830a92154c0d784f5047231cc059801707b2103c00c801d8592005200cc08d0486018a00bc003072600aa00ac069040d004e00184668013000c004400d802613d40064013802e00341a681ff040a01a4036807d00ae016c02e85e10016004c620882b05360a740b485690ace092401281c70a7e0fc45908b7517022b0c00a8b548027000c2798019023e071c088805f002605bc3e34019800a014c3cd890100322dda00bc00d09e607fc102807918b225940058005002e006c066879b00322ddc5c080af0a761df200cc0031bfe11fc03287c2802f000c00583e500110036005800300120034620820503fe01bc00b80b309e21a5c64287f9013e0efc48d401780060034102865d000900360068c41002e011c36f4017800625d40ea86de801b006c088400580362b1c0018b25007a0d6c081800501aa186446180b903fe018403e839b0166052c5c7814f04e600343bd80551aca0c44017400580062c94081835b002e0c1c0088009081226940218019000a0aa430f861b0b7218c402283890a1e115c0f4400586b6040c51b8005003e008406c813300e20624577813b00fa04d410c4019800610d45d08b8503d62c94081835b002e00340088975001200b45ac8d4b188220243af877f0b6a01fc24885910b9221c406d400d8006035405088c3062a0c4c03e891f1aca1eea001c003013a0064005842c800700340278073004e00740018620804f006c024400d809e006c013800b001a01ea001c3070005013e5fa809d01610036024800d009d01ee03d809d86761334034809d067503060058abc817b217c3e58ceb1089029e02980bc8047008c3a740818102029a05fc0191c0900ee0ca803a804f006401340938032024a031c46f00c502f6005814c816f0a1411e823f022902ae620809b8032026a053c2c100610296142807f020d027e46788e50ff22f34490409b80160022049c2ef005900260048092813300241db4097801207b204ac0090e29024600483b0811f00242f7408b8012056a044c00918e90206004871280fb0024743406d80122812034c00900f9015600486ea80a30024387404d80121c92025c0090df1010e00486e4806b0024382403180121bf2017c0090dd100b6004832480570024193402789320e8a011c0b503c6008a004c5430012030c102827f0016002406240259afa0ea200dc053005a23f46c680270ac20094233809717f60af400d402588b600b42a18025140a027a00dc0271b1a03f423386f3003213dc1a6824f000e2e145b880cb1b81004e0098b4d171a2ddc1ad801b00d1009e6c681850a86158419b81a7001600b4014802709e221740bb8c691195009e01680290a8603cc052402380162afa006c59b003229046268ca102c5000e0068c41009a000c3878031001a0c644718081001600ec42280430efe00fc05685bf0ba216f431d862900460f9c47882fb11d20ef4291811d10fe070446340238e1e1fbc01188f10d96229c474812f118d008e3f78019004613d4472402381ae079434b88e8801b003468980030046009c3bf402380060034689804d0e1e00ec4758845001600fc05988f10b0a0dec4738023015a1704326840b0702038469e88e480470134387838511de01fc015887e801b169400188eb0fde003401185c10c9a00bc1a78034805f00c4281802e806b23bc1da8a891bce34f4474402380061fbc011803d02220032011c04d0e1e002c22c400d809a000c3f7870f108a002c3bf803f08b2) (ReplayFast.packedGroup 4 0x1d4400f81910016012c0008011003e000413b804b009e16440078751107e05b40248009062a17fc2f48833036a0912000c001002a00140254011809e0a1c18a8040800b013c00780bc80030014051809b0ea2007c0c8804f001e0a1c1d386491862002c65d80010f8e022c02d81e703de082c004400181461d4400f8191000a04cc143800f002209740058cbb009e0074000800910ba026c0e08019005d0076007800b01360092008c04f050e0e9c3298611003e002c34640058136003c027802701020012007c5990166007c00780a30ea2013c278885d04ba0a1c008838500621f3c04082a300e200e4307815f0ba60072004c009188200240078035003e000c019889919d61f6a019c01f006a209c005856100a601dc3af402f803e08c404389ab0ee900ae044885c805315844364025804a001200fc02f11d6007c01e8111003e2114028803f0efd007e014800b0006003c00f80510042160c23f802b02421fbc22c83d5006500ae001800f004211fc02885830016007c47283cf00561fbc22c80338b7e170c3208669006500ae0078003004223941e7847f0b06002c00f802b0cd219f4019c4b90ab614f2015c0510076003c01085c30c0a02a405682d902be332417d88e8805300a40098101108900a6009802b008e2b1200fc31500a1))) (q (ReplayFast.packedGroup 2 0x2aaa000c011003600046c68c47029e232c63481f48023006c003801316ee008c11a400f826e00b2004c00718b200a2003c00700360444021800b0b3e13cc053805518ce1b7a003c01b0222000400d84f10042002c2cf801f004631343cd8277018e351c3bc4005809a001a000c0011882002c05180168003) (q (ReplayFast.packedGroup 1 0x2c8c5c181370012025c40187cb1b1a096c00f40018006001c009801b001a00440008457000a003c0608ae3005604dc0a7802c801f001c0f18009001e) (ReplayFast.packedGroup 0 0x16001c0098001016a006c0068ac515da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20662 : (runProg 6 (evenMask 217) (s20662,get4 s20662 0) p20662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h34 h36 h38 h44 h82 h86 h88 h90 h100 h102 h108 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s20662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5154 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z6164 u74 74),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,(R u127 (R u79 Z2437 79) 127),Z3596⟩,⟨⟨(R u15 Z309 15),Z5457,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6620,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2775 u22 22),Z3881⟩,⟨⟨Z579,Z5747,Z579,Z579⟩,⟨Z2027,Z7007,Z2027,Z2027⟩,(R u127 Z3050 127),(R Z4783 u84 84)⟩,⟨⟨(R u79 Z755 79),Z5966,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 Z2255 44),(R (R Z7508 u88 88) u92 92),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u127 Z3263 127),Z5005⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5209 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1190,Z6338,Z1190,Z1190⟩,(R u49 Z2515 49),Z3642⟩,⟨⟨Z366,Z5501,Z366,Z366⟩,⟨(R (R Z1656 u88 88) u94 94),Z6695,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u127 Z2849 127),(R Z4196 u84 84)⟩,⟨⟨(R u79 Z646 79),(R (R Z5772 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z7091 u74 74) u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u63 Z3128 63),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u79 Z788 79),Z6018,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2339,(R Z7564 u88 88),Z2339,Z2339⟩,(R u127 Z3298 127),Z5035⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5254 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1366,(R Z6414 u89 89),Z1366,Z1366⟩,(R u113 Z2621 113),Z3733⟩,⟨⟨Z401,Z5626,Z401,Z401⟩,⟨Z1817,(R Z6799 u88 88),Z1817,Z1817⟩,Z2888,(R (R Z4560 u36 36) u100 100)⟩,⟨⟨Z693,(R (R Z5788 u36 36) u100 100),Z693,Z693⟩,⟨Z2116,(R (R Z7126 u74 74) u94 94),Z2116,Z2116⟩,(R Z3200 u58 58),Z4917⟩,⟨⟨Z961,Z6070,Z961,Z961⟩,⟨Z2358,(R Z7709 u94 94),Z2358,Z2358⟩,Z3395,Z5055⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5288 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1418 u26 26),(R Z6522 u94 94),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R (R Z2695 u84 84) u114 114),Z3823⟩,⟨⟨(R Z485 u26 26),Z5706,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z6920 u92 92),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,(R u122 (R u113 Z2946 113) 122),Z4733⟩,⟨⟨(R u15 Z734 15),Z5851,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 Z2191 44),(R Z7339 u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3242 63),Z4963⟩,⟨⟨Z989,(R (R Z6115 u74 74) u88 88),Z989,Z989⟩,Z2384,Z3501,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5169,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,(R Z6244 u89 89),Z1130,Z1130⟩,Z2454,Z3615⟩,⟨⟨(R u79 Z334 79),Z5463,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6631,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u86 Z2794 86),Z4024⟩,⟨⟨Z586,Z5752,Z586,Z586⟩,⟨(R u38 Z2032 38),Z7013,(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u127 Z3061 127),(R (R Z4828 u36 36) u100 100)⟩,⟨⟨(R u15 Z760 15),(R Z5975 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R (R Z7514 u88 88) u94 94),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,(R u63 Z3269 63),Z5011⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5215 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,(R Z6368 u88 88),Z1200,Z1200⟩,(R u113 Z2532 113),Z3680⟩,⟨⟨Z376,Z5587,Z376,Z376⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z6704,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,Z2859,Z4328⟩,⟨⟨(R u79 Z657 79),(R (R Z5776 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2081 u100 100),(R (R Z7109 u74 74) u92 92),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 Z3153 127),Z4884⟩,⟨⟨(R u79 Z792 79),(R Z6031 u74 74),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2345,(R Z7660 u92 92),Z2345,Z2345⟩,Z3318,Z5040⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5264 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z6459 u92 92),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u113 Z2632 113),Z3758⟩,⟨⟨(R Z405 u88 88),Z5656,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1913,(R (R Z6818 u92 92) u94 94),Z1913,Z1913⟩,Z2899,(R (R Z4576 u36 36) u100 100)⟩,⟨⟨Z697,Z5824,Z697,Z697⟩,⟨Z2133,(R Z7161 u74 74),Z2133,Z2133⟩,(R u122 Z3209 122),(R Z4922 u84 84)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6079,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u38 Z2362 38),Z7800,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3417,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5306 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1456,Z6587,Z1456,Z1456⟩,(R u49 Z2707 49),Z3831⟩,⟨⟨(R u15 Z531 15),(R (R Z5712 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1977,(R Z6952 u88 88),Z1977,Z1977⟩,(R u122 (R u90 Z2995 90) 122),Z4747⟩,⟨⟨(R u79 Z743 79),Z5859,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2236 u108 108),Z7374,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3249 127),Z4980⟩,⟨⟨Z1037,(R (R Z6127 u74 74) u94 94),Z1037,Z1037⟩,Z2393,Z3536,Z5131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5179,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1176 u88 88),Z6260,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2496,Z3619⟩,⟨⟨(R u79 Z343 79),(R (R Z5468 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1617,Z6647,Z1617,Z1617⟩,(R u63 Z2815 63),(R (R Z4084 u36 36) u100 100)⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R (R Z5764 u36 36) u100 100),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R u38 Z2044 38),Z7032,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z3080,Z4853⟩,⟨⟨(R u15 Z764 15),(R Z5986 u94 94),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2318,(R Z7539 u88 88),Z2318,Z2318⟩,(R u63 Z3273 63),(R (R Z5016 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5236 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1247,(R Z6386 u88 88),Z1247,Z1247⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3697⟩,⟨⟨Z380,Z5605,Z380,Z380⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6734 u74 74) u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2875,(R (R Z4432 u36 36) u100 100)⟩,⟨⟨Z669,(R (R Z5780 u36 36) u100 100),Z669,Z669⟩,⟨(R Z2104 u33 33),(R (R Z7114 u74 74) u92 92),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u127 Z3164 127),Z4902⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6046 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2350 38),(R Z7669 u92 92),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3352,Z5044⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z5269 u36 36) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1401,(R Z6483 u92 92),Z1401,Z1401⟩,(R u113 Z2636 113),Z3763⟩,⟨⟨(R u65 Z447 65),(R (R Z5667 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1922 u102 102),(R Z6826 u92 92),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2908 u88 88),Z4648⟩,⟨⟨(R Z719 u74 74),Z5838,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u44 (R u34 Z2138 34) 44),(R Z7313 u88 88),(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,Z3217,(R (R (R Z4927 u36 36) u84 84) u100 100)⟩,⟨⟨Z975,Z6091,Z975,Z975⟩,⟨(R u38 Z2366 38),Z7813,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3452,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5311 u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1496 u89 89) u94 94),Z6595,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u113 Z2738 113),Z3864⟩,⟨⟨(R u79 Z545 79),(R (R Z5716 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2006,(R (R Z6971 u92 92) u94 94),Z2006,Z2006⟩,(R u122 (R u90 Z3004 90) 122),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u79 Z747 79),(R Z5903 u89 89),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2241,(R (R (R Z7489 u88 88) u89 89) u92 92),Z2241,Z2241⟩,(R u127 Z3253 127),Z4988⟩,⟨⟨(R u86 Z1052 86),(R Z6143 u74 74),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R Z2398 u102 102),Z3560,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5188,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1181,(R Z6294 u88 88),Z1181,Z1181⟩,Z2504,Z3635⟩,⟨⟨Z353,(R (R Z5472 u36 36) u100 100),Z353,Z353⟩,⟨Z1631,Z6667,Z1631,Z1631⟩,(R u127 Z2840 127),Z4116⟩,⟨⟨(R u15 Z621 15),(R (R Z5768 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2064,(R (R Z7071 u74 74) u94 94),Z2064,Z2064⟩,(R u122 Z3108 122),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R u15 Z768 15),Z6000,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2328,(R Z7549 u88 88),Z2328,Z2328⟩,(R u127 Z3294 127),(R (R Z5020 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5245 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1343,(R Z6394 u88 88),Z1343,Z1343⟩,Z2594,Z3725⟩,⟨⟨Z392,(R (R Z5611 u36 36) u100 100),Z392,Z392⟩,⟨(R Z1812 u100 100),(R Z6767 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2883,Z4496⟩,⟨⟨Z689,(R (R Z5784 u36 36) u100 100),Z689,Z689⟩,⟨Z2110,(R (R Z7120 u74 74) u94 94),Z2110,Z2110⟩,Z3177,Z4910⟩,⟨⟨Z935,(R Z6056 u92 92),Z935,Z935⟩,⟨Z2354,(R Z7685 u92 92),Z2354,Z2354⟩,Z3359,Z5050⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1411,(R Z6500 u94 94),Z1411,Z1411⟩,(R Z2670 u36 36),Z3794⟩,⟨⟨Z481,Z5692,Z481,Z481⟩,⟨(R u38 (R u34 Z1931 34) 38),(R (R Z6887 u74 74) u88 88),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,Z2912,Z4676⟩,⟨⟨(R u15 Z726 15),Z5846,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z2149 44),(R Z7318 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u63 Z3235 63),(R Z4935 u84 84)⟩,⟨⟨Z979,Z6096,Z979,Z979⟩,Z2377,Z3464,Z5091⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R Z5444 u36 36) u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1510,Z6607,Z1510,Z1510⟩,(R u113 Z2745 113),Z3874⟩,⟨⟨(R u79 Z556 79),Z5736,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2016,(R Z6980 u92 92),Z2016,Z2016⟩,Z3018,(R (R (R Z4774 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z751 79),Z5939,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 Z2248 44),(R (R Z7503 u88 88) u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3259 127),(R (R Z4992 u36 36) u100 100)⟩,⟨⟨(R u86 Z1059 86),(R Z6158 u74 74),(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u63 (R u15 Z2411 15) 63),Z3581,(R (R Z5150 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5155 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1112 86),Z6234,(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u127 (R u79 Z2443 79) 127),Z3602⟩,⟨⟨(R u15 Z320 15),Z5458,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6622,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2781,Z3885⟩,⟨⟨(R u44 Z580 44),Z5748,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z2028,Z7009,Z2028,Z2028⟩,(R u127 Z3051 127),Z4801⟩,⟨⟨(R u79 Z757 79),Z5968,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z2258 44),(R (R Z7509 u88 88) u92 92),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u63 Z3266 63),Z5008⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5210 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1191,(R (R Z6350 u88 88) u89 89),Z1191,Z1191⟩,(R u49 (R Z2524 u33 33) 49),Z3644⟩,⟨⟨Z369,Z5503,Z369,Z369⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6696,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2850 127),(R Z4212 u84 84)⟩,⟨⟨(R u79 Z647 79),(R (R Z5773 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z7092 u74 74) u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u63 Z3140 63),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u79 Z789 79),Z6019,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2342,(R (R Z7635 u92 92) u94 94),Z2342,Z2342⟩,(R u127 Z3299 127),Z5036⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5257 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1387,(R Z6416 u89 89),Z1387,Z1387⟩,(R u113 Z2622 113),Z3735⟩,⟨⟨(R Z402 u88 88),Z5636,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u38 Z1873 38),(R Z6802 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2891,(R (R Z4564 u36 36) u100 100)⟩,⟨⟨Z694,Z5817,Z694,Z694⟩,⟨Z2121,(R Z7146 u74 74),Z2121,Z2121⟩,Z3201,Z4918⟩,⟨⟨Z962,Z6071,Z962,Z962⟩,⟨(R u38 Z2359 38),(R Z7710 u94 94),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3397,Z5056⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5295 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,(R Z6526 u94 94),Z1447,Z1447⟩,(R (R (R Z2696 u84 84) u100 100) u114 114),Z3826⟩,⟨⟨Z512,(R (R Z5709 u36 36) u100 100),Z512,Z512⟩,⟨(R u38 (R u34 Z1941 34) 38),(R (R Z6947 u88 88) u92 92),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,(R u113 Z2955 113),Z4740⟩,⟨⟨(R u15 Z739 15),Z5853,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2229,(R Z7340 u92 92),Z2229,Z2229⟩,(R u63 Z3244 63),Z4964⟩,⟨⟨Z990,(R (R Z6118 u74 74) u89 89),Z990,Z990⟩,Z2386,Z3510,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5173,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,(R Z6246 u92 92),Z1153,Z1153⟩,Z2478,Z3616⟩,⟨⟨(R u79 Z335 79),(R (R Z5465 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6639,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2800 u102 102) u114 114),Z4052⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R Z5761 u36 36) u100 100),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R u38 Z2033 38),Z7014,(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3062 127),Z4838⟩,⟨⟨(R u15 Z761 15),(R Z5978 u89 89),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2295,(R (R Z7518 u88 88) u94 94),Z2295,Z2295⟩,(R u63 Z3270 63),(R (R Z5013 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5218 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,(R Z6370 u88 88),Z1201,Z1201⟩,(R u113 Z2534 113),Z3682⟩,⟨⟨Z377,(R (R Z5598 u36 36) u100 100),Z377,Z377⟩,⟨Z1765,(R Z6717 u88 88),Z1765,Z1765⟩,Z2860,(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u79 Z658 79),(R (R Z5777 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z7110 u74 74) u92 92),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 Z3154 127),Z4890⟩,⟨⟨(R u79 Z793 79),(R Z6032 u74 74),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2347,(R Z7663 u92 92),Z2347,Z2347⟩,Z3320,Z5041⟩⟩,⟨⟨⟨Z172,(R Z5265 u84 84),Z172,Z172⟩,⟨(R Z1393 u89 89),(R Z6460 u92 92),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u113 Z2633 113),Z3759⟩,⟨⟨(R u1 Z414 1),Z5659,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1918 u102 102),(R Z6821 u92 92),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2902,(R (R Z4580 u36 36) u100 100)⟩,⟨⟨Z706,Z5825,Z706,Z706⟩,⟨Z2134,(R (R Z7308 u88 88) u92 92),Z2134,Z2134⟩,Z3211,(R Z4924 u84 84)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6087,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u38 Z2363 38),Z7801,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3420,(R (R (R Z5063 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5307 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,Z6590,Z1471,Z1471⟩,(R u113 Z2727 113),Z3832⟩,⟨⟨(R u79 Z539 79),(R (R Z5713 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z2001,(R Z6955 u88 88),Z2001,Z2001⟩,(R u122 (R u90 Z2998 90) 122),Z4748⟩,⟨⟨(R u79 Z744 79),Z5861,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2237 u108 108),Z7380,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3250 127),(R (R Z4981 u36 36) u100 100)⟩,⟨⟨(R Z1046 u22 22),(R Z6135 u74 74),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R Z2395 u102 102),Z3542,Z5134⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z5180,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1177 u88 88),Z6272,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R Z2501 u108 108),Z3620⟩,⟨⟨(R u79 Z344 79),(R (R Z5469 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1628,Z6659,Z1628,Z1628⟩,(R u63 Z2826 63),Z4096⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z5765 u36 36) u100 100),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u38 Z2045 38),(R (R Z7054 u74 74) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u44 Z3091 44),Z4855⟩,⟨⟨(R u15 Z765 15),(R Z5987 u94 94),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2319,(R Z7543 u88 88),Z2319,Z2319⟩,(R u63 Z3274 63),(R (R Z5017 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1259 u26 26),(R Z6390 u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2542 49),Z3699⟩,⟨⟨Z383,Z5606,Z383,Z383⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z6736 u74 74) u92 92),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2878,Z4464⟩,⟨⟨Z671,(R (R Z5781 u36 36) u100 100),Z671,Z671⟩,⟨(R Z2105 u33 33),(R (R Z7115 u74 74) u92 92),(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u127 Z3165 127),(R Z4904 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6048 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2351,(R Z7670 u92 92),Z2351,Z2351⟩,Z3353,Z5045⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z5270 u36 36) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z1402,(R Z6486 u92 92),Z1402,Z1402⟩,Z2645,Z3764⟩,⟨⟨(R u65 Z450 65),(R (R Z5669 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z6827 u92 92),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,(R Z2909 u88 88),Z4652⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5839,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u44 Z2140 44),(R Z7314 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u122 Z3220 122),(R Z4930 u84 84)⟩,⟨⟨Z976,Z6092,Z976,Z976⟩,⟨Z2367,Z7815,Z2367,Z2367⟩,Z3456,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5312 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1497 u94 94),Z6596,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2739 113),Z3866⟩,⟨⟨(R u79 Z550 79),Z5726,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2007,(R Z6974 u92 92),Z2007,Z2007⟩,(R u122 (R u90 Z3007 90) 122),Z4760⟩,⟨⟨(R u79 Z748 79),(R Z5907 u92 92),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 Z2243 44),(R (R Z7494 u88 88) u89 89),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3254 127),Z4989⟩,⟨⟨(R u86 Z1053 86),(R Z6147 u74 74),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R Z2399 u102 102),Z3561,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z5189,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1187,(R Z6298 u89 89),Z1187,Z1187⟩,(R Z2505 u108 108),Z3637⟩,⟨⟨Z357,Z5486,Z357,Z357⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z6690,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,(R u127 Z2841 127),Z4144⟩,⟨⟨(R u15 Z622 15),(R (R Z5769 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2065,(R (R (R Z7083 u74 74) u88 88) u92 92),Z2065,Z2065⟩,(R (R Z3122 u92 92) u108 108),(R (R Z4862 u36 36) u100 100)⟩,⟨⟨(R u79 Z785 79),Z6003,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2329,(R Z7550 u88 88),Z2329,Z2329⟩,(R u127 Z3295 127),Z5030⟩⟩,⟨⟨⟨Z139,(R Z5246 u84 84),Z139,Z139⟩,⟨Z1349,(R Z6395 u88 88),Z1349,Z1349⟩,(R u49 Z2597 49),Z3726⟩,⟨⟨Z394,(R (R Z5614 u36 36) u100 100),Z394,Z394⟩,⟨(R Z1813 u100 100),Z6776,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2884,(R (R Z4516 u36 36) u100 100)⟩,⟨⟨Z690,(R (R Z5785 u36 36) u100 100),Z690,Z690⟩,⟨Z2112,(R (R Z7121 u74 74) u94 94),Z2112,Z2112⟩,Z3197,(R (R Z4911 u36 36) u100 100)⟩,⟨⟨Z940,(R Z6058 u94 94),Z940,Z940⟩,⟨Z2355,(R Z7697 u94 94),Z2355,Z2355⟩,Z3375,Z5051⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z6503 u94 94),Z1412,Z1412⟩,(R Z2671 u36 36),Z3799⟩,⟨⟨(R Z482 u26 26),Z5694,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u38 Z1934 38),(R (R Z6889 u74 74) u92 92),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u49 Z2932 49),Z4680⟩,⟨⟨(R u15 Z728 15),Z5847,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 (R u34 Z2151 34) 44),(R (R Z7332 u92 92) u94 94),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,(R u63 Z3238 63),(R Z4936 u84 84)⟩,⟨⟨Z980,(R Z6106 u74 74),Z980,Z980⟩,Z2378,Z3465,(R (R Z5092 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5452,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1516,Z6615,Z1516,Z1516⟩,Z2750,Z3875⟩,⟨⟨(R u79 Z557 79),Z5737,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2022,(R Z6983 u94 94),Z2022,Z2022⟩,(R u63 Z3037 63),(R Z4776 u84 84)⟩,⟨⟨(R u79 Z752 79),Z5947,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z2249 44),(R (R Z7504 u88 88) u92 92),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3260 127),Z4995⟩,⟨⟨Z1065,(R Z6159 u74 74),Z1065,Z1065⟩,(R u63 (R u15 Z2417 15) 63),Z3589,(R (R Z5151 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5156 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z6238 u88 88),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,(R u127 (R u79 Z2446 79) 127),Z3613⟩,⟨⟨(R u79 Z328 79),Z5460,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6623,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u86 Z2783 86),Z3886⟩,⟨⟨(R u44 Z581 44),Z5749,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z2029,Z7010,Z2029,Z2029⟩,(R u127 Z3056 127),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨Z758,Z5970,Z758,Z758⟩,⟨(R u44 Z2261 44),(R (R Z7510 u88 88) u92 92),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3267 63),Z5009⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5211 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1192,(R (R Z6354 u88 88) u92 92),Z1192,Z1192⟩,(R u113 Z2530 113),Z3647⟩,⟨⟨Z372,Z5504,Z372,Z372⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6702,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2852 127),(R (R (R Z4216 u36 36) u84 84) u100 100)⟩,⟨⟨(R u79 Z648 79),(R (R Z5774 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z7093 u74 74) u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u127 Z3151 127),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R u79 Z790 79),Z6020,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2343,(R (R Z7640 u92 92) u94 94),Z2343,Z2343⟩,(R u127 Z3300 127),Z5037⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z6438 u89 89),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u113 Z2623 113),Z3739⟩,⟨⟨(R Z403 u88 88),Z5639,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1911,(R Z6803 u88 88),Z1911,Z1911⟩,Z2896,(R (R Z4568 u36 36) u100 100)⟩,⟨⟨Z695,Z5818,Z695,Z695⟩,⟨Z2122,(R Z7149 u74 74),Z2122,Z2122⟩,(R Z3203 u58 58),Z4919⟩,⟨⟨Z963,Z6072,Z963,Z963⟩,⟨Z2360,(R Z7716 u94 94),Z2360,Z2360⟩,Z3399,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5296 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1452,Z6576,Z1452,Z1452⟩,(R (R (R Z2697 u84 84) u100 100) u114 114),Z3829⟩,⟨⟨(R u15 Z518 15),(R (R Z5710 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R (R Z6948 u88 88) u94 94),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,(R u122 Z2992 122),(R (R Z4741 u36 36) u100 100)⟩,⟨⟨(R u15 Z741 15),Z5857,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2230,(R Z7341 u92 92),Z2230,Z2230⟩,(R u63 Z3247 63),Z4965⟩,⟨⟨Z995,(R (R Z6122 u74 74) u92 92),Z995,Z995⟩,Z2387,Z3517,Z5120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5174,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,(R Z6248 u92 92),Z1154,Z1154⟩,Z2494,Z3617⟩,⟨⟨(R u79 Z340 79),(R (R Z5466 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6643,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2806,Z4072⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5762 u36 36) u100 100),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u38 Z2034 38),Z7020,(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u127 Z3063 127),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R u15 Z762 15),(R Z5982 u92 92),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2300,(R (R Z7519 u88 88) u94 94),Z2300,Z2300⟩,(R u63 Z3271 63),(R (R Z5014 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5221 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1202,(R Z6372 u88 88),Z1202,Z1202⟩,(R u113 Z2535 113),Z3684⟩,⟨⟨Z378,Z5601,Z378,Z378⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6719 u92 92),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z2871,Z4360⟩,⟨⟨(R u79 Z659 79),(R (R Z5778 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2083,(R (R Z7111 u74 74) u92 92),Z2083,Z2083⟩,(R u127 Z3162 127),Z4891⟩,⟨⟨(R u79 Z794 79),Z6038,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2348,(R Z7664 u92 92),Z2348,Z2348⟩,Z3324,Z5042⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z5266 u84 84),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1399,(R Z6463 u92 92),Z1399,Z1399⟩,(R u113 Z2634 113),Z3761⟩,⟨⟨(R u1 Z415 1),Z5660,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1919 u102 102),(R Z6822 u92 92),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2906,(R (R Z4584 u36 36) u100 100)⟩,⟨⟨Z712,Z5826,Z712,Z712⟩,⟨Z2136,(R (R Z7309 u88 88) u94 94),Z2136,Z2136⟩,(R u122 Z3214 122),(R Z4925 u84 84)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6088,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2364,Z7806,Z2364,Z2364⟩,Z3434,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z244,(R Z5308 u84 84),Z244,Z244⟩,⟨(R (R Z1494 u89 89) u94 94),Z6591,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R u113 Z2731 113),Z3854⟩,⟨⟨(R u79 Z543 79),(R (R Z5714 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z2002,(R Z6956 u88 88),Z2002,Z2002⟩,(R u122 (R u90 Z3001 90) 122),(R Z4751 u84 84)⟩,⟨⟨(R u79 Z745 79),Z5865,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2238 u108 108),(R (R Z7399 u88 88) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3251 127),Z4984⟩,⟨⟨(R Z1048 u22 22),(R Z6139 u74 74),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R Z2396 u102 102),Z3543,Z5135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5183,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1179 u88 88),Z6279,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2502 u108 108),Z3632⟩,⟨⟨(R u79 Z346 79),(R (R Z5470 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1629,Z6662,Z1629,Z1629⟩,(R u127 Z2834 127),Z4100⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R (R Z5766 u36 36) u100 100),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨(R u38 Z2046 38),(R (R Z7056 u74 74) u92 92),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R Z3093 u58 58),Z4858⟩,⟨⟨(R u15 Z766 15),Z5996,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2326,(R Z7544 u88 88),Z2326,Z2326⟩,(R u127 Z3292 127),(R (R Z5018 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5240 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1260 u26 26),(R Z6391 u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 (R u34 Z2544 34) 49),Z3703⟩,⟨⟨Z386,Z5607,Z386,Z386⟩,⟨(R Z1791 u33 33),(R (R Z6737 u74 74) u94 94),(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2880,(R (R Z4476 u36 36) u100 100)⟩,⟨⟨Z677,(R (R Z5782 u36 36) u100 100),Z677,Z677⟩,⟨(R Z2107 u33 33),(R (R Z7116 u74 74) u92 92),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u127 Z3166 127),Z4906⟩,⟨⟨Z917,(R Z6054 u92 92),Z917,Z917⟩,⟨Z2352,(R Z7671 u92 92),Z2352,Z2352⟩,Z3355,Z5047⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z5271 u36 36) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨Z1403,(R Z6487 u92 92),Z1403,Z1403⟩,Z2647,Z3767⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z5670 u36 36) u100 100),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6860,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,(R Z2910 u88 88),Z4660⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z5841,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u34 Z2145 34),(R Z7316 u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R Z3227 u94 94),(R Z4933 u84 84)⟩,⟨⟨Z977,Z6094,Z977,Z977⟩,⟨(R u38 Z2368 38),Z7830,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3458,(R Z5072 u84 84)⟩⟩,⟨⟨⟨Z275,Z5432,Z275,Z275⟩,⟨Z1503,Z6603,Z1503,Z1503⟩,(R u113 Z2743 113),Z3868⟩,⟨⟨(R u79 Z551 79),Z5734,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2009,(R Z6975 u92 92),Z2009,Z2009⟩,(R u122 (R u90 Z3010 90) 122),(R Z4771 u84 84)⟩,⟨⟨(R u79 Z749 79),(R Z5911 u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 Z2245 44),(R (R Z7497 u88 88) u89 89),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3257 127),Z4990⟩,⟨⟨(R u86 Z1057 86),(R Z6148 u74 74),(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R Z2400 u102 102),Z3575,Z5145⟩⟩⟩,⟨⟨⟨⟨Z88,Z5191,Z88,Z88⟩,⟨Z1188,(R Z6302 u92 92),Z1188,Z1188⟩,(R u49 Z2509 49),Z3639⟩,⟨⟨Z363,Z5491,Z363,Z363⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z6691,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,(R u127 Z2846 127),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R u15 Z634 15),(R (R Z5770 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2066,(R (R (R Z7084 u74 74) u88 88) u94 94),Z2066,Z2066⟩,Z3124,(R (R Z4863 u36 36) u100 100)⟩,⟨⟨(R u79 Z786 79),Z6007,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2330,(R Z7554 u88 88),Z2330,Z2330⟩,(R u127 Z3296 127),Z5032⟩⟩,⟨⟨⟨Z141,(R Z5247 u84 84),Z141,Z141⟩,⟨Z1350,(R (R Z6402 u89 89) u92 92),Z1350,Z1350⟩,(R u49 Z2598 49),Z3729⟩,⟨⟨Z397,(R (R Z5615 u36 36) u100 100),Z397,Z397⟩,⟨(R Z1814 u100 100),(R (R Z6794 u88 88) u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2885,Z4544⟩,⟨⟨Z691,(R (R Z5786 u36 36) u100 100),Z691,Z691⟩,⟨Z2113,(R (R Z7124 u74 74) u94 94),Z2113,Z2113⟩,(R Z3198 u58 58),Z4914⟩,⟨⟨Z941,Z6067,Z941,Z941⟩,⟨(R u38 Z2356 38),(R Z7705 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3392,Z5052⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1413,(R Z6506 u94 94),Z1413,Z1413⟩,Z2678,Z3800⟩,⟨⟨(R Z483 u26 26),Z5703,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u38 (R u34 Z1935 34) 38),(R (R Z6890 u74 74) u94 94),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,(R u122 (R u113 Z2940 113) 122),Z4688⟩,⟨⟨(R u15 Z730 15),Z5848,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u122 Z2168 122),(R Z7335 u92 92),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u63 Z3239 63),Z4955⟩,⟨⟨Z987,(R Z6110 u74 74),Z987,Z987⟩,Z2380,Z3467,Z5095⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z5453,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6616,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,Z2753,Z3878⟩,⟨⟨Z565,Z5739,Z565,Z565⟩,⟨Z2024,(R Z6986 u94 94),Z2024,Z2024⟩,(R u127 Z3045 127),(R Z4780 u84 84)⟩,⟨⟨(R u79 Z753 79),Z5955,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 Z2252 44),(R (R Z7505 u88 88) u92 92),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3261 127),Z5001⟩,⟨⟨(R Z1075 u81 81),(R Z6160 u74 74),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u63 (R u15 Z2420 15) 63),Z3591,(R (R Z5152 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z5166,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z6242 u89 89),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,(R u127 (R u79 Z2447 79) 127),Z3614⟩,⟨⟨(R u79 Z331 79),Z5462,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6624,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u86 Z2788 86),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u44 Z585 44),Z5751,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z2030,Z7012,Z2030,Z2030⟩,(R u127 Z3057 127),Z4807⟩,⟨⟨(R u15 Z759 15),(R Z5974 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z7513 u88 88) u94 94),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,(R u63 Z3268 63),Z5010⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,(R (R Z6358 u88 88) u94 94),Z1199,Z1199⟩,(R u113 Z2531 113),Z3651⟩,⟨⟨Z374,Z5508,Z374,Z374⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6703,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2855,(R Z4244 u84 84)⟩,⟨⟨(R u79 Z656 79),(R (R Z5775 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2080 u102 102),(R (R (R Z7107 u74 74) u92 92) u94 94),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u127 Z3152 127),Z4883⟩,⟨⟨(R u79 Z791 79),Z6023,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2344,(R (R Z7641 u92 92) u94 94),Z2344,Z2344⟩,Z3317,Z5038⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5261 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z6450 u92 92) u94 94),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u113 Z2624 113),Z3756⟩,⟨⟨(R Z404 u88 88),(R (R Z5653 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1912,(R Z6804 u88 88),Z1912,Z1912⟩,Z2897,(R (R Z4572 u36 36) u100 100)⟩,⟨⟨Z696,Z5819,Z696,Z696⟩,⟨Z2130,(R Z7159 u74 74),Z2130,Z2130⟩,(R u122 Z3208 122),Z4920⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6075,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2361,Z7774,Z2361,Z2361⟩,Z3412,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5299 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1455,Z6580,Z1455,Z1455⟩,(R (R (R Z2699 u84 84) u100 100) u114 114),Z3830⟩,⟨⟨(R u15 Z519 15),(R (R Z5711 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z6951 u88 88),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,(R u122 Z2994 122),Z4745⟩,⟨⟨(R u79 Z742 79),Z5858,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2235,(R Z7350 u94 94),Z2235,Z2235⟩,(R u127 Z3248 127),Z4979⟩,⟨⟨Z1023,(R (R Z6123 u74 74) u92 92),Z1023,Z1023⟩,Z2390,Z3522,(R (R Z5128 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5177,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,(R Z6250 u94 94),Z1167,Z1167⟩,Z2495,Z3618⟩,⟨⟨(R u79 Z341 79),(R (R Z5467 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1606,Z6644,Z1606,Z1606⟩,(R u63 Z2814 63),Z4080⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R (R Z5763 u36 36) u100 100),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨Z2040,Z7025,Z2040,Z2040⟩,Z3071,(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u15 Z763 15),(R Z5983 u92 92),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2316,(R (R Z7520 u88 88) u94 94),Z2316,Z2316⟩,(R u63 Z3272 63),(R (R Z5015 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5235 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1205 u22 22),(R Z6374 u88 88),(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u113 Z2537 113),Z3686⟩,⟨⟨Z379,Z5604,Z379,Z379⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6732 u74 74),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2872,Z4428⟩,⟨⟨(R u79 Z660 79),(R (R Z5779 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2084,(R (R Z7112 u74 74) u92 92),Z2084,Z2084⟩,(R u127 Z3163 127),Z4893⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6040,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2349,(R Z7665 u92 92),Z2349,Z2349⟩,Z3351,Z5043⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z5267 u84 84),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1400,(R Z6482 u92 92),Z1400,Z1400⟩,(R u113 Z2635 113),Z3762⟩,⟨⟨(R u1 Z426 1),(R (R Z5665 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1920 u102 102),(R Z6825 u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2907 u88 88),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z5827,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u44 Z2137 44),(R Z7311 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u122 Z3215 122),(R Z4926 u84 84)⟩,⟨⟨(R Z969 u81 81),Z6090,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z2365 38),Z7812,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3451,(R Z5069 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5309 u84 84),Z247,Z247⟩,⟨(R (R Z1495 u89 89) u94 94),Z6592,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R u113 Z2732 113),Z3861⟩,⟨⟨(R u79 Z544 79),(R (R Z5715 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z2004,(R Z6957 u88 88),Z2004,Z2004⟩,(R u122 Z3003 122),Z4757⟩,⟨⟨(R u79 Z746 79),Z5871,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2240 u108 108),Z7465,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3252 127),Z4987⟩,⟨⟨(R u86 Z1051 86),(R Z6140 u74 74),(R u86 Z1051 86),(R u86 Z1051 86)⟩,Z2397,Z3547,(R (R Z5138 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5186,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1180 u88 88),Z6287,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2503 u108 108),Z3633⟩,⟨⟨Z349,(R (R Z5471 u36 36) u100 100),Z349,Z349⟩,⟨Z1630,Z6664,Z1630,Z1630⟩,(R u127 Z2837 127),Z4108⟩,⟨⟨Z618,(R (R Z5767 u36 36) u100 100),Z618,Z618⟩,⟨Z2050,(R (R Z7057 u74 74) u94 94),Z2050,Z2050⟩,(R u122 Z3099 122),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u15 Z767 15),Z5999,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2327,(R Z7548 u88 88),Z2327,Z2327⟩,(R u127 Z3293 127),(R (R Z5019 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5243 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,(R Z6393 u88 88),Z1341,Z1341⟩,(R u49 (R u34 Z2547 34) 49),Z3706⟩,⟨⟨Z390,(R (R Z5610 u36 36) u100 100),Z390,Z390⟩,⟨Z1808,(R Z6765 u88 88),Z1808,Z1808⟩,Z2882,Z4488⟩,⟨⟨Z688,(R (R Z5783 u36 36) u100 100),Z688,Z688⟩,⟨(R Z2109 u33 33),(R (R Z7119 u74 74) u94 94),(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3175,Z4909⟩,⟨⟨Z922,(R Z6055 u92 92),Z922,Z922⟩,⟨(R u38 Z2353 38),(R Z7683 u92 92),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3357,Z5049⟩⟩,⟨⟨⟨Z194,(R (R (R Z5272 u36 36) u84 84) u100 100),Z194,Z194⟩,⟨Z1404,(R Z6499 u94 94),Z1404,Z1404⟩,Z2665,Z3793⟩,⟨⟨Z472,(R (R Z5671 u36 36) u100 100),Z472,Z472⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6881,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,(R Z2911 u88 88),Z4668⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z5843,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u44 (R u34 Z2147 34) 44),(R Z7317 u88 88),(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,(R u63 Z3234 63),(R Z4934 u84 84)⟩,⟨⟨Z978,Z6095,Z978,Z978⟩,Z2375,Z3462,Z5090⟩⟩,⟨⟨⟨(R u86 Z276 86),Z5443,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1504,Z6604,Z1504,Z1504⟩,(R u113 Z2744 113),Z3873⟩,⟨⟨(R u79 Z555 79),Z5735,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2015,(R Z6978 u92 92),Z2015,Z2015⟩,(R u122 (R Z3012 u114 114) 122),(R Z4773 u84 84)⟩,⟨⟨(R u79 Z750 79),Z5931,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 Z2246 44),(R (R (R Z7501 u88 88) u92 92) u94 94),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3258 127),Z4991⟩,⟨⟨(R u86 Z1058 86),(R Z6155 u74 74),(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2401,Z3578,(R (R Z5149 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5192,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1189,(R Z6306 u94 94),Z1189,Z1189⟩,(R u49 Z2511 49),Z3641⟩,⟨⟨Z365,Z5496,Z365,Z365⟩,⟨(R (R Z1655 u92 92) u94 94),Z6692,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,(R u127 Z2847 127),Z4168⟩,⟨⟨(R u79 Z645 79),(R (R Z5771 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2076,(R (R Z7088 u74 74) u88 88),Z2076,Z2076⟩,(R u63 Z3127 63),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u79 Z787 79),Z6015,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2338,(R Z7562 u88 88),Z2338,Z2338⟩,(R u127 Z3297 127),Z5034⟩⟩,⟨⟨⟨Z158,(R (R (R Z5248 u36 36) u84 84) u100 100),Z158,Z158⟩,⟨Z1351,(R (R Z6406 u89 89) u94 94),Z1351,Z1351⟩,(R u49 Z2610 49),Z3732⟩,⟨⟨(R Z400 u88 88),(R (R Z5616 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1815 u100 100),(R (R Z6795 u88 88) u94 94),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2886,Z4548⟩,⟨⟨Z692,(R (R Z5787 u36 36) u100 100),Z692,Z692⟩,⟨Z2115,(R (R Z7125 u74 74) u94 94),Z2115,Z2115⟩,(R Z3199 u58 58),Z4916⟩,⟨⟨Z960,Z6068,Z960,Z960⟩,⟨(R u38 Z2357 38),(R Z7706 u94 94),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3393,Z5053⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1414,(R Z6519 u94 94),Z1414,Z1414⟩,(R (R Z2694 u100 100) u114 114),Z3813⟩,⟨⟨(R Z484 u26 26),Z5704,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z6895 u74 74),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,(R u122 (R u113 Z2943 113) 122),Z4716⟩,⟨⟨(R u15 Z732 15),Z5849,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u108 108),(R Z7336 u92 92),(R (R (R Z2184 u74 74) u98 98) u108 108),(R (R (R Z2184 u74 74) u98 98) u108 108)⟩,(R u63 Z3241 63),(R (R Z4956 u36 36) u100 100)⟩,⟨⟨Z988,(R (R Z6114 u74 74) u88 88),Z988,Z988⟩,Z2381,Z3498,Z5099⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5454 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6618,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u38 Z2767 38),Z3879⟩,⟨⟨Z573,Z5740,Z573,Z573⟩,⟨Z2025,Z7001,Z2025,Z2025⟩,(R u127 Z3049 127),(R Z4781 u84 84)⟩,⟨⟨(R u79 Z754 79),(R Z5959 u74 74),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 Z2254 44),(R (R Z7506 u88 88) u92 92),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u127 Z3262 127),(R (R Z5002 u36 36) u100 100)⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z6163 u74 74),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,(R u63 (R u15 Z2421 15) 63),Z3595,(R (R Z5153 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20662 ok20662)
