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
private def s33182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260781) (lf 990906273405468720) (lf 57349)) (node (lf 10805780625) (lf 9298023790048298139676) (lf 10805780625) (lf 10805780625)) (node (lf 62128917192783) (lf 1004400582565707784) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 7453115184498247565320) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946296333) (lf 13826023502) (lf 8707908141265799938108) (lf 1946296333)) (node (lf 855780147877691534) (lf 1117009263874179112) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7986667591) (lf 1004400583371014164) (lf 7986667591) (lf 7986667591)) (node (lf 16980599003) (lf 666609713886167052) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190542357) (lf 116557896908816) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279021593) (lf 136351656640566) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890977949) (lf 114355585286192) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050817) (lf 7305676346494193844244) (lf 17249050817) (lf 17249050817))) (node (node (lf 1286173) (lf 7822284261949826400280) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 138552693194836) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 122608163913788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309881) (lf 1044926379994775590) (lf 3309881) (lf 3309881)))) (node (node (node (lf 73733) (lf 3391869) (lf 8707709977384637136946) (lf 73733)) (node (lf 127005338427527) (lf 8265123215508996046876) (lf 127005338427527) (lf 127005338427527)) (node (lf 131956429430928) (lf 105012488208392) (lf 131956429430928) (lf 131956429430928)) (node (lf 7852679219) (lf 747672308155727880) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 1117010368419266646) (lf 8707854109065387671632) (lf 13892706443)) (node (lf 1466419) (lf 8855274920576303972398) (lf 1466419) (lf 1466419)) (node (lf 6510256153) (lf 1004423673115541524) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672121417788) (lf 846753699786522636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 9298167898639304491024) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 136351925076026) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 860290894866645042) (lf 778331) (lf 778331)) (node (lf 3227913) (lf 1062930883168043028) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 8265069170114444247064) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 7896161339924160348238) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 990902975072010314) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 828755793683021866) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 878307490654584856) (lf 8707908135768241799218) (lf 13355901063)) (node (lf 57728185999369) (lf 12214255656) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953375891) (lf 1004400582834143244) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 6936777487219280986120) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429036952849072136) (lf 7084252365015470014480) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1466517) (lf 136351119769646) (lf 1466517) (lf 1466517)) (node (lf 138003542139083) (lf 1004411579695415334) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 7674674273965792755724) (lf 1007711) (lf 1007711))) (node (node (lf 31337759285257) (lf 837753097467265048) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548475) (lf 136352327729216) (lf 1548475) (lf 1548475)) (node (lf 1153045214564843680) (lf 891813887665029176) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424537) (lf 8560117993903508357140) (lf 3424537) (lf 3424537))) (node (node (lf 188431) (lf 9298275989428408090648) (lf 188431) (lf 188431)) (node (lf 663627) (lf 8265123246295321624660) (lf 663627) (lf 663627)) (node (lf 16175177963) (lf 114356994695248) (lf 16175177963) (lf 16175177963)) (node (lf 3539279) (lf 909824986230177840) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10201727113) (lf 878307492130979886) (lf 8117513249515194957880) (lf 10201727113)) (node (lf 1941675) (lf 1008911876090232872) (lf 1941675) (lf 1941675)) (node (lf 761941) (lf 990868890211549196) (lf 761941) (lf 761941)) (node (lf 8121032761) (lf 8117414143935113560072) (lf 8121032761) (lf 8121032761))) (node (node (lf 1543675923) (lf 7895990169053459496976) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 9298276001523035996206) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 1044940128319766570) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 8707800028486463782924) (lf 1958079) (lf 1958079))) (node (node (lf 828750302635262088) (lf 9297942723055982067736) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516155) (lf 9298167925027583557696) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 101162855161912) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 8117504222524730900500) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 9297942725255005323292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929432590) (lf 9298276025712291807322) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 122610311397468) (lf 16040911023) (lf 16040911023)) (node (lf 3473761) (lf 909830483788398640) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155655) (lf 3482023) (lf 1062964968028782640) (lf 155655)) (node (lf 15100813457) (lf 123155772080156) (lf 15100813457) (lf 15100813457)) (node (lf 6510223377) (lf 891787499385962504) (lf 6510223377) (lf 6510223377)) (node (lf 141303419347153) (lf 8559919828922833928200) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10537246859) (lf 15033983072) (lf 1062958371496099910) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 1135026961187029032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 860290892853379092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 7453151215494289850380) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046450943836164) (lf 131951059927056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 9298276005921082507318) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 120952655151152) (lf 139103322218709) (lf 139103322218709)) (node (lf 17248952545) (lf 8117333085738890510356) (lf 17248952545) (lf 17248952545))) (node (node (lf 51131384569877) (lf 9150449835259330035736) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 136353804124246) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 945864779774967878) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522875) (lf 801732000922091558) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 8117459203021131530290) (lf 1006706695)) (node (lf 126455515504774) (lf 9298239962830412316700) (lf 126455515504774) (lf 126455515504774)) (node (lf 47834460741651) (lf 666609717040283660) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315731) (lf 765686706665242632) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 5756068777307456864272) (lf 990907374527807570) (lf 7600842263877932630150)) (node (lf 11289920813158002606098) (lf 7822284274044454305838) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1549291054145634328) (lf 1062954525352886292) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224653501) (lf 1044912086343614476) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268893331) (lf 6420169582758764707864) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 9298113878533520130106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 1004411580500721714) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 7674647256766074994708) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730829) (lf 8855392002071987912728) (lf 121508719730829) (lf 121508719730829)) (node (lf 6107553867) (lf 9298113889528636407886) (lf 6107553867) (lf 6107553867)) (node (lf 15906726059) (lf 1044957722653294666) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 1044928579018031146) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541129293829) (lf 963877532842246168) (lf 8117414170323392626744) (lf 22541129293829)) (node (lf 10994736881380318601250) (lf 1116992771199516712) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8043744303020015894674) (lf 860290892316508172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 8117369107938839773192) (lf 16712130775) (lf 16712130775))) (node (node (lf 114908697059465) (lf 819734300642836496) (lf 114908697059465) (lf 114908697059465)) (node (lf 103366442500244) (lf 9150539919346505515054) (lf 103366442500244) (lf 103366442500244)) (node (lf 9224371956933029675210) (lf 1062972118746890278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 828739305035202572) (lf 2105591) (lf 2105591))) (node (node (lf 3825410057) (lf 963853888912687128) (lf 3825410057) (lf 3825410057)) (node (lf 16980091067) (lf 7896161332227578953792) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 1004413779926663224) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 7453331363877431509012) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 864776894657396764) (lf 1319055) (lf 1319055)) (node (lf 7315628107) (lf 9150593983432754987092) (lf 7315628107) (lf 7315628107)) (node (lf 1957999) (lf 1044957723190165586) (lf 1957999) (lf 1957999)) (node (lf 3178841) (lf 1062947375842476080) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9597722763) (lf 1080971124630487086) (lf 990893080876646456) (lf 9597722763)) (node (lf 1548429) (lf 13825065000) (lf 1548429) (lf 1548429)) (node (lf 7852433429) (lf 1044957718492545036) (lf 7852433429) (lf 7852433429)) (node (lf 140754200477928) (lf 8560199052099731406856) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5570453523) (lf 100065222246416) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 9297996782744185028662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 93466273767466) (lf 6510321749) (lf 6510321749)) (node (lf 8658067569) (lf 8707854071681992327180) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959644179) (lf 7822239225953552613400) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 116562057658446) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1004413780195098684) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 8117513229723985657876) (lf 3326251) (lf 3326251))) (node (node (lf 4362346525) (lf 9150404801462079504412) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967751) (lf 122609640030271) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 127556167565416) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162467) (lf 1044938474622779440) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1062977062656868400) (lf 1204359)) (node (lf 417827) (lf 8043708243428550230044) (lf 417827) (lf 417827)) (node (lf 123709085573265) (lf 936823495659749384) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587536) (lf 666607514862911496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3154255887) (lf 963883583041880142) (lf 8560235117180634153034) (lf 3154255887)) (node (lf 35737416622097) (lf 1117024657037197352) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798001593970114710) (lf 1004413777510744084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 8559955859918876213260) (lf 2072701) (lf 2072701))) (node (node (lf 117108257235091) (lf 8043708236831480463376) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622809) (lf 8265006138411358617658) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520916) (lf 129749620351024) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3187075) (lf 801722100888240148) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 117657945423896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468220762757849094) (lf 136354072559706) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136905372803303) (lf 1062958370959122502) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 8117396146029278461990) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 878297594512916496) (lf 909824989048946738) (lf 4765048839)) (node (lf 26940786663433) (lf 864786790262095912) (lf 26940786663433) (lf 26940786663433)) (node (lf 12470512453668838203410) (lf 1004393985764278284) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727597867093) (lf 801715503818473480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175837705) (lf 7084234350616960499728) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308953267) (lf 9150449847353957941294) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248956256280) (lf 122605479559188) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153060609606779068) (lf 7305712370893166362636) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12282159251) (lf 85772107743256) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 9298239979323086733370) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321745) (lf 1044940128856637490) (lf 6510321745) (lf 6510321745)) (node (lf 3457297) (lf 8707664924895688933396) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939724) (lf 8855401009271242670104) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120410416439435) (lf 8855419053356566134862) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 111058459811914) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 8707664936990316838954) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061028098481635332) (lf 13087506460) (lf 7674755362948341383224) (lf 9740061028098481635332)) (node (lf 11745452171) (lf 954865381221548072) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 1004411577950584844) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 6936804508817045258248) (lf 16577781975) (lf 16577781975))) (node (node (lf 114909770817673) (lf 954842291477217296) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407855654) (lf 8265123225404600696878) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 105014769352746) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 7674755338759085572108) (lf 2056439) (lf 2056439))) (node (node (lf 88520954912905) (lf 1134990677302902808) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559197) (lf 9298113881832055013440) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 945857083193573432) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 8707709960891962720276) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 1080949679992406044) (lf 1269903) (lf 1269903)) (node (lf 663565) (lf 8265123247394833252438) (lf 663565) (lf 663565)) (node (lf 7449731119) (lf 122609640308818) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 909828284765110320) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11476787339) (lf 1008913531129298998) (lf 8117477222917199183932) (lf 11476787339)) (node (lf 129754989936780) (lf 15033172008) (lf 129754989936780) (lf 129754989936780)) (node (lf 7852433429) (lf 105012756643852) (lf 7852433429) (lf 7852433429)) (node (lf 1153058410315186360) (lf 8707809033486695284744) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 7822257235954015617040) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 8855301946572114755638) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321693) (lf 105015977410608) (lf 6510321693) (lf 6510321693)) (node (lf 8658034785) (lf 6789149498030877360148) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550643867) (lf 9297978751853001097240) (lf 12550643867) (lf 12550643867)) (node (lf 35738222010417) (lf 131955220676686) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577798375) (lf 990896933999181884) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 8707908119275567382548) (lf 3162419) (lf 3162419))) (node (node (lf 6509830169) (lf 8264979100320919928860) (lf 6509830169) (lf 6509830169)) (node (lf 8191291231262545068174) (lf 666607518017028104) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129454063665) (lf 129750157590623) (lf 62129454063665) (lf 62129454063665)) (node (lf 3342691) (lf 1044943972181000240) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 7305757427780161077298) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 8265096193911231774748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123159329751184) (lf 1044909887320743944) (lf 123159329751184) (lf 123159329751184)) (node (lf 1990771) (lf 7748299118475156291592) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 1117009268907638868) (lf 8707854105766852788298) (lf 9731956871)) (node (lf 62126769446953) (lf 8264961095818015064110) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967255) (lf 945837291984273428) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366077) (lf 7674593209172499939340) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108525703317) (lf 8855401004873196158992) (lf 117108525703317) (lf 117108525703317)) (node (lf 33539064487979) (lf 116560715481146) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 7785406512) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326211) (lf 909808493555744788) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 136349643374616) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 138553498501216) (lf 127008023109831) (lf 127008023109831)) (node (lf 16644907238) (lf 122608835002438) (lf 16644907238) (lf 16644907238)) (node (lf 3506497) (lf 7674755353052736733222) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 1008913528579162128) (lf 8560235103986494619698) (lf 13355786375)) (node (lf 57727112241161) (lf 1116988373152940072) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361361107) (lf 76972189679628) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724918087124272316500) (lf 936823494652854280) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82208726765350394861289480) (lf 8855121781696298680336) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1089973376620322962) (lf 117659421818926) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357895706) (lf 1004400584578973734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 8707664920497642422284) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 9150287705672744402968) (lf 14429905047) (lf 14429905047)) (node (lf 1423172670715281436) (lf 117660629778496) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1153045214564942032) (lf 105015306780722) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227925) (lf 7453313349478921994260) (lf 3227925) (lf 3227925))) (node (node (lf 270351) (lf 8855446045267516456984) (lf 270351) (lf 270351)) (node (lf 981897982089117834) (lf 9298167932724164952142) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930661) (lf 990906273606893648) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359055) (lf 8560226092389193351210) (lf 3359055) (lf 3359055)))) (node (node (node (lf 83572548509830) (lf 107214061027368) (lf 8117504242315940200504) (lf 83572548509830)) (node (lf 15771984011) (lf 1135009369000722472) (lf 15771984011) (lf 15771984011)) (node (lf 64327672045651) (lf 936825694683004940) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 8560117987306438590472) (lf 2039929) (lf 2039929))) (node (node (lf 936836693155233932) (lf 1134986279256391696) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107957927) (lf 9150593962542034059310) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1004411579963850794) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 8707773006888699510796) (lf 2023663) (lf 2023663))) (node (node (lf 720660063086346376) (lf 7895990173451506008088) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2072765) (lf 8265123235300205346880) (lf 2072765) (lf 2072765)) (node (lf 133056612319426) (lf 1044936275599810616) (lf 133056612319426) (lf 133056612319426)) (node (lf 3260711) (lf 8560199058696801173524) (lf 3260711) (lf 3260711))) (node (node (lf 1564823) (lf 7084333436405832597532) (lf 1564823) (lf 1564823)) (node (lf 12249124504285802479628) (lf 9298239994716249522262) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175194287) (lf 1062970465587028060) (lf 16175194287) (lf 16175194287)) (node (lf 3318163) (lf 1044936275599491120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624500363) (lf 1116999922454822970) (lf 8560226102284798001212) (lf 13624500363)) (node (lf 25841409253391) (lf 1008919572671741992) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295908500) (lf 1004393986301149204) (lf 14295908500) (lf 14295908500)) (node (lf 8389615675) (lf 8707908112678497615880) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 8265006115321614434320) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 117659958689846) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 111063492804656) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 747678909788897300) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627467) (lf 8855274908481676066840) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268019740704) (lf 119860995244116) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911015) (lf 1044938474623066172) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 828753594659766310) (lf 3326259) (lf 3326259))) (node (node (lf 10805813401) (lf 7822284264148849655836) (lf 10805813401) (lf 10805813401)) (node (lf 1712209) (lf 1004393985495842824) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991998988336) (lf 630578717843881992) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3309929) (lf 1044946171204288560) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 1044949469739221040) (lf 155653)) (node (lf 12953329817) (lf 116558702215196) (lf 12953329817) (lf 12953329817)) (node (lf 53331750412305) (lf 860288693024784392) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074449) (lf 7674476113383164837896) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887580933094851559428) (lf 14228676692) (lf 1044938475428446268) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 1135023662652096552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 860288693830090772) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 6567707499954620760076) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 117657408552976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11511308765289750265880) (lf 138550679928886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053766869) (lf 122609505796144) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249018097) (lf 7453250299084138692628) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537051025429) (lf 7896071238244798824472) (lf 33537051025429) (lf 33537051025429)) (node (lf 1153027620231119008) (lf 119861129461846) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 909835982755938374) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 1062940778772693030) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106501) (lf 3416479) (lf 846774594265645106) (lf 106501)) (node (lf 127005875298439) (lf 9298140883638609985564) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728595) (lf 74774576095240) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 6789149491433807593480) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 1008926176385433690) (lf 8707908152260916215888) (lf 11745222791)) (node (lf 32439284424723) (lf 9150422825756193669166) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120868889) (lf 1044940126843371540) (lf 8120868889) (lf 8120868889)) (node (lf 139105067180253) (lf 909804095509233676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691192343) (lf 9150666003643397701648) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 138550948364346) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 846774592856358962) (lf 778327) (lf 778327)) (node (lf 3260681) (lf 81371645476884) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 9150512885654113337368) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035945575395639430) (lf 8043735292514105196622) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 1004423676739420234) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 846770192460939306) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 1044932977870307378) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 954863182198259752) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 133605092909203) (lf 860288693293219852) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 7453286321284087955464) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849055752) (lf 85771570872336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548473) (lf 138550143057966) (lf 1548473) (lf 1548473)) (node (lf 121510733373595) (lf 1004418176765280294) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 8117396131735627300876) (lf 974959) (lf 974959))) (node (node (lf 1677893641) (lf 864774695634141208) (lf 1677893641) (lf 1677893641)) (node (lf 12685107357) (lf 138551351017536) (lf 12685107357) (lf 12685107357)) (node (lf 843877) (lf 1004411580903374904) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 8707691946493453205524) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614215221262) (lf 783712100156768284) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 761931) (lf 9150566961834990714964) (lf 761931) (lf 761931)) (node (lf 16980484331) (lf 122609506091088) (lf 16980484331) (lf 16980484331)) (node (lf 3162451) (lf 936846584397054000) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1138699) (lf 13087653934) (lf 945857084602859576) (lf 1138699)) (node (lf 12684976269) (lf 1080969471201902632) (lf 12684976269) (lf 12684976269)) (node (lf 7852499029) (lf 1004423672578670604) (lf 7852499029) (lf 7852499029)) (node (lf 113643749955258445950943288) (lf 8560136001704948105224) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1812111379) (lf 8264925050528321617936) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 7084387493895012302902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 1062954526829281322) (lf 8389369947) (lf 8389369947)) (node (lf 1827007) (lf 936825696092291084) (lf 1827007) (lf 1827007))) (node (node (lf 1269787) (lf 6863008534118911098904) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 9150666030031676768320) (lf 516151) (lf 516151)) (node (lf 893029) (lf 122607895478328) (lf 893029) (lf 893029)) (node (lf 3195179) (lf 8560226080294565445652) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 7084369465202851627036) (lf 1318945) (lf 1318945)) (node (lf 114912858300615) (lf 9150666047623862812768) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 1062977068226936936) (lf 16040714415) (lf 16040714415)) (node (lf 3490145) (lf 936852081955274800) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3506545) (lf 115456506216496) (lf 155659)) (node (lf 15101075617) (lf 131951865233436) (lf 15101075617) (lf 15101075617)) (node (lf 7583965201) (lf 1004411577682149384) (lf 7583965201) (lf 7583965201)) (node (lf 141303419314385) (lf 8707493781512778776584) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537279629) (lf 16107724912) (lf 8117504252211544850506) (lf 10537279629)) (node (lf 35737416622121) (lf 1080987063388209192) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917328870719638) (lf 891794096455729172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 7674512144379207122956) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046451145187332) (lf 136349106503696) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 136901614297241) (lf 105565599039546) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709890928797) (lf 122610311200816) (lf 123709890928797) (lf 123709890928797)) (node (lf 17248952513) (lf 8560054943508725055508) (lf 17248952513) (lf 17248952513))) (node (node (lf 51131384569869) (lf 9298023787849274884120) (lf 51131384569869) (lf 51131384569869)) (node (lf 178127595274244) (lf 138552827412566) (lf 178127595274244) (lf 178127595274244)) (node (lf 13282196222757368004648) (lf 1004418178912763974) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178813) (lf 6936804525309719674918) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 891810590539431986) (lf 1543577607)) (node (lf 126456052375686) (lf 9298275991627431346204) (lf 126456052375686) (lf 126456052375686)) (node (lf 12470512453668972429395) (lf 1004384090159480844) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16846315699) (lf 7674611221371986198536) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 684626310882066448) (lf 1062964968565866578) (lf 1187857)) (node (lf 11289920815357025861650) (lf 7896071250339426730030) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12691900407449786155032) (lf 1062930883168428052) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 139104127525053) (lf 1062926485121531916) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893319) (lf 6715317487938654404632) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 8265123232001670463546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 936846585403932722) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 7748434233061047418900) (lf 3375377) (lf 3375377))) (node (node (lf 6936696433977169445004) (lf 9150539907251877609496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7181295691) (lf 8265105228598277226574) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 1062960575552520266) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 1062942977795948586) (lf 3162439) (lf 3162439)))) (node (node (node (lf 22541666230281) (lf 981891931351760920) (lf 8560136028093227171896) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 1135007169977434152) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929188018558074372242) (lf 846753702135431180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 8560090965708674318344) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520417976457) (lf 837748699420753936) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 8265105211006091182126) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 105014501474342) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 7674692288364302270476) (lf 2105583) (lf 2105583))) (node (node (lf 84626873552489231146975240) (lf 1008889885857480728) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581245) (lf 8265096213702441074752) (lf 1581245) (lf 1581245)) (node (lf 13060808272824844976162) (lf 936853738202202168) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3408159) (lf 7674692292762348781588) (lf 3408159) (lf 3408159))) (node (node (lf 1564833) (lf 10469310492) (lf 1564833) (lf 1564833)) (node (lf 7315480589) (lf 9298167936022699835476) (lf 7315480589) (lf 7315480589)) (node (lf 7584211023) (lf 1062964968028889170) (lf 7584211023) (lf 7584211023)) (node (lf 3211609) (lf 97864319909936) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10403029131) (lf 878307492667850806) (lf 8707908139066776682552) (lf 10403029131)) (node (lf 1941693) (lf 14227767336) (lf 1941693) (lf 1941693)) (node (lf 7852499029) (lf 1062954524816015372) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315186360) (lf 8707773004689676255240) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10134659219) (lf 9150404794865009737744) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 105565330604086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 105015306240048) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 1044912087149379596) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 8264961083723387158552) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 117661569302606) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 936853738470637628) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 8707809040083765051412) (lf 3359023) (lf 3359023))) (node (node (lf 6509830173) (lf 7084387479601361141788) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 860264503768612872) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 127551134302303) (lf 62129722695761) (lf 62129722695761)) (node (lf 3195235) (lf 1062952873400696880) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 127551134302256) (lf 1597575)) (node (lf 1368103) (lf 8265069172313467502620) (lf 1368103) (lf 1368103)) (node (lf 132505178595473) (lf 945830694914506760) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731837136) (lf 6789068426640514777096) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5301739535) (lf 1008919579315667022) (lf 8707809069770579001418) (lf 5301739535)) (node (lf 62126769446959) (lf 1135039055815114792) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510272597) (lf 936830092729516052) (lf 6510272597) (lf 6510272597)) (node (lf 68727732084845) (lf 8707529812508821061644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312403) (lf 9150512881256066826256) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184537) (lf 8855301948771138011194) (lf 136902151184537) (lf 136902151184537)) (node (lf 1008927827197329564) (lf 129755190755376) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195139) (lf 828743699055116308) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280076) (lf 119856968712216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468229558850871302) (lf 138553095848026) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 136355549880550) (lf 1062972120894373958) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408193) (lf 8560118003799113007142) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 8560226096787239862322) (lf 9597689991)) (node (lf 57727649128487) (lf 11677319208) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410953392339) (lf 860280996711710732) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 828737101985349640) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 44531361882121) (lf 83572547584016) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550824083) (lf 9298023799943902789678) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 860280998456541222) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 7748434228663000907788) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 7822122132363240767512) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 9298276008120105762874) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 1044957721042681906) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490065) (lf 801722105317441556) (lf 3490065) (lf 3490065))) (node (node (lf 8117414155484147122316) (lf 9150548914451132366872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129206509461643) (lf 9150566958536455831630) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 122609103437898) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 801734199945347114) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061028098951421958) (lf 963877533110681628) (lf 8117477220718175928376) (lf 9740061028098951421958)) (node (lf 15772016811) (lf 1008908577555300392) (lf 15772016811) (lf 15772016811)) (node (lf 696403) (lf 909832137485139980) (lf 696403) (lf 696403)) (node (lf 16577781943) (lf 7453313342881852227592) (lf 16577781943) (lf 16577781943))) (node (node (lf 720655664502898824) (lf 1008885487810969616) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 9150566940944269787182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 860285396771553322) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 7748542315054057996300) (lf 2056431) (lf 2056431))) (node (node (lf 101715094446217) (lf 6715398552731947221016) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123837) (lf 8265105220901695832128) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 990896933730746424) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 846758101591228436) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 1116978477548240924) (lf 1564827) (lf 1564827)) (node (lf 893021) (lf 8855446079352376918102) (lf 893021) (lf 893021)) (node (lf 16175194347) (lf 1044956072647655516) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 936849882931986480) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624270987) (lf 1116999922186387510) (lf 8560199080687033729084) (lf 13624270987)) (node (lf 1433647) (lf 16107044904) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 76973599350796) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200363192) (lf 945830696323792904) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 12013723795) (lf 105562780467216) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 9150449851752004452406) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 122608163455024) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 6936723450620822208532) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 7084387477402337886232) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241712) (lf 136353267253326) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638257863) (lf 990895278490615868) (lf 15638257863) (lf 15638257863)) (node (lf 3227955) (lf 1044916485195890708) (lf 3227955) (lf 3227955))) (node (node (lf 4362346513) (lf 8855274910680699322396) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092566125297806) (lf 1004384089891045384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991999184976) (lf 129757338304620) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3178857) (lf 1062958370958917680) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 106662426919046) (lf 3187075) (lf 7674692309255023198258) (lf 106662426919046)) (node (lf 88859811120682653817520134) (lf 9150539909450900865052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131955422773392) (lf 1044957718224109576) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986913395) (lf 8117233999950018412552) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745239183) (lf 981902379597906006) (lf 8707908148962381332554) (lf 11745239183)) (node (lf 62125695639569) (lf 9297978763947629002798) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510272537) (lf 1004418175557320724) (lf 6510272537) (lf 6510272537)) (node (lf 68727329235005) (lf 8560036924712169029644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14295441557) (lf 9298122862643030704144) (lf 14295441557) (lf 14295441557)) (node (lf 94902964506261946789871642) (lf 119859250413626) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135030266232471708) (lf 860288695843356722) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3350935) (lf 936830091722620948) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 138548666662936) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 136355548954736) (lf 118211393151111) (lf 118211393151111)) (node (lf 16644964585) (lf 936859779543466058) (lf 16644964585) (lf 16644964585)) (node (lf 3522881) (lf 8560199068592405823526) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 878287699444989976) (lf 8560280139982768406578) (lf 11208351879)) (node (lf 31339370061833) (lf 1135002771930857512) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410819158163) (lf 122604942131212) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936101522781798484) (lf 1044909887320358920) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907356971112272592904) (lf 9150269686876188377104) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515699) (lf 119858445107246) (lf 1515699) (lf 1515699)) (node (lf 121510733439179) (lf 860288695038050342) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 801717707270930444) (lf 1056879) (lf 1056879))) (node (node (lf 1253401) (lf 9297861658262689251352) (lf 1253401) (lf 1253401)) (node (lf 1423205656265465914) (lf 119859653066816) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1013431976714698912) (lf 122607492825138) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277077) (lf 7674674278363839266836) (lf 3277077) (lf 3277077))) (node (node (lf 778273) (lf 9150593950447406153752) (lf 778273) (lf 778273)) (node (lf 1053955576127045770) (lf 9150666037728258162766) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 1044949469739343952) (lf 8389533805) (lf 8389533805)) (node (lf 3408207) (lf 1062942978333311018) (lf 3408207) (lf 3408207)))) (node (node (node (lf 83572548509830) (lf 107215269134376) (lf 8560226100085774745656) (lf 83572548509830)) (node (lf 1053944579064422538) (lf 12885426216) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7852433491) (lf 945860934504169484) (lf 7852433491) (lf 7852433491)) (node (lf 8121131113) (lf 8707691939896383438856) (lf 8121131113) (lf 8121131113))) (node (node (lf 936836693155233928) (lf 6862972500923845558288) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107957911) (lf 9298167915131978907694) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 945860936517435434) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 909804098328018956) (lf 2023647) (lf 2023647))) (node (node (lf 828750302635278484) (lf 8264925054926368129048) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16980091037) (lf 9298140903429819285568) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 1062954527768805432) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 8707773011286746021908) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 95667980976156) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 8855446081551400173658) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1062972122370768988) (lf 16040943823) (lf 16040943823)) (node (lf 3375457) (lf 1062950674377408560) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 8707800054874742849596) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 1117005965339246632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14765695124) (lf 860280997248581652) (lf 14765695124) (lf 14765695124)) (node (lf 8255135803) (lf 1044909888126124040) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 9150449830861283524624) (lf 14161436819) (lf 14161436819)) (node (lf 35737953443865) (lf 119858981978166) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369885) (lf 122609103093808) (lf 8389369885) (lf 8389369885)) (node (lf 17249050873) (lf 765693303735009300) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111115) (lf 9150422813661565763608) (lf 14698111115) (lf 14698111115)) (node (lf 869299194305118368) (lf 123159530176596) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781959) (lf 1062954528037240892) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 846767993437683750) (lf 3424567) (lf 3424567))) (node (node (lf 10805813393) (lf 8265006121918684200988) (lf 10805813393) (lf 10805813393)) (node (lf 6510223439) (lf 860280996443275272) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991730552880) (lf 6567671468958578475016) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342697) (lf 1062960569982206000) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 1062963868517138480) (lf 286725)) (node (lf 15100813465) (lf 117658213859356) (lf 15100813465) (lf 15100813465)) (node (lf 62127843434513) (lf 828737104602660872) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 7748263089678137262088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321394720907) (lf 14362894422) (lf 1062952873937961020) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 1008923970718318632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 828743701672427540) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 6789068428839538032652) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046451145187346) (lf 119856431841296) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12953526455) (lf 9150539923744552026166) (lf 12953526455) (lf 12953526455)) (node (lf 121510733455517) (lf 115461539381296) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018081) (lf 7674611227969055965204) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537050976269) (lf 8265006119719660945432) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 123159664394326) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 1004413780866187334) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 91267250126886) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3506557) (lf 7453376416366379712562) (lf 172037)) (node (lf 100067236438150) (lf 9150593952646429409308) (lf 100067236438150) (lf 100067236438150)) (node (lf 50033618231379) (lf 122604674252808) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 8560036922513145774088) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 1117012567442522202) (lf 1044949470544724048) (lf 13892706439)) (node (lf 63225878470707) (lf 9297996778346138517550) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120967193) (lf 1044916484390510612) (lf 8120967193) (lf 8120967193)) (node (lf 139105067180221) (lf 936825693676109836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838675991) (lf 9298239956233342550032) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 8265096210403906191418) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 1004406082942500914) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 6936777493816350752788) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 7896161310237346398232) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 8265096221399022469198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 1044946177043005514) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 909820588183650346) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 927848735823216664) (lf 1062947376379822130) (lf 7305658333200028598407)) (node (lf 1400875) (lf 1008906378532012072) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 828739303625916428) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 7674647250169005228040) (lf 16712130803) (lf 16712130803))) (node (node (lf 79724190736521) (lf 7822122127965194256400) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515669) (lf 9150512897748741242926) (lf 1515669) (lf 1515669)) (node (lf 138003407855819) (lf 990883183862710310) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 8560117989505461846028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3825410069) (lf 10200875032) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 8043708263219759530048) (lf 16980091067) (lf 16980091067)) (node (lf 942181) (lf 909832140437930040) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 828743703081713684) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 819740897712603164) (lf 1319067) (lf 1319067)) (node (lf 893003) (lf 9298140914424935563348) (lf 893003) (lf 893003)) (node (lf 16980517101) (lf 1044950575089516626) (lf 16980517101) (lf 16980517101)) (node (lf 3195219) (lf 990889780730806320) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2885787659) (lf 963877534318641198) (lf 8560280143281303289912) (lf 2885787659)) (node (lf 15906349227) (lf 1116998268757737512) (lf 15906349227) (lf 15906349227)) (node (lf 958549) (lf 1044940126306500620) (lf 958549) (lf 958549)) (node (lf 136905775456441) (lf 8707709954294892953608) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422724115) (lf 9150368766067990708240) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 102266795671606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 1062972119015325738) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 8707809035685718540300) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 7084369463003828371480) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 9298239982621621616704) (lf 516143) (lf 516143)) (node (lf 958565) (lf 1004411581171810364) (lf 958565) (lf 958565)) (node (lf 3244331) (lf 8707800032884510294036) (lf 3244331) (lf 3244331))) (node (node (lf 2214830105) (lf 100066027552796) (lf 2214830105) (lf 2214830105)) (node (lf 131405666967755) (lf 9298240000213807661152) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855513644349823500462) (lf 1062977062656868447) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3514795) (lf 945859281344233520) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9518673074317735018500) (lf 3539313) (lf 1062970465587003440) (lf 9518673074317735018500)) (node (lf 319523) (lf 136349911810076) (lf 319523) (lf 319523)) (node (lf 62128917192721) (lf 909801897895477256) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107210014928) (lf 630578722407284744) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 85771571798154) (lf 16644595832) (lf 8560226109981379395658) (lf 85771571798154)) (node (lf 26941189333009) (lf 1117015860944044072) (lf 26941189333009) (lf 26941189333009)) (node (lf 1108007568553951382) (lf 909832138022010900) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 7748299120674179547148) (lf 16846119099) (lf 16846119099))) (node (node (lf 86321931657363) (lf 138548129792016) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 7822284280641524072506) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 127556167467056) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248821441) (lf 8707628896098669903892) (lf 17248821441) (lf 17248821441))) (node (node (lf 85835946946058649289785356) (lf 113259898847256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 123159932829786) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 990900776048754758) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3244349) (lf 7453313359374526644262) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 8560199075189475590194) (lf 2617319431)) (node (lf 1035927981531652230) (lf 819750793317302312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12470404365078758055954) (lf 860278797688422412) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16309182643) (lf 8707628889501600137224) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898509) (lf 6420151563962208682000) (lf 1044956067614490716) (lf 44531361898509)) (node (lf 12550856883) (lf 8043645202929371578414) (lf 12550856883) (lf 12550856883)) (node (lf 1549304248285167640) (lf 1062972117538930708) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1153060609606910172) (lf 76973598965772) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282175639) (lf 6862891440528599253016) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 9150593969139103825978) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 1004417078058942514) (lf 1827023) (lf 1827023)) (node (lf 3408145) (lf 8117369114535909539860) (lf 3408145) (lf 3408145))) (node (node (lf 8117288054694580748428) (lf 9298113859841822457880) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519692063694858) (lf 8855401038958056620110) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943787) (lf 1062960569982378058) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 93466273382442) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9739988966106397196292) (lf 1008913529116033048) (lf 8707709980683172020280) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 864793387331960872) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206032956583854226) (lf 1004406080392364044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 8707664918298619166728) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697043081) (lf 864770297587630096) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 8855401021365870575662) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 91267250511910) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 7453376395475658784780) (lf 2105567) (lf 2105567))) (node (node (lf 84122774184073) (lf 1080947480969150488) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 8855392024062220468288) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 936849883938816056) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 8117414150532183326740) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 954848888546983964) (lf 1826977) (lf 1826977)) (node (lf 761937) (lf 9298239993616737894484) (lf 761937) (lf 761937)) (node (lf 7584210991) (lf 1062972121699680338) (lf 7584210991) (lf 7584210991)) (node (lf 3277145) (lf 846777889042399280) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11476770955) (lf 13087719478) (lf 1062950674914705464) (lf 11476770955)) (node (lf 1941645) (lf 14362001448) (lf 1941645) (lf 1941645)) (node (lf 6241820693) (lf 1062926485121916940) (lf 6241820693) (lf 6241820693)) (node (lf 140754200477880) (lf 909801899304763400) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10403094675) (lf 7084387473004291375120) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 7822284278442500816950) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 105015708942384) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067521) (lf 1062926485658894348) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 8855256894083166552088) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 119860592590926) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 936852082962071612) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 945837293393559572) (lf 3506479) (lf 3506479))) (node (node (lf 2214797329) (lf 102265050841116) (lf 2214797329) (lf 2214797329)) (node (lf 113813078204559) (lf 630578720997998600) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 127558315049064) (lf 62129722695729) (lf 62129722695729)) (node (lf 3260771) (lf 103361878130736) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 129750157590576) (lf 1204363)) (node (lf 30239724216359) (lf 7896161312436369653788) (lf 30239724216359) (lf 30239724216359)) (node (lf 132506252353681) (lf 990866691188293640) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731804368) (lf 6936642379230459625480) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5301985295) (lf 963886881576763476) (lf 945866980207509578) (lf 5301985295)) (node (lf 62125695688721) (lf 1135043453861691432) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120885333) (lf 1004417076045676564) (lf 8120885333) (lf 8120885333)) (node (lf 70926889558125) (lf 666609718449569804) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14295408787) (lf 8855391997673941401616) (lf 14295408787) (lf 14295408787)) (node (lf 1116998273120780440) (lf 9150449853951027707962) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9298167940976811344028) (lf 129757338239024) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3219847) (lf 846758097833033748) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663780156267462668) (lf 123155503644696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1468229559387742214) (lf 131956428636256) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136355549880550) (lf 108864469893190) (lf 136355549880550) (lf 136355549880550)) (node (lf 3440961) (lf 8707691956389057855526) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 954870333050617872) (lf 8707800049377184710706) (lf 10134560903)) (node (lf 31338833174537) (lf 954858784151683112) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092925651) (lf 765688908842614796) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 846751500763267080) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44533509398541) (lf 7822104113566684741648) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308986035) (lf 113261375242286) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 105014500917286) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139548160517701820) (lf 8117369110137863028748) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12282159239) (lf 8264843990133075312664) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 113262583201856) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474257) (lf 1062954527366152242) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522833) (lf 6936804515414115024916) (lf 3522833) (lf 3522833))) (node (node (lf 8117414157133615890572) (lf 8265123213309972791320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129207314768011) (lf 9298140911126400680014) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224444023324234301610) (lf 945870277333106768) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162443) (lf 8560199070791429079082) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740061028098951421956) (lf 1008913529384468508) (lf 8560199078488010473528) (lf 9740061028098951421956)) (node (lf 12550758539) (lf 1080966172666970152) (lf 12550758539) (lf 12550758539)) (node (lf 7852433491) (lf 909804096918732812) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 7674674271766769500168) (lf 16577650871) (lf 16577650871))) (node (node (lf 7674566190327676371080) (lf 1080943082922639376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407757334) (lf 9298140893534214635566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 860288695306485802) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 8117477196528920117260) (lf 2056415) (lf 2056415))) (node (node (lf 101715631349897) (lf 7084333434206809341976) (lf 101715631349897) (lf 101715631349897)) (node (lf 139101174472861) (lf 8855401031261475225664) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 990893079467360312) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 891794097865015316) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 1134992876326158364) (lf 1826971) (lf 1826971)) (node (lf 761869) (lf 9150593984532266614870) (lf 761869) (lf 761869)) (node (lf 16175194343) (lf 1044956066809110620) (lf 16175194343) (lf 16175194343)) (node (lf 3440987) (lf 945857082320945200) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11476885643) (lf 13087752250) (lf 8707773033276978577468) (lf 11476885643)) (node (lf 26941189349415) (lf 16643981352) (lf 26941189349415) (lf 26941189349415)) (node (lf 14765695186) (lf 122604942688268) (lf 14765695186) (lf 14765695186)) (node (lf 2056315) (lf 8707854069482969071624) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 7822284257551779889168) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 9298023804341949300790) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369941) (lf 108864469516336) (lf 8389369941) (lf 8389369941)) (node (lf 8657969249) (lf 7674593213570546450452) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 102264782405656) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 138552290541646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 1004423675799896124) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 1062930883705405460) (lf 3277107) (lf 3277107))) (node (node (lf 6509830161) (lf 9150422815860589019164) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125265038) (lf 860278797419986952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991999184944) (lf 5460866824533992112136) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3211625) (lf 936859778536783920) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 872488965) (lf 3219847) (lf 8117414167024857743410) (lf 872488965)) (node (lf 100617059360903) (lf 9298113862040845713436) (lf 100617059360903) (lf 100617059360903)) (node (lf 1080987069898670224) (lf 1062954524547579912) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8255348851) (lf 8707529810309797806088) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892722831) (lf 1008923977362178134) (lf 1044946172009840714) (lf 13892722831)) (node (lf 62126769446929) (lf 7084387489496965791790) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120885273) (lf 990896931314827284) (lf 8120885273) (lf 8120885273)) (node (lf 68726792364093) (lf 801717702841729036) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14295474325) (lf 8855446040869469945872) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665754) (lf 123157785346106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1004403883919212594) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 990873288056373268) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 7896134288639582126104) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035945575865442498) (lf 138554572243056) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 1004417079669555274) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 8560226090190170095654) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 878301993096364056) (lf 8707854092572713254962) (lf 13355835527)) (node (lf 57728186064937) (lf 837769590141796392) (lf 57728186064937) (lf 57728186064937)) (node (lf 133604958691475) (lf 860285394758287372) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936103172250566740) (lf 1062924286098276360) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 82209907429028706310520840) (lf 702640709391581200) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12416606357) (lf 123156980039726) (lf 12416606357) (lf 12416606357)) (node (lf 138003542139091) (lf 1004403883113906214) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 6936804511016068513804) (lf 1056863) (lf 1056863))) (node (node (lf 1677910037) (lf 783709901133512728) (lf 1677910037) (lf 1677910037)) (node (lf 1423205656064114716) (lf 123158187999296) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1153045214564941984) (lf 860290895269298232) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 7748461254658811691028) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 9150666008041444212760) (lf 221199) (lf 221199)) (node (lf 1053962173196812426) (lf 8265105231896812109908) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314408036) (lf 1044957723055947856) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457359) (lf 828760191729549360) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9664798854) (lf 1597480) (lf 8707800052675719594040) (lf 9664798854)) (node (lf 1548459) (lf 954868679756480552) (lf 1548459) (lf 1548459)) (node (lf 5704933397) (lf 945832893937762316) (lf 5704933397) (lf 5704933397)) (node (lf 66528306077753) (lf 7453331357280361742344) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936836693155217544) (lf 95667175669776) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107859607) (lf 9150666020136072118318) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 990896932791222314) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 8117504218126684389388) (lf 2023615) (lf 2023615))) (node (node (lf 828746454143238280) (lf 8855220865286147522584) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091037) (lf 8855446067257749012544) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 1062950674377728056) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 909808496374530068) (lf 3326247) (lf 3326247))) (node (node (lf 1564815) (lf 8264925057125391384604) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465414) (lf 9298167939321234718810) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 120959097798748) (lf 16040943791) (lf 16040943791)) (node (lf 3408225) (lf 101162854842416) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 1080971125838446656) (lf 8707854098070271393852) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 1008922871206674472) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 105013292957716) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 1062924286635638792) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 9298023783451228373008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 123157516910646) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890978005) (lf 114354578513968) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249050865) (lf 6567806583544469602324) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698373275) (lf 9297996766251510611992) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151800) (lf 131955623329876) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1062972120223285308) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 891803990382477350) (lf 3506487) (lf 3506487))) (node (node (lf 12953329821) (lf 8855301932278463594524) (lf 12953329821) (lf 12953329821)) (node (lf 7583965263) (lf 105012487651336) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279994892218925104) (lf 6789032397843495747592) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3178861) (lf 111058459639856) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 114356994572336) (lf 90119)) (node (lf 12953329809) (lf 119857237147676) (lf 12953329809) (lf 12953329809)) (node (lf 7584096337) (lf 860290892048072712) (lf 7584096337) (lf 7584096337)) (node (lf 132507057856721) (lf 8117197971152999383048) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9731940491) (lf 14631329882) (lf 8707773038774536716358) (lf 9731940491)) (node (lf 1071961176664227982) (lf 1117010363385823272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 1004403881905946644) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 6936642381429482881036) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981044251920580612) (lf 123154966773776) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 9298167919530025418806) (lf 12416639129) (lf 12416639129)) (node (lf 139103053766813) (lf 120959097602096) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018049) (lf 7748398204264028389396) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129237020685) (lf 8855301930079440338968) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 131955757547606) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 1004417079401119814) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506491) (lf 6936777503711955402790) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3539325) (lf 7748524321546269409330) (lf 1105927)) (node (lf 126456052433063) (lf 9298167905236374257692) (lf 126456052433063) (lf 126456052433063)) (node (lf 63227757764691) (lf 860268902083624972) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880243) (lf 8707610875103090622472) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 1117015865977405536) (lf 1062963869054238800) (lf 13892968591)) (node (lf 11289920815357227327522) (lf 105564793733166) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1549304248956272724) (lf 1044957719029415956) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141304224653533) (lf 990868890009862156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838921751) (lf 702645107438092312) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 9150539925943575281722) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 891817741525762098) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 7453286327881157722132) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730837) (lf 8265096191712208519192) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 9150539936938691559502) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1044946171204460618) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 990885382684278826) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 954870333587488792) (lf 7453331383668640809016) (lf 1122313)) (node (lf 10994520702000933650442) (lf 1080963973643681832) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056162730178) (lf 1004403881369075724) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 7748434226463977652232) (lf 16712130791) (lf 16712130791))) (node (node (lf 114908697059469) (lf 7895909104260166680592) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548437) (lf 8855392014166615818286) (lf 1548437) (lf 1548437)) (node (lf 120410684874907) (lf 1062954526560845862) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 8707691942095406694412) (lf 2105595) (lf 2105595))) (node (node (lf 31338296188937) (lf 954846689523728408) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685107357) (lf 9150512907644345892928) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 909828286174543928) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 7305757411287486660628) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 837755296490520604) (lf 1319063) (lf 1319063)) (node (lf 614413) (lf 8855446078252865290324) (lf 614413) (lf 614413)) (node (lf 138554573168874) (lf 1044950569250971730) (lf 138554573168874) (lf 138554573168874)) (node (lf 3277139) (lf 1044932977064558640) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033517067) (lf 1008913530592428078) (lf 8707854095871248138296) (lf 5033517067)) (node (lf 15906201741) (lf 1135012667535654952) (lf 15906201741) (lf 15906201741)) (node (lf 696341) (lf 1044912086343999500) (lf 696341) (lf 696341)) (node (lf 141303956185273) (lf 846751504521461768) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 9297942718657935556624) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 9150422830154240180278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 105014769909802) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 945832895347048460) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 100065759117336) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 9298276011418640646208) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 909832140706365500) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 936830094138802196) (lf 3309867) (lf 3309867))) (node (node (lf 2214830097) (lf 8264961085922410414108) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300559) (lf 9298276029010826690656) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 1062977070374420584) (lf 1974385) (lf 1974385)) (node (lf 3539297) (lf 990895278289027120) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 120954064437296) (lf 1138823)) (node (lf 352291) (lf 138548935098396) (lf 352291) (lf 352291)) (node (lf 132506252353743) (lf 1004413776705437704) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011731837160) (lf 6124985639985762959368) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 16913031292) (lf 8707800062571324244042) (lf 1171471)) (node (lf 62125695688745) (lf 1135030259721961512) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553853078) (lf 909808494965243924) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 8117234002149041668108) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268876947) (lf 7896134284241535614992) (lf 10268876947) (lf 10268876947)) (node (lf 16711688377) (lf 8043645209526441345082) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 127550328922160) (lf 139103053717661) (lf 139103053717661)) (node (lf 3162371) (lf 765693308298412052) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 116558433779736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1468229559387799623) (lf 131956025983066) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 13282196226605860028456) (lf 1044943978019749958) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3350935) (lf 7674674288259443916838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 107212047712272) (lf 8707773027779420438578) (lf 4764803079)) (node (lf 31339370061863) (lf 837765192095219752) (lf 31339370061863) (lf 31339370061863)) (node (lf 12470512451469814947858) (lf 747674510333100044) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1126035163082014898) (lf 765686711228645384) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 44533509398543) (lf 6715299469142098378768) (lf 1062977063193772136) (lf 44533509398543)) (node (lf 12282388627) (lf 8265006131814288850990) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956272664) (lf 105013293514772) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1153060609606910140) (lf 6936777489418304241676) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14429659287) (lf 7084252369413516525592) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 9298167921729048674362) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1004418177570586674) (lf 1843297) (lf 1843297)) (node (lf 3440913) (lf 8560090972305744085012) (lf 3440913) (lf 3440913))) (node (node (lf 8117414157133615939732) (lf 8265105198911463276568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129207314800843) (lf 9150548944137946316878) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 1062972121162809418) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 6936777505910978658346) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061023700435124228) (lf 1116999920173121560) (lf 846777892800528440) (lf 9740061023700435124228)) (node (lf 12550791339) (lf 12482723880) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056095482002) (lf 891789698409218060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 801715508247674888) (lf 16577880247) (lf 16577880247))) (node (node (lf 114909770817677) (lf 9664004112) (lf 114909770817677) (lf 114909770817677)) (node (lf 93694038668630720082395158) (lf 9150548926545760272430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 122606687518758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 8707754992490189996044) (lf 2105535) (lf 2105535))) (node (node (lf 101715094462601) (lf 1116976278524985368) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980123837) (lf 9150539929242110165056) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 945860937456959544) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 8560136008302017871892) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 1008892084880736284) (lf 1269911) (lf 1269911)) (node (lf 893009) (lf 9298276022413756923988) (lf 893009) (lf 893009)) (node (lf 7449960527) (lf 115456506323026) (lf 7449960527) (lf 7449960527)) (node (lf 3342681) (lf 891813885987192880) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13624254603) (lf 963877534855512118) (lf 7674755365147364638780) (lf 13624254603)) (node (lf 15906349197) (lf 14630469672) (lf 15906349197) (lf 15906349197)) (node (lf 64327672045589) (lf 1062972117002059788) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905708339384) (lf 936823497069035528) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12013707411) (lf 102264245534736) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 8265006136212335362102) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389402717) (lf 103358321360944) (lf 8389402717) (lf 8389402717)) (node (lf 8658034801) (lf 747678905225494548) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 9150404799263056248856) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 123159127523406) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 945860937725395004) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 990873289667346452) (lf 3211569) (lf 3211569))) (node (node (lf 4362346521) (lf 7822257242551085383708) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092566125297862) (lf 860268901815189512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722499121) (lf 129755190820972) (lf 62129722499121) (lf 62129722499121)) (node (lf 3309923) (lf 936857579513495600) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 828760195756130354) (lf 1597579)) (node (lf 56628540203047) (lf 8043735265026314502172) (lf 56628540203047) (lf 56628540203047)) (node (lf 131956429430990) (lf 1044940126038065160) (lf 131956429430990) (lf 131956429430990)) (node (lf 1153054011597586640) (lf 7674512142180183867400) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9731956875) (lf 1008922877850550356) (lf 8560280153176907939914) (lf 9731956875)) (node (lf 35737416572945) (lf 7084369475098456277038) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839167513) (lf 945860935041040404) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366109) (lf 6789149493632830849036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537345173) (lf 9298113855443775946768) (lf 10537345173) (lf 10537345173)) (node (lf 1531963) (lf 9298023806540972556346) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 12818743344) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3285391) (lf 891794094777827348) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 131951596797976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736550504854511622) (lf 136354475212896) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16108036326) (lf 108859436556358) (lf 16108036326) (lf 16108036326)) (node (lf 3473729) (lf 8560136018197622521894) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 963877532305375248) (lf 936846586813218866) (lf 11208302727)) (node (lf 57728185999399) (lf 1008901980485435432) (lf 57728185999399) (lf 57728185999399)) (node (lf 118211795902611) (lf 105012756086796) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681428) (lf 909801896485978120) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 44533509398537) (lf 8264825971336519286800) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945163411) (lf 116559910174766) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 860285396503117862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060608667254972) (lf 8560090967907697573900) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14429642887) (lf 8855139800492854706200) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 116561118134336) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890896033) (lf 1062972119552196658) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178773) (lf 7305739396888977145876) (lf 3178773) (lf 3178773))) (node (node (lf 270363) (lf 9150566928849641881624) (lf 270363) (lf 270363)) (node (lf 1053962173398212802) (lf 9150593980134220103758) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 1004418179583852624) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 8117504234619358806058) (lf 3391821) (lf 3391821)))) (node (node (node (lf 84122371432583) (lf 1116999920441557020) (lf 8707773031077955321912) (lf 84122371432583)) (node (lf 15772115115) (lf 1116994970222805032) (lf 15772115115) (lf 15772115115)) (node (lf 5704933397) (lf 1004413776973873164) (lf 5704933397) (lf 5704933397)) (node (lf 9150697582724241866934) (lf 8117396129536604045320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 936828446616682632) (lf 1116971880478474256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730988573316399126) (lf 8855446057362144362542) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321755) (lf 860290894329774122) (lf 6510321755) (lf 6510321755)) (node (lf 2056383) (lf 8560199054298754662412) (lf 2056383) (lf 2056383))) (node (node (lf 6789122479188201341064) (lf 95667712540696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548445) (lf 9150548936441364922432) (lf 1548445) (lf 1548445)) (node (lf 1990851) (lf 1044940129259290680) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 7748542319452104507412) (lf 3211559) (lf 3211559))) (node (node (lf 1237135) (lf 6862972507520915324956) (lf 1237135) (lf 1237135)) (node (lf 892941) (lf 9150666042126304673878) (lf 892941) (lf 892941)) (node (lf 16175194319) (lf 1044957723861254236) (lf 16175194319) (lf 16175194319)) (node (lf 3490139) (lf 990893079265738800) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13624369291) (lf 1008913531397734458) (lf 8117504244514963456060) (lf 13624369291)) (node (lf 26941189349391) (lf 16912449576) (lf 26941189349391) (lf 26941189349391)) (node (lf 120960574963860) (lf 860278798225293332) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389615707) (lf 990866692597579784) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 7896071233846752313360) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 116560447045686) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241820701) (lf 122608834625584) (lf 6241820701) (lf 6241820701)) (node (lf 8657969217) (lf 8707610881700160389140) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 7822257240352062128152) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288176160) (lf 117661971955796) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911047) (lf 1044940129527726140) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 801731996492890150) (lf 3309875) (lf 3309875))) (node (node (lf 6510092321) (lf 105563585773596) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 747672311309844488) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225344864161882050265136) (lf 6124949611188743929864) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3260777) (lf 990902974870536240) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1409359877) (lf 3375485) (lf 8560136024794692288562) (lf 1409359877)) (node (lf 127005875364007) (lf 9150548916650155622428) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898670224) (lf 1062924286098661384) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7852679251) (lf 666607519426314248) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 1080981571400237142) (lf 1062960570519355466) (lf 11745222795)) (node (lf 11216124835161333678120) (lf 102266258800686) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120967253) (lf 990873288258060308) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658288700) (lf 828739301008605196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954848893111279762) (lf 9150593946049359642640) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 94905178124558541550600218) (lf 131953878499386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 846774590708875314) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 1044916484390125588) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 8043708241229526974488) (lf 88521223348365) (lf 88521223348365)) (node (lf 963883583311200390) (lf 138555109113976) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 945866978798223434) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 8707908129171172032550) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 878304192119652376) (lf 990889782341763122) (lf 11208417415)) (node (lf 57727649128457) (lf 864791188308672552) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605361377491) (lf 801717705861644300) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 74774575710216) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072140) (lf 6862891436130552741904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548467) (lf 131953073193006) (lf 1548467) (lf 1548467)) (node (lf 121510733439131) (lf 860290894061338662) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 7453313345080875483148) (lf 1007727) (lf 1007727))) (node (node (lf 31337759301641) (lf 819738698689347608) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559227) (lf 131954281152576) (lf 12953559227) (lf 12953559227)) (node (lf 9445746397716005126304) (lf 891817741928415288) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326229) (lf 8117396136133673811988) (lf 3326229) (lf 3326229))) (node (node (lf 778267) (lf 9298239960631389061144) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 9150548947436481200212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 1062963868517261392) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490127) (lf 846774590507466800) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10201669766) (lf 131954482479144) (lf 936849885348102200) (lf 10201669766)) (node (lf 1400973) (lf 963875879145439272) (lf 1400973) (lf 1400973)) (node (lf 64327135158293) (lf 1004418175020449804) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131065) (lf 7674692286165279014920) (lf 8121131065) (lf 8121131065))) (node (node (lf 1204243) (lf 7822203192758487072784) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 9298239972726016966702) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 1004423674591936554) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 8560226075896518934540) (lf 1958111) (lf 1958111))) (node (node (lf 828750302635278472) (lf 9150368770466037219352) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 532543) (lf 9150593972437638709312) (lf 532543) (lf 532543)) (node (lf 860261) (lf 105015709433912) (lf 860261) (lf 860261)) (node (lf 3424553) (lf 7748569341049868779540) (lf 3424553) (lf 3424553))) (node (node (lf 1826959) (lf 8855220867485170778140) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465358) (lf 9298239996915272777818) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 120954064461916) (lf 16040911055) (lf 16040911055)) (node (lf 3440993) (lf 891816085010481200) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1946263563) (lf 1116999922857476160) (lf 990895279899902012) (lf 1946263563)) (node (lf 96218744414351) (lf 1080980466318344232) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151175) (lf 860285395295158292) (lf 5839151175) (lf 5839151175)) (node (lf 16980599019) (lf 6272559594774731063308) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 113259361976336) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 131953610063926) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 114362027737136) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050849) (lf 6936741465019331723284) (lf 17249050849) (lf 17249050849))) (node (node (lf 8043618171440365453450) (lf 105563317338136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595545760) (lf 136353669906516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15503777959) (lf 105015977869372) (lf 15503777959) (lf 15503777959)) (node (lf 3178809) (lf 936839987327270950) (lf 3178809) (lf 3178809))) (node (node (lf 15100813469) (lf 9150449837458353291292) (lf 15100813469) (lf 15100813469)) (node (lf 5436465169) (lf 860285394489851912) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107241) (lf 6936606350433440595976) (lf 132507192107241) (lf 132507192107241)) (node (lf 3244397) (lf 945870276460675120) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p33182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e40b875e8ef7205c3bd52178076078290acfdb0d323f72909c5d90c1d48461278324a41f012c719520d8402036a905c04b1c69482631c9207871648163d38812a40703948ed520184060e028ffc73d102547f601d91f7045147ee2df8558a3f3010c2bf83a4a3ef028c04f801aa3eb0dac325812d05cd47c6284853ca35747c48d5894505e229028d5c2fb235547ce34085070d6147c64bf8aeb05ea296a225c389089547be1b6809b21e547b60f4833123d705940c851e982f6025c0f051e783d61f9c0c887498f3a1d228f2c20102ad478e3418326a3c315d42cc49af8946127c24a89ae9c3717542e985589c0f0dac09682e292cb2594703894305e624fa703c2ff05f228fa4b2c30105ee0bf44b24187830e381c0c4818b1be9381e70d81851c0d39862ba8594830f38546ff81871cc13b6e1e283d71db5477e06e879ea3bb1b2436886aca3b7009408391d9a2ea0e2a524ca6513a60cc452b444b8c5a112a4b7ca4912dd475e1c48478a3ab05bc04481aaa3a71bf42e286aea3a33c8c22e900aa39f08140ad444b81f6112a8e6c9990096242a43cc87f066221e28e5c3870b6615628e4c527040a1bfc29e432986d20ca28e3c1c5039e055a8e2c03700b12bce102853c8ed31e3c3b44a4995e60bec1788a4895e7299417a8af292df25bc4a782ef1311470e078844ca38346ec8dfc037045546f6294852b088d46ee2be85790dc946e612783268553084415451b783f2055a8dac29515612c9e50d8b2706622d3a8d9c38901e2112a8d8c6830651445e37e9116a35f1c041bf51ad8712112a8d5c96705de25fa8d4c5c30ab1469e2b4802f0b16469602887d98ff21c963ec8724a3470ba4096813500bd46862ba82268f6b0d9c101834f06fd1dae3da876aa33f024413d432b86d20caa8cec3690d060caa8cdc1fb01160362143c36d050d46661b381fd06f5465e2af858a848f083c0328246a32b0a0c8c9c5e10bba15628c8c47f0959463e24e849b172d46360a481431d090e0e3868382a31346248c683c51dd146361e19188a317157c1c551899db20f4c76a5187a30e38cc0598e9ea30f02d405b8dfca30b3c4c0a18e32a3071b443638670a3031ba434f517f825e12328bec1c5039e05628bdc20f00ce09323d3c7d90f4d45e60e281cf02bd1cf63ec873ca2ef0c0431c51758f521cfe3c7873ea2e715342a7868ea18f15fc86343f38a4e104404e83f2a2e30d9c386820b06fd45be386820b070145b604d80d8a2d70d548b4c7010701459e3768374a2cb147c37a840d0a65458e10383808d6f022c04486b70076006a8b0c62108d2039408382a922bf037439b515da2861bec3725141841245022a0c70d0a81456e33286670dc945660a18469020d1dc6033824a81bb206c3b840d781ba072406b45418a4e082c2a04161813a03520aec15d038e05828abc11b08f5455607d844e85a70d8c16951538e3e1e8288dc35f223545461c2803d014e0e928a7c06f077145360b9816f0771452e415876aa293147c299818f228f1f743a2c8230e894516097815ea28719fc33e8558a283026c06d513f80de0eea89ed005078a3fd2847d08f078e0f14770508fa11e0f5c768513b8b5e0edc3428558a2730d9c1c15137837a02fa89ac6810a0e1aca899c167097144c62e6828f0bf544be2e6821504f5439629680a721c944b603783bca2571a1421c84cca253141c893c35d0d6944961e983d51dc1448e76e83d72141448628f81f7223614cc88fc7990fc71f943f1511d840e036a88dc1f706f144661b4868b222f174c37251158a4e142c29e41b58136081c06941b3836607140da511388e2039408451118ada00c41ca510f8402057a886c0750aa2153412d910b82ea006a38fc81d0e3d44262ec86128ce71a0c372466f8ce61b2433751078e221e7a882c1f902b51e8e3d187ff902a1ffa881c6990c751c5e38b88110c75440632a813905cd43fe0a8814d03c143f630285ff0dc943ee22f80e7021143e632a813909191cee401873aa1ef070c3e988230e9543d62eb8612a1e7176414350f18d021332877c5270a8143b61c390ec85bb15d416e8617807e08aa308c6110d96185a876c5b300f20eea875cf5305863d12874c2bf1e6543863458326800b001400190e0a1cf03b407581e0a1cb178c1f950e386da0a1285ac52d0bc60fda35bc199033e02240f080eb21691ad635a86c70d6d42d6046801b0332067c85a50e18c420aa286fc12d060e055a3aec52d07e51c6e38d875c900b1d6c3d8c7d90f611ed641588048f57206c3da47118e221eaa86ac0050006435286ec7ab10361fca3b0c81b0ec1436e09781e08f8f1c5c3e350d98ad20e4a3fac58b0e2b1c543fa50d78b16151c31950d58632188415547758e2e1dd23d6c7150f591d5e40e875685030db4140475590361d523b2c773102a1d92869c56b0b1543463f0873190121cc2867c133026e006a866c1350262006a865c12b0252006a1c0c3670701432604882910181431e021822a903f1e0c415881e86ef0d7c1bb49b38942127c24989b2a18b071c0e781b0a1870f541e39052a18305bc0b983bca17f0f1c1eb9056a17b07240e881b0a10342042f785eb1fd142067f585f1210142ee85b90b9972a102448450b7880e0ff45b750b5807e0782859c293053a23927b4c45308c23da2858c1f706e9) (ReplayFast.packedGroup 6 0x4bae0e880daa5d315ec1d152e78e8a064a972c1730a0206c291dc1f724754b8e04b80d8a5c305f419452df84121bfc87752dd8fa61f7296dc37725b3064c96bc7470f314b5604980bea5a716ec95552d18e1243ba94ed29f049e0e040e281c925394b3e369926ea59b07ec00d816d021a06aa965c70b22c5143637f850ca537059494d52c982da05bc00d52c7825e123a94dc335253545a610391688e9b1cc43a647bb8fa61eea962c6c90da21aca961cea707863a8a960c64d0dc94afe1d492bd8ba20f7a313c6270dc94aee0fe92b98e160e0295bd0c107ed4ad61ea83c71fed4ace345832aa56307e40af52af88661334368848ca55b1a0427f86b2a55702442e69166a553093c93781d123394a9e0b2833103254a9619b86ed06ed49f60f392a1066a49f2951c091052202fa950c4f30dd614ca94fc24f0d8e1b2c19581d124dd4a7693786d306554a6e33c831ea5331c2429f50db8a56436a94bc6ed25254a563858614a5270ddc948c6a10fde1e4a2fec10d0035023e04781bd0bf94a3e0de9272a51b075c0ab528b89fe14f2944c67b075212e2943d0cd05d14a1604a83e0a5071a342685281810e006a93fc4d1099e10cc28d527d82ca13cc0f587dd0e8a02040c9527b8402034a93cc40d053a48ea93bc12d05cd49d6148809124e70ddc92080bea4e3026c937c24f21c549b691985f8a4d71d143a548278d421d263a48826a4d305ac25c52678136466a932c1c903ae0562931c12d05d1498601b8228a347468c2995137a26e064a92fc575045149769208376a4b707fc87752598bae027430a921107e9495e0b984cea4ab15fc1d1525383a20352928c16709ce493e33b84b8a49b1e3c412524b83f204640d6524982020642923c6d9091d17f618f824521c517de2fe86bb0bed49160f492438dee0dda920c7330f3148fe04d90e28a1b1434916523d8136488a91dc6f906ee447e88f8532a47304b40ad52378fe217ea91ac3d11d4d48ce3cd880ca463082429e522f841243ba916c1ff0a7948ae8ca805ca45314cc3f1880aa44f1ee439552258136093c911c5d921c548862f190e2a43f174413d521d8aea46fa908c5730b31474623291d0a3e31f1c3d251e98cee12da8dcc1d702bd468e35087ef0fb90e0e1b383828ed31da43a8519f83fa44e28cac033006a07828c5c2032271459e05f85f90e6b1cd440651618bae0fd202cc00f00b145662b292088c1b175c30651498cee204289dc093018144ce01292088fcf176414147898f121f9a897c07d01ad1a7e34f85610d41435e2ae90d6a24b0dac8d1512386da4652890c21122c1445e0f59148a227007c8ac50e9851e44ba864c35f224142c6892912292df0da4908482d8a4e47c2415c52923d120a6010918a904719fc88b482186ca467a40ec36d2371206e4b2896e902b0d7c8b347718b421dc2408c521226520261c3913a900f009488948038df61ac23f2c2c721d10de61af83788493083c124424d841e0932125c20f04951f5e0f990c88a67147c29942d586c60b5210dc20d04350866106821884f70d9413d42d786c60b5a168c36305a10b3e1b182ce84fb0d9413e42ab84220aaa153c211054d1e761af90b086eb0d7c1ba437386be0dca25cc52109710f7e29283de8e331e7438c479b8f3a1e6a3c4c79d0f111cd63ce873483871f940e147478fca1d1a3dfc7e50f7d1e3e3f287d68e671f94399400d8f1e0032393c78f0e4d1de63c787788fe3202440347bd90121ef23f7c82310411f4e41187d28f6f208c3db478590461e123f5c82b0fd51f4641587d08f7320ac3dc478390561e0a3f6c80310211f3640187cc8f1b20543c64729902a1ca23e5c81d0f951dbe40e876e8ea7206c3a9436190360d823e1c81b0f851b1641686c48fd720a4362454b8fda152a3f4c7eb0a951d4e3f4854a8ea31fc42a5474f8fde152a0e1c75103851d363a781c28e331d4c0e147138e9a070a006c71900191c3e389800c86c31c3c006431b86c20c6a18ec36106390c7e1b0831e896f148425b43dd8a4a0f721f0c52507c13da62338f68a3c70da48f150f18a5243c28d7c367235d0e0e105838295e7149c579517f8a5645fa8d8c3692361470e1c491c28f6b0c343da516583ea459288dc6f9223545ee2d0917aa29b0e1c8a6514f870e453a8aac62d22a944b61c3912ca22b07fc88a513f870e44fa895c529225543ce1b690f2a1c30da4870428386da0a0a144c36d05110fde29683f6899314a426443bf870e0efa1dcc38707710ede1c383b687e314b41f843ef8a5a0fba1fac52d07e90b961b582e485d30dac17442eb86d60baa223c389088d0cb61b4832c864f0da4193432586d20c92227c389089d11261c4844887470e141d144918a561242247c52b091d1236295848c85c70dac17142e786d60b9a1d2c38507490e861c283a0873b0e141ce439f870a0e7a1ddc38707750ef61c383bc889b0e2422644898a561222245c52b09150df61b3837c86ff0d9c1bf437b86ce0dea29ec5270a79134629484d0899b14a426644cb8a52132a267c529099d43061c390c08a77149c29d45398a4e14e229fc5270a7d47e61c291f8a3eb0c2c8fa51bd871246f28b5c1fd22d543e629590f8a2030dac88048178bb218523a0c8170e810a16112822b0af20a1290dc2810146026c02c474b8e96070a90cc0250715)) (q (ReplayFast.packedGroup 6 0x25941798157022e29344e482a300fe0d823d6c2ed0d9e0dac36e83670e5304ec335881a8e432fec3908beb06d20d9c5fe823d0e5209ac603837106322932394c3d718391c861b486e10d9e09b4134860f183a301c5fe85ed063208f452a4083a79233849cf8d8f26f6305c017802103ba072c1b387ad1bc609ac1368d7718ca343406980650162371402787210e52020c0c28ca3058a355c1b888cc9b8b31949bd8c17016235dc1b481cb03a608ec9d58d571a620b1418c8ca30356061445f47ad9bd24f24670820f273e363c9bd8c17005e0dac1b6859f044a089c9d5800f0a9a159c69883c51b4a0eec1de83db07261eb43f4862307a6371425d8dd2a7934edc6d28261078a378a6f4c55f0aca37a2389c77b0e254f1e2a685c6a78b154c2e353c385de2c129e0c5a7227d4efe25d8446a77b11c490153bb805e01429d5c36906d60db4112822700224eaa9dcc54d0ace44fc1ed8392a76f0da41b693b58b6601e412d53b38bda16229d8c5690e221d4c86c85a10b3e0f6c1dd8daaa75f167c3a953ad8a9a0eea9d5c54f05714e8e2ae93a28f8f0e542a3842e8f5f1f1c3d753a98df2135c86453a78cd20c529d2c14300a14e8e3108cb6a7431b3c36e86691a6234e40a1865b13314c7698e8b6f07fe241a9cfc36b06da4e762bf804304594e6e2d3912ca733016c9c9c00f0119332e0a48050998f0f8c876438f8ad20e3a65fc4bb225932ee01c83a28e7b1cf40a28106996f196c2348638996b0da41b58cb381f618b415c4c2d8b4e171a5fac65f0c711ffe3ff85bc93d7104c06d49e38dae0da4367836d06ce278c12f826d04d232d46598cc7197e27ac65d82bb19961abc65b869906322964552828b162d27ae4f1826904da32fc65a8371198e1b5c37086cf06da0d9c66586af0d322acc533828d051e08ec47e8b6517ea033430949e3a72627ac4f18cbf04d630b466353978c4203949ca82a90eee037439e880f020e0bfc31c539585e60bc463b4c2d87ae30b28bbc62101ca4e54154877701ba1cf44079177020d4e5617a82f718ef041c8ff863893c732ec65a8c77185a07640e581d306d60d9c197818506e206ac4e489e305ea056c49749eb996a4e4c63b8c2d0dae0da40e581d306da0d9c16182bb197e06ac6658cb7030a4e5c4e489eb13b20c641478cb313fa09848e99395198d4e5e65f836906da4e5c1308cb30632271c14589d6a72f332c65f86d70d9e0db466386af0d32278414589d4a72b1a645005393996a0b1c65f82c1196e0b1465d83690d9e0dac36e836706e24e4c9ca826119660c6457182f70cda2c529caccbf1976332c36b86cf06d61b741b38cc70d5e1a6457a82f70cda2d9a9c9c2c7197e0b0465b8ccb0dae0da43678367149a0c646598261198e1abc34c8a66a72315a49c7c02f07294e3636786dd0ce14e2e2b49196a71315cc1d153878c4603a421753858d9e1b7433653838c4218e29c0c6cf0dba19a29bfc31126fb046c0ad537b86d60db49bcc03704494c362e6930ca5a3103c968516188264582315c6f703e60a7493946278c56189a9bbc6790d414bde00d91f725ed4dd604081e703254dce104841525a14dc60e784d0a57b025495e536f825e05629b6c6c90db2183a9b5c20306f54da637d866ca6cf1c143365365812e026400d53638a164d86382922c82df05bc0b6935f80ae006a9aed24106f14d6e0b2867906394d661a4919ca5f7082c97d53578ca60baa995c4d707520fec845435186a20e02321c643024e0b520dac207013606d499590e2a6ab13cc0c9482789f6209a0dac25f03694d261039348a6a70c3c3839138904f0cd4413535186964b2a985c33526154d3e866801b055e0b9a995c6cb26554d36867848ea697139c2708bcaa6930d2c1bd4bbd893a128c5de5347932a463c5c25331a66226629a2c13909214cb69968b89094a2642996c499093626620dac1b5265a026c3658287006e081c1a5837b061a017a9a1c16d035542668c483c707ae42629a0c0f901ea078299fc43b0a2d4cf627784f109ae288a99dc43309114ce627784f112754cde1fb8416a66b04740d5533389422dfa998c49f131d4cbe27784f109d22872996c20726570d2c1c05329801e017a8b4c34f22d14c9e0b8834303554c960ff850b0a754c8e1b4817103c12eee0b8832a923f242c5cd840516e5244e343868b0ab1100e4898be31246100c5dd4913922610342028bb69227247c2008912a643178c05383f4a63f4814319431f863e1e163c28792a4d319ec934531d87f6102447f531ba63642dc5f1531b880e0fec5dd5319a632247c2038922a63310242058be2a5a7079c374808125a544de0f387330e8e44da98bd0d1017d4c56051821d050d0446088801a8e9b1d3405f53138866123297fc5e325fd4c46386853ca61f19dc350530d852a17e20c8c78703214c2e2dd8826a61313bc27d8a24a60f1b443278655236613323dec7bd0fc14c1609c848ea3471bac8d15303a3ee0a1a980c389070e132a97fc0a7050d1f060b881ae8e331c643e052fd82ee078297dc70d0a7d4be636386cb099e07443ae47498e92064a3c3c7470f0d209e0b28679104e064a97bc25121c54bd621984cc8ecf1cf43b352f3886643e294ec33f25394bc61279221814e4882884c5d921c6099c884529983fe4a62977c68b04ae0caa976d1950035) (ReplayFast.packedGroup 6 0x11cc0d28dc90a2e187c348838b0f4a1fb4319849d094a2eaa6ded3dd1b520f046de852d0a4e0f1c6349203819a10625d7c4a5175d26d60a18ca6934311c422d89b5194d11be295852d27a1116622c89a1023611ba38bc7170f4911be6f6856508b211442958529194e11bc1c49155240634ca237c47908b314ac29484591b920e248aa93e1089246f46998ca701be18646f691ff1bae11bc9f2c56523b547fe293852908e2144428986910302159431d91ff100d11669f98c690a4e14a46f6861f08b2375c28885130d2206040d2856508b6329c0128bd1021511666f693dd1b524f9425a84590a4e14a45e086cd0db619a424c8bc2a7e74f741e38da8a7e314ac294852d07720edc00a93ef8aa6113a56ac29315a94fb616386b29bcf14a429689b780f216cc1df49b5a7c237224d0c9a11bce4f741e28da893434f546d493e50d9a149c36d852d0cd226d41d489a10932268a4dac5270a5226d49f286cd0db619a44db53d9853a4f6296dc52b0a524f6a4dbc499136d2f468ff863a975714ac294852717a214b45d5914f25b5040e8ba8102a7d712a49f4c7cb0f414f969f293e78a5a14ac5b553e5a7ba36a49f1c52b0a520ea45c153dd8a5214b48a793d518d20f5c6f353d98dee172c0f98405246f48dc1bc53d78dee0dca91bd2370f2d4b6e1d48da8989b09d410c47f7a7c631a42af8c7508ca196c96d920927ae1fdc62652db8a5614a430c861f18be311e078844e8fef157c9ee82c1188e31049ec862125b618e43f687f6a7c731a42af8c2b004a119c1c587a50f421fb438a8c750cb64b6c9ec8c4727460aec62053e18a5614a49efc0f108914f7616282bb185631d4620802508e2349e31080e507161e7c3d487a501ba1cfc69353db871245529ecc23d187520662c48819009d30c662891f918614f5e01282c718554f56294852d27a7169c1db53d180720e7a96dc55f0a5614b49c58c5123f2434c618528f89f6102c04081e70dd20cdc14e928f25b54f3e50e84d9142d4f36346817d06554b0e19b833512e5204e2b2880f102603743d3800507154a4e376867725254ad695a92c2a7973a041e38f18a793080c1899138a4ab010c92a51b1868a46c29d9c7030ce119ce37e8672a7630394310810722be0aaa9d5c55f0cc208dc2c553a7847e4eca929c1c524a532de2ae8cb6a74300c410c539f8ae60e829cac7c30e6d0e560048394a68b196c25344c98d0213228cbc5a70775454e32d8586a207153411450d98b660ef26f4c5ed1e3137162b48d95805e0e4a6c7c5690b1535be2dd8b7c9a9f19549a24d4584aa05e41924d3f8976470a693c7ed0556201c19a863a99b71fb49d14c6b878a31aa651c1e925b5325e07486230861320e00582aa90330a5410c479b8f3620623bcc7ed10011d4615587790ea131c63cd837898b71bcc1bc4c3387c6309e03784bb07712fd64078bf4927f050449f473d98660b0464b8cb500fe083415f82bb18e21cf46418d4f188634f4238861f01ce097c5fd8cd5101e167c3e18753085e159c2b6847d1a7e0f3c1e2839d1a960f8c6a2473d98e20afc61982c1192e32d439e8c271912097c63d89e318f91cf636785b70dae1abc62d8ca301ce11c4012873d1891328e03f836704be328c66b8cd10d3208bc1b88a669947039c30f8471004a01fc1b68367194633c4117827519b64e545184cdb86d60db45164ca381ce11c4012873d97f61cf44094c5b98b635bc12f8d0513c6336a638c2bb057e31c46bf8d5f04be339c4f18d16986730cc63582bb1ab60afc6bd825f19c6344c4f1c37100fe08bc1b6836713c530ce1368c330576310a619c2bf04c230cc03f836d06ce312461b8c9d845e09d41b88a30992f15942b18c7104da37ba646c0150119305e268851697f7117c5f7c61f22052fae32e863893c709d451847fb8ad2162203fc9e306d60db48d0807e8f5b05249dd4769a2a60e2a394c1a501190a8e010838b22a6013a041c36b06da468203fc9e300fe020c6f4937b273e0dac1b68225044e4eac013800f002215342a785670546300c5ff82c517de308401280e508e21da409d91da85470db41b582270a9a089400785670a9e004401393ab00fe020c6f4939f00420a8c39487691abe0dac36786dd06ce4e9a3a7c7b10e9d1da63b4821106d20db412d836b06ce18843d682c3062a1964904845108e211ac22d8c89193a325c22684bb191a31ec18c82a48f5b0da41b6825b1a7e335464182c908e209ac1c593b10f3d1da6108836906da096c16282c71a7e33546af8d3d0c420c641528d4507760ef41ed90d90f661c443bc879f05560e2c074846b1a9e12ec6a94729842200849cf937b06d20db41b582270a9a0894007825b0ace009c0ec81cb02761ca469f8cd502ae0b1c6af8d3d0c420c641528d4507760f6c86c87b30e4e014411f8cec8e534dec390c1d903960d861628158854b16843b4917a85474dec9d5807f03b2072c68d82c518fe05649d0407f810637a49bd939f0d9e0dac36e836d06ce0bb411282272756009c007854d0ace01fc6938bff004209041518729234d0a8e32e8d3880ff0da41b6825b06ce0844390802104820a8c03f87ad00a21c7439387fb232e19741798a4d054a31c46ca8ce704da4ec2151c36b148101fe120802104220bb40ec836903960dac1b387ad00a21c7439387fb232e))) (q (q (ReplayFast.packedGroup 6 0x4cc69729330a83b10cc23a4f65a83a3d92a0fc5e3082d50762f885ef1ee13d967b285ed1ec5506e1048416a8331b2c36c8670a82f017ca0ac037006a0baaa09c4110a8150463ad87b12221503e1e583dea81b053c247540b8f2a1dec3215409840a43baa03c62101ca0aa48efd1df071550160eb80d2a80702742f254018fb2013a89cc20722714ffe9a0844ea7fb1b2c36c8668a7f7336404d85e4a7f300e49cf53f3861e166a9f8c3e9082d4fb604d8280a7c31f843f885f2a3ff07140e880d2a13f427c1e38eec8e3b008401691ff0e3a013a9eec1fb03554f3e1f2913ea793009423893af8c4245629d5c03907414e9e31080e505552066016879f0f521e843aa87270e2a20629adc16d01f918ce22f8632a5570a54955527383e649ca5f5c55d17d54d562ad93a6a69707ac9aa52d388164b4a93ac1f324e947069bd91c0a667119489949b3935e26ca65ec1f519794c462af92188ce70da433953058ad64eaa97ec4db26954b962529332a57f025495f528982d64a22951c1f3254549e60fa9278a1d30d9487452a7866a4d6a952c1e925494a860ff92e4a53307ac9505145840a451290bc6ff10591dc610787708f3b1be43ce43c981fe0f228b0c09d22c11ed638087b4a37b07140e880d8a2cb167c125515588ce0e2a899c5650715432625d83bc9bcf195498246418ade15c4372435183fa0d42169c64105a5378612793cc9b9b140494c47bd80da01a487143e18a661ef41f04dc9802a033c0d1808c9b1707fc29d4d858db21b4c3178e1a9afb15442c94d7580820e7a6b4c1cf038e06b26b2c5a30ab135262bb83a09a6f00f40f04d1596d212844c64d0b973233de5c084a1133533961848226843315ac10c4cdfa37608ac095921699b314b404e81e0999f0e142bf9142909321242ac4cc983d207cc0f788a897ab0f4c1e29070936726cc4dd89b3092e2f52661c5b300f2141c1de4cc18bb6156265ec2950122103498b916499731be4864420b84164c42656c07709860ef2650c6fb0cd13246100882b26be30ee29492fc98631c1c9e44c0b83d24a9a5fcc62105512f869e78a188dc700041c54639849e4d6225ac55f0dc6114425a8bf90b061fdc31c8a498286476a371c58314921b8c3fb4a498b061fdc07f84b517f2076c0e681590286263a31cc0e701ca18e4605862d18751b8e2348cce8c7314ac29480df01ce113c60544b588de330401b8ccf096a30c42c187f7057630ec072862119224e8c40780dd05562f8418c8cd8896b160c3fb80ff1982333c2ae86cd0db60bb432e866b0dc60b2496d8c0b0c3e117c31c84b5101d1b8e37181df03b61b6c15f825d05ce0a1225ac65d0b061fdc07f8c47039a07545f08cd9149212d40d5826d1b252f866f3826104be36146c983cb17c129266b281cd05da1b341bf86d503aa0cac524823d19ed30ee295852d187532461618d64988f15a42b58583188e333c3fb865b0a86151c8994c478ad215ac667858308d21fda61dcd2923f232e2605c52b0a5a330c8fc8d8a97f314ac2968c0b23f22fe2618c52b0a5a350c8fc8cbc97c314ac2968c308e3b1d5438e43958e220e525efc7270f652d6e64d93db19011fde1e487f70a5214b48a78c9104da0f1465643c98fee09b41e487f7034a1b5436685270a5246f428b4ad58d5e145a3fbcd330fed12d6107855b275d0f2636a86cd17c232849f68ca117c20f2425a8df31bc21a749ee44b5896a1a5c34d93f8896b376c34c82c71ae90f266508be11a66116436f86d50d9a07340ea860f07922b5425a8c631bb609a412f85ed070235d466f832b16ca2cc41b883191b912b5636f81df0d9a07342948bdf0bda31bc134825f0702438c56a8b5a896b0f242958529187617b46378cc904d2097c60d8d7d19ca36bc25a820f071245546238d370c320c642af82a49877149c6a443c98a5214b461d8d151a160f248a78cfa9a93135c5f244b59b5e12d46e64ca199422f846568d33185614a4296914f079232425f0cd3317c209b46154be197c209b46314be187864f5416384590daa1b3429386db0a52368c6b482c50d6236cc3358d490d3619745f384d717c1482607486230ea137b618c87509a6734cc9ea83d708b2157c22c8d3327e237346f38ce5199214a429683b70b3a008c6f6879f0716116c6f94ded841e37b2664c52b0a5a15ac2b48cc89bdb1d4c30f8df29a67008c6998ded21f611641eb93e127e6373430f84550cb6157490453f9858e35f29f9d3f30a4e14b41e883c727ef105c6ce53f581d20aaa9f9cd331bda01f429381cd03aa14a416385c50a224cd428b53e1878e36ca9eec2c71b01329e65387a0a3ff15ac0168239043146f616386ae9993364c8fc8cc8a1f711cc9f04ded878e32426ebca0d09b62e5a38cc71907bd372616082c51a3936f61628d629b5300dc02f4ccf8a5614b466791f91b31311e2958529188d34ce1e383d51b45329e38a858698d30c648bd4c1b8a5214b48a74bbd977a149c2958bbf09362f225dec5270a562eae2528bbc936b00c42b6839293432ddc24d8b7a88b3149c29585291bda4f742b28da907860f1c6eb8c6908b226842898511030206943488ca7004a18cc6e4838922aa46f4699861923fd18ce30f8bd121f5116622c8dbd183626d46de8c1b004211449ee8da9078e31a41e18dd71bda159422c85270a52) (ReplayFast.packedGroup 6 0x210443953318da61b6431752e5a6624b944ca487f8dee0de2420c87f05fe2102a22d445132d546637b85f8aa2f22342528888a8830d6c36986cb28812efe923932c8beb1bdc2fa4bab82863cd24d7cbbf093626aa4d2cbab135e26944d340d5838e075c06a5071879a0f048385515a9a607bc0f4893493e35454199833713e154565978331144d544e07d8478868f05c41a3832aa49b138c926551186b2093c15a91e2aa1f03c43174789a5321e2494d550da626145a21dc177087521ce439884e93eb5434199833713e9543651583311665542e28b847aaa1310e428d5507878e414289ac35d226951c6a2d9470aa0b073c0eb807b2195540e2d583e5076d2f4e37086df0b5a096c5e9807103c1462628186ac91c312644705099a3120f5484c55018a0248b2926c6ed06664a249269376a9ff3b040588e54a9fb00c410d5249823a06ca476c4f924912306a7b88c1066a23b240fc81f253553ee0e3853ca4af140492b54f9a09a0f148234b6189f62d82a7bc333066e22faa7ac6d30d9653ce28486b0a9e307bc0f288c0a9df416c32d905ea9db168c2e354eb86820caaa74c6d30d9609b413486aea86750cc00d40bb817614caa71c6d3296d526e865815ea85f03ec22651b58da61b641a08b55855a526c1944acd806250ba1f0c6eb07c12aaea7494e2923b23cc8da890891ef17fca3948e1923a23dc47048e39556238a48ec91d052a0a445aa4aaba9d60a74a76491d95560a7456648e391c6247247bc8f705262462a75cb5d05222b5a8dac29311b942cea7590b316c60a4456e50b3a16646d2a75d4eb124553b614a8aae91c7238c14988f8a9d742cc47d52e582764cc497284a316f553a614e8295154d2b3e24d8acea92b1294a4a54e781e211d2a72c2b10c5d538e55f8291167d4fd631093f4a9c30d5c08981aa836f0cdc0db487f90820bcc41e487390fe0bc44394a9f86622a7aa65c341055a3512a19c6e10dbe03cca1954bb84aa01eaa5cc209013a104406c4bd78dee0dd25e9c07529952d4e3798374962327ec588833516c12b2e078811e93db048c16749b1866627b24c1c98316a62b2ca5c849913612d4e4c18bd317ae52ea4c1cb53159652e424c898305262562565c4a5093a2b2a5a9cbd32976126c5a9443b88761342a6fc5bb2345537604e83f0a9b71bc43798b5c8877133c21d851aa9b3026402242638da6098c19494caa9af15a49aa54d5967e2e6c17f8996a9a707dc0f581f1125d5346247932ca99f128c24e8b76a99b263c4c884951331532e2d6825aa993336420b54c79bce4cb2a62c1fb0116034aa61d231082d53062bb839ca80b071ca0254bf813204d402254bba97626f2a5ecb6513fa0cd458954bb93120a4c4af54b993722614149895aa68f4d34996d32d268d0496092812315f152de1ac91d2a69b519c9a65483838e520a5abc98503ca27ea5a9cacf05262d5a565cb53159552d6446888909322212a59c6f30dee2e6aa58cb391682125459b54af89322ae2a56c49907f62daaa55c2710652096aa54c499167151ee2a8947aa93f1b8436986df0d96527aa53c5ab0775529604e841697a72f8c5af829315b12d4e5e9829316a501ae035806903c1528e01e83a0a81b4eaca0654a1892a2df2a4fd1bb045952769638b9b09322e1aa46d0cb291a006a4d2c49913494bae0e292eaa3630ab48d8949b839e0b9aa4cd46308f14b969728b96a8ab515459e5497802a047aa40c1c72901207e40f9376a92b12745655493869e45baa48c3050705445e2ec941e90d713c488b484190820be4435548f861e0e0a2b7c56f0b2d52360878156896f0c1c25b548b8a9e154c2f25489869a45baa43c1c709194b8615a92e0a90b0b9c17281350451520e0eb80daa903075c06c547f886a1232a3ec11702b943c60e790f0a8f715542f2520984224822a3cc4fd0a7951de1568328a8eb1b8436f819b26ca07820c8d2a7066a05940c854738ade164a660c5df198151c6a3385589ed7114c7b5546f82360572a36c2b105c951ae21a9469891a122409b83a0a8cf0e241c28488a8cb04e417590f928c70e243168558a8c30c1c93b545f85620b9aa2ec3110cd912de158927682d719ec0b584b6a8b710d48bf545982e606b2a1ec48f287a1222a2bca8f094a2a523ddd2890f764afaa2ac3fb1669514e1fd83e0a8a31294558544f82020652054c015002202a2a26c2ad2201512e09c82eaa8930d3495d5447861a462a97dc6ab25f5479e8f3853291a707c40f688d2950f126c5434bdf805e4e445ef804ea82350449d0544589462df2a21c1fb19b1510628786b0a87f142423d543d8266113238fc12305a51c3e027871f0e1d447e25289428f3b1be488f879ca8772d0459e84a512fd50e60179437a8021feaa1ac411245d50ce07b81e0a86342fc76383c51d7d1fae34e869920d11a4e34987eaa85f15b41cb542d82fa05d4226541b8fe61d549d050d182720ba205dd0d101754e862b693a0a80707a419b88148fa7034ca0d80d68e931f4c3c941b782ce1d249874197a0ba033472d4195832a06dc0cb5151a3f245441404f93a84a010c2f18d4897af126c5eb4e59a2da500a711cf931cb208cc7114f93847e08c47c95403a8060362a15c4fd04155086a108996a8532e1c5ca849b132d509e24d8b86a84b010c1145423932e2e6ca10c4a51729)) (q (ReplayFast.packedGroup 6 0x434632a90d0a84b15fca1253cf8b564f3a38cc5250e311d461088750a59b015c96653f186b21b4c36586af06b2505c543932903e2506436586d92ade4fc4a1a94f51fe24d34a6653f18b8a4ca41ac941728321b649f89346aadf2a1c1ac9417265207c4a0c86cb0db248bc02f8039268d505e36986cb2a7e1aba9a1c201290203640ad810f26c92e269a19417172e124c5c453fb8dc246f49fd80d8aaab55547c9d56f05ee0bf457545798af23e4aab7cb0105de2d02a0fc6010af2507c930556da9024df2ab0c3e91a9154fe2ff856eaa6f2e545c784db1415537617d82fd135552d67ed83d71d3d423e2bb855886b7423c1e7835aa94352841e783d71d81528682e83d11d8d481e7ee8fd91d3e157432d84650046481aa4ec3d5079a3b02a3dc65f0cc2404a0f8c1f12ac151960668610a883004402f41f18b8a07c24d7c9af179107c60f89560a82f4d0c24f953ea6872dec5bf849916ed4c6e25f817ea38311942338f229db345a418a4ded8ebe1e52557c5ab076d0d6e1e883c11db107c6557808b06b6141c269944103f61b2c8e09435013a178c543835922d21b642b78ca10b4616dca9e81f102a6015c9a191d523364fc496392cd0892474444141f18bc654f4ab486cb286a177c17685c90db24ca418a81f1077a51941fc94dc955f470436c85a30ade32848b485df0d9650d454385e32ad24c6c0a7815306b216dc17686d32a7a505c1fc93f107ca4b1ca5a953519821ac430c84d305760984a9b949d155e37b2a0bc2010dc2505c66c547594e6101c538541784da46f298dc31528ca4cb28e0ca8706b21b642b78ca123825104286808b082e499ca3d92e502de053ca3a51c1950e3fc41ac91690db215bc65085b705da1b4c36f86cb0b924c6c10494f5245e48c41fc80c909fe505c0a98307258e4704a8e8fa904c24fb4501953d29414c6e36c856f19422a1c7f891692ada4b1c36986cb0dbe0c1c8e08153082e1a4498d826127da54f48018f1b200e52b632d9540a6374c6ca568872aadb531c18a54178db2505c18a556b81ee05faa0bc2bb282d5446a8891929fe300e46a44a85951a2a1424e894a9f53119423384531ed937b68098f1f1fd23ea47c08ff11ff23f1c107856d0b4215940728decaa7b54f4ab58abf05162cfaab5c28f05322a9aa6ec5df19765372ab4c0372a953b461e18ed0aacf13942788bc0aac705e4a7555418aca00942389207a40e18f2563c28b05322b1a543d4e3150d548e7ec8e331ef208e4a9654d98c06035a6b2c60101ad337e17e89ba950f53a43658359150e0824a7a90b72ac6522ca3d8d65246213fca9194d90db253a45438209216e558ca45835929ea1b2c91884ff2a4650f466f952729990bce1798a429acb15e46b2954099bf53a45438209216e558ca3d948b06b253d43659567060e337c91884ff2a465362a50d4a12a6252c2a50cb9b29422e1aa98c1e918e15366a0280d302b2536404b9530aacf558454394e92ac61b2c10490b7291615bc36c8ca122d20c54a3d86e10da61b7c6b291bb280a559615d82eaaac708242088160a93b172436c8cb9293a48a4a5481eb13fd54c6087801aa16f026c0694cdf84021b8436986df0d9647fc66f41f1aa6254dc0f88b3d216e31c20f8c1f1245153262bc822695df2bbc17a898495af2bc417a898690d321a4145829915ad51d60fd9475036148a637a92290bf12a1ea7486e1299215bc543856f29d21b8436c956104c2035c8ff8bbf27e2105c0e483e500f632849a35475a7ba5384a3a555594b629d41798a40aa33296c53a82ff128953261008bbf81ae47fca0294c8950f5064a7480d7280a4fc45df485f90be29824a7c94d12860a4c49e4949950e253c24c8948950f12945434c71aaaa21fa406d5190dee07bc638880ca7c30ab48f14f9f8dea4f84299486190c2298a704ce331fb208e47bc4df79c1208dc6fb4e279f3e39e411b8e269f3f090411a8f9eaac31b4c36582c30d5d557ea02910e86b70d6caaec6d30d961ac22f2c57707d21792aadc2012ab350140ac5243aaaa490aaabca61148a0bcc54653af8cb64ebaaaad2332a31554e103834f235d1c7613a871caaa3432c8f2554f946a29741498a7eaa9b039c22e91daa9cb1b4c36c85790456552ca729192aa9715e411455498042456238ec2390e39551e30f86211c8d3866aa38e1908b6387aaa3c47108ba39caaa2c00923b52b2e2398acaaa87187c31d5531932a32e44bf45dd8bba1784a98855910ba0a6443d554186b254e25aecde729992abe2c28b9690fb0a3c4aa486996ba0a3c557486194aa0cc44e8485f95160a4c51b485b90b6217c43e828f10c1217e14c828b10d1216e42f88590526216aa9fc495170954f65198a5b052629caa9dcb85092e2652a9cc6d30d961abaa90c3312a4154de59f8cb9172954d653a8a71093229b2a99c5db225a5372a98c88b232554be1fd8b70aa5b29d453884a5128954ae284853eaa5329d4535849f14e1549e36586d90cd9549622984651ce542ae22984652155548e6a4951b00221132a8ac02508e245627bec02f005a3df2a17c62d285d5116a228b9a96af54545ab552182ca328aa8fc3fd257d2c6e0b3816516352d5ea698b56aa3b1b8436f94cfa6821122a66d4cd299e2dfc24b8b88aa371b642bb9469298142de0fb81ef132921ce85b8b949083) (q (ReplayFast.packedGroup 6 0x4dd48fdd2d706e92e8e1fc83f32bd21484ad286ff245e43bc0e395a7174612341c286d90c9a1944b0d91fb0c25569e29085231705569637f95a89747149429095a5038e0724102848f00aa1b641fa8ba31766128c4cf55a586e643bc36486cb0dfe123cad295f887e7569cb0b961907120eb429285210a460fe4b0e86cb0e0a1c2437f961b17062db45c78b93086a0fcc1fa85bb0732164c2ac85a71bc95876ad396172c320fe42a085210a7248bc92d95a909a6586c2928521037e1af45b68b3b1726281c48285d7066e02043ae8ca321b20a449108abaab4f585caf4852107f2587492d95a70a3214e2ad3c52107f257a4b0b96192c3e586cb0e90ef040a072c1c485250a3a148c5c18b6d2c421924ad385d7286e1b92b10c52116f22e442518992ac37586c5c7561f8a3a48bc10486cb0d9e1c1437f853b268257e428c8449089a0fcc1fa8553090a43040f0561d8e0a1bfcb03561987f2072487787092c3157e629285212bf22e8ab0cc5250a4258645b6809d2c37102c48256198a422e3ab0bc5210a3e2e32b0ac1d109a14a0e0be9282ac270f046d355f98a4a1484afc4d9f9596367ab08cb730c622dd2342c6850d121562b07c5d70eb9583604e83f4a3e315948f8560b8a46147c5c2560980ee0ef2b03cb79172618c45c855fb8ae219342ac55f9976618c45da43ad879e0eb2afbc06f01194d16382853888c7169c2ac43ad87a20eb4af48c6d268a116c21587c50f96118a9a2d345078236b29a2c3cd074e372c2ae8dd92bee12ec2a991c319560094afd43adabd20f441e6826d07820eb463095f918ba116c21587c50f964d12afcc55d09761194afd95f9004a11cc61443ad84da0f4462a40678a4a148403385a10759581637f8538ab4f1c0cad356038e0a569ab00c03900bd12be008811e88c7196c291851f268a12bc231845508d204ec6ec95ff9b962b2c65553458a46147c9a255fd8a02362aafdc5230a3e119432d838b27d2129aafcc52116f1470e23991c29a7f11cc69f51f188b60e2c8f8842aabef37646368dad197e372a215c5210a46187c21555f580de006aaf9c06900de1d72af8c14309510e3e2928523071d10b6290852301ce10b2af7c7090a7157b6324917eabd700bc1c855e987a231cc1e7826d1be1579e1368c72abcb188c15455e38e020df2123c31904ea091aaf0c4bf089a112432692c6abbf015c887527989e60cdc93c55dd8e0a2bcaaedc6f50a65576634c85610b791db604a876c8f3b07dc3ce55d7806e0172aeac36b0c961b92ae9c63f0db20b541098286aba317042ac50d980f24362ae5c0432b95573e102853aab9b16442ac453f8e12175c29f81c907e9572e2bf83a0ab932434025899aab8f194424755c58a9a166294dd3570b311e1e0b2929b0f0e4dd2ae1c9cb009624c24baca4f009625d2ae0c00f013e08ac87955bfa1da528c1dd46258c52189437255bd8c9a1b943148490ab77465c87694a3813e438a9cfd39f0ae6528c02190f2ab7315d411555b7822647da90fc095243d56d610286ff220243e429e84ff285d56ce32386450ab156c62e584050bf156860f995a0ab5f192c1859366ab5b0c442cd55ab8616498aad4c5090a71569e3248668ab4b075c1fa55a383e6012c14b95a1a6ba0302acfc29d10fd567620785d72b371c2430a55998e0e44e2874c3b107ed1dae2c286ef012244c43b590e89a97352c1e88c42ab2f121402083a280ab1924247405380aa00040294bd18aca201c3108bd0ab2b11848074aab8af61b9248ecaab1239564e92a82870bc65302ac8c7050a79563e00d91f7006e0a1aac6ca6511ae0a74548558b83e60dda3b6c5d1257a1db413d5589a6ba02faac3c12d02ad561636c82e8a4bb07cc92e80b8ab07153c2c955818a9e528aabfcb6916fe24045be8b3714d616149ec557d80ba00cc01c83f48c571014315403d874600f43ae557b80720172abcc1c903a2022ca709364aaef16bc1db55758da61b1c30755719fae0f4c7ed556f8d8e1b44334551d86b21ad2a72c6d30d8e184aa1bc59122851db63df876ca4db08141b9c70521dd042e37b926d06e5041638186148007042c0018104a86715cc2cb541f805e17b42ad823f286d505e0e490f293a3270c4e8829313914fc619989c6a6870d2c8b7508f870a423a998ca4f13960cc452d520785f60bbc4b54b119392299c19a8a4c94530ccc51449f193e22c42434c6f50dd62d9242fc86910bd3e5e5cc8b3d066e2822543c22f047a3e5a0f8c6cb0da60d640f886ae8bbb432c64841f183e20d64a0b941927e22a1c02b82012aa61b2c36c85c5268603340649561258e507c29e882d09fe547490385dd2ad2498caaa45dda40e0d64a0b94192662464c2ee947b1119481e1ac94170d2255bc1ac94170d224cc42ee9206a663155c99894e528660944140541f86b22a1c9a180cd27e217140f894172832554c36c8417283e178c93195552ae155ce100811702de06aaab8c6912adf54f490353fb9d520f1c7fc53438b8617149f8820103e209b4a4093fb0aa24d0aab1c22f047a3e728aac01f22a92fee2b08bfaa5a70a54969552b84aa558a565c1a5159553d637f952aa9e307b4a78547f8c9a51faa6dc6ef29b5517e327945e8e3f0be438f52e18d1a4b82416c20510594a162e89284a667008499944b78c9e12daa2dc64d28b5) (ReplayFast.packedGroup 6 0x56a5b1d58d16c60a6c14c88fa96c7248c14b8b62969b07240ad4a7f922a2d3453f564f88ce11947a95649a5fe43b25a6c297169941e614d829d14b93ee61618270950b273c4e984a5124d25264a48a849f3b28e414a88d69deb46f4a554ac788ce11947ba42198af619241d2400784ea167c10c80070495091e130826b04da091c11e82331f1e0b142338ef48ecf0c34b2442479dbe3e7483c8fb9045e416c16282bb1ec642948198185048e1d9c4034aa9958e2aa41478b4c91bf237c146828b11e9237e554829711bd593628d85172c9712ec23c533fa67e146a21dc43b0a2d4ef62b293bcac57154cb15564986964daab23c34d2331591604e80970775590e1198f8eabcb0224a4b4981abca2602b20c6c90db21852641c31919060932b1fd425218e488488091f8ac7b1194803563b81360a1ab1cc09d0bae104c3ae56378c921232b1ac1eb09b614cab19d2d1081e07243ae85a721e958c637e9212a61b102c986562f825a185a10dc621043547668ec8002a8971954a25562d897650ba196c2570d160cb2b15c2532245332e0168cca97d7203c5f54ccb846a332ab14c47d089d440e1de96232205589e2d784c1077958961f195caac47436491083b8ac4301cc1f383b8aaef1304abb561f8456468401d90e2ac3b0f8c1d055ab8c9656aa920d2410179586e15691f48e27048c389871ea557079c04092aaac33059419a819284071c1c10148fd91fa236414e8a6691fb0a6414d88fcac2f181c2e352c18a564b02b09c54f0b31584620990ecac17189c15c56078e12496a63bc47b219211e20dcc61f01ce31da061cfa11f7a0c647e640bd817a06e406155f9839e0ca296ec6ed02ce139c651462b812618aa25cc4d7075212e2922c64f05620baa25cc53325ba12e218fc331248a059418f55e5869657944d587072bd30c3c1be55e5869619648b792e4abb71c2c1be435386a6578aad4c20726a50b463859138859f157c151427d842a0b3c16881c10d8609f2ad3c09b27da438c0f085e10c2d541e3258670a14f12f42234eeda14e3bb41e78ee2a90f3ab41e89006a8bb03a4af250a787a20f5c853541d8b4e0ef25dac28b17693b06a0e8ec107823afaa0ec3d12a0d376e1e78ddaa15f158c2af8565215d4e5622984651dcd4dc62aa85c6a5f30d5c13852918a9a164a917cde7284a4342901c36d0e121764372519b8c960b9a890c2af05c53dae96481aa9dd3386c3074ddba1620f441e68ee89b47448409d80609b17119c7b54d6f860e498a631d1a90d5d2ed617782a9842a3de210dc56b059a08dc2c587f30eaa037410d800905512ece5d98da31836318c9ea83d71bb52ece5d983c718c52ece13683c51bb52ec6293852d019a10725d6c47f27212e8e293852d24052e8620395da8863039c22f861f0861267e385860e921f509405395ca918f05cc0ff8501035d20d61b685e10dc9209670d86148f3755e48cd46c18ae60e720bdc6ff09fe14e20bbc17b02ed1af60fc81588d43081c1bd4663a72a04222efc6850ab20ebc267446382fa1a3419442038626080c1bf43f38ae632ea1f5c79b0cc50eb62ef839907e906fe1c38462837757a4232890f07d60fe41d690ef039607240e381bb0a7213f491788c70a3a06fc41a83f30d421b64660843f09191a8634286e50eba19344cf41bf921e0fac1fc83ad037614e427e84ff09a6496c2a0840b14062cdc5c086c1037e1af419b93750e8e209435085b721ea2df2487c3eb03760fe41d6853909fa14944878b68875b0fe40dd83eb118e1b245d083ad0dfe1c14af485252c222da25d0c4fd2626071c29d43ad918e0fac0dd83ad123313f4a0e43ad87f206ec46386c928ce0fcc1f587090e0a164c1d643f38a9e0e641f943ad87d61c2437f8919185a57a41d684651bca246e6b78b8092330fe41d688c70d960fac382870907de0e642c99612921f1194af448c7abd211941fc83eb0376149429188c7174213f429c853b0e1208245d6840b121d231e1f581bb07f22e8c27e95a50a72362c29d92f90e1208246168523118e102c5c348c78a46246c48c88c70b7613ec6ec4ba38a462dda5a2c469194905de0bb801a94230c440ae49118df651721f5c5250a3e0fac5b74823887e1934a3443eb837657a428e851f07f20fac1c4960b086610fc5bd8cc107e6120c1cc86850ab20ebc3ae81dd013a1b94483882308162e52411c51d0a3e208c3818b990c622e5a1f9ccc107de0fd41d781d72b8e15621f5c5230a3e2e140dd83f907e6244436c86d307d64dc4246491187f20fcc48881bb03ae1d741d8813307360e1400d491187f20fcc1cc838503761234368864d12221d744cfc3af0ab124460e883ed09a106ee290851f03762e321f9c48b0912075c36c83f4837706ecad343b386e61924a4341bb97460fe42a083f32bd21b04292852103761af4488848d22fe071c29d837321de134c38495a90a160ecc5a28a11133e2ecc5da8bb105fe0cdc2dd8375a5220dd21d9c91107f20fcc24681c721de1c2436581d728ce14843ae961b2bf20ecc86755f9a25a52e2ad4c5212c0d24465d183f90a821b2436c86490a7248bc92d90ef09a6072410295a90eba2442ad4c3f307f21b2487781c709160e1491786510c9a1b6429085590b4e184cb0d49118a4a14840df81bb0d7a2d145088911133e2ecc5da82ff066e))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c772847f1d9d219e1c38389084a119484a486387ae0f14766485990aa2144440850d2cfe219c447483390b23b4c27e845126e659fc4438855110220cc1d480811d9921666c5888d0e0a3b4c228850909fa4dc4443888f111621542dd883d0752220442c943510c64b4c4194ed390ca210a766c385070e0e24766847f1da5362e24e88428d8b1b143f19634912f59c444b48a3893e213a44fc89310ab21544414893acee5a4cb3a884290ef0cdc0f486f309a6129417f889d280613f43cc879311361d1c3c787ef02ce064c8a483cb261d21c643888970936211a438c493092e2132436c4951105219e9b883891086222c2dd81171b1520f61c28387071220f2432c497110521562858850907b424c23f908690730e24b48483790b250d4b3f8865106e4b4c44f471f870e0e241e390948e270e249ca463f88164aaa04ac4d3030202521eec3a922910b5e1c283891a9e21b2169c2ed2d1d025616983850712122c0eb838728ce1b641fb81cf0da213446a784a510aa21c4451889303ca059c1b1871f0a421c4c3be8093012a1e3c41c8867251249c443b42d3870a0e2424581d7070e519c36c83f7039e1b4426881210c7e59d4b3b8d4f08fa212c41e884f108a20ec42683fb03d6059c37883a90a6612e43ef87db0d7e1dec3dc82d305ae4afc1ee82f728215a4e251888c8f0b1e14953517b83aa1b923b2c0e906320aac3b2917aad23046c23c568f86fe2102383c70722c55a3600b8728ad1707c491f56898e0e0df2afcc2ad05ca0b8c36895f8ad0f1b44363866cad0b0d2caed54fd8ada53f2b41c6d10d5d5a0626b87ba834f069c23c567f870a0e1c2eb840f07dd132627f84c8869b0d341869198a5071b6414151af870e0e2443a9283110d11de1c4811d08ed0d560fe8355235d428685083c52115514e3839452acfb0e2423a567b8d8e0e0240fc335103d13261c38389099159e60409618a60314049805377866a4dda42cc5e3070a0e1c05383f69063192c9d9482f905e0a5c1458830905f20bc1488858acef1924a335675870a0e24b39c12f09154c060b99300ace3129424d96711132192444a56718936519c44a50b5814e42d2b37c1f9022e06bab35c2ad233559a62a785911dd157a60b68113035d566e3148446a453101c2dd9228aa1b0d2c18295daa8b3431c97f528583f251623c4c5ef0f11086610c846f00720e14abd805f0136564c0978d49250a572a6a4d2ff1a920a1a942d2210bc6431c9428a890919131637284c51ba552ee35386a30dc9511ea86851aa50b0db410081e1268201d4ac751e7893e2e52885c28f11b93fc61f19196843300e410c805c9bc71c2ca234dd38c4a1132570ca5b052228ca569d2110c29086601c821900bd2b1615682ea9547104c3084a898af6195465d441582f252ea10cc767043254f2123c1eb09b6479a10cc2192cd211bc01c83851fe2091c064841327a20e842bd8a89082a296a544c54f06ce1c2c90086e515121a9477444158072091c20983a10af6153c9e88415019a03241fc8ff104320804b34846f071a0e1459e8b35154e4a143dc87db158a2a8c7744ac58d9e1bf486d8b4325924a644fb4aa384021714544807f045e2a8a544c12f04021b9486d8c9122e657a48854247840259a43088247013a09b406c42479fe259a430a87090d924a5410c8201284a0e149e8917f14b65154308826d01b24d9421b8247166d0866b3482192cde3fc420a959a8ba3378c1eb8c64843359c401c966f1fe259acb34861508260e842bd93d1025e183c06680c907f2080410c846f070a07dc37c85d105162a2417e8aa321b6324437281630cea2ad425c8aba9547074c03f823318ca355c1ea83c702a609ac6e98da50b8a06acb264a898df207dc2db8ac50b8a2b8427785330fba1fbc544836915460ccc9bb4a89825e080486d8c910dca058c56986750971174601c8ff12cd2185420983a10af64f44307838d2ce604bc5358a3314d217442e2931309ae13bc544567389d228cc2e88a68942f135c27884e9142d59aeb35966f86de54f2b36c09d08260362b35d6690dfa1b3c364820108de00e41c2966b0c22032420993d1074204bc86d854f19224b2428b848d26821134b36815308f559b6097937cacd7080410c96692cd6182406c809d27a20e149b294810d92123421b966d2cde59c655e828b14e159be24f8a7505162b02b36ca6b05162adab35d465018a1b3c364820108de00e41c2966b2c724f44097806b00364d048bf566b818a1b3c1c2806f0bba4e6ab34c219242136ae1eb83c71b55086601c821900bd57b627981eb2345086610c8c312a79131e25e868e843300e4263841327f20864b008311276557a686d86e502f245ca263c4c72b5254f2263c039070a1c0c7f886150c2615cc9fc8cbb013a131a7f8c5d71fe1131eb1c85a700be0804af680d9273632fc21f84c70bbd0dce1048372a8a70d2caf445a38b46169437245d1812a1744a295667927a0a544555665924a0a5c5b25663853223d2b30d1930ab216a4871565f86ae06cab2ec2af01f9596e83890772cb30f5476556578d4611eaa5ec6a708f52cc637d86709453168c2d4923e903f1bac279881e93e752f451489f3066e2cc2514c3311451594e97f94a72ca559560e486cb21c541461e29050aca743b41415651886e04ccb1b558d821e) (ReplayFast.packedGroup 6 0x36e600991fc9b6b004c70d4d9b8026448a6c5c01323511ade00986b69afb004c8ae4d6d8026450a6a7c0132199353600990ca9a57004c867401b8026006a2acc0130ab134068769623155e528a649c629097a113a62cc0e50c421d42608c1d7022e056a605c6d30c292fe60e9917a90cb07cc43243dd89c60f725eac5cd1b150d261a492a895130cdc96e4a7f87f2376a411c54f104527ae340918884c70d0cada406d80da098a43ac64510e923b63268874914f0c24b3548a58c52429a451c12b2bbd22860f9959e913f149c901489d8262448229fc40f0a7d21a637c886891370d149f048998376324a44bc1bb1a0122560dd8c10912706ec6dd4891837636e2447c1bb1a5522360dd8d4c911706ec62c4889837636fa443c1bb1b3522160dd8db4910706ec6e04881802647da43dc54f293121e6a99960c90ef079447648758a9e51aa152c20f054921c627b956682db05b4a70486fa4424542436c09d0eb91aee0f9872b0e62452c3cb88210d762192433c04b01712196148837890c71bfc956485d8e12502242dc1bb1ad921660b985052495215e98b853290ab11442264853825e0152428c0932b41213e279923a8beb17d491993d68eaf024c3ab484d85fa1614419484b85f6568a3f4c6810d611ec6203879b89e248ea3bac1ed0096052a3adc325038a59ec193475988a6119c79e47578de6568238cc0130402173c02b935f25024b8a2e7c01301ae483404c928087570794279814503210a9e0099510841b59249f6416980261e6a0a3c5e3294d04fe310856d0aca0084016820d059a53f43ad87590eae1ec439287750fd226d49dd804f17f20a9c2e783ab07fe024c0a3813f02d21c62424c0250aca45da423c09d13d521160d295f690872e6427d8a0890834954544926282070094081483f804a039c081c103071520f641e83cd07823fda41ecff507864002311c0130d0e1a2cae644edaa8e393c3118e7289c3138427c84ed17b920ee207926c817707ac2788409010202ea41ccea307ae3fea41bca7f20f2598c46848338dee48da417c4e9197120b68da92708f83160c337477d8522487a3b2c64b05d1155e8618ec28aab40341e28ff68aa31b4435844c9a3321a8404644b983e2184a23bcedb213d10965ea9075078641f21c4c3fb2d010e1e22d8f66870b07c4307437f8bae183a1a1c6ff10590b5e385919e836f0d0c3e04095866a47aa00bc325064e0714363837e80270e2400980172cea02540db8475108d06de04a80172cea59dc4294095870a0e2400b848b038e004ca3386c90a7a59d4b3b884d114e128c23a8896802f02540098017036e577444441b7910a005c41c8424812b22142498095002d006614c8cb8802f004c2ab85550aa2005c0db8849113a00649b084771142128c44a401980260e2423a81b7002600641c48895023e3da20dbc0132cfa3b4a00bc0132cfa20ba009c013110a06dc25c8016836f004c44280170926025641c8882802f222404a81b726e659fc0098885002e5a3404681812602221c42a82d7110106de0098885070e1094284937108a2005c04a8765011a132403e84d31116223c42a85bb107a06dc1d4887b282622023b2c095071206942858fa9110513261c38013110a221c27e842590da22321c3c013110a025400b8705070e142427e850b011a50d4440888726e2109444541b783d21bdc0db4425875220f42dd888e870f220c0098885070e21447698095002e0234618887b03d21c14a1a807d09a6220444586f7084a221c8d784c92616223a212c013110a0ea443343878026221443280950302069498088871106216416bc387071210941d484671ead004e0098181113e1d92169cfd1078a3f6a090c3c11fa1004e3b280951066519c3648017011a458c43d83850712122c0e396751a9e59dc16981d702421b6416b807d21de4dcc0668893002649bcae9877d0e8e134c42a8c0b10e9004e1c283891a9e004c2a8822d2cee35f4b3a831510b63f647198f7904722172419c26901291d96b3a96772a2e210a38fc46508a6418a389c6230ec919ee0fc81ab09a3073c0ad409590661c4c41c80950973126c4214095910a519c368838707120e1424581cf09a259dc3898095094a229436c81d707ee2204b3a871f1a9e1b240e382d310664cd442b83a908f20b14160837f208e0ca443c4095870a519c36c83870712122c0eb83f72cee59d438f81c70da2073c26888330e2614bc427884b108a1bc499a883b03d602540b383fb054212e4194867b107d20ce3898833108220dcb3a884710a712844514847ace2211a420c4930932226241bc895093e2282419c7132cee22142498882905f14bc2ab85550aa221c444a84a110911c7e3898389058e475c7d49671108e59d438f88948e271c4c44488331d9e218c41984fd0a12142c2ab85550aa20e1c1c48479058a45c443d888f105e59dc382866d1092214c44d88370c960cdc448886f07520bc4823482f8a1220cc1c48479058a218c8b8888f10f6142c2aa8385070e21dc6a7848b1082075ca1885c704c24dcc44f9223066e20bc7e648778aae15542a8884910a621dc450486387120b1c23c4833907220ca389c71311051c7e13588628e27114c232871f0e253b3eb3a88849d9b1bb4ad04d8b8dee0a4c2fd46c58dea10042e586c490c7218c1c28389107a)) (q (ReplayFast.packedGroup 6 0x303c5d990fb25b6370c6968c950c424ef424e951483b7171430741cd88b211bc1ca848108fe1fdc23393110f521e943d0873f0fda1c540e681db0fee119c01283c908b2157c36686db0cd214746e892db1a76039408392f70212127425a8d628a3b119c012855f0a4e1474294852d0cb654549d191530c3a18642c3847917d22ef45d38bc917861b148ec458788ce0094295852925b6113c06f92f70212347425ac185058634920edcc5f25b631d49d18c40839b0f240ed86cd0a4e14ac0e686db096a056c338932c896b1fdc233845908de4c443d087150abe0e5436a86cd0a4e1b6c334826d05861abc25a918f260112d623380250abe311c0ea8c0f1766149c2948bb10a2e179c0c08587093a4762237c1d51b2611642af84b508de361c6818c5117621fdc2f3802507161e8438a91531b3111be23781d4896b364c0ea846f08b212d42af80231a060e2c3d08715260a350c3d287ed1a6636649d182bb1a51364e0ea852d27f2361c29681d527f22e8c6288527082e181c1eb8d9297472e8c0ea43958a4e14ac5c2852b0a4e4d7c996935f072a07540e681db274a056c1768c0f0dbe077c295931714da0c3490e8b3919720a2c98653a58a4e14ac9d0c11b17110e5609d84590fee157c62384672622476c1ca879ea6bf1b3436d935f0cd94dc601b925ea6cb08543b6535f86124f9c9f181d50d9a14ac36d8669243a320460786df03be14ac37c81f70a661f6c14387b9257a2ae29a7c3370f394cd66078bb303b6149c0e686db0a524dfc4888510a62f149c2958309060e4cb2987c54f0b2d4c361438ab8a6172bf410a8abc95f31264a57821515f12fce36685270a561b6c5f9866d17114c0e4c089ad066625da980d54d1b6e4b6c6e193bd1a59091e0b382469b7b050c9de4b5b8a5614a45ad4d2f981e2ecc87d82bd1a5d340e6078bb308ce1194658845321f63742679d53b092612844c84c8186220c3c612cb39093625fa5f9c5270a562e245bd8b770622292624d898e83ab075436d8bf30d9a19b45244bf383aa076c0e6815e95ab1c9c40241d583aa1b3436d866903b6073416281591493149c295932c83ab0b0c0e682c503aa0aec366838103b6073436d8159062a478417541d585861b540ea82bb06520b1417681df039a0c441878bf30356034c56a8c2519e647045244c25981e2ecc36f86d503be149c294826121c62474a5b851695ab0b0c18782c517e6303c5d98529039a07540d585270d9a1b5456a4c0191e653dc4864bf38daa1b3413686af0dbe077c12f90e304da303c5d986cd0a4e14a42968517298a10646814a4997e61964980854507161e943f68c011a7636f461280e5149130062a286210c7a3204600814312594c065f986592602303c29391591b7a31d40c28143125e24d41e88cb8a60345646124dbd9b7a32c2681c6131a052fce012802117e54bde0a291da8f5f11fc6c087af270d340e293852d1a054bb65cc92cd1335454e6239152a5c7153493052dd804a47626c0c47f22212e2e24c8b8a936326c45074d259b024e0c6924d03923a42ec68152cd89362e2a6d9cdf3078a36ca6cec2fd278533ee007805c981f33ec1e18c0e99f74f549664c0f981e149c29683cd27ed303e6ce86df0d9a18541e1852d0a524b741db8cfb1b3a116462385e70a4e0f542af8c57083202ac0668c0f004208fc2c487f90e4a013c016802f096936761e1852d0a524b741db83d31b5e0f343038d9ca5bb4b742a68553208d4b7696683d3078636ba966c5290a5a453c1e983d518dd4b2622692c38cfa1ac2956c4ef197117d617e85850be943de0b38521012643dc1ee49b1936227da496d2c3125a0ccc49752ab82362842954c4ef0f394a1e37e85c529c6184a5d7c2ed05a2206a4d1d4251bcd26765d789a3093226725d7c49b175d2dae5b5849b13191f1e23f814301ce12a43e487110f861f1a940c6210ac21a642cf863b101e1d8406e8c82885f039c22e842ea1af1e943d087ed0e2a435a925c20525a148e637485bb261948de324866ca46707d405f5229808e0572906c5bb18e1480e0f384fb2cf126ce219848a935f35340ac49a5934a26cc4d74d37808234da89bc081226d47f60be868d068251da8fbc4ef174147ae9cd83bd0b5e1aca8e3c1f9238e06aa8ebc0a5003546be1839238a353095c2ac519f811234aa878c4332626140c8785199a84a4394ae5400180020024083474f8e9e0e4a8c9c5750ae6011400d51898c461a140bf517b8d021aba8aed4190c1d454627e853d038e4c4a8a4c4ef24512aae1ae81b28b1f15d42cb458d8b1e150c2c64805803e4e922eec57715550e5e2b6803104ea0e5c40293a08027004c2ee514380265982891c0132cd144860099302a19f004cb1550cd802657d2631c01318c5177e00985de8d0b004c34250cb802657ea774c0131dd105de00981769ed7004c7b5482580262092853c0132b1d427e00992c8a12b004cabc5093802650da843c0132b6541f600995b6a0f3004c943506380265732823c0132ba13fde009949a9ed3004cab94f3d80265542772c0132a093b6e009948c9983004c6604c91802632426c2c0131b093b4e009935e82df004c0b74ecf80264bda739c01326c9386e009934e8bfb004c2fe4111802604426edc0132325244e00989129b83004c9764dbf80264a026ddc0132599) (q (ReplayFast.packedGroup 6 0x29c44a2849b14d904e632a813905d20aeca2555d5a09a0f5c75e476d87521db2ae9d44b2ba3572c6f355cda65a531cae5944aab7b572ca6355b7857e0b0c17355b5aaaa296c53b92a914e1324e6498478ab67080476d493b925a24ea751c6fd0d5d210e99e884289731bf425c4b6187a20f0475149fb96c227ea3ddcb2115822e443dd8b72ab4f05140a48e10ab470c0417c88c8ab43189c831559fa8d2075c3ae558fa6be0b9a8c6d35f24ed2d360eb8b4ca1d74634875557983ae0b741435573a6be0baaab3c5b50ab1297ea4181589287250c24d8a5eaa13542428b495b92b6525456c5551a3c24d5a995ca530cf22a3a248c49113492ab69958aac977f081c1b38bbeaa8f119c7b7553b80de0fda587c167161d54ce3128478a7c315ccae3452786d212d429393e0aa2f1b740ec848eaa23542c9725341818a032c0b780852681541684386689dab0f0476a54fd80de433469586cd091953de868932ca9c71c0c8ae43858dfa0e12a70c1cb03ba034a605c6c71815533e0e683a2a97711ec5c454af981e0892a55d4a300d605fa0d6c1fb0359528e06780c703c1526e9af84b4a9334ff4a46c36d0506438c01d93f6a8ef00ec11551f9801e47e2a35c0a328cf04440ac54578a9e46b2a1cc43b00352cc63258309166150de1b684b5050e4d7c2be822aa82717641b68703210e12d2a08c2f114954ffea2b8950a7ef1874115524d893e2cda318c8d90c62235a482d24d12094f9e2fe8158a7c716949f0c6870ab14b0696086510ab12d264c08b4909362d2a9ebc47b08f2145c219932ca31b46340a28df49dcf11742388ee6a7ab18949e1c6cd23594e9674a845b1d1943ae8c68dfca0d30f1c7ad4e899d260f14744446da1d611b42389068a1d743ac2358f3ea74717741d0535f8ca6193c2ac53419a9a078299ac5af09693096762865b1d911aa66128b3c8d4b1a9435484b4a64707240eb8c7902ad4c5e6b69218a45705249154b5b96b60b22243c041090d4c460e581dd01b54c3688681e0a5ef4bdc330865f21054c2e0fc81aaa60b1b3c370860ea60300842af94388cd7421c33552f7a09e196c825421b8cba086a974d1ff27b94a369468ecaa5b748643688b30a51b02d40588e5ea5171bf4a9c860ea457051470a4bab97563942170c21300fe189c17085a30ab1486637d86aea3f708ac84f8d4f03c147e600890a6a3b307440e481aea377068c0ce81e095ab119c0a1915502061ea40048ad4a32b488420e518f88122cf28c4c52f094d456e0fc90daa0e341c48ad5175816e233a2c6d3330cb616343d040538286014a8add077078641ba295d0870a55435e32d846521ae4cca8a9d2450629453648584a5116544f60aa814f00d544660aa814f03c1441610380d8a1ff080406c491392260caa87ec7032832185287dc61d045943d684393b2a1cf427c0f050d38d2e1a747f64df39a9a44126f6c1cb03ba03626e9d59905a2166a6e8c6c90db2184a6e1c90305222ce26e0cd2b091536de3e684a69b6701dc03986da9b5f0a641478ab29b33166c618891c91bb2374479828b119d364e93195ab1b0f15c42cc4d7d8022003c2c891889ac756ac2cc85711add31be177821518dd350e1b88af49a771a142674d378d0205fa699c3690c4612d2697cc9108b134b606c91bd01fa39ca694c2bb058652aa692c4f309b2281a0bcc179188f05d400d458d8e2a1632243c48725d106660a6815100d6311c04681990d6d347689e8d03879e0f047fd4cb1882643d264dc13101f932560e4928c990f0dac09681e098f3043c4404c758402026c0f04c6f848637b488d4c5fac1a55f262bd0cb26991a261d786892c2a0fda628c3072561311e03585fd0119310637f928a98570814097815a98370f8c8fc4c0f807e00ec0f04bf383a2453486085db07e910be30f842e97d31574869421b8aba086a5e4c5652431206611f856b10312f0e238880722ea44ca5dec19903c12ece1b6836b261601fa436c86d074107360e68d368bbb07342ee45a3839a168a262c1cd09892ec60e68dd297470734a5d4b5b839a582a57ec1cd2b4d20d60e6883494930734a6747f7839a56f2035c1cd00d518960e686248dcb073491546df839a575236dc1cd21fd19060e686408ce707343394627839a189a36ac1cd26451b360e693408d8b07346e046b7839a465230ec1cd2375161e0e686b68a5b07348ad452b839a35f2294c1cd21f9149e0e691188a3b073487344b5839a1b920f0c1cd03c112060f4833123f647b2237c1f91ad2056a22cc1cd0c4a4ffa1e4d0870cd90efe23283958cbe45620efc2b10ab107360e683cf07a20f040ef8daf04da315a0efc1cd07a20f3c9ea8c1b18dd07560119158839b075429585290a5a11bc1ca847f039a0f2422c81df0902196425a93292882113c2a786190aa6165ca8a83bf0c0e36ca25ac1cd08de0e5423f83c908b2077c99a84819a06149c2958529231e166cb098607089e037c8ed85630aca37ca0efcc0f1766116468190fb1746075436f81df0a4e14ac6158cb116b6008c31091590cb2126432f8c87262e487457e953518f208541438abc88b32e8c62f802308b2326c68186cd0db612046e884b50cb219b48ac86211a5d12d6293852b02364cb2240c5270a562e245bd93351491116623380ff08f22fca1e4c46f072a11fc6db846f072a) (ReplayFast.packedGroup 6 0x2d0276ad675265939ae297943b0f3a30764d8833716d70cc459143619b6a559a009c01316d63074043806d1a9a0d826f7d1e123dd377684991d2983b2dac0098a0100d90e162e2838496d7004c2e28b6b019a12e25b5c0130b8a01b41008057029e2dac1388ea30dae55d4a72867d0cfe4874064855923de4c325b5c35900252be652d8aa7042a2baa41ec6fd071901b62e29169062a0d641c290931d45004e41e806d010e3534009836184020d8241ec83d00272dac00995c500da0804297805724b24fe457c80cd0116021c89f8dbf04da315ca72843b18392be6009921d23de01b40a7805716d60b0c100852f1bba181c06482710b324f8488681e100fe54d457c8b009bbb004c5b5806d05863da4100805724b24fe40a9814f2b8a1c6400a82bb18ae34b4297933f183b455c60e4d2f9a5e38041e28e0a9a5f0f5c1e38e6a96032b0410a8b009a2b01d412d4a9f953e26c45a18335161533de100927b280a025c04c946697f31b346df401380da004c1008bf919c7021c649c2c5135d2fe6009883d940201b2328ca6b093e29d2009c0130192104c0368153029e2dac100852f0ca24db49828c9103c205bc28b847b029e3074246940d0d9a153c226465180260324066841300da053c29785c10c12180441e8c9328b6411c3289313091a0edc21b8ed3082a45cc5fc826100f5324e9e88153029e080423d84791a5e1b749bd8581208e5424640c3571ed120f6009806d0c0218240648153029e2dac09d883d183a4b1c2468219155a32d468b8ceb277a31f2556c20119222ab241ec0130c0218242e08b6b0da21b749608c1c802718442e0806d0e32005400983bb1816054c5b5852f02d210ec23d8c0b0a5e590460e92c7043210ec41e4c1d8a5e2e225b5c31100d92d26649847a94030804aac46698402022ca629405012e02649f3406d80da149e9a8831484ef146c25e847880db4d443818669224609dc1fd806d127619943018a010a4e134c99c933d09de1a1467b92cd17f24bd2500c06d0c061c0c334912304ee0fec209836d247a47bcabc852d21da56e43428d7d2c12528c84c452780da19a449d86030e061994891852704ee0fec20982ed23420b1416182bb1692033c063825f16d61b5c342960908f62ab429794692d3628025b5c6650a5e14b40ec8b6b183a511cb26843b0d8201146df4c1d88f635c46ee869919ed2dae60e8d7b1bde34d46718ca9158e007c18c93b096931c0c89194e104e214b487686852c124262556c6cd17612806a348fa9169124ee381838c92270cc449d46698b82421c03686070e0619a243ac4ef09e228021fdd095298909de03684130e060bb4066932904ee164433286030c0e4fe490e852723de0f849a6969b19010f861ab8271058a096c9ee85b117f109de3818277071b4ff430742778e061704a82406da6a2244caf98b6b07f605a4b4f80d70a5e5154a698087294e36d42ec85d30da6172433292eb2906320462b8875091a511c93f838d19ee18b468a933d07c201b45568fb704ee40025b5c70307f657cc489969f0cca164498886130a5a411c31494691901244e99496372be64fe448985d318ae0fec6404913ac6e57cc9fc932907f61c0c30985c118ae3202411c3d11da90fee97080d726224bacaf982ed12264ff42ff80d7010e529c2ec85d30db2022ca41852f20c62dac43a8823288e4cf468a83fb2141244e04595f30e060bb430a86130b221994133826f247a244cb4d90470c4a51a2970d5f305da4ca40b4963727f248748f7969d0ba636d462b8b6b96d617fca53969b06824b841fd96392c124282b4ec6650b2257cc38182ed0c2634cc823969b28d201540ec8624ad372dac1fd96390a5e2a7caef5639a67213bc9664a9f86de1e7465c89b105162a7ab1bc7032d3557ce381963922c2175c658969d0b4e18540e585910cca14a4b1b93290d0a0ef2423c655258d004e3088201013a58e42eb88472cda169c30a95f3225a1b3c00955d1aba24342b56c2b11b695aae06880c903c15aa696084b4ad4f424c29656a58e06448ab17d62f0402303c63a8228aab30b14aac56a38bb25322a7ed0871941496604e963922c2104cb3683f324b21b2436794fc80ef01dc1dc56a1981e08a2b4fc61104da035ab4ed1612c02211ab4dd3fd0c295a663418ea2ad2f1a0425a5695821e006ab49c6cd089958de34285af0ab20ef48968629001e0354b1b83a2ad23510408f568f8426089c30ec07f0c395a366ba942526ae0e724d1c9a3289558aeb15897f05fa2662b40d67714ed59fe0e7807b1a9d59de27796768897112c7d45609a6e6145a929c1772c112bd653382f515e906b692981aca5532dec5c092a9166d0bc64a58a6105e22912521ca5d05e2290ab3ec51d023d59ee1569460acf31bcca90567789f6273ab3ac7f72b8e1562ab4c6510b01069e28b81a70a215276a4e905907a23b0a9e4c5d92ad1420e841901f27923d3a511ce671c2a4f2472044d589aa288a020c041025e0e92ab2d56505d159c628e86cd08f159ae193817eacd34ca49a34bcf979e12945e5566386020bec4ff566180de130c1dc56498de6328ab15c30105f62d02b0ac6b703c2053c02f53b182864ec2b05cd4d003614740ad55fba65a4f842cc4cdf87760d6a4c2ccdf130957d618494e2a6cb0ea49b2449394da29ac2498a70abbf)))) (q (q (ReplayFast.packedGroup 6 0x3344f3c6130ba62ee2240c5c100262ee221dce571fae08c47c843898712004c168955f235610ea236c253247910ee009806d0712035c303846d13cd0e2621d801305a2555400983890902279e4f382709487290c4a3443b871212041388013177216c412c8c6f0e0632c487682d1213246ac7698c81087531be00989e697731c0c1e4448180da181c30285c100260f24240438980260b4423683892aa92c6668983d7186d0e2603682c7068209741ab826b0e0632c4236921d23de004c168866d2d0e4e1436c86490c8a421c6e885b501a20324b26847b2356359400a83b5235a3ea458c8b79156e2da41c48b7a92d30bec1778968975f4b1c5c4446d84d6004ca188baf07f20b1c1ab832f05a2593423d846d25511206a408480975f2ebc03694810026120624095fa975f09ac0098a599ba227ee381866c93cf5284b089430898313049e946698c0a0ca62e083c882d30a2c637406d80260b440b492250652022c0438bb91a6629644f38611154655d41fc825f279a0c9c8a7806d10360b0479e406d8a2e01b4334933d20ce0f1482949e784da0ca600989fb1a66279c8ff957502d20ca413894e304aa4db4a0282c123ca2ebca968ce3218e4d1a4fdc9e7280a47fc0b4801304d609849e6832b064a0fec160918323ca5442036c5171ace36ec99e806d13f536ee72b8fd7047e4192509c9cb14ee0cdc52d49e782d20da400989e70c224db4699827104aa538c06480d11aca284a4f3c369002617041358261279a36ec20980d10192180430493d3082a34b46b289e69b77302c8de94ea9acb015cb054d33868205a2696c5c121e905a66998169010e296400982d11aca18440678d2d1fee206a696c1691aca184406783f926da34cc043808b14b2004c1688d2d218e36167fb93469acf412c7e6823f1ca1359613681689a6705a45dcc26d28c905a652c801305a22ee40b4955f103505a60b48bb9280a4db452c8013221e54b467190c729a12ee600982d114b255540b48aa300262ee413890ed28612ee652c816917721844068936d002609741638a1302b604bc772964d29752ee69b683571ed2284a0b4c5c104d6098491e81691aca035ca70940507f218241fd8bb89a5b338c32895b499c7388c7044bb994b2004c168910f175e54b45dc90c71da92ee6a918b1113c227c47358a8789de2d0a293ca871ef608dc7f4448184025204293416980260b4452c955504d6098452c923d02d2004c1688bb907f2034467184812a59338e9bc8b11153f27c44d884f1153d277609789dd258d2ee6b20948114260804293c52702b5284e02f80392cd1278650989e096233e2c7e6823320952c1e82d96431fa52bd67e983d11d3d05a62e081691ed21804304932913cf017c01c8035265a4d1c4eec6dd2ce919464f389dc890354d4097815b01fe046c3288a8f14a629844e795570dda59dc2404a5980262964a71498b95ea262a489c2fb122625f256dd41112a129662e0801321e9284e145833706622a924f0c28b13ae0ccc4f049e796220cdc1988a5893bb27549f889c88edb0acc192406d80da0cdc5838a8f17722b6c5ee821505161db2036c9e7139e284c4ee806d26ca28825d9c2b5064d0e360f483758dda0dd2036c9dd0516273a009d37300261bf42e28bb300da080425c838d0116021c06689af0236280635a917b0a250e3600985c5071a2ecc6ee84b900da08045008271243a015c0a780c923de1664a5b910d0dae07825d9c35900250e361c28013871a08040098aad99c62802334ca8f139e34cc5304527821e1c62009c527071a08049b98013243a015c8f782c325962ecc334808b010e03346df94e504be0aec193831113e2571492c83bb08761092334c153029e015c9b982710cd20c44ae296130b3236d48868d2d0c1603241f08aac9a5b539438c80151a512ece136838d0a4e181c38c80150b820b0c9658153029e08049b980132cda19a48de83bb04c20aec1928d2d13e24cfcb2d4527871a08042938087176651946494d33866e10925d9c26d0a4f0e3410093732cda0b0c33485270c224c1413890ed2ab2053c0648c910a2e4262293c38d040255641c68013058619a40a785270c020e3400982c30cd24dcc0a783e102a6149c0648609155b324428b9157155a4282293d37307c2170496591bd21fe302c38c8c752c8a10ec2934669840219a46dd815323a9149e59e8abd14e20a2c95a43e1976629c21c6d3730026149c38183e10116021c1c686651ace32c477a92cb04be0b1415d8d330da6180ca538db51b0a0c9ca8489f120e134ce2c887031a6627c48b984250a36145c23c82772a1216d48315173ac9e2024b2684b508f635c4891cbcb09f6286284acd7d29453bd613483e09acf09b41f0493b8d0a18ba1c6c5270e0642541c643e18a4e1c0c9b9801322e632c4891893b0cca0b0c965827107c253841fd94d921da14b4699868513e2145c21243e1a2e60b0c96582bb127609c429386650e064dcc009921d28824ca402f91ef1ce600d41f08ef51a664ed46b34ef58da6174c3018ef49acf1c0c69989f104b616c425a86d59af60f146b343e18a4e199438181fb0daa2f4c1f0493b8a4e24ec8b9c5270e064dcc00985c1212a164433286070bfe035c6f684b520c605a434286250a2e11d4b4890a19f522dea84ac5c10a4e1c0ca824fb7a49a) (ReplayFast.packedGroup 6 0x3e767ce8a90a12b33041fa508b9bb60a1a829cea51e3606148294a29945248fc838c1f10b8d4196a208d4f1b525614853505dac56546282dd3151d9d277e4e8828b13bd41664e8828f13b1414e7e1900717863c6a828c4f3137d04860908fd29feb4dec01b937901360a127c8c21f0ab13e2e9af90789e7b353c1714ef588f611e427e844e9dbb168c2e3486fa84a15fc437444b88a2112a76ac6ed10a13a763138d7c9cd73ff41e38eac994f157c653838a9cb3411c9b64cdba7f64f2c2af8025071639643d28e9d19b63ab272cc3c71ffa4ebc7e04def86960c52699cfd1078e3a7a5e8c1c7035517d614c85f4907f117441f4bc3804a2f0a424c47110911aee14886ba9767174c6f7478789f61e1a54fc47117a121ee2a9887a8d1334cc54f46878d0e2eca2edc5db0d1131d61b68c7498a304b462845bf8b7e156230ec2130c39117e2d38c768373117c0dc4afd86da2bf272bc0131cb11f4e00987d29bdf1c24b194d9d81f257823c3c3350f0d361e00980609afb411c6da858098b30c6462c4b61a65e448a4eacb611fea0f1c7524875a67221d427884ef05f6275247dc30111f5358e880821f28c5356e6ad83cf20a1356e82b83c120b92a8e2308aa298df07e48ea8df2890312046374cb19b3a2bb417b8b4e988737cc0464bb58e16462a551c4652a8d269663c8b4c91bf237c4d24a3588f211ec282844e934b297446882911469237655b8b37176a2bda411c8dd051a0a5c553413599f6023207bc29711b9026602f944102fe1ada009d3730026208c09a81311b7e004c41180f7026a02648fa805f2809208e07b801301320e26184919a81ef03dc009836b071204b46c38013071202644d285c1104526961c4801301323744a304389802602641c4898593464cb21c4c38901ed1fde1e990008b7b353c17342db930a310a07bc099002616f4a0282db01ee1704183958e81ef03dc16dc2db0b7b16f43fb85c100260264411d35f28c11fde2de80f7802603dc04c936d28c116f607b85bc8f470f34b2c45bd8132004c994805f1b52353ca0a935726da193c823446d887a422c1e38edc887b0f3441140f78132004c07b9405082755442cc42db81ae104c00980992b9903de00980f71bde4dc46b140f781ee004c2098cb081ef0264009836b237a520407b805718ea497c94d40f785b603dc2e094810132004c933843c85b703dc2e094810132004c16d843da6e255ca16dc0f70c0a17fc56985c10b8a5204009836b262a47bc04d821f286e156431486850fee145c23a89a481ef52048de809900260daca728dd105d650542ba962f2792498423685591d9e18bc221843d1349026616d85bd0f460264009836b0c96022c06380871a9e033c0f080f71b7e57d43bcc7030c0635f425a45bd802602643d195f505b6004c04c864b0e061e8c1b58603096a189c83185b1057e09c216dc0990e061e8c00996ad0c2505be3bc85bc81331e8c00982db1546356c9b682ad0402026406682c121bd0266100816f24f6026404b82bb1db505be096836b02de56dc1384d87a946033418391789ab70b6c00991e11ac505be06496ab192201d40b7956a9547004c16d82af0e310b6e6ad916100261e8c55184131ba20b6c6c39425244209440218e1a9c47388c75583cf1d49388e1e883d72009361e2b982e921a204d41d142db85b20b6cab242d185a23f4a240c3cd0901361617f89c89acb003c1144d5b802656f400982bb29ed32c69fc94c6928f2a0452e82ff128d20ae38185ff2b411e8e13680130f46080409685c126be17141b584b7060e0abc15690471b6a498c38c82230c1212d4347882b1da656ca3d1c0130b821e8c6ad90f51961356e2e0935f06d617fc30286070c4e5204823857505d132c63d180130b824d7c158904719625014174857f298d32c60098da922492d7e17e82fb12bd26164c282fb06022d7a621ca61151a0bfc4a547a380260b6416d85c126be559225cc7a30b79120682e83d320b10b461e78fda80db1894246401380260b4403684812aa90bce54082f314b90e161ac921880db310c0438013097201b41008ff680db0e140368c43010e16642b98571268d12e662180cd097101b603685c518860e142c88269262d310e1c2806d0b8a1bf465880130902571425c86031b0e244c25a8681076e50c225cc06d0b8a12e2489cd5b07ae310a240c06d070a424ca5b4385870a01b21c4c25f247901b61c4806d0baa12042cc438980da12041c480870026244c06780cd0b3215cc2b88d849227244c30986cf0712021c0098d650402228c6a6910f018a582a6b2c06d0712244c6e88481010e16642b9934698df419c1e790589807494c0f0492d81ee0782489c26d071112061c4808b00da1c0c2c8848106da48f42ec91ef08da099c30995b90c2e4254a09468b85f624b4489448187121a2c067848118de004c04382d1180534ce03f8235045e2ff2601cff723551a2e637848100260b44a41910f235512063818481196201b41c4808b00260b44637826904be1a2c6b24a9f80fe33b41188c028d17180c1fc91a10b222ee43458d330ca2188c19593cd00ee16d2345cdbb153e16d4345868513e2145c99e843a953f36ec8a793cd153d3826496899a9b773f3472882311f15359638184810026279a699c3f92d0229c43ce8a5a98df1c0c24083890026)) (q (ReplayFast.packedGroup 6 0x2d9a4ffd4cb188e0c924f7c5bb26ed25765a08585167d10f621e89ef16a20cd458645f596d22dfc5358b7d166e172c2fa494f94ee296c1998a4e89b32d0c59e84d9167510065bd8b7d166e10045b4438d866e0e32438cb3717020cdc50145eb8ca227cc2c289f488db29fc858443d93de0cdc1988b28819710f4065846c8803100465c437390e22862171c6f50dd22f2a068c9f513fd032e1ea8ed08133073c5e8405f80c2004c02f809906ce0db4a9e405f81320dac1b3805f235633b202fc09901a209b4689825f19a2167c03f805f007233d42b682c5058631f468b8cf10576158462c8cea8133034403080cb002636a404c82c7058a0dec171825f243654f2171c0d100be00d40308099058a36a416082e301960b1c1bd826d019a004c4ae859b10363f4c7ee8fd91fb617ac32d8b9a813302640688061019a0dcc4a744bf88f612fc23c494f8132253c068806100be00e401a805501964d4c03080131a29253e4a7809892bb1d948d582d0929f0344136805f007200d402a8061019a510499491c11a3a4c144d040998132034403080cd0a820264030934900c2017c01c8035298e53443649162813302644ae80d100be018400980cd0196253a4aec0610026017c01c93292a7a47e436c9346929f54f487786cb23f121e62d38cac8133018406880cb00be1adc01a8039019a417443c90ef0a761b2c62f96610242034402f80392652018406680cb1b5200d435b887921de1b249a6853b01160c54562809909fa533243cd05d25ca4cb4a6389b3062a21e403b826d1ab524b6b23808c90fb253c43e895d0516261a079c0f31259430e17a8b08a0d31c14a83487d853221f22abd0c30aae0f0c75f4e899d120f5c834530da2a60eda7facff527d94c1623c847b18ee12ec9f744bf897e113a97ace6b0cb64fea970d15307794b6e39a95b0a0b311ec28493c51de93a9e75383d307aa3aaa753d00d07ae3a9a41cd059107149862d585af0a5a4a42923d52728e54896b33894ca31710245e3517b8e025a5a8b9d64b08f5454e2d59334934326844c742b7856e0baa224c4bb0891441601280231d0141c612793ec9dbf3b7c84650658dbe4fda68ad5df0d520a64a144cdb81de544a2d6d50908f10836923967481a3361c2d68061041a0344994944119b65664a9e4cdba14e15bc912420d841a361c03085ad01a24d24a9e4a4d8a164922106cda90b5a4ca403081b520ca08349f6881b04c250c250eca4d052628ba2d6c0d10432510499480611b0e287416182c50576017c6d48e73006a336c1878fb924c20d6c84c91050b5a1c1402a90710a9e154c2cb95048b5b3ee415d82c322e6105c36c86d303e216b46608d152a1218ba882d0a70ade4ff266dc05f006a51040308e731b520aec1618a1d01a208649948d871f7249841ad910519b60c548b1934322f5336e1ad82bb058a0b0cab28139248a1b6466d9172a20b06d48a9908a9f3b13c45074a1d81a20864a2080611b0e0b0c7398a1d231645a4882916f1f39462e6c38061143a462c06850719dea46b47d48aa89db329b453a849d1289336e77a94cc81a3018483880d119b63b649a992db00be36a401a91e529694a5e35f9296a5b7018483880d11db24d4c66d8d8700be36a401a876525b6169c9338c2ca5b746ac69951398df619aa76cccdb2652018402f80391db252d482e838322721b249a34ed999b6018483883f92652361c9a48ed9232e10442cd892320ba2e5c5a08e9f259b0f5465c4ed9a0ba34ca66dccdb20b220e499482c3057636a49308fb899b741c49948d8719b6169c8cb941d07ca3b6416182c5057630b484386910df61a0425a8c371a2e33ac63e8cf1224b061454f4ed980c241c49948cdb232e10446c391251db230b266dd60100c241c406493291b0e4ad496682c5057628741fb8cdb0cca4874b0b9259186e0f1c67c52cdac02018483880c92652361c2cd8a1d07ee0b1415d8cda901b2e6c4cc880d1681458e18a8def22c54b2e1f193ad275541c699480611b0e388c4ea91970b4e5804838960ca583545cb5452a986d6526a94dc2fb05de25c2933c6fb07914986b2991609dbf0f1c76f425b8b66096c23190d8a0b30f141e38eaa899f05dc267807b28713e66a2c932093bf170c9af925893a3277c82c829913a13a6674c83c71f3149660f88ba2a4a746b47d44cdba382465c66d4f858a324f6c23c45078a0e06ca424cf8520263c7c4248fc695b72b6c4c54f9184a63e42926c35925b548f63258e1aa44b50648534f85846e3dde7bb8eef10923e1290ec54d0b2d47be876923ea3cb1d948d549b7858e0b044db827091f30a6c47c4aa99552553a8c5d3292882429ca9e4d2996fa29ac14c8b369a2b0b0c1388d2902e234528bdc6cb22e526de4db93b4a2e7105c1fb9161a1b2118c9da512580be00e4a6349df93be27f2891cfed08e23c524dbc463136d2bb653382931475290e9e3859692d3290c4b48aed05ea260246ec8dd14d5443e7ee84711e2544367528f1b030a3f8a86fc337161532ce232959491f30a6447c4a1d83e253b212ac0fb1966095400d49ef93de287419989f8a143072c0d55053a1ba4e2a7cecc2d266d2b7e8298fe291cb23947ce4add99660b22491d47b1fb2196c7ee48e792460a3c14d88e6924724941468ade91cb248c147829b11c9248e56e828d1245) (q (ReplayFast.packedGroup 6 0x1a5c7f3489fa0de0f1483d486580d254ea41ac83507a2396a41acdfd04623a5a3e3c9311412129450645d383ae59fa2c4c9d305f227121d7c62705910eb61d683d507ae419a1d6cec707a63b0a196c1f503d622a210bc0a9042e09663348d2c842f0ebc3e380a90c0e18142ff932d25ca57142cc8ad32bf6432c0eb826d26760eb41db8ec083bf5a1482e40a983be2ed40ae832d01524db49d982c124ee55520efc32d01524db49d99575042e09643848383113e183c30e881b0ba6077ca42432d815255d49b68217042601fc19691790b121c24102889f26ed16261968bb5237205748bc80a926da4eccaba8611042e162490992230dfa09449d0821300fe2f44963915b0086431cb12811124ee49fca1745898026179c5949425070a2e247198fd91f9e114401085691246329a196c0a926da4eccaba8217002609643848383113e183c1c28b292a965334a5a911527250966054936d2766085c99692e516522f442ec8435086e0964247803f1d9d0966487832d218d085e054936d276609645da92632aaa09648dc90f301524db49318bb50276338c00985e7070a28cc5208e331ef23f6410b8ed1004200b48d285889047413c825858d1ca10966054936d2766208c384838304b2206c17282b11dd10966054936d2aea208c44f83832766338c38480a926f2445412c482381524db49d98823075f0ebc996482381524db49d987c799c654b21d7d0d12d0a206a12cc01314ea296c4678a331396020437988650f321ccc95183f907fe183453440f7811241e2078c06b011902a641a8591075e1f1c41a80f70e120e0c054853d2bba071c8f240a9815203dc41a882322f205748dc820524da057c301812b26ce5a1c84381171db652dc28c825927160ed403d40a981ee20d42c887090792154c5d992370d8202a429e81c5038e0724022847b08ea03c400d844f076a34ea054c0f70e1220d400983c9219e48dc2e986131766154c29b84fd270a02a408d882381ee1c2441a87c707062b723e3c8350b220ebc41a87c7219e2ee23e3c0f711ba103c1c188350a5e004c47d86c1070a3f6ca5a83c51fa2453c4a38845221e12ec3e3438590460e124a3c3d31fad23ee324936691bb03dc41a870913cd1f1e7198fcf1faa3c4c7be87c6906b20d407b838311ba45e48dc8205190e555246ec0f70706417441ac0f711f6584cae2860307061c242cc91e1106a251ca66815d2372364c8d990f30e3e23724a3c5730ae24f84a1e84892582071c25e853c906b51bc07b88fb0c065714b09859923c215c441a8709222a103c00989e1128d20d638487e7106a0a1c12781c90a7a485c27e868e928f251c76c937b19e5251e1c184fd0a120edc85f894714de272c52d8a77070a2a224f0c0f70e12445447d85990ae24784ae2840f070645449f083b7038e485c4a3943104d2284ca7c494793c233ca47dc0f70e1243bc0e594e50c821662036d3e10ab2432c03645b3810259e2249c94729ba26041808b4e868f0d1c17d88fa868f22c417e88ba81ef03dc2ba83af068d10ee2ec905a865b3e4491140f7865a0d1c07b935102ba4d4c8dc90f3176a043c5dc811b0aa646b424988dd08ca114ca92823b20150cb61a396a501ee4d445da815d22f2043c5dc811b022e154c8d6849305820b1c38f832d262e10f46dd434781ee057408d85990ae215cc5d740f7868e03dc381945315b90d1e1a380f72d4a0ebe52c86030e065a1c33686df210e4a6c113438595c2233a1a3c0f70e060d1c91b95de868f03dc381933719e603dc38180131772174c30996870cda0e1432489a107a60f1420c843b1f1a0ebc2d9851706ae0d1c4fa49e1878a3e3207bd68501ee206c99691e121a103deb4296132a5a4cb4a1d859923c257ec6da857303ae34ac4f090f32d0a004c20c83f700de03dca5a49e1a65a34acb42943b2a5a5394943952b03ae43cca508269233e01bc6dd89e11a394eb60898586a71701bc12c85b4a6f70f4c21d44b98ac612e41c5529b84a64c527c6cfd11f1a08c47294f958bb244827c7c43508f1396e72a82311f1d33ce72d8f9504623f6a56ed3372355268667989a0807b00f436049f5823a2b7423c49f193e2382425280d193ea034256dc6f70c7d120e21984832619262e4c5929b15b511661e18ffa815311e477a80a908b116c62d8868ea6f329ac4a284a314e94dde30e96a0942b127450a53738026166a6bad5cb1ae94dc60978de72b8e08aa9b2c01326394d4e3819336a6a31c0c91b5347802610621b0c6d10c8a0d8299ed2c72a6946e60e491b8a66f192c33642478dea091a99ac3f52653029492f5187a30e53fc7e94d75a1a20e746ba857b05d137de2f18df69d37233c2048a709bef029c14442ff9156235c17f88cc9b5336a46fb8241046a3a6a98dc47908f6120ca235185ab4e461298ac5752c3d4c4699c923aa437003c008931b0399458e9af82e4a16352148d0404d80420132768c55f0ac641aa762c021004a384a6dbc9970b0a26626d4cec51bfa08e474b4d15a4321b449b44c598c8e165a31ec7a50cb636da31bc63d0a8a18da60ec1ef10fd2f8e607925e97a343e48638489091615f430b4b29a45e0894a128227026e571a586cc1d15f117ae32889f30bd616140684a7f94322d2c1988b2489d721fc1bc94db17c5135627084eb09a903460688b15066a) (ReplayFast.packedGroup 6 0x53b41fb409f84da027a680c089003528860448a2097cb084c03f93ac9543233c52d829d14e528860fc85fd135d285e2e194fc86e7285c510837292872744198894310c20a2c550494385322872460c29b052e2cfa267c9f30ca223f414d88c087e34884ae58d9b2b020a0215ecfed1e2a3fa47df855d280d09de13b9235200109de1ea83cd1d49027e15e809f04d609dc1f891ff12860b1497482bb064a288c26791c0944710f45548b6a9287027c1f8826b058a4ba422880d707f247fc13b82bd05da11ec23c84d30b8e145c959843305762f9432c831716d6288c841885f047e1e744a14be593e2260c5b5d1051fda3fa49d78fbe8db338447188bc31c7d0fc613b82bd185a247421089d484ef0af413b94ed247d09de135809f057a0b1413b83f1056e53b487143f184d60b1415d92e52ade0c9c1f84277857a09ac1628277278e4f148a182b783a207240d54277857a0b1423d847904ee4cfc5b54277857a027c162847b08f20c5415b821d04ed0ade94182b6899f217c250887c84ef145c99f964d04ee2204267409f857a0b148be926524f609ac985809f22fa0aec19283f1862e593c501890117022dec5be9279166d027e162917d04d64c2c932927b057a0aec1928c2d062e10841f89199013e24744ea43f187e242ec83783c71d9503be1418d9b05021b64369888101de543a5b5d3fd1453220487148f99ce649ea3b5c073232d027e14081c903ae027ca3542bd8b8653f413582bd0ed60b14176831522fa4c2c47c955b0b6e261648e91c115b523e651492212afe54a48e08b63093e23e45ca476b858a0af413585c3297a595ca7e831522fa0aec8ab930b0a062614aad8691123a10843b59319290e196c78f8ea91f8e44947f4476ba21a1daa4c2ca2924422daca468d010db2178498e947113aa3b7c5b18be52a690ade6cd828103ae0adc44042bd86120c1c972830705760b142e1935f297a595c4c2836b096a0c1c6ed82bd26592f9611f865b1cdd2dae9108b6b040210725b5d0b7232926c69e68d4507790c5e4d88b6b21be0c5c19a89b093b72cfc5ce833714151dae4f289db141a230c4e5876b141519a619281cf0cd124864e084f31271174e490840b17c90bae2e982ea8bcb02848eb44358b46179425a42bd857a10d431741158a121bfc90b943f08ea53cc74b81c7022a1a0433e844f2b8e0e6457342bd857a21ea601c65b0c6d15463648550975f2e245d792e4917b300c45e4b09a6ae0c52573d4c30835042e2e6810a8c532d3c24641a1a266159498f419b8342066c0f044c78d4618a426349e98ae22e8a47ac9e916120cd457348f19c4e2ada462c8f5118a0cc44784adb94062cdc5be8ab715b6240275ed3cd0879277e1b589de80f701ec695480d95822e6c2e6880c9d3b26244e0833712713a5e6b686b09cb71a04acd4e51921a102c5ce4e2796fa2cdc50185cd2a6134ee2308d3a9a6f118469b85eb08ca42b25b5cb6b168537f60eb90949b7738243288c01809630021b9ca1706e536a60258900992b04bc24686c919292d2e5a58a19066e2f2a6a5c213218e01fc24786c9041934b69e6942f1a5934ee2328453215134de232907e9a5b0c9c1928629285933ce0f785cd18e132c62c285f6944f16148984a2189ba13dc51044cb82e6132a26fca2709be288264ac6d10db25aa2601c8d9066a232a5dac081017926ce19383251a8a05d44d98b4894373a1c1e38f48942b285450d49b3891e26cc368966a97670c4402f4bafa2fe2d3e36886d90dba5aa2571c30700bd2b862d383e7180529f62ee855894a30f1c1eb909a939b0bf449c48d1855a59ec3688326890716bc89f437f844e1874341821300fe089c11294af0c3a003c0088d368653120c8e3421780260dfc30840a9842e1c0c19480a88983004c4e688d114fa2a0c93e8a50842f085ca3e84c095bb3b9c9d242f399620bca411ccad2c1d0dfe1bf8418898313042e280a88983085c5da84c115c202a2260c0a915ba130410b8bb50bce05748bc826104d60b0441183250ca12b762608217176a0d1c6d48ce315ba2b862e0890f2aa92b761eb8e2694b3197c3308eea93eb0814384853c93cf046ca5849e19f9a39440588ebc8983130430380a8938b0814ac34963804a008470a49479ada1aba05ad28d016a02dc6ff48358dfa54e430946319d423f8c0598e348983085c5da84c112c65552260c347015209843f3826b0b8a461c10b8bb50026130408d8af5106a237c31889468983352c30285ff192a0ebc82385730c8242542604963a4c6193c2b890471ba1243e9af9262898352742608ec08cd3351419281d12325120e0448d4d236d085e33480a90b8243d405486690b82120c10b8709121e103c300838310360dac9af82e51aea3a72487c6690906085c38483832c822094a36881a91db3a7c1ea8fd68907085c4878669002602a467188cf068e180420785c10e1243d476c937911da258c823853d0aae55a42bd81c70396120c246496394d2445427e89cb27a629bc04083a91d7d251e82f83d11d9119a60548669042e0e0c82e89468ebb1b041d1800f014a50743ae49478152181c487c013068e2bd48c38835119d0d1e13680a885ff0d1c17f48dda76a09c23f5c7eb20da1a6c83345b18b620bec17a8ae28b6325cc177896286470c8c2d843618c8e0d82454cfed1fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46fc5ae809f19f6023402f85e1029e054c1d085b7123a261422f887104c20aec4d9831697a72f4c1fb4c81811631e61ab8f6a975f1d9c02f492585060a1c13382b68ba7174c203840912492b862f283f487430e842f094ec9447094421b486d807255821d0c5e1013e34dc1d0803910d90e8669b809f007217849e383a108222ebc0668e99029e054c5118c812635288e69b809f1d320c1c863963b0ece00e42f08baf019203340aa93c707420f8c570821902a6470413582bb1ed2288a5d7d3c7197521b69e38c2d10d92be678f9013277a3f1a570c369082a311c86d48f196fa16145bf45e18bc20c4474c45e184da23c40f88c7911e21784570850d2926027c2db8da902a60d0c4c24ae18dc21b2c2e185e303e2106ca0490ef2b4a071c10694cc8bc323c404f85e100be1ed42e181532a7a07c42108ae08bc3170c04f85e30bc2105c02f815302aa1ed472b88c115c333ec5d748f195c2524c37f8c790b86027c2db82ed0a1a2be410492df2462485c1fc80c90d464b0475094cd02a6015c8e0943711e13a86a668057286e54f257cc6ff013e2be4735d40900bd2be62869493013e16dc20d8e9902a605541a18c410af22612570cc790b86027c73591691d423a640a7815500ae2b84b068af92782591487f4af984da2752570c3f9082e033406483f715c20bb41b6836b00fe0f8461b92cd15f13a868b4809f1d32053ca9e836d013648fc63a8c9104ce15e420b91bc9d33017c04f4e6b8b86027c2108e6b00c2054c67d826d175f09dc4ea86a72192117c5d74e6b9b521ed44604da980c2027a679c20d265931e604f80390b8633cc63c86ff1a6e082402f815318824b7ca1a9561019a4f4c6d44c799a6e07c404f805f02a634dc67985c31cd609b46f68c7904ed39ae20b80cd07c636a634892b5279631e497a95411a2d34deabd809e99e7086404f4c798d461a9cb5485dd19752efe8b78bbe9477026c91087d291f30804a028159021e23e2473c3f1273923664738a3b15260a5446c4adba8965a321b9c47506e6113a1cfd5930146029c1cf41a1a69a113a04fc1a11486027a567c73f000506860d0850d03421bfc04f85972a7e15c45679231174609b4a704acf813e06842c79493118254fc2db8acf058a0984a1f828315b52b3e16291c0949b27dc2728b3a92b7072c29e4959839214f20d0c09f0342290a471c3130b3522b645c828f115904564ad88e3022a257a471c95b292a2b3a318c0b50c610d261a482868343027c9f9809f0342238c1ae808b298a538485e86a30d4e2562471c26d11c52566320859691c7068406b83f929c2027c2db82ed0b3654fc2c786652c762e8ca9e8cb3058a11ec4784373a9ce11ea0d0c37306ba1a4404f8421146a166ca19930f0b1e230432c86671fde3dfc71c90072c7a47cc010933303421e7c30f86210e223ffc7e1911101f658a2470c8e311c242ca1c0c1d107ed0dce04f859b2a7e165c2108a351182199c3328cff0c822e8c340900106e60b14b2b409f813e4d0c04f834b070110de440828083fb07f47b54381813e0e041368bbe8703027c186809f061e0b141c093c7146a108404f830504da098461694ed25ca11e4996952d086e25641138db921c528d685c840b080e241a380c3f128490e062e1809f0e0254141c081c706ce28d41629657265a51fc106908f2d5128d604f85c30e02541497249599d3227541198ede8db3111c7d4425bace228d208ac499094a256204fc26b04da096c04f8115040a556212dc26d04b6045404f891d058a08142db815926de4704094809920b22b6a1a4cc7924c9096e1a4825b02290d2608a830706924f1c9e2822b0076450a1a4c09f022a230418882ed068609841629221238255fa12dc261058a4994140411584d604520b6c9a9116a0a744c0411584da045404f816d04122a8406994b923fe025c8cb953d04c20b142e392e925660c5c438416d84b6247408a93c5013e16dc176834904c20b1415d85c7185a43844388317030207fc9508a4d02da1b6422691d11202012c4c7425b822a096c5aed0cf0b8d21c675083c71fc117d66e094cc84b721c41fd88710bea54f412d811504da0b1415d91ff23822dac192831690e317d4a9e809f04b60454438818103fe09b416282bb149a4c9c8e08b6b0db229ac6d4930290e354f4a12826d058a0aec8e08b6b10e20c5c19281cf1365096e2fa8267022a096a406c7052a09096e176953d0b6e4f1c1138ce504520b64007825b27f62754735865b07f22032550c209216d17d608a809f0b6e098413682c5057648845ae8315154208744ff847b2cbe34dc21e85f496bb1c14184956f29312a8608a8c2d042601fc04f831505be2a848a088c113a92a8629a8edc942f579404649dfa5fe58ec20d434994e6277c20588ce854f0a9c1a448c195422304484829911e5277ea9e894514b629cc6798a328af3488486c90b4822b0d6404f86ff0b860454a7e83150af24d7c87781c72ac915e604f89df0a1a1bfc2db83150af250d4162943f1309277e37f85c306da4bfca7e831526be15e429c90ef1746071c9228dda8af3106c4ef8ae6822b027c50b8115062a0b642bc89a3299915e608a8a170dfe170c10f8d6d255215e45ae4115822a5692761d2590d4e2d3a04fc261013d3afe0cd84ae90e721cc203952e837f4f149e381bf1c4f) (ReplayFast.packedGroup 6 0x4c1d082bb058635fa064c07504020764390815e80eb03641008af9002601d498780c90b3650cc42993c30986487484393691146582c6e983f926ce5a1ca95841501fe053464885151a7610f4123441580262be403a858f0986487448780c90402228cb058015261e166cb43952b0572421c9b380d92866214c9e193692116374c0668fa905922aa4135851b1d4d01d657c841509860804097815b0192436c07688a3089621b4767922f01b24d2410c80cd00260b1cb058c910cde01d473b8271196614642e18ec2882b112c57c93d107c6032410084c3114632ecb0580cd082a03642a793c30af610441cf9255108221b410c80131da62ebc33789231dea39dc0688e571071112e57c80c9089604bc96396730c9a3202225caf90192080426188a32c16005406c93490896053436d82c1192201d45248ee5096e22048054ee58cde004c7728e772aaa1c7a225c4c315f2032406c8ed326920804451960b002646bc772844a9deb137ca94444b8cde0b242258e769dcb09447fa4ed3a692080406c8013058e09748d7866f1fea39dca9e91c09d831a0c694c6ff0d5d2fe6843936695f3130c451820102be04a46df955e955b2be48e088f0874717741d1462f966e32e45bd44c3802656b431780c90402004c04f80cd029e07847dc80751da61b34186831102a603647d488f11a52130a317c20115590b6616c821d17f218ba3b5d4a10ed63b02583cb072ac6400c11b8f7e9cef166c47882f315523f6267bc2cd1479336e2389280848f2dec5be8a03048e2de2478c8f114d5320606c820119225a4a07cc0430035036610080d9023203e402b8c8097c30e7c2bc40f98402036408c8cf7010a26ba06cc20101b203e41b5812d00d62f8402b80c52ce2006a07cc0d917c2015c10080f9010e416207cc0d904be03645f08153018a015c07c82010276004c7fa8dbf013e59c466d836720d9336673b8e3c97c303640438201023626ba5a4d0e11f5921ee35a91e30a062f823b4c04d00421da207cc26901b303e41008cd901f20364100811b02b604a40978d4d16920b24a95887b05713366096937c98eb278c6ab44c39d520f5c80840d998ea03640648cd881b303e477280d9023630aa06cc20101b23b94a5c84c3190e03e4009811b02b60764094825d15fa3bd48ab948b0a6a54ca772c0f918ea3b9402b820103ae025c8254ee581f2080477281d926f93b9663a80130402036402b84c301f25aac36d960b06b2417c12e8ee499b303e4100956c98eb03e4aaf4b0d94e23e9c5cb44c3839e03e4100937c81f3080409d801319ee054c0a7847b058603e463a84c3242e13f41868307057656b41d08b0d03c25aac66c809707720d6a261ccf7029e03e463a82c302a6080409d8013061a0c1c15d95ad0742130c836c6cf0dae35fe3578b0d80fe0da45868d7e8987004cb558cd92a7a21cc56f40f999ee054c23c80f91da601d400995ad07423ee203bc4c300ed419e92a82891bee53020b0c01302c11c5e2b2871682c30fe40b08872a0bf105c1d8950aa003004c80080d6a0b33534825c11102b5402e70392e32b1d4006a5280d29f5b1a1c2ac4fa78b0a2e526ebcdbf28092a3e53985bb14ed136e547849909b52a3e6eb8b9089b7281426d8b828d2717a434949ff864a07440e790e113fe088c0224a8b951616ec54748d383ae03f42f2432d865a234c4a54a559fce403c8068fc525023e9a465ca55145e0a544654d7f9afe34849de8c889cef38a471a8e3f250238c2724ce7d07a639da53ece4d07a6392226bc4d71796138c5e045a38b4629f27c6d22328ee0a0a7bec15300bd3dee08d81170a353da60088a28999333244974eeb83ae517a771ce6f1dc602c4803422d8c3a08b2774c1f326ba02e22d6c5ad0a35311e1928d45188d3b9e30e90469dbf25244f88d669dbb0c540544be7852228b2515d309145613c45f34581896a1604342493b8a2e542449d4edb85c24632600c10d0b0d26164c28fec97bb57943944aef98023822274d20715dd135e26b84ef1789137627484dd09ea2f72768c5c30d4e19aa003c233000d3a8611b8ea09d970c2491e45a58dfe53ca263c5a5098d3b261b3917a97c3033ca55477983a61de2588c1e721ed149e03791ea89bf149c58844d597c2135426f4ec786fa59541bd45898b12249a03dc1cf03ae01ea316c0fb0c5a2202546ca8d148a0be44a547e98dfe13fc3f44ea18cba2fa274cc54f0c9e5212440c8811bb6438a389cfd51f9a3e847e887131f79161e109807f0b0d2d3e3648b4e9c4f389ca774d9b9cc2560c6cd4b5f96be2ac209fc235027d395e69d8ba31a0a115468b4e278cbe19848524da9a7c60caa6c0c6c929f5358e48e89229a6f04e46b190f8865b234c1964cf583ce102c040916696bb1ef487191d901192a4e5048a05093624c2111c68713fe088c2ac4159840a056247ec8fd2cca2a4a4d9cecf04591ebe7ef8f7b1fca1ebc7df49859f96402c7d687131ff921c67f4865b1fd9178603f8cf51b02341204fc09f074256b402f445f8dfe50221d0c09f00be1d9c135809f00be0e8402b830702aa054c2f093c7237e09b413082bb0b8e4fb48708f6b2a7a0c5c8e08b6a874309ac2f083a1118209b461689d48743117c04f805f0bc233ec0a983a108361084463941d04da0adc713445f813e017c18385e1278e)) (q (ReplayFast.packedGroup 6 0x141c02e850d03fa50bc15d80450b2a15c4248404586ba026415b81b300ba163c0228f6b0396032468a41fd80ba0d740fe8e610aea4c5c25f82c883fb0d740d984d301320adc283805d0a1a01140fe909f27ba1b6416484bf08022c242ca4401aa720b24332921900aa19f472d84210a4e03f4570883708011b6617682c888330b1402e8460817307cc05c405d8026143402e84190b8a0d7441a4527a87a1b6202ecbe10b8a004c1ae85270a1e2aac0e881c903ae077405380a517c601740548ddd0576166475188d327c22292555c35d17c2175c2938ddd0b8a1bf489a85992b8a15cc1fb8cc30d6744b413845278bae171437e913506ba1acc5558d6d0a4e15cc8ec83f697c317141ae8ea321260b1408b8bbf802647845b5c06101512be6849957495c7419c85a4adb878a3c9a075c0eb294502b60de80ad03252ae624694cc955b14dc23d411192f255ea038c8c125fe4e7c87980a30fce01c40eb8aa90b3215c49f094d1171204449324aa980261c242a090ef282e0e1252fd2ff273d290e29d853d0e12106a20bd347082d01ee03d860e940f0a6417d83788c1b103c30649ff8b960ff490649a398e21e6439987bf281e02fa4c8c05f01ad036e02b805f01b51e163c292a492f3015c02f49679b5631ac62944618b36165c2b8936888a711842299060920b004c46748ff80260cbc17683712bb6233247cc5a72c2e181c2ca809f24cd23c600787d780be015c02e452b8a56164a333c5732c390af6333860b0b3504ce099807b84da12fc03d82c5058609840e581d303560db41b382bc8b030db41b3838480f701ec099c607013d01ee099858100f6108420c86090c0217043eb8155029e0174abd86e501e200cc95b47d79766016c01a803919e51aee008805c8b170c3403044bf8b8a027a03dc1330b16054c0aa830d013e2ecc2e086010c12160457183f905da098425f957b08f601ec5c4458b80c204ca2c0c133013e4d0c300860915c60fe4176805f040a054c29e84bf8b82011caeb826100ba55ec37287e70022277425f8d9d1f5229ac55b890115ee2cdc10a86bb0fad12fea9984be870326c41c08324891f0e6424744c79b862ae2262ca4f1396233c3c38a76889721b4507429192ae22cc148897e826709b4099436393ee2cec59a8b1116850a161b1835f15d504ce0998307098a0b148be9265061a0fe4176809f0b8a182430082852616098491182bc850b431c2e089dd0b8a45f4932826506ae0d049118285098e089ca5780110a9e08148d68fa911be2d8422544c5858604cc186809f058a499487985c522fa4c2c13082bd85760c9418b964f070a2daa099c2c3057901ee5a7820d091201ec09984c4898f54cc773847b098e11e2175c8ff11de23cc482890c857b027c30485c12a0a18042e282c504c20bac38082bd298e160215ec261013e0b142e286090c02170417582bb2a0a4d0c20783150596574c111858b057a4454a6642bd862e0e1415e458b8876087c911904703a2162a175c2bb2a0a0bac2c081392659160618a94490e410bae1419343081e0c54478935f0b024c3417542df85be089a394c08d0e5248b20c7c1e70102063a2c5c62519350b6616c808b06ae4ba2222c4431f563fec6348fc888870f147fe8fc125023e9216cc2c30026110c5df844305860b6415d8fb922c2162c41c444388864d0c8b480570e41110e16182d900ae0c5415d89a300ae4cb412f82cb00ae104447889ff088650fca664443802654f418b82bda2460af40128f1485b3015c04d81b5062a0b6415d8a3b23fe1f4c97f85e31f22416c64d8443088a2f8216cc09b019e097c9f6923f05be1b4c16c458b80ae004c2c5887c91e3509456d42d985b2376a3ecc04f0fb2363a451c4331085220610494f490db13ec2718a06818b07ec0d8811301892106104809d0822036a390d3d725c91c665068b4117222a245cf470f967e282c5c78a8917391b6e5068a05093a24c2317d2a712f1096e23d91bb1a56096a2fec69b21a640522e7d00d0d32403a191c627064612d22c5cd2f02863a2228ac02f0e1d04960928991024e259a261cdfb07ae3932225d1c10c5d10568a9964481b350042c5405780ea045c02b81d300ea0364045930a87c311ac7b042018bfa056a06cc35700e903262cd921d2a7e290c8438ba280af01d4064934100ea045c064805700ea080463c40c991f2022c03a40c59ce6066a03ac013018a01d42cd9385002656b403ac0750402031436790ef01b2004c0648047082a4e341f04415818a4e0422543e1aa5201fc1b5836d06ce0f84580849f0829112e0648153018a0db41b3807501b204ec0098ded00fa1cf426140c580ea08040628719025256320b4cb7b156e2bdc0b48b36818b031400995ac848f4b5c0c740c5818a091c08780750e31091e03a820102b604a438c40c58192053c0a9805700ea0364100813b0026091c062961506220c1c1868dbf02ee03cc36684c31f32112cb398b8925be1464ae744c3aa7a2ab2225d3d1275615342a78c81192910565358b37156e23c45bd816915ed091e100807522da004c186953d013e388a064c0750192043c2e740c980ea080452f407580ea0324009859b0d9e1b74ad6866c819301d41b5836d06ce036400980c9271a39dc232836b06ce55546af40c98192054c03a86d70d9e0dac1b683670276) (ReplayFast.packedGroup 6 0x1b3c009807f042602a49c2811100be23c4a8b8729274109ce3f5904f20921a5c826426f86ae4752132c39f2641078e2b2863a82f305e48ce41bb86020bb44a484a5245e2a320d3c1a705f60c0458a41a792f60bf44b9412585623a62065c6d10d92187416f40b5a59e2072057cd67047a08ec73140738df62802038d18328324192036c06d007a1704406406d8e1243bc0e581c724b621742a0801300da17142e08629169e0834038851928fe411c2d1857f00c21a3c5628edc80e310fc25e85a280db0fcc27e84d30e1200f430a85d500da43bc0e2834104c236a2036c03d0e120fccad290ef038e078c92d885d0a82004c40b83850b6e185441285d50bae2abc036924504524e4c4ea406d862e0a1409286db05d62c6c0388291098e01b424e87ba80e302041b196490e3101b60dd80af24d64dd201ec2730c0e18142ff80130b8a170419686d100e215cc56990470d0a0a7c312875d007a5a1c1d9806d273650740e3826b058a0c3c8ea85ad070a09da038c26d04e6170419680710c0e02d430385ff07ea0fbc039962704ed02d64ea957704ed01c613985c1065a171430386050bfe004c2db850706920e14990807124b643bc55481c90aea488c884926f0d0a099418b80b505d501c6303801306920e1499085c10bfe56fc2838273065a171430280710b22418c342862505d2069c13780ca85d3181c2e285070692004c1c29321263a01c413985c1065a5a1c294851d05d2098491142e983a2072418482e88a3b17fc879907d124901c6009838523c201c21a4c34904e6170419686d10c0e15041a592b9038e514ca6843499bc61474303885d0a0e004c1c29321263a045c00983850c0e217413985c1065a17142ff83490b2220ac29491f504ca3e321a4c38523c20d22294c6d10c0e1644311906310561a1418b893b108641da28ec0130a0e05749328de3070a43cc18891e08a0f004c0308de30bfe004c67d86bb214e0e1220cc90b1206126448343f397122174a66432d8c0a14a432090870b3109ce00986070c0a072c87781dd06da0d9c2ff827307ea4c741c28cfe84e70cb403f82130c0e18140e590ef0bfe15cc1f99389208e02a400782c5192609cc4d0432d8b8a004c3038605039643bc0ec86dd27c21234823947f087e14442c08cff1a0e32cc2988b7a857b0fd498e403d8ae600f4acf806c853f0db452f839f0c4a2f42139c57308f23e3c21c875c832311c45e4418b8aea339473040ef8b3647840544017806e1f5a003c017208a001c1eb8eba818b26941434007818a062c06380cf000e405c7e5805700be393c11d80ef0026005c8228d390116097c134934920460b241b8851d2cfa298c6df85bb007e21ec533418b800e405c7e580c500ae017c727823b0026005c822903725d617bc045825f04d24d241928861204503be7c480c5000e405c12f826926923f2c7d993ed193a408a062c017208a001c80b825f04d23f2c7d9902305920dc407f80c51f1203bc117827514625a149a196470ece0d4c3ad88d91196270c196869d0321031600b904504be09a48118007202e3f2c1648d3917ca062c727823b018a09cc046800f1a8a08a492f82250afa0b9c0e3837b123a4a2c328418b83324712062c2c917ca408c80b8fcb06e23ecc11d95f720621dc43b1876f053e179c2f6858f2085005e00b826d1d75005e15e8261000e09ac7e582c9002e2ebc02f8057123a575c07740179f96001c80b826b20460dc4164826100fa34e472780b10476005c02b86a123fe501419280c5139219440c585c303e240fcac78ba3210e206a00bc8cd2c8e0d4c00b88bc857b09840039017002609acb428fcb20460af472780b1047623fa15ec6bb2bae1062003c0070802001c1368ebb02660f4481b4007858a3ccc1619023057a3aec0c29045000e393c2b18460892312ec86c44618286119c96e42bd8586408c1628f33000e393c8228fcb08c2410c12f8fb30b3e141c81b85630ae240ac2b98701057a2d242cc85971f12251c188830f002608c42488dba8ae33ecc2878fca8a4f09d4519450f805e007c0a1846722aa1da48ed879f0f52002c3b0872704960a349dd4507879e4112230cfcb208a17b42ad80071c9e08fc2c182c51e660b0c8118d39079e0f4c1e29037207e40c4037962704be0c9c230808d0923060456a446180260b640458707243227ca21bd66f00bd0cfe89e8058800f3f2c10c805f2056055402b90451a72575c3728f8903a210dc821855b046617b43fd8a730fe643cc3b08755070a001c3da92b928920cfc262443780be015caeb95ad061a43cc1c24419886e0e12200c013013d0d56b5483a285d3303cadc41fd8cf20cd4af6410d853a490445040f781ee43141744045821a143c022410d821a449a022c045021a493428692e4821b017c28685c5021a108451a804507420d542e1913920ba23047e9410d8a1a07ec045900080bb04349ad404580ba011425f846083a71b24b414045808a0d74a9c808b00ba074c0fe916b123a163c14141fd808a44a4045805d0a1a4874210912d1a39074e02291290116017428690d922d610844608d1c808b01141ae850f2491011602e835d083206cc0e9804512f20324a9c859b0df6163c90c86d10d06018435d95ad1ade2d6a022c35d0832026435e805d286601120e9c1d3214101161ae84190132))) (q (q (ReplayFast.packedGroup 6 0x3d543fd84030ad21fcc3fc83db0ea61c443d383b927220e2c25d84271ed910fe1f1841686a301bc00984251eea0f3c7b3808d0c160d449e7825f1e4632bc1e98f6f2c4e19042cc83850dbe3e321a4c56d136a31341a444259e4610fc1d98e1f047e109221fc3630766387c79180b11209109601e8f728807157c11f8dc521ba1fea1f9c06f2bee09cc6a691ba86ab0f8cabb835487df47e43eb43b380be1d9c791837d80be015c1be8384873f017c02b839f175e0e121cfcbaf06fb017c02b95d70d760df21a4c3db06910df67ca88c086c709b474a4349a1da3c3a192c3251e450cb623f8b76864b0c942cd897900c230c4460432592f2575c4bc8f230d762ebc7ca838485ef169c25d90c92a0600545d886a70c1230b2174c2e909f613bc50442e99f3a2e62173c8f70b2627a49e3427380b64e6401980352375088e109807f272600ec01f91ba839f31f422e8d048377075c1739476822b22a42fe85ce81870f4c22c40af815e097c13482c50582030c0dd88c105d209a412f82c50582030c1118273022a06ec02f8fcd1c66073c6dd42e984d2097c16282c10186088c13981150376017c057826d05ee230417481cf1c12194457782fb1c6238a418c8b16839f09a4136825f015e045416282c1018606ec460822304e609dca8e81d329d2134c42282e505ce16f43de963f039e071c0eb949717c60fdc28485030cde248c20187ba85d3088c13982cb1f7e3fac7f686210ac20ba422883250c7654744078acb01ba51747f242e980be01f4af2811f095e22747658e6105d10c967f68feb0ac23efc31084510c76203c06e945d1fca2b2c1a442f784d2097c16282c10186088c139811503760b2c057826d0d220bdc32c864b0b7a525c2288325065a24743de856f28310cb62288fbf1fd63fb42b0881327050c9602f84cf06590bde348826904be0b1416080c3044609cc08a81bb00be02bc17b8325099e19442f58aef1c750c9605782c50582030c17b826904be04540dd805f04da01f417492f716c50bde730929122c50bae6c289d28447438411195f884e702245f28f3c83770bac1bd854d038e563a061c2c1058a045402f80af04be09b4134807d064a591c8b7945306a61d6c763837b06fa071436381bb018609cc1b1839f06020bdc495896d115e25ac1d98952873f0e7c4af88bb137a24e44dd83b389e632f21cfc2f511d623d490543638b122a34279839f06c62a4446b8cbd14710e7e49e894d197a22aa1b1c2f92b4628b465e8a4684e709cc4a88a4b05f22a52139c27321862702139c30105ee25c2061cfcd1fba3f6c061869912fa2cbc2528b32837723640dd8273108a2b2c60b41bb91ca06ec1b18301115a0bdc14d896c86c7162419a88ca8377239402f865f11ca399c11d81bb24490c9605788c1064a0b041628115015e097c136826906c654744228acb130a0ecc1cf8fcc876709b4134825f015e045416282c1064a0d8c68a881a873f3e847ed8fbd1faa116c940436380be0d8c4c58fcd1c663f747d08fdb1f7a4a04228811f01da1db46dd436380be01f41b18c4716920c9c00886692306206c90a82e886c70d8c4228acb23561c4a1b1c36308a2285a1b1c05f19b229548698dbb1fd50d2602f808d2bee525c2128451065b19445778cd8864b0b1408a80af04da09a40d2811d224e2304192827312d213d42e78fe6864b262cab842eb86fa3b1c16086c92909045616282c1015e04542cd8269015e0a4408a811702364dac12f810f05d624748fa91a104da34548bc832526d64c3c90e8597210e15cc96391b3062e3fb47f284550f5d0bae9238a28822b19bc08a42e99c6a3f347f48fed048219745488a6511ae420437b92750c5628e49108a7a8333311c05180b4822b0a44134936b015e097c136917923720c9408a891d16c60a0487192f7180254e4267411584be09a403e892322f20c949b5811702362dfc5908b9b141a2d04659816506621bdc2698ca2815f0b1416080af04da04549b692772aea184412f8277033202a460088e704ee0664afb93932372488c87d949f0e120fdc20b4115815e097c08b810f022a15d46dc9223053f4e4c92f4115815e0b1414880a8815f02bc162805f17ca02a2057c2c504be09b405795f70e060d8433640af80be09a416282c104be09b404695f72726351403480a92446017caed82132c7e089492f954b22021844945860f07ee0fe4373870916ae0a7c16d88750a661f6c8a589f1022a25244ce80af243d0a7e02f8ede8523066413bc27705220a7c422836d06ce09b448e82df9a260f1467c429f8522076436e805715960a7c1758ab8853f0b1c14f86d704da34a414882df06d21b3c1b384fd286a453c18b86d485230a4414f42df83960a7c36781a50a790a7e163829f04ee076436e836d06ce0b7c174848d05d6260c02b88e085d70b149c242e984ee0db41b38acb00ae247216fcd1708ca01f439e825f1a2e33ac6788cd1250209b4689429f853e097c03e873d00fe1b5c1b486cf06da0b1416386b105be33b46af8d3d19aa346c34d827506322a9216fc25f00fe0da41b582df1a2e33ac6688cf1059a0c6434d8ae885bf097c03f836b06ce0ba416682df04ea339c66b869b1a850ba669089e319a50b7e1b5836d153613bc54c429f84be337468382c5058e354c4f18d7085231b3c4ad4277858a) (ReplayFast.packedGroup 6 0x16dc744406380c60b14018802705860aec0b7825f15b6078c2cf928108a20c6431086990ac2036c3c587fd101e0cecaec863506de179c32c8d9b0b2a159c15292091e323d5c14c8d2d1439078e1e28f0282df018c1628031004e0aec0298adb04be0f14781859f01b61ff46f495d881b71d8406e86211905018e1628031004e097c0b7821100c6092c1e783e080c7018c10883870976036c0b782c304be0b1401880270d3215842db806f0976588c65f8553089a00449df8d2b229e15342ce962700621884114808b0a960fb42888efb1dde3c5c18c856d03c514462de85110a3a23622decea322d624722a5d1bb0b0231f206dd14f00de0234289809d0412036a1c3c25f042205bc1628031004e1a642a5859f25020c648e88387079e3d7a1c3c0310ac20e1c9fa85ef0ffe1dca2a5c3cf1e090846162803102de1884108825f00c60e9c01386990ac20bb42a584d30b7a4a0431d8c7b101e03743e183631e0e4fd4a2e8c97270e12cc934914f225a1f541f1859d0ef63c043a9856d0c8516f616285bc8a9700c4551824ba502092a0b7c2c5057605bc1e98f2c82df0b1415d80630a9616f478893cf04be3bf42cf820f18fe01bcb13816f06c63caa0b7c2bb058a31fc01880270d32158430f954302de203c2f385ed0ea63cbc2b392610a5a560c2ac45bd88ca00c22a5c3cf1e51018e2288027058a00c412f80630bbe4a042a58c7b0b7a3c2a2efc2c5057600c4013845104be018c34c8efd1e5e167c2ef95d910021fb431b865900de0b14ae28c768bbf31fc2dec5e724c245cc89640638576097c2288027058a00c42de80631e2116f615d825f08a20b1401880270d3217b42a58efd0b3e576440087ed1805152e22886990ac21884940863b02de203c2ce87c3225a12cc64b8f070976092e1e98f08804f0b1401882c3004e092c2a58f4e82df15840b7863a8a97385478a823f0bda1632125c54b05860b141e28f4900de009c70a8c8907a63d34b1383cf1e964f3c125852d24223d1a125cc8900de589c9e7852d005e00c4999879f0e224ee42cc40278a960b1401882c305763c94310821119121f5c0138033007200dc7a38ef30ada25e403091190496167c12f8efe849715843a9874f101e0f6c1e2824b1e9259847a6454b85860b141cac3d71d0d0a5631d92051051078e108854b0ea21fb406f885503c5092e2b0846b0d2e18ea076c35904e103ae07682610b1e09b404f824b099e33b4075424b9bee0a0420d876a81db25e4130858f04da4fb4a70809f099e03ae06488ec80eb08d47774063a5023bea029c3c50b6e014c5288ed680a70f3c84683d3212e03ac02980751eb2097c7da826900c641ca03ac0eb00ea056c09587d702b901d6075815d00ae07e409a406b825e01ac03a4053879e42341e9909701da0e5402940638576427466d902c80a703ac2b18f59004a119c1c587a90e4e1e7c3b085bd04be09a40468fb520e63fe4031859f0496093413a83351f3612e48e28295051e014c73445bd8ac63d64012846707161e7c3b0856304be02347da8ff900c6167c12582751f3647142de439581da0f3c84683d3212e03ac7ac85631b4a06041ca45cf828620fa2dec4611cd10e5623082731cd103b61e7908d019a39a41e9909701d63d6405581430a2903ae6d281a50b7a2b2c84880eb023e114484e861f015e03347348021072a0b1482a40eb81da03ac64645bd80ae02ba2d6cacf0f9d168e01e90f48b13015c6cc457f8abe1fea2b8c1ef140d10560538ae283bb077420a405d825201722b4c0a121d105d60ba876c833f067c13b8bbc89d7446c275455b86de250a298c36f0d150836a8b820c80eb01d40464529a1c226c228ec40f0bae0fd40e492d08a2b119c2b195450ed105f60be868d29d5141e20583ff16e1133e1c280132a79131e30a84bd807a184a03dc07b0c291156102947887bf024c0b383a9031e1d0c3dc87d107be1afc4084119823237ca224c5d726c910a637786e9173d07960f281e703d222c2213d2fb22e1109601e92948807015c4c843b3932a22cc206899686f70dec37886f316790dee5cb86f916810d4637b925c86931144929432592122afc1468a72859f247404f837a806311541678f751e4600c42138f7280630d441928e1f1e4600c4118858f1df100c61678f75080632bc1678f75079e3d9c1e28f5d07a63dbc1d980310966158c1a4838b0f3e1f0c25d8f6d192e001c8b9806f1e461f9415d8f5309923d141b88a5c80630b3c7ba8563069232bc1e78f67078a3d741e98f6f07660e2c3d487270f3e1d54388806f064a387c7918351229e588c1f18f550f5a00c47a2818b1df10ece2288fa906c732fc25d85532c4211346e486cc8693008422a403180620d22167c351013e0d8c1678351195e0f441e383d51ece3d747b78c2d0d461a9c32088f8859f0ecc70f8f231e8a08ec0108f7304da098474a8f0f0162083c032871d084a3be41e383d51eba3dbcb128f55005e2f7c28a82cf08fa037c214845108923db223fd12b0bbd1166695942688ab0ecc70f443f848219840a491a6884f17b411f835114e5109602383511ece035c2f8890886a310947ba835108070f5c74a4351884a3dd41a883c51eb90d462128f7506a2184412f8f0f0b3e083c9e7860f0e1201bc7b9855b0766387c791823f0bce00841e98f6f087e)) (q (ReplayFast.packedGroup 6 0x406414a8eaf04be3ebc7df859f0a1d0a5615d82c3004e007c00381550ac211840a185152a9a11c41c587a90e7e000488980df0e4e20140c4824d81623efa0c4c18108fa0aec003802708e205542b0838b0f3e1c4403182c50d3206240c282a50a8e18641268eb31d6a3ac422791ad072613f48b983db082e0d6a126c2bb000e009c23881550d320a942a480ab04be023403784b90536110a0aac2bb000e1594013805d00c60aec7268143000e11a4161933323b611843cf87a9001206040aa87610e4e20143b4825f01563ec47e4808d051a01bc3b8902e809b0aec003805d00c6009c161804d07f20a548208e4d0aba11c4414879f0f521e943b0873f0fda1f3432d814308c2444c65b9541096205540fe800b0a92097c1268fb0852b0aec00382950d320c34026805d00c6009c16282df1c9634c400f95410cb20b6418a83d71d6d0c5669880070d321584029806f011a060412d863320710c3e0128bff000e1a642b083c51c8601bc046818104b618cc723425b834601bc25d8cbf06c658842a9825a85bf0aec003802705be0a5602683f90576001c02e8063004e0b0c8108d23203e390468f829508e2007c2b0838b0f4a1f343f686950cb6050c2308cb70962151c30d9299194e1a4c3ed4295804e017415d82c31c82007c00380632042158480f8471052a0e2c2a387a10e2a4d547df430d8576018c161830d20420f4c80e430d8576001c031830d0d361a6481e430d8576009c031805d000e52b481d90411c9615840c48460809b0aec003805d00c6009c161804d079e406c81982df8d3252b2026c1910f4a1f343f687a90e4e1cfc23880252082393481a865b028632dc25880010a8e01342068ca6857b453c037884101190ade77180b3016e3ab20d0c3111335055681081851d71053e59b8a6b052e2402099c1e918b501e641b8f9511bd0176031802705860aec099807912f257dc5d9805f030204ec233805d2182571485792dc80bb25e4afb818100be04ec23380030e6e1c440fc8437029e017486680390d6e16042f0414f80be25e4afb81f900de432425d8553029e55ec35d81a0829f1b743724079826601e40318fb880f30b0c15d805f21b243b403c9161276e053c0aa8147014e30ec8534133873e04ca0d9c5d907dd04ce02f8155029e04ec4bc8063004e0b0c15d82c5238220e412f82df01e2060400187370ec21114082cfeb078a3f8204cce6717863902031c063080204ca031c26d04c2018c01382c305760b1404c8105030206cc7228e6f1cbe38ac18c880722be4e9a082c2c505760b0c031826d04c2026404f8027020a1b4c2ec83270366100c7228e391cbe380c7158319030a22fc4eb828d138d041616282bb0586018c1368261013212fc04f8105007a302c19381b3062e397a0d9c2c505760b0c031826d04c202641cf8ade820b109404f4099897e027c2018099056e041438584c6820b027c08285c1097e0af418787091cd618542cc91e1061a0a0c0d9430fa63a55f4990838103650af6abd83f1098e1b1c19381b2856f1b2c36984490bb20c9c8b78e6b03670c5c2678e348133027c2e082b72892488c1c28099056e100c08281b3082655cc03d94250e120af20d9c1b3056e100c18a930b195a583cb03931c80c70b0c15d82c5008e018c1368261013e170415b81b301324ba4a248133061e1c04ab9833b070a041426383150e124c2c411931c870b1b2c92d844886770adc911833a820b00f4082430f808e4ba40999449056e488c187833b899e2b7a187c04725d204cc15b830f17e606ac0ff931d08920fd2187c04725d204cca24838513a90c360ba866880c7027c00981330586098413680470b6e0aec16282ed097e0cec03186311186243447787a30cf20e34479830f061a45bc390433b8eb614a40cc84cf13a9018e18b830d0496018c19a95c914ed0a9638b91328497570c46140db8c423f1a031c97511dd009e16180db004e0984136816f058a0aec188805f013e004c099806283c700bc3ec4027858a00c401382bb1e6218840f180db870e0b141258027054a38740b78f7105863d4415d8f310062008412f8f211e1a08fc18c80db1eb614a419d40db9e1a00c42d080db0f3e2b1c8994387858a00c4013816f054a3dc41258e1d19523a4c790823f01620e1c16c865b11ad0e1e30880d71eca235219dc65b14ad0a96200826d049605bc16282c3057604cc04f826100c7018c74883d11ec5018e6058327054a0cec03183d11e950cee1e88f04854b37d47458e81047e45d2031c06307a23ca470b8319047e293a125c16f004e0b1401882c30576092c7988f511ee242bc310865b158e4e0c8ac880f0046037474990d504be3c32125c16f058a00c413683a104c2004c5d781332bae55ecb208d7d0fce133c30c8f1f1d02196c108416f82de00f404f421188ca07520b7c027058a00c415d8f310c4205bc0f1c6590622078c02f8e1c82df0b14013859b23c2004c790816f1c3a162c1be41e3958e55220b7cef700263c8411888cf01623a4c12f8f0d0fce149a031ce8107a23c6a013c3d7058a0aec0318e830062009c0b78e7f08ca4a020b7c2c50576018c74181e302de00c4013869921b2084456e846b09763a3a108c4b30062158431d880f0f86325c74684bb07a63a3a0f1c063058a00c415d862107ae3a0a0b7c063058a) (q (ReplayFast.packedGroup 6 0x57dc463842083b307640f184bf1e6a00c40f28f151e9e3b4432e821b1e9617c45cd421b83c608cc10d94e9143508ce03f81e3097e3b4416483530b861a9c35181e51e2a2e8c95496a90c4e195c2be89df099d086ea8183e509fe105a0f2c5c503c7072c70a8f1503c63d341ea83c3079a3a1c7a48f4b04ce01bc9cd93cf019a2d7404688c708424aec26741e384da01fc0ec8f4f0396385478a8e8714360f442d38c2d1e96179c00986010c120984aeb8eff1de608cc13a81e31e8e00e41aa41e3a83615fa0ecc07f039638544bc826d02220324a9f8cfb0d76286c3038ae1232d072e02389631e2a09841368eff1d0e286c05883d107aa3d2c7a681cb039e3d3c2af871d1de658947a3802f17be078c24a82a2839f01fc30380c8828f051c91f41cb9e2a08ec0008f348333171494541898d56578a0c3c9170b7624520abc2f315022c141548ac882ab093c0cc410983ca53c4664407f82ae011c0c38189186e097c668807f000233b439e8ceb059a055411b85830dc21b3c1b5836d06ce25e41368109147e28b4464860f063209e41a88a4682af061c0c48c3704ee31f403f800119da1cf467582cd02aa08dc0ec81cb06d62ff40ab893e8313061c68b8023030e000467681550abe01fc10d8ea119d61fe465a82c10f4e073c1c5418786da0d9c267415586d20db414581551a1a061c63283c71b4a4ed4670800118e9061e0aa8d0d051601fc1b4836d06ce01f412f873d19c234c413a8319153a0dc40008d5682ab0a2c03f81d906d2072c1b583670312055403e827704be1cf46688ceb00020c6467682cd147a056c2d84155831205541b4836b0dba0db41b38b19186e061c1ea83c707a2341c67c8cff0b4e4ed430384212c2e334404f93670a12092467691c105e506260aa836906da062412688dd12cd09360c4818702aa072c1b6824c83130a2c0aa807f06d20db41b3807d04be1cf40008295031209d44f18d1b063228bc54e829711b50a56000826d0dae0da4367836712f2022c34486af0ca10a2e0aa807f06d60db4678828b00fa097c39e8cd71a42000413a8d3d045e0b34516428b82aa35dc67881cb06da061c62483d707a235ec6b58607059d093601e82ce84930b0403f836906d633c46758001063233b41668ae483130004669818919a905560aa8269030e09240c4826b057e30f41eb8d34849300041358912831301fc1b5836d06ce08bc1668a3f17ce23220aac155031209a461b418980fa0f4458c8cff0c0e0f541e38d0719f21aac616418792f253820aac15500fa09ac2e8415584d2319206cc02d0042157c2b580d8821301fc1b4836b046e33da083c01316d5020e0418be281cb285424b84a3143d02de2ba90b0816736d42ec8e992d450266320867080c705049f2404d9d5602cc8024027816202dc770401f97a221ba000c09900c6009c000804d003e11c42b28d2680c70264013804d003e00040728063058a0424563814323b6041c2a285430e6e1c4406e82ab06323eec12f84771dda43b466383db1b2a4222084c563009a009c00080e50286119c8ed4099804e01340a182c300c602648428563004e000407282c52c9e476a04cc027000236f4026405d87c644fa026c1890586013402e8e67004e00043108063180e0aec16283cf07ae0f1472f8dff1cba01bc0aa80990212023204cc1810131055632c95148213004c2cd82d8809b0624013800101ca017403182c305760b140c381551842392471780250632167c12683c51cda0f3c1eb8e6f1c1a01bc71f9627064e013408487370e721d8406e878d0492320c19e8339051613b4348836f04b61942026c3d7009a3832126c155049a0f14736424d830a38347248181049a0136228804d1c3109367248e3f00de14a4046801300ae093425d8cbf057a588c90e85170ab639ec0e98ca122d22574a96424d9c5e0c642b1802501ca13b48ef82aa82ab188434c8154830f0624013800100ba018c16182c5049a392434c8a9f04be061a126c18900ba093412f83d71c1909360c48001004e18842b08699049a203c234863a849b062402e80270f86097c1eb83c51c02436424884b3086238120c4c00100ba018c01382c31cfa39941268e2d03122a7c403869b0e6e39d43e1825f1a5e436424884b3086239c2126c06300ba39f401380010586399418c93a70eee1e9c0c84189830a097c7054155804a11c4152404d98420f3c1e28e6f06c639b2000c05d057600045ff8063058639040aa804d004e0b1426183cf14fa0f14722830f1c86004c04393cf0b36589c29640df805e15b41188c4c8003009c00f82bb000e05542b0804d058611c41c587a50f9a000406f824d0ae6050c0c484ac849b11c400f856107161e7c388901922224e3c7c385472a2a19648f040df804e0aec0038471003e05542b0838b0f3e1f0c000842f0e22013434c9541054a19642a4854701be4e3c81383d71d6212e41e283d30bce40948149291197d037e01382bb000e055434c95410cb2484402640018576001c0138155009a037c2b980010d3255040c4c6590b31000606f847d0576001c0138471003e05542b0838b0f521c9c39f82c302861454000880503120934757418985860aec12f886f1f7e08c47c340df8576001c0138471003e05542b0838b0f521c9c39f82c30286118488985152a9a000406f88050312) (ReplayFast.packedGroup 6 0x4c91f80cf009e365c1f1805d00ee15341a581cd1a560e92027c0210a4a148c017941f072237ac3d9871b0e4e037c0278ccd0476062c6b04413910606040d2803104b6173c6e74401852231ba1fdc99b05f62d0a161c05700be0fea13bc26d200909be02b801315ae015c00982fb05de25b2100c053214506ae36993cf24ad066e0fc91d5135d04ae0f995888037000400d41298e12183a00dc1f91822080409581ab03f209dc0ad812904de006a095c00f0256066c6f942018002080400782c2840306ac0fc805714860004100827702b611bc0948d0084ef053413b420183f2075c01980a1040106ae08b86bd025645f40fc8357144206aa1f9c11706ae31ba1f6c35704350c76987864513f507de4889687296e31620f0c6471b15064e1ac84b7235223420bbc5d70e12131a039cab702ee01ccb45805700be064a039d68b04c2026c02b805f298a0d6402b807325c905de04d805700be5314535831d002605dc0fb81e116fa263c37c85710f321f8c8fb8b8083c3015c0fb836f00262f1c4d38b4b05320bec28d8b611fce0d041f6417786de05dc02b805f01360824a62832f087a378494f83f282ef015c02f809b298a064c0bb8a028327097c550417780ae026c02f82091542021c03e90e305021b2c200923109a6064c6a7821d02ee07820c9c1e906de015c009896915fa058c0c987450f262f5c40a8bcc8803026c87186cb00ae017c10494c507e7146429e41f783ee07bc4d343ed8dee2f5c3cc87930fc61fbc5d08a19179627bc59243e58dd2209a1c2c09b2b960fc4b1d8d49049e0e14a8d431d966e06d455b407f82ca0c72035c07f00d50d8e03f8362813301fc04c425b80fe096a17bc07f05ed0f8603f944287b701fc1f9427380fe09ca173c07f05cd0f0e03f8db280e301fc03843af80fe14aa1d1c07f0745032603f80c8864701fc19143a180fe5a82078c07f01e10e7e03f8ebe872b01fc761419b80fe066a1c9c07f08690e3603f91ba870f01fc1d7438580fe486a1c0c07f25c103ce03f80f286db01fc930436b80fe454a1b4c07f2d4d0d9e03f86a486ab01fcb54435180fe533a1a5c07f29450cfe03f93a2867b01fc607433b80fe47ea0e6c07f03990ce603f85dc864b01fc5d1432180fe292218ac07f0c490c3e03f86e4861b01fc32042df80fe1ada16cc07f0969078603f81e0859f01fc9ea42c3822e37ca15dc4d525fa13845e284f3178107ae27981eb2532451cb0c429d83e60a742e5809313462282159c1170cf50aae15580870002004c159864b20f2163c33742b380ae00049a491aa855700049a4805720b90aa66d78aec80eb0aa403a8e10855308ec1178e0e854b257452d4295a6ca21ca08fc07f0d8a054408f428b80fe0cfc04642799bc6238a13bc07f03f2439a13ac0151445099e1a58ec6816b0d0405a425584c2484a126d69502b908de279934e8467192498941db80020d4a0dfc25f247d066637e81da82af1c2422a40c58b821c0c01e95048177000405d92ff0466017c02b80c50d763e540cc40c5817608cc062805f00ae1aec7ca40c58466017c05d92ff00ae106c05d823300be502436580c481a3046c8e740bb81760b1c00080bb057e099a05dc00102ae2c1c119805f09be02ec11b81bf26d619bc491824d04ea0342126c05708be4c620dfc00102ae2c1c119805f26d602ec11b866f124606fc02f8057056a55ec3eb891f006642520abc23300be00049b582370cde248c0ab82c1037f381c5808f931ef1055e03f82370002248c33781bf0466017c02b936b0176099c8e082ad05660ad40ab8479049a0c8412a86b7040a1082126c057279a1084615844e837f01fc119805f00ae55ec05d8001049a33ec35d841b084235342f2820503c209d40bf87e9037d09d608b8c6e849b08cc02f80572af6000405d823719f61aec20d84211a9a1794102824d04ea09c40578c6e84eb4ed45e9424d811a09c49da8838833308cc02f8057083e42ec58340bb8466000411b80bb03320934133c2370466017c09d88491fba3c4c9de8fbc849b017c7038de3124619bc08d81568333000411b8451049a32cc119805f0cde08dc4918de3058e045c26f819901a2118c28c424d846e212488740bb858208cc02f8de3000208dc02b804719f63534491866f1be6056c4858ac1141a0814048837b01762e5a124c3250536442a11bc39f046708dc124823d0465092612482371c4a08bc1194249846e08ec1194237846e08cc12082351f0108de7108e3b046e08ce0008ce28437000416441cb8aa62ee4b09416fa61e422c48e40fd8bae4c8499a40c7800237ca041c0831c2a2ebc1be8f14810700040e580c7008e3c540418f5107ae3a1c1e98f4d078a3d241e78f4b279e01bc264807f00de02340ce81a304be086c111801b220612ec07e891d295e4db470d40fda1c648840eb83bb01fa1534157822a81073c5402380c703963d441e983c5079e0f5c7a68f491e963a1c03793cf04be02340d1819d02de132410d808304464c5476782af0591086eb2980a91239031e0e58f510062031c7a78f150bda25e470a823f0b19031e78a81cb1ea20e549b9825f03963d441e78f4b018e1c1c1e28f49279e438c26741e58bda08fc53941e3899e0984aeb87e683b325e421041cb839638540f281d91e9a0f541e183cd1d0e3d247a580cd2736))))) (q (q (q (ReplayFast.packedGroup 6 0xbc6ec809d000e0f146d0806f2596363400b8cc500ce1c443cf8190809f0034027802507a6307c04f80fa809f0074020800d07a602bc6554041805e017200ec02f003a013c04e800d0081013e027897917d900760178065000e119401080070a46147c999801d0f4a1f34253865907a64dcc6ea4065801a001c0d4814900023572020c0cd00810176027800d18da0f4c6304041982a0f4c60f402f81be039c00385230a3e1194017805700822b2c02e8c1308561f143e584a70cbe0b14602405d804206a48f88149058a3542020c0570082001c032805d181a062c6474065804200945f8405d8026001c23285230a3e00748f891330f4a1f34253865f019e062c0328c99190a0db465f402f81be039c017804100ba303442280cf819e2fc20acc3e30cce01dc20b85370399033e0038465004a007460c809d0a46147c0c891f10f3e1e9460987110f9a12ec253914f0cb20f8c604806723c22fda02ec09d000e0084999818b0f3e47c438880cf034a01746478c33193101764228d9e8083001c00680410042062c1e291f12bfd010600683c5183d00be00380df001a04ec0d48c1f078a001c2b28465027600bc06f81a91812039c04e85250a3e303442283e300ba453c2a69173008205645d241a988ca148c28f93eb266506966c18845191500be29285230a3e12a43e487cd0e221e9401740fb82223642074c0cd04e657dc1ed801b07ce105a06fc09d01ce033406f81a505224e6206fc0df001a32ac07483c5191d03a60038465013a039c066806f2bee4b2c12d8c8b08f232646e0832c81bf001c232809d01ce0334291851f03221e943e680df0951039e04e804f001a001c63680e71852009423883c518aa007463380e909761244a819621031603ec5f6418b88e2148c28f933302864faa07dc04f0a4225e400095d700be364c617828915f629bc10a8aba81d3013c0038c29004a47c462e40e7809e039c62e804f01d20b1c62540e9800e116c21587c3101e013c0068c6d0ac22fba073c04f058e03a40738c5481d3013c6258473013a148428f84bb092258b469f9503186a34b461f8315063214d459540e7809e00341e28c6c813b001c232809c81bf04ec139409d81ce013c445800d1112001c06f8895004202748f88884813b225407485210a3e0f1412f888700de12ec65f808d229e0af42d58013013a48fc5688bdb112e44741498b5881d315840c081a508c2226206fc04f1116039c003800d1112037c44c80e9110a062c0c081a3033a06a416f885b0d322a7c44780fb219a0f14443418b878a221c4bc95f681d310ac3e1880f17f609a442d40df809e037c44540e7801a22241e9889081bf25e4057404f809e00341eb8888809f0f5c02740678a4a148c566404f801a001c0118465009e0f1c6f28dad013e364403391f11b95027e006800708ca148c28f91330f3e1e9438887cd019e12a460f813b00bd019e29285210ae60f8c1ce8b6d08662da2032c5230a3e32945a295f0809f119400e402f8dc60e4200ec5230a3e0072006c26d0002003444583c7110e169c0178893013e00f407482e6805f0034032826d1116001c1e388870002223429085830cba027c107822f110900360008065005e001c03380e700460f1c0068da71a8e08f432e8565226645643d085470fe900360e78067000e0194135802301ce0004291851f0b4e013c0068d790cba129c9f49132809f35640278d4107c60edc25d91f11aa100360e7800700ca019c2b280e7005e0dc406f800d1b8e10ac30f87c317e9003617b8473001a329206fc5a7039e001c03280e7000200bc290823d0cba037c0c5820f1b1208be25d866f1721083e215861f0f862faa0c5c3e3076e19bc0c541cf80ce00bc003806504d60f1c1ea80e7000235cc6ea8d551b420dc411e865d0b4e037c6c683e3076e062c89c90f50b8d062e292851f174e2edca158b4681cf00bc303800101ce062c47b85930aea171c4ef8353099d062e0738607000203a693385c681cf181c90e406780ce181c90e80670c0e000407385730b26549c1d785c681cf019403386070002039c5fc859a81cf1484291851f171a2dec5c28b4f2675019e1368001188a0194017800718ce08f432e80df189e039c2d385a918aa30d403387ab0f3e20a410c8bec81cf039c1368c670002311401780070cba319c622823d01be313c2e3835304c20fc426740e784da319c0008c45000e19742e086090cd6149428f8b73081e2e5a06fd053071d027e44583d5112101962328006805f09b4003802f1871013e8999107071d00be01783d51a1100be44b85230a3e008c23281cf1a1e007631e9132801b197c291851f030a05142d684aa800f013c6f895e7078e36c40278df111060f546ef80071b2e3fc41f1800f082e55dc29a833e800f0f546ef83c71b62037c611801d009e37c401780cf0f660984674820f00ca003404f8dcf01ce03a401882c1000d027e0278df10b4e037c61188830a42148c28f82f708e612ec01883b702862e345c189932496027c8a240df8222365c0008d61002e34640278df10a4a148c666822f072e0984674404f87ae31cc1e2804f1b61033e29285232bd5013e037888304be0f4c6ef804f18460334057808d0062096c0c080251b9e117407386630859013e4418d1907a6377c674856300de4f3c209808d0156) (ReplayFast.packedGroup 6 0xafc7f18699030a09dc7524005800a4014803856101ba38e4b1e93330f4a1fb41628fd30cbe4e0c0d440dd858a25e48038fd3015e0b0432f8ea502263f0a002c1d5039e07541628fd31c7200f42c78f7f200e06a411a81490cbe0b34181877f0f020374392800519950756136900705823f0c31090030cb63a94b1e81d483530b047e141898bee1cd45da416f82de015c0f18ed10b8606242848395299906260b7805703c63b442e18395265905be0b781e31da208440c481a9146a389c5b18fd2835306240f18ed104221424460823082df078c3558ed104221a8c210841b03521fa48b8816f044e08c67ee892308ca2dfa113c579099d084635586a323a5078e35386a3061a00f42cb41b988f24f6c10d416f8b86171435386a302de108420b805707d20d54996416f8d461aac353833918c6142429b81b90c9a32ec0b741b98a6e14342e286a70d460c941c983e9070a106a0b7c4870c9a057ca66416d82da26a4149898082db01cc0b6403f807e0b742c7816981d2497a097c12f255d04fe37d89ea8263174c0c385bb2315048609084e5089504864368b9282331c2430640efa97e03ae0988dd6806700cc38180012a4e12f2019c0eb01de30c4090926d0002364c02b856f0b06011cabe83ef217600cc08d963d023100ce077926d00ae15bcabe90bb186204840198f1a823305a4535403381de30c4090926d00ae15bcabe90bb004a33ec35d85970ae6214c09d930f243a196400090070aca06e47ff91ad0232073c01940eb81de30c49368a11024200046c980570b2e15cc2b7810f05822b8485d82851fa638e47f78f7f01d6401a090c0570ade00042c4816f07de4c8a077c5970ae615bc90e80ef28a6048448e92ff04ea0a0c130825f19bd048600084032c1a0aac136913f1ab503be2cb85730ade487400080ef08065834155913f024103be2cb8573243a421c00080ef027e078c136945305a209b400091ab20f201bc68141e380be165c2b9930f15ea46141d9899711660e0c20291ab131a37f43b2413f8cb2000405782c705825a2417291ab1d3e3f740898fbc81df017c0008cfd1fa638e47f78f7f046a251446781411e3602bc16082b701d704fc7e140e98bb20fbc077807b80024d4c03d85910bb23e34b438253282501ee38192130bb21704009870300f6168a058c0910182489c95e4031a60a46b2016c337109d007e1288f3b003e3d0c0188607005a3a1412c83c71e7230b40c480ea80633d0478980b1003e3d0c0f18e13005a3a1411f83c71e72169c01885c70d22435a058c02d1d0a007c7a181e31c26094479d85e701523c4c058823f078e4c0479c96251e6d01d61088420805b089c00fc0e91d8a384c0168f4104621e8438a825904a23cec1eb8e850ac63c4c40c94d7078a3bc479b825f1e720f8c613801e805b03a41eb8e8504a23cec016858f008603ba016c0e91c260f1479c83d71d0a3c4c0378ef12ca601d401684cf015624b2074c3d71d0a094479d8259078a03a479c425984b23a141ea8f3e84b309b479f83d31e8509461e88e85079e089e1368f4283c7017c0f18f1300ae089c108c3831181078e02b8f131bc6078a016c02d0ac6084415142318ac608441c54227884228d479d421188a20f5c1e283d3079e3a1479c8f3f1e760d8c3ac41bb842a208436182d482271884108407580ea384c1188ef081670bb402e80b329c602cc176825881670bb416b905c80bb0bb45df829100be0bb4054857500ce044c0598289043a06ec128805c83771c0c36f864b0aea438c0dd82e1044e5392144c64b051202da059c11305da017c0548db5056202ca148c05f05da02a403381c70226466c144831d1b690a2632587030aea1b7c170868529ca0c8c113c04325f1044e381811305da017c0548575044e5a8c98a825306ae0e1c2ac411380be0bb405491e100be0bb405485750e0604740898db90512089cb5195b90c2e4c54ae0839f17ca094c84394130d0a09841c090988513017c17680a90c96044c21d82c1016d09fe27482f084e70a8403f40c7a5ce031a12dc0a724dd08be2cd9010841f0204095403392f21f5c019908717724d9c0b7897908421f5c9c98e22839f017c000803d0b2e15342cd81f70b8d07360e284d0838700041f941a98b4a10820d2c261247d06462c2805f1c75033e36986cb0026033a083c41700c233ec00d808c8087000402180c50e06004cb5294e30c0606444328bb90396069405481070522310a0d2c1a506d616bc1f391cb0c96438cb4741a587ee42d499441918002105c009870326ce06448a795012bed067e23a831506e50646062825f06c103ee325968e8087010c38180fb000227ea021c0390086062e00080a881f71b4432483a281cf16fc356405b80660fda026c00f0786016a01ac291006a4e62013c0270099037e1028c86819f0c342cb40cd87d20e72003c0070e99031e003874a813f001c0e1409d86d644fa03bc077200a0f348064077879e1fda033c06700020112033c35d03f2045c8ea80c680cb3c641e28f2080bb09fc19d404f95f21b7a020d32f1732282427c8b7a806b00d402d402fa44256ea00ec4891b02122a006c0772aee14dc29a81cd067d001e017805d003a02bc0178041000e062c0068c9f07a632aa01ac0350066067a020c041003a00bc0278c1500ca02bc64f4065801a)) (q (ReplayFast.packedGroup 6 0x12ec38f8072812f4d0c03884cf00020034208897900ae036429a80970fa652d441c81dd0c9646aa04bd34300e2133c000800d00ae025c40d94b4812f03649a18071099e0004006841112f2015c6ba8de70fa620e404b82dd299903669a18071099e003475340738412015c0098b7d00e6263c5b48b3703de30744ff879917021efc620951f16f101c6006820912f242da029c1ef13fd0036000826d00e24d0c00680530b06133ca0c81be80e3015c4bc9343001a014c2c181e51c661c1432c80ab01b23de48c1941920d201c412f8f692d1d014e006819706ce0da4029901086d30d9c006819705a625e4208800d06d2004c9a180572356163c0774367801a065c9a1805700260d9c06784cf0b1e277a1b4c8fb0d810d9e029906b03cb41a48d541978e0a4d0c208805700264f3c037848307760d9c36f921d099e46ac7ec400d810e065c1b3934300ae0034267905d1fb500361b393430822015c26783b920ba0f4c7eb800d09fa12ec2fa4197a686015c82e897926860da4009859b032e415c72981e520a9065e208934306d2004c2cd852f07f2015c1e2819720d608fc53483a9040d0da602b905d05a50d9e20893cf23dd0d8e1728b9e86c300049a4428187fe4b52108c66f01760a046b18a7481a71764094407589f608c2017c0d3075a155ca4e88ed00ea1804130826b2bb600bc26740d381a623b2103c21126f1034e2ab83ad0b4e591413083611476034c10384ce86c325e41d68557293a0d841b383ad293a0d8c2ab4367875a52742ab83e7002e43cc13595db099e23b21b1c4210b4e171c8e4806086c3465c20d841700b21824579435d8a3604521aac03502b90d466ad806f29410d3e02b957c82d7115c0b5432583da0c921a5c0e9099d0d2636f9314868b26044bb833112650cfe1a29698809f181c30186fd0086013c03d8369006e4684054433ba5b60492188c047138907de18881f70cdd0ce6a059402865b108c8f4432983ea215a193d69516990c96048886686471ae435f85fa863b1824002431587f2016a085ca61021628da10cce9b002651d20a7d221156d0496202913a80db47848d08703024a36d436f405b800201b4b2090fd00b6037442e80131d36001410c933c80b701b46f186110b8202a40a7861504b246e41fa805b062a133a0a7c0a91b6a12dcb51406dac8200049d9800100be18442e2801300da09b413595db20ba461c6b388b3121624344798337094a128c57a949d1186241c285814e80db01b4a964319894a29d218ac26121c5016e384805a80773e6401d405b852a001201dc2250076016a186c0bb14e90c0e65d917906a10966a1290c71a6e49520ecc92f139a249a061c0c30aa901564bc805500c100d64bc806103b20c0c12c8979006a08140e6830e84b3017c00d8258860725e403081d900ab01542cd41d9975e0764181800512f21f5c48e856f23f10c0e4bc8a34842f1c0c10b42f9869e45c215dc2bb25490bde197923a85e32bdc5bf82f305f21d9c4c742e596820cdc50642e189461c2488a8b80843b003c10e907881fb509407e42df8cde29d216ec4fd10820ee216bd22b17550b5602b801328450b3627d913681cf175436986fd01cd05a60f3808102d10b2644f83cf078241d20f0c2fd0b0a21341bc86c307d504fe09f806703c213d453b41e183c229aa148c1f9235d078653b84ef14e229dc271813f14de04741ab88c6827f272c09f84fb14ed04fe09f82c914e104fe4e584f714d6134c4e584e514de0d0c16482110d0204fc4018291059a10e40f042cd86ce54fc65042c989e2272a108ca7104223b6206fd1792372037a15ec5530a9e185c6a542bb8e924942059c2ed0166045c19442b789f6500c19b92d88563004c05742a380f6133a097c173025d066e08b819a853b00dc2cd4293946a0012148c50908e905c61a081708327064cb3d428b87fa0a72144c6ef144d036611c80d884b325e414540998c8e0262128c3ff04b103d607a8250819b15dc0664283977e166a13bc52f09b509d61b784ea84b313941ef40ad83ce02b2085c2930215095e2ec8f8c84a31214a2b9596846b29cc54788cf139610a431f8a3284634a5c9214227a2d2015c176881b2362226c329864f2351064e3298192842b13bca6f4211923229ba0b8c171055a25ba0f1c64921e1073e00081cb86b2345437d85c3097e0f220d4c421000905fe1fc82952c1a28d2036c06d2bdd00361f1800d082d05a62dd83e482a302049ca414d883e42ec002407982d202a202ad26d006f00c44bc81a912f201841888031243a0f22018c97900c20c4401e803712f2018467d86bb039a01540888017057e0d5c5dc81cb006607dc1a088531bc60974187807b2d0e549c1a483f9040a16d498280310a362adc46f84c111da13348828f77057608548078fc51b463c7202ac03712f201840e686bb002e2ee40e592ef2b560ae4164403792f2018467d86bb0e063df40a8814d0fae55ec01e82df00aa00dcb4383c9063a4dfc08b91ad058e080c16081cf02fe176c13890ed00f207569ca83d7215501e603c8838839f095c19341a98e0a1082089c5d90baa175c6b294a6816f192c1a091b5055a57e45aa9271016e460a077c0ef0ec9016ea1294c907e900e601c805a81bb005c05d4005a00e001478d80011fa6051432f84690aca4ef496e95411f86) (q (ReplayFast.packedGroup 6 0x97c134800d000a4bac043808b0026133c9f6923f028e163c369820105920cac11f933080eb25e400680d7001a00041558e5480e709a404380010991014e010838a8033144c764851a801b000402980192aa6015c82e80130b360b0c02b800d0032554c1fc952d28760b543e3829901922c347ec40538396006616180191396006453b83f900a6023c11b82ed066e4a643f087f10586015c00680752b522d5c03986f50b76085435f87c10be5023e00c80752b52296a03ac053003201d453a836100ae447a03ac019001a015c9ff80190586003402b8075066e2a1203ac36f0032014c53a82c307f2015c00984a5124e08dc27982ed12ca48ec43e808f105a01d2047c3f900a6015c161801914ea129449392990fba1fbc3a287db0f0613cc11b80730dea19e424f92a723da1a7c8c08025272d01d618c894080e700640098a728033014c161897907f2015c009808f036a00640398b65130e27f494c87df0fb61dec3c18075012a2c4c1a0824f02aa4fb415082ad042627b4578409583fa0f5c0f54075836a015c00982ed04de5354325821d01d60e2445382a1254e2c4a039c0950032014c009808f036a21a41618057001a2d5c4bc83f900e614cc3ce87db0f0601d204ac019011e06d4161800d002627cc88b927080eb06d402b801305da09bca6a82fb0c96087449b89bf01d60e2445382a10c5d01ce00c80530586015c009809b0032023c0da801305860034269805307f201d424d84a116fa11d404b84ef17b1006604a82c300ae003404781b516ae014c4bc83f9082e178c0d292710032160c05a83170bd20ba48a4923b16850066047800d082e4bfc04a81b500a60b0c1fc80b7013e00640398843008210cc5e8409f811e003404a8053002606d443482c300ae2d5c1fc809e816f023c00684170bc649c404a8053002606d443482c300ae2d5c1fc80b7013f2a1c29987e10fe217dc2dd809e816f0bec2989310816b03640ee4095811e06d402982c3053202542f6800d07f2105c5a189f70bc607f49388b0a812b0a6404a809f811e06d45a1409585320b0c02b800d011e06d45ab805307f22a1c2dd8f9f0d7e17248d19271062d023e02982c3001a0fe402b8013011e1bd404a80b506c22d5c04f829904ea00643cb87f1016e12940f08cb105121a5c4b040b7801a28aa04fc6f5001a0fe402b8b57150e14cc3f087f1016e027c1479450813f0fe40678057016e129404f8ab0819f2d9c1448ab2816b0254047805305860fe402b82ed269202d4543805707f20b0c029808f012a0bb49a480b5001a2d5c37a85330fc21fc405b830116be2d9c147809e816f25541448988816b0a6417e82fb1d3a248491d4095811e014c16183f900ae033c04a829905f602d44b0802d125102d6067809505f6023c14c82ed0586015c00695a916ae014c1fc85cd2672452491d898b016e14c204ac095016a033cad4808f00a60b0c02b83fb00ae00345ab809e812b033c17682c300ae0034ad48b57011e014c1fc89d91566255417a8a97012a02dc54e4095a5321f743f7874509e6025205ac0cf05da0b0c02b800d2b522d5c047805307f2004c14782a910fa274405a82f525322a5c3ee87450fde02dc54e8095866a07f433c8165075602548c085b910ee00948bb40cf858656a4029808f07f2033c2678cb916860fe402b800d16ae32e404f8aa6819f13bc7ce40b5855213cc4e8409f8b9a452204dc2fb20a224da047c13f013619bc009858f0026026c029813f2b520b0c4bc83f90b2e15cc077826f011d026e09f82ed2b52014c16183f9011f004c5ce8013011e08dc4e892ac811f004c59f407580ae004c49b89bf046e261a029c361001a2cf40068b99032e0b0c00683f9002601d44e78337037e014c545810a80a7023c161800d00ea273c0df833700a60d040008fcc80a7023c0df800d00ae01d416189cf032e0fe49958a53063e09149108052811f0b0c0068075139e06fca0187910f061e543bd8799066e0d7c000800d0026217c04d805712960b0c4e781a716ae0794522812304120a8405a932b14a6059404f80cf011d082602b894b13da4a9c109907114a50796006801310be0b0c4e781a712f2192c10e80eb114e0e24995827314a506fe0068057034e25e400982ed04fe192c0df885f043a03ac1c482af019e416a0dfc00d05da0b0c03a89cf034e065c00992a50f2e1fc454583f90f8217da03ac1970586015c0068b5707f20a640df81e505f624d419b807483cb0a6400683f918e217242e68abd034a07760008fda837f16ec0cb41a7834e003402b943a834f0b0c0cb8057001a069c14c952c834f015c00682db16ae0fe400981a7161a20ca0d3c057001a2d5c16d887f0d7e17242e681a715b249c491f8b2d048a0c7c51241a7834e015c006952d0f2e1fc41fc85bb1961069e0068b98832f004c0068b94827f003416a40cf819e506206cc0d92022090471e40d9847a08ec73c4053827e32e44a5805314f1032614c916900ae1ec427883311972089c0d34073801a015c9768057001a1aa41fc92ad00262d5c549807309f60cdc1188b94812f228c0204073801a0fe400985bb046e2e52006d3430002025c006820900ae004c82e91ab2b220324834407183ca4172006c073268601c42678001001a34ca039c097268601c42678001001a10449e9802f09fa) (ReplayFast.packedGroup 6 0x29d45348a5b0eae233a02dc05b015a004c064405b816602d402d801300da097c00080c5043602a42ba829f0bb218b48718a2904ae07440eb965c819304d4059c0b500b6004c03680010192008c6e88089002602cc05484810aea088c70d822a8193100402f40c5856202b205ac05b04d201b2056c05b00db008c05680b5000202a4a72806c8173008c13840b783b2598c17540b5800203a2056c1b30222008c1ad80b5015a0afc13893b5056a36d462f90ec816b017c01189b70bae0d3a056c05f250e0fb4011835b08da2174b2640a580ae028600881a88137015c1b781810022026c5ca8a350f3613c419889db19722c7c0c99554813752cc02b890901020dbc0c080110142029419889db163e064caaa809b0255029605094b300ae2424040801124e6026e049809b16e1028602b89090a0e026e539805712120814a598b9b06de0bf404d80a7014a06f40b180a1190e5162052c057121202040f48011056e2e741a18b7d09ee54841538b1e8147020414040a180224c841fc820e81372e6c59f81e900220bf462d87950ef6166ca5980bb0426509404d80cb258e2e1c321830715fd026e55f8b3f03d2004417e8c5b0f22452c02b8909012202ec109827b0b921df45b894250302026c04080570176242455f8091040a2cfc008870f1dd23a7c37f837f008e02bc4e2409b9212060400885690102023474f409580b25352043ca0d140a12645044059aaaa417402c81170521016604a955505da021ca2680a322020a8482e801101421e1402c86f306f6098c5cf4059812a55541768087289a028c050816506624404150801300b24174008958b0f221e0c18d8245013648bc8dc9222813755541768087002e4342043c0950136021c17e9534810f4174052811b2aaa04b4176809b012a021c1fc8023172e056c0fc803d173e0d6435a85030371029604d8b888147293c17e8b2081370254043955520ba04b4176801b01a2028404d80de8143272c17e8a0c8137004c02c83f9008e00445da872d0e8a103c35d8cfb003608148d78a4301fe047c2698163031d0256043955520ba04b41768095081e35d46f389e7239d025659e8b412952555482e8b3d05da3edc6f3811b02220572043c013012a021c479918f10ba4172043c08720ba015c02c809b08122e5a04dc08705fa0862043d05d0036015c043955505da004402c809b05fa29dc4e58a13254a1e643a3873309f602040568195017203fc188409b973e006c50683f9251e0ffc5cd817716e5021e1fc845f20b9016646782fd121500f600882e5109e2832011c03d062a008a026c117250900be0f381f313ed008e2e280230bae021c01783f7014a02840008327005e031404a86090046175c04383f703ae103c2e0820d265900be2d380950c12021c0098023005e01842eb89dd0002168c207860701ba54d2017c0010152169c0118095081e168c008826d04c24884594932d02ba0b047bd811b231a00bc65982f08047008c0268011000a0c74303801104d602cc00080a904da098404380591c6a3f7c7f480210abe10fa02cc60700220004aed85c5062e05f434393d3208e4fec30e866123060d8a026c26d0046170404a8001015218043048417002223b429b8d3310f256fcabb833d255208b2011c095002e031400080130b820134136841707065554011404d921e01647c540238022181c05d80870026179c0008fd91f9e3a7c2af857f00461fe469987a7232e0134887838a812f02440498ab4812b00440024087822217040008259015101ce00a9120802300440068403010e01cc26740878022003402b805f2906100c043807522820a5497f922121ca4c841328f9904a644b407c865508821232008c001012a5a140008095099e00443f38245049e025c04d80bb098a253c467837d04ba097c05989e081370d2c04a4097899e02542ec80e90331004604b809b0022028c8a680970022028ca9682972875026e04d890681470a8c04a409b94e20a5c59e4097812a133c03d84cf012a1c24297801100c2176482e80e90332484cace80970b6e572c04d853d09a6027c4678a5b26f2081c0f991150cee284c1ba409f8e1203a490985c10bb2066412a826b2446359c0eb80a3041a533488a831702ea3b3a04dc0e903920954911409794ee2d0c14b890c8023026c04b801500221aec126409b812a133c2ec80e9033201ec10987090252567400d85c12b96277404f8285013623cc5a18b3513ee2ce457594b1024e055c5888b3a813f087c76d409baaaa02dc04d890d11860ce4481409b852e07cc53a8a1314da502c5a94097899e025403d80e9013602d404b809f2a69025e8638096816f290414b88e8816b10ec04a409f852e106204dc07b16822cf404d843b15d5026e07482cb218e52a404bd371057a4b1c1108e58812b2304a298767012a4d0ca964095812a514c14d890b012e026c3b388b31bde12948b7890681370c1404bc0950536092494e88ef07060d4cb238907121a230c13382450f12207a04ac09512122cfc5398249253a2c7c04b922103b62e7400083832c8e2e5485d927d1415025e04a8b3f28a6025c5ce94930f6a508a04bc909012a2cfc5398249253a2c7c12294531736025c3c38a0a812f52241a69420812b0dbc460408f93362e7c2528b9880eb003403a804701ae01d4023826d00e6)))) (q (q (ReplayFast.packedGroup 6 0x103c3cc8b8914121ccc5da804728dd0176096805c811f004c026c12d01660116102806d02bd004e1b7864b00b21954364801100b601d4996840f008a01343798013299a445408486db18b60cdc3cc82cd010f22cc24e8902809b004403a8a7512162e7c8e68ed516e501163258655265a008ca66850923b900b6016808f025a0174043402d80b600b4047804d008a0252047c02d00b6023c0168067060e02560088095197214bc27887c6810f004404a8cb909a600b4297805b0046013404b92c50caa0cbc3cd8086812f013426986fd24c612dc07382d90d0209dc6678846812b00b41b7805b05da0164026c04f106100b6016804d025a0254176805d816a4ac2026c0750df2004c1b78011009a0164956404d805a192c04a82ed007b01749d9402d802201d437c8013005a14bc1b780c5007a013449882fb255900f600880750df2004c016852f06de016401e8cb90932010469292f3140901361b7801100ea1be4009804d1a4a48ecb0d8316809b0254176805b0086004403a86f9002600b4297804d26a6025a026c2ed022e013405a84d305ee471a04bc36f0022031417789e4812b01d437c801300224ab2009c0131219023e011804f1079004e02d808f14ee07cc1b7801300220fe404b899b07f6012c1bc88510f322dd4399840f176a02549768d0b141e2e4c3248433267614141f184ca812f0fe40478a7706de004404b82ed05de02b458192ab2b5e586c628804117320c5c91d4097811e010c1fc81f3002600441bc87990e66025c5cc8095105e32e45c98b8110b20ba204bc0111076006c5ba80a3141d023e1b78059173e004c04b808f1726025400d82e1133502560088b99012a4ea2047c097173e0dbc02c8013002202645cc808f012a127c65c8b8b1702134c097409994ee373400d83f9081e266c425809316e9025e0f9801106de01641bc87990e66008c50780a316ea025c26982e90a7e484408c40978022283c040952116460d0404b81f300220dbc02c83790f22452c3ca877b14ee118c6f093cd05422b0c122827d23fa2c0a04bc01103e60dbc02c83790f321ccc50780a316ea175c04081212a422c8c04b825b1585025e53b801300220c94951899b07f2217404ac90d08122e62042c011012e02fa017c1f503da00bc59e801b12fd015e02b899701320254000808516fa23ec24b8b8680af02546188099012a49b41fc801b1416015c4848011167e026c5ce80eb254a0b343cc409b83ee025204ccb95010a2df404c8057146a029204ac0a1012a282c065809b167d032e0008383173602148f38b7c812b2e6c0428b7d012a02860429444813312844cb40958036479a042c09501a2004404a8085011728d40d44085967e25e4006912f0196015c4cb8099171e022c06a8b9d1416059c04a9537172a1be404280112a42328c58f832f26b2098435a408b80ea25e404a81fb01160582042c09501422e74067805712f201d44cb80d9167e03540fd8161033a021206cc09501a3033c000959905a9033e04a80110526025421040a1812a0284055c00d0841028604a80a1121201d414a8057132e2e540f8817f05aa126c5c39651073636fc20140a1812a2e540088409000902560558b9d0a1202ac5ce86ff0a7202849a18b3f01322e3c0678a0b09ca2e6c00880ab173a0d0c04a81330f321ccc3a3816707f20034484937501020cc490b92a3163e071431c8abe81574d0c59f80cf141602645c7801109ce02aa067c50b01a224240068979019e03fc04581ac81a302845cd9343167e006c4cb81ef0022025462d87990f1e1ccc3ca87410a1a2e742858099171e12745c39115264a1b241fc80d11d9a02f40de81c100fa052c07f8d6909c60cb424640d18036265c0a180cfa6862cfc2868b9d0a1607fc08e81b706ae2c7c1998082814302645c7801126c6282c05084d30a122e740559343167d02ae0f48a8905760cdc1e5929281434d8caee820b132e2cfc05080d517390286382809900024da491b864506e5026605084fd01562e7434086ff019e5644ad28001038a2b9c04c847e819f02840678997123203645c340ab819e028448c8b8701564d8c06c89968157033c4cb80ab01aa2cfa067c0a109fa5774a15801b019e2cfa055d42b014303445ca840901560282068c909001a0d8459f80d1173a220407740d19212015c4cb8075001a03440b995fd010b07ec02b899700ea25e45ca829502c20f84042845881df015c4cb8b9505aa126c0f18b8681d70cbc10189da81ab004450580d103de1bb4348836f13b60ddc3cc8075059a2422068c1ef0dda0044348836f13b60ddc3cc874714160fe4068870f01de2df40758b95094a13cc9a58b9b093606540de8b87028a050cb2882331dd204dc48489791b7e0352077c4f9289d03ae00880d106de1a4438783f9123213f45c3934501b312745cd40d180fa0fe4505808108062422067c09b1415032e4bc800d25d503260088fe8818b29c452d9681142648ea05ac3f31b0d00f65a0803d172d02b603680b30bae02b4021811118bd02b601880ac8167105c02d40ad80da008c10b406d80da004c42e806080db01b420783830026041c056803700b102b6036838300464db49d9805880db103c011801300da041c67d80372b8a0eeca18406d881e0fe41c1870900464db430793b30022004c02393c90176) (ReplayFast.packedGroup 6 0x119c010802700ae163c006805d1f064bfc1c18ccb12ae25fc39180910b9a1bdc39d8cf50005009e0098005004e34742058409013a2df499289b880470594587400f801e0572009c0130082008c0088838802700f4000803701d2015407e801323410156018818a807b00dc000803100aa004401e800100e5004e1fc8012806f00048768059006202a40898037058e15d498a880901661c244e28349050500de01b80b280b343b402080b8807b02a401e805880e70264020c04111e2023402080010169010600083468073134c020803902e659ba026c0111c6500fe000800f823600c48a28205003646e40af80df1fee003caee89f523922bcc056820b0d965554a58803f08a6015c5c08a03251e021201fc32101ea15a2007c2050062006c08d800f01be057c0268709015200fc0848224809b00c408d82051fee013400d800f01be043c05d85412812117c365955506a2044408089b300e502ee018811b040a3fdc02684d301be451407f801b01761ed462093df0022555438f8b7f166e280c0428b79026607a40408167048d02ee02e811f0062046c1028ff7009a006c00791450a3203ac066925500e708140188ff7003602ec03980d081d70ec406f801b0ad242d407580bb01a1047e018811b040a3fdc2cd804da28a081400d870524da047ca93804d00ba15a40fb8518823f0c0c2b9857b0ce1003e00784af040a3fda08ec11d000219ba08ec6fb1bba487400083c8823300041aa41179b6e2512027c04f1acd03e632d80f8805f07cc017405580460152088c02305cd042e21380d88213008c9094107800205ba080c023278d022e011808a81f70a340dd40f984722fa2031c47100c503de23892dc81e34d0c06c40ef94b23092019c58f006503ae2f1949e81b3008c06c40e7933629dc025807a81b30044006408b87c60172006c00d0115035e0068bdc81ab003410840d3801a0532068c00d0469033e00688c08197003409840c5801a061a05fc00d021102c600688fc815f003405740ad801a290a052c00d01e1028e0068e5081430034462409f801a0bfa04ec00d2bed026e0069392812b0034646408d801a0232047c00d1169021e00688b8810b0034480407f801a23ca03dc00d121901e600688b280eb003448b406d801a242a030c00d116d0176006841a80b7003420e40558bae267a006c0010019013e0648241008500364bc800d01ae09b41558011001a0b42026c02322ba01ec01196a501520e8403c91a10c961de201cc4dd09ad00de01181288063017c02681c300621f5c00b897900664e4c01b4031806200040e68979009a0c3c10286bb19f61f5c088859b2b8a584c6da8c5700722e22026c011002e02ec000804e80734c1401c80b2806300c44bc957b002202bc02a804d0ade0a7462f814c8063054c4bc8cfb2af6046c00880af00da015401895c518ae2e2202ac01701763df4027c92305bd01367be806d12f202bc00b8055008b248c337830c8087004471a403d8e06008c9d99183242603ea009c03d292201d402d8013007a010c030840f0022008c52d88f312fe2cd4017804b01260304397872b0ebe452c022804d1c7a0f5c1e28df9016238dc553914f227e0ed4b29404d85da296c00880230426487c1218aa70b06034a022c075002623cc02d803d081e2cd40498011005e296c021897f0096030439687450e561f443dc80450a1a2d0c0268b3b09c64afc9448aa702e22c2a026c35703fe05cc280804d035e0474983404d86ae06c40d795e90b0e03da022c8f313ee01145a183dd24062cec8fe8b0a808b27dc3848023008a2cdc4f5833f167629349448b0a808b020408084f7289e094419788631675010e183808e807b543402182ed009a077c325803d008901360218de3009e0162021c0432892004c02e804d12fd01760098043289201d4479802f167a296c008804b00ce2d0c375849b1672017406087310fc214cc25084d925e62cda02ec07511e612945a0809100f62a9a026c30700b9010ea868013167a27dc02280430e621f84027837b0099013e325830b13f501365a096351f6e52a49798b3a8087004c4fb8075009a011c0228b3d11e6004402d8081246606f4021837b10d603fc183815d0089010e021830b1d3d013603a88f300222ed2022c075002627dc4798a5b002225fc0258bb5002625fc4fb8b3d00b61cc43f09299094a2d0c5a0804f166100b60408a0280270004016836f00b6004c022865900b2013405a805d00fe1c242078011004652d404e82d280ff004403a8086809b0dbc022865900b21bcc009802d0022016c0118075010a04b49319277012a084c15081f318b61e448a58783009a282403f8b6f0efa2af407496311f2e56dc7e6407f83e600442eb8081025606f415b8b990dfa19cc16c8b1d0cea0cc403f404d881e0132042c02d002201d40308085010f29c404d8906810b016c2078d75008a0dbc32c8059002201d40848c5b0f321ccc0308e330496574476c8087013e02040424045802601d402289fb1215026e04b89948133008ca5a4045802600b40088075008a018404c8a75012e266204cc01313f5025e17d920e808b27ec022408f80da037a022c12d0089004e01680750c96004c0968095011e01160228b96812b04b40228906811f004c02e836f0c96016432a802d0022016c0f9808f18b6)) (q (ReplayFast.packedGroup 6 0x73c06b8009004e03bc9ca8b7e804f003401d80150dfe13fc00e801f0a1a035c0ea802c803b005401c800d09fe14dc01d850d00021aac08380f1023a00fc06b881b0926027c05b801d02a1007e8e1867d0d5d005600080150062057200ac0390076003429b82f909fe134c2868015003a3ea487c8359023a086c15680050062007c16b808f12ee24cc4c080270b6626aa00fc03101420d14875808101c90076a17910106423bac22340158076003427f80151f5250bc1ac821a802b00ec00682f90a1a0d6408e82f3000a00c4083801f2baa01347608143068900361ac800d10c6001407690d9213100361ac811d007600e437f85c3007a003404583bd002a4b24579801d299900360218039001a01046c5839900761bfc1ac811d15e65332021c039001a010466086ff12b20fda020c3590dfe4b0a01ec3590fd100ee01c800d0a121bfc1ac87e91d2e1544aae853d033e071c247402d805a021201cc45f0072073c000810b2c0a041c0888070807300e41ac86ff0d5e19fc0bd90d90d6500e6002835a806714040ff853b02e614040ff8357036257a44638be503564482012c14101ed00860148b99004a266c0198b43004200e4ad78b0305de29da01cc033168600845cf82fd14ed00860108033168601ec01b88a10f321ccc01c8029173200944cd801b141e004401f9229176900e601b8039173e00ec2c28a76807700440108033168601ec01b82ed11421e5c3f88029173200944cd801b141e4f645ea832316ea2b0c9108245049e0c7c5914039804a0682019c03714ee00944cd803906262e7c2c2827900522e64386801b141e01ec008808100664802012c025027601041fd8a76804b00dc09d801114ee039c01e80250612004403d803700822d0c45087990e6607b409d80e7024a2dd453b879122961e543bd87411606048c3ba80fb1586178c053804300760a1a021c0ff00522e64382807b006e22843cc878f07f2043403e8081141e07fc88a950126c24c9c5c08b9309a605ac591404180522e64a47813b01ce29dc01b8011007b2e7c0048190804b00a45cc838300522e640128037168601ec01e828b16e900f6507807b006e2d0c45087990e661d1c37b81ed002202040108bb5254604ac0a18ac3037a06349788316807300a41c18b98805314bc0088006804b006c02f9489004a019c5a18a7700f600a44cd4025a912019c012403384d23aa2009c013006500de0098056806b004c08b402b8026033a013c01302d9009600980b08047004c15240218026028a00cc01324390036009805c8017004c05540098026166a003c013001900161368269000e001435a850900260014134826d000e54e412f80670d6a026c0bc808d00d2025400585030022047400083530012153cac1822901a90026057821b05720064a128865001100660578139089e11e2005c00504be53a451440098026034a002c011004209b4001800704be09a40058009078a0f3c7fe80250009002600980070016008c134825f000e008413680090016000c34c83cf000a00941e280af0032022428b916f155a11e47c280a500d612146f3898b00023f4200cc01300320232012c06f2c4e02745dd85050346588489680f3071a154c6a782b8804713f4006400b815e11ea004c26d0006001c12f82691fda008c064800907a63f9a004c01300023f347d180af0106114401a84d319de01f402181410ac2014c03180f70f3e002c00480e101c61d848b287690122079c06340238b0609a4438826d00063fb40578083000e1144aa09515004a151c2dd8ca6804309a4057821a8033142c0064007815e00448e082690032009c008825f04da001c011809d0185001e0038019040a09a4013826d015e3b046948095014a19f409682b904350066013801104be09a4136807d004200ac35a953903a6025404e809b145204140bc8019156d00ae013826d002209a41ae801300422df417180270022097c03e807517961034015932f065100ae03a809101262adc9108ba8804f001c13680110006097c13480af00fa019c00d80392382004c5be80c5019616ec0028bcb00b632f40a74007802202bc8e08013002209b4001800700ce246a003c26d04d2097c0088021000e009c08a89ad0056514c8b78bce80570084136826904be00440038027022a01d44d68b5100be2a0c014c001012d009e136826904be004401080070a36008e04e851922de3af40824007815e1ad4a9c81d3002604745be807d012a027404d8a2902f2340c0828065156e0d141b2801922de13fc05f8b2701421bbc0488145027a04ac003802313f1006600984d316fa006453f8cbd0141008605780112381000e0188e3d000602bc71188391d4e008480a93330f3e1e943d087110f9a1c54013900909220b1c1384027804e404400081591fb63fcc0a4865f2321009e009865b01f22eb47c18ff318360f8c23e918900b5008623290148007004c790804708ce050c00180051c46347403b825f00de0274134962700ce06747f5819b0656009c9818087264a101c030400380263c840a1846700420fe402b800d0a5e00ac03c800300520e2c3d487a50e4e1f3402884b10cb21614117402b808e00040ae402988ce050c6888009005200ac08181810102079c7558007013a09a40c181048007004c2af901100023f6c08c8f210286) (q (ReplayFast.packedGroup 4 0x240068001008a248c001801714ea01b48098fd91c760b0402480db077d000e0058011000e00240228923002e29d4036804f000a000c06c80f1003a003c010809705ca0acc01a400d80160044003800900620014000800d1e3e03248098fd91d5238ec2b281850049003600080310022001c0ae91850069002e1358002800f000433780190026421c9b3800a8007004401b8007000600342dd8020801f00a459e8015008e006c000800e8037005452d807f009625fa00ac01f002200dc00680150046160c03f8021005e1ba42dd833b166a006c9b189f701022ed4969816909f6009a00dc0370046003401085bb00fe1ba400f8011005e0cec59a8583002a2cdc27a801b13ee02045da92d302d2009e3968aa716161edc12783d9074e580c20a401b801a00dc0118021166e13d42dd807f0dd2007c008802f06762cd42c180150e0a006c0ff805f004e202c91c85f9154e17240539603059e5492013c07f005e003401087330f1e02f401380c0804700dc00a801f0022003403f8021005e16ec01185f713ee202c9b187330f1e2cdc05e80c109ea009e1e381bd0122493c55380331675008e00a85bb0311007e00f800901ba296a00fc009004600ac71d4015881601fa006c00d058a0052006c015007e1bfc00684ff002a007401d8359003e) (ReplayFast.packedGroup 0 0x11000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33182 : (runProg 6 (evenMask 217) (s33182,get4 s33182 0) p33182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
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
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3814,(R Z7548 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z789 79),Z5147,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2038,Z5980,Z2038,Z2038⟩,⟨Z2888,Z6723,Z2888,Z2888⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4560 u36 36) u100 100),Z7730,(R u38 Z262 38)⟩,⟨(R Z1176 u88 88),(R Z5296 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2197 44),Z6120,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3153 127),(R Z6887 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z472,(R (R Z4861 u36 36) u100 100),Z472,Z472⟩,⟨Z1414,(R (R Z5615 u36 36) u100 100),Z1414,Z1414⟩,⟨Z2378,(R Z6375 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3294 127),Z7073,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z671,Z5005,Z671,Z671⟩,⟨(R Z1656 u88 88),(R (R Z5773 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2645,(R Z6532 u122 122),Z2645,Z2645⟩,⟨Z3586,(R Z7317 u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3874,Z7586,(R u34 (R u1 Z39 1) 34)⟩,⟨Z962,Z5183,Z962,Z962⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6026 u122 122),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u49 Z2921 49),(R Z6765 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4688,Z7828,(R u79 Z341 79)⟩,⟨Z1235,Z5451,Z1235,Z1235⟩,⟨(R u44 Z2255 44),Z6156,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3201,(R Z6948 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z512,Z4900,Z512,Z512⟩,⟨Z1490,(R (R Z5670 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6406,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3353,(R Z7093 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z710,Z5032,Z710,Z710⟩,⟨(R Z1814 u100 100),Z5817,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),Z6615,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R Z7399 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4080,Z7630,(R u65 Z129 65)⟩,⟨Z990,(R (R (R Z5237 u36 36) u84 84) u100 100),Z990,Z990⟩,⟨Z2122,Z6052,Z2122,Z2122⟩,⟨(R u63 Z3025 63),Z6807,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z378,Z4757,Z378,Z378⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5471 u36 36) u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2329,Z6260,Z2329,Z2329⟩,⟨(R u63 Z3239 63),Z6975,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z579,(R Z4925 u84 84),Z579,Z579⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5715 u36 36) u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R Z2505 u108 108),Z6459,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3434,Z7115,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z735 15),Z5056,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z5843,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u86 Z2783 86),(R Z6651 u122 122),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3688,(R Z7493 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z4328,Z7674,(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5264 u84 84),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u44 (R u34 Z2147 34) 44),Z6087,(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨(R u44 Z3091 44),Z6835,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z408 1),Z4807,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,Z5508,Z1382,Z1382⟩,⟨Z2355,Z6338,Z2355,Z2355⟩,⟨(R u127 Z3261 127),Z7020,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4965,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5749,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6491 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,Z7154,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),Z5101,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2002,Z5868,Z2002,Z2002⟩,⟨(R u127 Z2850 127),(R Z6700 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3761,(R Z7514 u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R Z7555 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),(R (R Z5153 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z2045 38),Z5995,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2899,Z6728,Z2899,Z2899⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4576 u36 36) u100 100),(R Z7796 u122 122),(R u86 Z281 86)⟩,⟨Z1181,(R Z5306 u84 84),Z1181,Z1181⟩,⟨(R Z2236 u108 108),Z6126,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z6893,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4865 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1424 90),Z5652,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2386,(R Z6387 u88 88),Z2386,Z2386⟩,⟨(R u127 Z3298 127),Z7078,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z690,Z5010,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5777 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),Z6579,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3596,(R Z7331 u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,Z7601,(R u1 Z89 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5191,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2087,Z6031,Z2087,Z2087⟩,⟨(R u113 Z2955 113),(R Z6779 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,Z4733,(R Z7839 u122 122),Z349⟩,⟨(R Z1259 u26 26),Z5457,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6162,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3218,(R Z6956 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z539 79),Z4906,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1496,Z5692,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6416,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,Z7100,Z3375,Z3375⟩⟩,⟨⟨Z717,Z5039,Z717,Z717⟩,⟨(R u38 Z1873 38),Z5822,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2733 113),Z6620,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,(R Z7408 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z153,Z4100,Z7639,Z153⟩,⟨(R Z1045 u22 22),(R Z5245 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2131,Z6058,Z2131,Z2131⟩,⟨(R u127 Z3050 127),Z6814,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z386,(R Z4771 u84 84),Z386,Z386⟩,⟨(R (R u90 Z1337 90) u122 122),Z5492,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2342,Z6288,Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z6981 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4931 u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u86 Z1535 86),Z5732,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2518 49),Z6464,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,Z7120,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R Z5062 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1932 38),Z5848,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2806,Z6664,Z2806,Z2806⟩,⟨Z3725,(R Z7499 u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4360,(R Z7684 u122 122),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u44 Z2152 44),Z6092,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6860,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4828 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,Z5597,Z1392,Z1392⟩,⟨(R u38 Z2359 38),(R Z6347 u122 122),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3266 63),Z7032,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4984,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5761 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6504,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,Z7159,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z761 15),Z5125,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2009,Z5930,Z2009,Z2009⟩,⟨Z2860,(R Z6706 u122 122),Z2860,Z2860⟩,⟨Z3765,(R Z7519 u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R Z7564 u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5167,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2065,Z6003,Z2065,Z2065⟩,⟨(R Z2908 u88 88),(R Z6734 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z4628,Z7805,(R u15 Z308 15)⟩,⟨Z1190,(R Z5310 u84 84),Z1190,Z1190⟩,⟨Z2241,Z6140,Z2241,Z2241⟩,⟨Z3177,Z6898,Z3177,Z3177⟩⟩,⟨⟨Z489,Z4878,Z489,Z489⟩,⟨(R u90 Z1436 90),Z5659,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2395 u102 102),(R Z6393 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3318,(R Z7082 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z694,(R (R Z5015 u36 36) u100 100),Z694,Z694⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5781 u36 36) u100 100),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2678,Z6595,Z2678,Z2678⟩,⟨Z3614,Z7339,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R Z7611 u122 122),(R u1 Z104 1)⟩,⟨Z976,(R Z5211 u84 84),Z976,Z976⟩,⟨(R Z2108 u33 33),Z6040,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2977,(R Z6793 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z365,Z4740,Z365,Z365⟩,⟨(R u90 Z1265 90),Z5462,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z6168 u122 122),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R Z3226 u122 122),Z6962,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4911 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,Z5706,Z1503,Z1503⟩,⟨(R u44 Z2465 44),Z6438,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3395,Z7105,Z3395,Z3395⟩⟩,⟨⟨Z721,Z5044,Z721,Z721⟩,⟨Z1912,Z5829,Z1912,Z1912⟩,⟨(R u113 Z2744 113),(R Z6627 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,Z7421,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4152 u36 36) u100 100),Z7660,(R Z165 u36 36)⟩,⟨(R u86 Z1052 86),(R Z5251 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨(R u127 Z3061 127),Z6818,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z397,(R Z4777 u84 84),Z397,Z397⟩,⟨Z1363,Z5499,Z1363,Z1363⟩,⟨Z2347,(R Z6294 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z7009,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z602,(R Z4936 u84 84),Z602,Z602⟩,⟨(R u86 Z1540 86),Z5737,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2532 113),Z6471,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z7126,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),(R Z5070 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 (R u34 Z1937 34) 38),Z5853,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u63 Z2826 63),(R Z6672 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,(R Z7504 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4456,Z7708,(R u65 Z232 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R (R Z5273 u36 36) u84 84) u100 100),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u34 Z2156 34),(R Z6098 u122 122),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3122 u108 108),Z6872,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4842,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5605,Z1400,Z1400⟩,⟨(R u38 Z2363 38),(R Z6358 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3270 63),Z7056,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4990,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1617,(R (R Z5765 u36 36) u100 100),Z1617,Z1617⟩,⟨(R u113 Z2622 113),Z6518,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3553,Z7170,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z765 15),Z5134,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2025,Z5959,Z2025,Z2025⟩,⟨Z2878,(R Z6711 u122 122),Z2878,Z2878⟩,⟨Z3774,(R Z7536 u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,Z7579,(R u65 Z32 65)⟩,⟨Z940,Z5174,Z940,Z940⟩,⟨(R (R Z2078 u100 100) u102 102),Z6019,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2912,Z6742,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),Z4668,Z7813,(R u79 Z331 79)⟩,⟨Z1200,Z5439,Z1200,Z1200⟩,⟨(R u44 Z2248 44),Z6147,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3195,Z6925,Z3195,Z3195⟩⟩,⟨⟨Z498,Z4891,Z498,Z498⟩,⟨Z1452,(R (R Z5665 u36 36) u100 100),Z1452,Z1452⟩,⟨(R Z2399 u102 102),(R (R Z6399 u88 88) u122 122),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3327,(R Z7087 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z702,(R (R Z5019 u36 36) u100 100),Z702,Z702⟩,⟨Z1808,(R (R Z5785 u36 36) u100 100),Z1808,Z1808⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z6600 u122 122),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3618,Z7370,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,Z7620,(R u65 Z118 65)⟩,⟨Z980,(R Z5220 u84 84),Z980,Z980⟩,⟨Z2115,(R Z6047 u88 88),Z2115,Z2115⟩,⟨(R Z2989 u26 26),(R Z6799 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z374,Z4748,Z374,Z374⟩,⟨(R Z1287 u81 81),(R (R Z5467 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2319,Z6244,Z2319,Z2319⟩,⟨(R u63 Z3232 63),Z6969,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4919,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5711 u36 36) u100 100),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2501 u108 108),(R Z6446 u122 122),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3415,Z7110,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z728 15),Z5051,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1919 u102 102),Z5834,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2764,Z6639,Z2764,Z2764⟩,⟨Z3680,Z7471,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4196 u84 84),Z7669,(R (R Z188 u66 66) u84 84)⟩,⟨(R u86 Z1059 86),(R Z5257 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2142,Z6075,Z2142,Z2142⟩,⟨Z3071,Z6826,Z3071,Z3071⟩⟩,⟨⟨(R Z403 u88 88),(R Z4783 u84 84),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1369,Z5504,Z1369,Z1369⟩,⟨Z2351,Z6316,Z2351,Z2351⟩,⟨(R u127 Z3257 127),Z7014,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4960,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5743,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6483,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3503,Z7149,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z752 79),Z5091,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1948 38),Z5861,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2841 127),Z6695,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3756,(R Z7509 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4508,Z7715,(R u65 Z239 65)⟩,⟨Z1141,(R Z5288 u84 84),Z1141,Z1141⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z6108,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R u63 Z3128 63),Z6881,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4855,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,(R (R Z5611 u36 36) u100 100),Z1404,Z1404⟩,⟨Z2367,(R Z6370 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3274 63),(R Z7067 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4999,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1631,(R (R Z5769 u36 36) u100 100),Z1631,Z1631⟩,⟨(R u113 Z2633 113),Z6523,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,(R Z7308 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z785 79),Z5141,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨Z2883,(R Z6717 u88 88),Z2883,Z2883⟩,⟨Z3799,(R Z7543 u88 88),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z7549 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z790 79),(R (R Z5150 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2039,Z5982,Z2039,Z2039⟩,⟨Z2891,Z6724,Z2891,Z2891⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4564 u36 36) u100 100),(R Z7731 u122 122),(R Z268 u22 22)⟩,⟨(R Z1177 u88 88),(R Z5297 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,Z6122,Z2229,Z2229⟩,⟨(R u127 Z3154 127),Z6888,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z481,(R (R Z4862 u36 36) u100 100),Z481,Z481⟩,⟨(R Z1418 u26 26),(R (R Z5616 u36 36) u100 100),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2380,(R Z6376 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3295 127),Z7074,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z677,Z5006,Z677,Z677⟩,⟨(R Z1657 u88 88),(R (R Z5774 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2647,Z6571,Z2647,Z2647⟩,⟨Z3589,(R Z7318 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3875,(R Z7587 u122 122),(R u34 (R u1 Z42 1) 34)⟩,⟨Z963,Z5186,Z963,Z963⟩,⟨Z2083,(R Z6027 u122 122),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6767,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4696,Z7830,(R u79 Z343 79)⟩,⟨Z1247,Z5452,Z1247,Z1247⟩,⟨(R u44 Z2258 44),Z6158,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3211,(R Z6951 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z518 15),Z4901,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,(R (R Z5671 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6407,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3355,(R (R Z7094 u88 88) u122 122),Z3355,Z3355⟩⟩,⟨⟨Z712,Z5034,Z712,Z712⟩,⟨(R Z1815 u100 100),Z5818,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2727 113),Z6616,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3635,(R Z7400 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4084 u36 36) u100 100),(R Z7631 u122 122),(R u65 Z130 65)⟩,⟨Z995,(R Z5240 u84 84),Z995,Z995⟩,⟨Z2125,Z6054,Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z6810,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z379,(R (R Z4758 u36 36) u100 100),Z379,Z379⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z5472 u36 36) u100 100),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2330,Z6272,Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z6978,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4926 u84 84),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1532 90),(R (R Z5716 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2509 49),Z6460,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,Z7116,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z741 15),(R Z5058 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5845,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u86 Z2788 86),(R Z6652 u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3697,(R Z7494 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4332 u36 36) u100 100),(R Z7677 u122 122),Z194⟩,⟨(R u86 Z1110 86),(R Z5265 u84 84),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2148 44),Z6088,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3093,Z6836,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z411 1),Z4809,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1388,Z5587,Z1388,Z1388⟩,⟨(R u38 Z2356 38),Z6342,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3262 127),(R Z7021 u122 122),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z618,Z4979,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5750,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6492 u122 122),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3519,Z7155,Z3519,Z3519⟩⟩,⟨⟨Z758,Z5116,Z758,Z758⟩,⟨Z2004,Z5869,Z2004,Z2004⟩,⟨(R u127 Z2852 127),Z6702,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3762,(R Z7515 u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R (R Z7556 u88 88) u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z794 79),(R (R Z5154 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z2046 38),Z5996,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2902,Z6729,Z2902,Z2902⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4580 u36 36) u100 100),Z7799,(R u86 Z287 86)⟩,⟨Z1187,(R Z5307 u84 84),Z1187,Z1187⟩,⟨(R Z2237 u108 108),Z6135,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),Z6894,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4866 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1430,(R (R Z5653 u36 36) u100 100),Z1430,Z1430⟩,⟨Z2387,(R Z6388 u88 88),Z2387,Z2387⟩,⟨(R u127 Z3299 127),Z7079,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z691,Z5011,Z691,Z691⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R Z5778 u36 36) u100 100),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R Z2671 u36 36),Z6580,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3598,Z7332,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R Z7604 u122 122),(R u1 Z90 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z5192,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2104 u33 33),Z6032,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2956 113),Z6786,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,(R Z4734 u84 84),(R Z7842 u122 122),Z353⟩,⟨(R Z1260 u26 26),Z5458,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2265 44),Z6163,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3223,(R Z6957 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z543 79),Z4908,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1497,Z5698,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6423,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3392,Z7101,Z3392,Z3392⟩⟩,⟨⟨Z718,Z5040,Z718,Z718⟩,⟨(R u38 Z1874 38),Z5824,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2738 113),Z6622,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R Z7409 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z158,Z4104,Z7640,Z158⟩,⟨(R Z1046 u22 22),(R Z5246 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2133,Z6059,Z2133,Z2133⟩,⟨(R u127 Z3051 127),Z6815,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z390,(R Z4772 u84 84),Z390,Z390⟩,⟨Z1341,Z5495,Z1341,Z1341⟩,⟨Z2343,(R Z6290 u122 122),Z2343,Z2343⟩,⟨(R u127 Z3250 127),Z6985,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z586,(R Z4933 u84 84),Z586,Z586⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5734,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6466,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3462,Z7121,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1934 38),Z5849,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2814 63),Z6667,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3726,(R (R Z7500 u88 88) u122 122),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4428,Z7685,(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u34 Z2153 34),Z6094,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z3119 u122 122),Z6861,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4836,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z5598 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2360,(R Z6350 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R Z7035 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4987,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5762 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6506,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7161,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z762 15),Z5127,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,Z5954,Z2015,Z2015⟩,⟨Z2871,(R Z6707 u122 122),Z2871,Z2871⟩,⟨Z3767,(R Z7520 u88 88),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R (R Z7565 u88 88) u122 122),(R u65 Z27 65)⟩,⟨Z917,Z5168,Z917,Z917⟩,⟨Z2066,Z6007,Z2066,Z2066⟩,⟨(R Z2909 u88 88),Z6736,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4636,Z7806,(R u15 Z309 15)⟩,⟨Z1191,(R Z5311 u84 84),Z1191,Z1191⟩,⟨(R u44 Z2243 44),Z6143,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3182,Z6899,Z3182,Z3182⟩⟩,⟨⟨(R u90 Z491 90),Z4881,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1439,Z5660,Z1439,Z1439⟩,⟨(R Z2396 u102 102),(R Z6394 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3319,(R Z7083 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z695,(R (R Z5016 u36 36) u100 100),Z695,Z695⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z5782 u36 36) u100 100),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6596,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3615,Z7340,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4012 u36 36) u100 100),Z7615,(R u65 Z115 65)⟩,⟨Z977,(R (R (R Z5212 u36 36) u84 84) u100 100),Z977,Z977⟩,⟨Z2110,Z6042,Z2110,Z2110⟩,⟨Z2986,(R Z6794 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z366,(R (R Z4741 u36 36) u100 100),Z366,Z366⟩,⟨(R u90 Z1267 90),Z5463,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,Z6234,Z2295,Z2295⟩,⟨Z3227,Z6965,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z551 79),Z4914,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,Z5707,Z1504,Z1504⟩,⟨Z2478,Z6440,Z2478,Z2478⟩,⟨Z3397,(R Z7106 u122 122),Z3397,Z3397⟩⟩,⟨⟨Z722,Z5045,Z722,Z722⟩,⟨Z1913,Z5830,Z1913,Z1913⟩,⟨(R u113 Z2745 113),(R Z6628 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R Z7422 u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4168,Z7663,(R Z166 u36 36)⟩,⟨(R u86 Z1053 86),(R Z5254 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 (R u34 Z2138 34) 44),Z6070,(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨(R u127 Z3062 127),Z6821,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4780 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,Z5501,Z1364,Z1364⟩,⟨Z2348,Z6298,Z2348,Z2348⟩,⟨(R u127 Z3254 127),Z7010,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z605,Z4953,Z605,Z605⟩,⟨(R u86 Z1541 86),Z5739,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2534 113),Z6478,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R Z7127 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),(R Z5071 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z5857,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u127 Z2834 127),Z6690,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3735,(R Z7505 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4464,Z7709,(R u65 Z233 65)⟩,⟨Z1129,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1129,Z1129⟩,⟨Z2169,(R Z6099 u122 122),Z2169,Z2169⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6873 u122 122),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4849 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5606,Z1401,Z1401⟩,⟨Z2364,(R Z6360 u88 88),Z2364,Z2364⟩,⟨(R u63 Z3271 63),Z7057,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4991,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1628,(R (R Z5766 u36 36) u100 100),Z1628,Z1628⟩,⟨(R u113 Z2623 113),Z6519,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3557,(R Z7171 u122 122),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z766 15),Z5135,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2027,Z5960,Z2027,Z2027⟩,⟨Z2880,(R Z6712 u122 122),Z2880,Z2880⟩,⟨Z3793,(R Z7537 u88 88),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3866,Z7581,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z941,Z5176,Z941,Z941⟩,⟨(R (R Z2079 u100 100) u102 102),Z6020,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2914 49),Z6744,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4676,Z7815,(R u79 Z334 79)⟩,⟨Z1201,Z5442,Z1201,Z1201⟩,⟨(R u44 Z2249 44),Z6148,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3196,Z6929,Z3196,Z3196⟩⟩,⟨⟨(R u90 Z501 90),Z4893,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1468,(R (R Z5667 u36 36) u100 100),Z1468,Z1468⟩,⟨(R Z2400 u102 102),Z6402,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3328,(R Z7088 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z704,(R (R Z5020 u36 36) u100 100),Z704,Z704⟩,⟨Z1809,(R (R Z5786 u36 36) u100 100),Z1809,Z1809⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6603,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3619,Z7374,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4052,Z7627,(R u65 Z126 65)⟩,⟨Z987,(R Z5221 u84 84),Z987,Z987⟩,⟨Z2116,(R Z6048 u88 88),Z2116,Z2116⟩,⟨(R Z2990 u26 26),(R Z6803 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z375,Z4749,Z375,Z375⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5468 u36 36) u100 100),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2326,Z6246,Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R Z6970 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z565,Z4920,Z565,Z565⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5712 u36 36) u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2502 u108 108),(R Z6448 u122 122),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3417,Z7111,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z730 15),Z5052,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1920 u102 102),Z5835,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2767 38),Z6643,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3682,(R Z7488 u122 122),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4212 u84 84),Z7670,(R (R Z189 u66 66) u100 100)⟩,⟨(R Z1075 u81 81),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u34 Z2144 34),Z6078,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u44 Z3085 44),Z6827,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z404 u88 88),Z4801,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1370,Z5505,Z1370,Z1370⟩,⟨Z2352,Z6326,Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R Z7015 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4962,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u90 Z1545 90),Z5746,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2542 49),Z6486,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,Z7150,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5092 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,Z5863,Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6696,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3758,(R Z7510 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4516 u36 36) u100 100),Z7716,Z244⟩,⟨Z1154,(R Z5290 u84 84),Z1154,Z1154⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),Z6110,(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,⟨(R u63 Z3140 63),(R Z6882 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4857,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,(R (R Z5612 u36 36) u100 100),Z1411,Z1411⟩,⟨(R u38 Z2368 38),(R Z6372 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3291 127),(R Z7068 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5000,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1653 u88 88),(R (R Z5770 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2634 113),Z6526,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R Z7309 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z786 79),Z5144,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2032 38),Z5970,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2884,Z6718,Z2884,Z2884⟩,⟨Z3800,(R Z7544 u88 88),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R Z7550 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z791 79),(R (R Z5151 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2040,Z5983,Z2040,Z2040⟩,⟨Z2896,Z6725,Z2896,Z2896⟩⟩,⟨⟨Z275,(R (R Z4568 u36 36) u100 100),(R Z7732 u122 122),Z275⟩,⟨(R Z1179 u88 88),(R Z5299 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2230,Z6123,Z2230,Z2230⟩,⟨(R u127 Z3162 127),Z6889,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4863 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1421 90),Z5636,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2381,(R Z6378 u88 88),Z2381,Z2381⟩,⟨(R u127 Z3296 127),Z7075,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z688,Z5008,Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5775 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6572,Z2665,Z2665⟩,⟨Z3591,(R (R Z7319 u88 88) u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3878,Z7597,(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z964 u81 81) u84 84),Z5188,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2084,(R Z6028 u122 122),Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6776,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4704,(R Z7831 u122 122),(R u79 Z344 79)⟩,⟨Z1248,Z5453,Z1248,Z1248⟩,⟨(R u44 Z2261 44),Z6159,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3212,(R Z6952 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z519 15),Z4902,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,Z5689,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6408,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,Z7096,Z3357,Z3357⟩⟩,⟨⟨Z715,Z5036,Z715,Z715⟩,⟨Z1817,Z5819,Z1817,Z1817⟩,⟨(R u113 Z2731 113),Z6618,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,(R Z7403 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z4092,(R Z7632 u122 122),Z139⟩,⟨Z1023,(R Z5243 u84 84),Z1023,Z1023⟩,⟨Z2128,Z6055,Z2128,Z2128⟩,⟨(R u127 Z3045 127),Z6811,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z380,Z4761,Z380,Z380⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5486,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2338,Z6279,Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z6979,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1533 90),Z5727,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2511 49),Z6462,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,(R Z7117 u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),(R Z5060 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5846,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u86 Z2794 86),Z6662,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3699,(R Z7497 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4348,Z7682,(R u1 Z200 1)⟩,⟨(R u86 Z1111 86),(R Z5266 u84 84),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 (R u34 Z2150 34) 44),Z6090,(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨Z3106,Z6837,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z414 1),Z4811,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R (R Z5588 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u38 Z2357 38),Z6344,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3263 127),Z7025,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4980,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5751,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6500,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3521,Z7156,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5117 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2006,Z5870,Z2006,Z2006⟩,⟨Z2855,Z6703,Z2855,Z2855⟩,⟨Z3763,(R Z7516 u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3832,(R Z7562 u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5155 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2050,Z5999,Z2050,Z2050⟩,⟨Z2906,(R Z6730 u122 122),Z2906,Z2906⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z4584 u36 36) u100 100),Z7800,(R (R Z295 u66 66) u102 102)⟩,⟨Z1188,(R Z5308 u84 84),Z1188,Z1188⟩,⟨(R Z2238 u108 108),Z6138,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),Z6895,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z486,(R (R Z4867 u36 36) u100 100),Z486,Z486⟩,⟨(R u90 Z1432 90),Z5656,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2390,(R Z6390 u88 88),Z2390,Z2390⟩,⟨(R u127 Z3300 127),Z7080,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z692,(R (R Z5013 u36 36) u100 100),Z692,Z692⟩,⟨Z1765,(R (R Z5779 u36 36) u100 100),Z1765,Z1765⟩,⟨(R Z2672 u36 36),Z6587,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3601,Z7335,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,Z7609,(R u1 Z91 1)⟩,⟨(R Z969 u81 81),(R Z5209 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2105 u33 33),Z6038,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2958 113),Z6791,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z357,Z4736,(R Z7850 u122 122),Z357⟩,⟨(R u90 Z1262 90),Z5459,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6164,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R Z3224 u122 122),(R (R Z6958 u88 88) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z544 79),Z4909,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1499,Z5703,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6424,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3393,Z7103,Z3393,Z3393⟩⟩,⟨⟨Z719,Z5041,Z719,Z719⟩,⟨(R Z1897 u33 33),Z5825,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2739 113),Z6623,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,(R (R Z7410 u88 88) u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4108,Z7641,(R Z163 u36 36)⟩,⟨(R Z1048 u22 22),(R Z5247 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2134,Z6060,Z2134,Z2134⟩,⟨(R u127 Z3056 127),Z6816,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z392,(R Z4773 u84 84),Z392,Z392⟩,⟨Z1343,Z5496,Z1343,Z1343⟩,⟨Z2344,(R Z6291 u122 122),Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z7001,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z593,(R Z4934 u84 84),Z593,Z593⟩,⟨(R u90 Z1538 90),Z5735,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2530 113),Z6467,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,Z7124,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),(R Z5066 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z5851,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u63 Z2815 63),Z6668,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3729,(R Z7501 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4432 u36 36) u100 100),(R Z7687 u122 122),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u34 Z2154 34),Z6095,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6862 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4838,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z5601,Z1394,Z1394⟩,⟨Z2361,(R Z6354 u88 88),Z2361,Z2361⟩,⟨(R u63 Z3268 63),(R Z7036 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4988,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5763 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6507,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,(R Z7162 u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5128 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2016,Z5955,Z2016,Z2016⟩,⟨Z2872,(R Z6708 u122 122),Z2872,Z2872⟩,⟨Z3771,(R (R Z7521 u88 88) u122 122),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R (R Z7566 u88 88) u122 122),(R u65 Z28 65)⟩,⟨Z922,Z5172,Z922,Z922⟩,⟨Z2076,Z6015,Z2076,Z2076⟩,⟨(R Z2910 u88 88),Z6737,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4652,(R Z7807 u122 122),(R u15 Z320 15)⟩,⟨Z1192,(R Z5312 u84 84),Z1192,Z1192⟩,⟨(R u44 Z2245 44),Z6144,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3188,(R Z6900 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u90 Z495 90),Z4886,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1445 u84 84),Z5661,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2397,(R Z6396 u88 88),Z2397,Z2397⟩,⟨Z3320,(R Z7084 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z696,(R (R Z5017 u36 36) u100 100),Z696,Z696⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5783 u36 36) u100 100),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6598 u122 122),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3616,Z7341,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,Z7616,(R u65 Z116 65)⟩,⟨Z978,(R Z5215 u84 84),Z978,Z978⟩,⟨Z2112,Z6043,Z2112,Z2112⟩,⟨(R Z2987 u26 26),(R Z6795 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z369,Z4744,Z369,Z369⟩,⟨(R u90 Z1268 90),(R (R Z5465 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,(R Z6238 u88 88),Z2300,Z2300⟩,⟨(R Z3228 u122 122),Z6967,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4917,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R (R Z5709 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2494,Z6442,Z2494,Z2494⟩,⟨Z3399,Z7107,Z3399,Z3399⟩⟩,⟨⟨Z723,Z5047,Z723,Z723⟩,⟨Z1917,Z5831,Z1917,Z1917⟩,⟨Z2750,Z6631,Z2750,Z2750⟩,⟨Z3661,Z7465,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4176,Z7664,(R Z167 u36 36)⟩,⟨(R u86 Z1057 86),(R Z5255 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2139 44),Z6071,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3063 127),Z6822,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z401,(R Z4781 u84 84),Z401,Z401⟩,⟨Z1366,Z5502,Z1366,Z1366⟩,⟨Z2349,Z6302,Z2349,Z2349⟩,⟨(R u127 Z3255 127),Z7012,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z608,Z4955,Z608,Z608⟩,⟨Z1542,Z5740,Z1542,Z1542⟩,⟨(R u113 Z2535 113),Z6479,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z7144 u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z750 79),(R Z5072 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5858,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u127 Z2837 127),Z6691,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3737,(R Z7506 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4476 u36 36) u100 100),Z7710,(R u65 Z237 65)⟩,⟨Z1130,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1130,Z1130⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),(R Z6100 u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,⟨Z3124,Z6879,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4852,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z5607,Z1402,Z1402⟩,⟨(R u38 Z2365 38),(R Z6366 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3272 63),Z7061,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4992 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,(R (R Z5767 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2624 113),Z6520,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3559,(R Z7172 u122 122),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z767 15),Z5136,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2028,Z5966,Z2028,Z2028⟩,⟨Z2881,Z6713,Z2881,Z2881⟩,⟨Z3794,(R Z7539 u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3868,Z7584,(R u1 Z36 1)⟩,⟨Z960,Z5177,Z960,Z960⟩,⟨(R Z2080 u102 102),Z6022,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u49 Z2917 49),Z6746,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4680,(R Z7816 u122 122),(R u79 Z335 79)⟩,⟨Z1202,Z5443,Z1202,Z1202⟩,⟨(R u44 Z2252 44),Z6154,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3197,(R Z6946 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u90 Z504 90),Z4898,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1470,(R (R Z5668 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨Z3351,(R Z7091 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z706,Z5030,Z706,Z706⟩,⟨(R Z1812 u100 100),(R (R Z5787 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,Z6604,Z2700,Z2700⟩,⟨Z3620,Z7380,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,Z7628,(R u65 Z127 65)⟩,⟨Z988,(R Z5235 u84 84),Z988,Z988⟩,⟨Z2119,Z6050,Z2119,Z2119⟩,⟨(R Z2991 u26 26),(R Z6804 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z376,(R Z4751 u84 84),Z376,Z376⟩,⟨(R u90 Z1317 90),(R (R Z5469 u36 36) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2327,Z6248,Z2327,Z2327⟩,⟨(R u63 Z3235 63),Z6971,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4922 u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5713 u36 36) u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2503 u108 108),Z6450,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3418,Z7112,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),Z5054,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1922 u102 102),Z5839,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2775 u22 22),Z6644,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3684,(R Z7489 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7671,(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5261 u84 84),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u34 Z2145 34),Z6079,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3086,Z6831,Z3086,Z3086⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4803 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨(R u38 Z2353 38),Z6334,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3259 127),Z7018,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4963,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u86 Z1546 86),Z5747,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2543 49),Z6487,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3506,(R Z7151 u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z754 79),Z5098,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1998,Z5865,Z1998,Z1998⟩,⟨(R u127 Z2847 127),(R Z6698 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3759,(R (R Z7511 u88 88) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,Z4544,Z7728,Z247⟩,⟨Z1155,(R Z5294 u84 84),Z1155,Z1155⟩,⟨Z2189,(R Z6114 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z6883 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,Z4858,Z455,Z455⟩,⟨Z1412,(R (R Z5613 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2375,(R Z6373 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3292 127),Z7069,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5001,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1654 u88 88),(R (R Z5771 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2635 113),Z6528,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3578,(R Z7311 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z787 79),Z5145,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z2033 38),(R Z5974 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2885,Z6719,Z2885,Z2885⟩,⟨Z3810,(R (R Z7545 u88 88) u122 122),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R (R Z7551 u88 88) u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),(R (R Z5152 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z2044 38),Z5986,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2897,Z6727,Z2897,Z2897⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4572 u36 36) u100 100),Z7774,(R u86 Z276 86)⟩,⟨(R Z1180 u88 88),(R Z5301 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2235,Z6124,Z2235,Z2235⟩,⟨(R u127 Z3163 127),Z6890,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4864 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1423 90),Z5649,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2384,(R Z6386 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3297 127),Z7076,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z689,Z5009,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5776 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),Z6576,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3595,Z7321,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7599,Z88⟩,⟨(R (R Z965 u81 81) u84 84),Z5189,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2086,Z6030,Z2086,Z2086⟩,⟨(R u113 Z2953 113),Z6777,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4716,(R Z7832 u122 122),(R u79 Z346 79)⟩,⟨(R Z1257 u26 26),(R (R Z5454 u36 36) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6160,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3217,(R Z6955 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z531 15),(R Z4904 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,Z5691,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6414,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,Z7099,Z3359,Z3359⟩⟩,⟨⟨Z716,Z5038,Z716,Z716⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z6619,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,(R Z7407 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z4096,Z7635,Z141⟩,⟨(R Z1044 u22 22),(R Z5244 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2130,Z6056,Z2130,Z2130⟩,⟨(R u127 Z3049 127),Z6812,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z383,Z4762,Z383,Z383⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5491,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2339,Z6286,Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z6980,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z582,(R Z4930 u84 84),Z582,Z582⟩,⟨(R u86 Z1534 86),Z5730,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2515 49),Z6463,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,Z7119,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R Z5061 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5847,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6663,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3703,(R Z7498 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4356,Z7683,(R u1 Z213 1)⟩,⟨(R u86 Z1112 86),(R Z5267 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 (R u34 Z2151 34) 44),Z6091,(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨Z3115,(R Z6838 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z415 1),Z4812,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,Z5596,Z1390,Z1390⟩,⟨Z2358,(R Z6346 u122 122),Z2358,Z2358⟩,⟨Z3264,(R Z7026 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4981 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5752,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6502,Z2594,Z2594⟩,⟨Z3524,(R Z7157 u122 122),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z760 15),Z5123,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2007,Z5871,Z2007,Z2007⟩,⟨Z2859,Z6704,Z2859,Z2859⟩,⟨Z3764,(R Z7518 u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R (R Z7563 u88 88) u122 122),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5156 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2064,Z6000,Z2064,Z2064⟩,⟨(R Z2907 u88 88),Z6732,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z300,(R (R Z4588 u36 36) u100 100),Z7801,Z300⟩,⟨Z1189,(R Z5309 u84 84),Z1189,Z1189⟩,⟨(R Z2240 u108 108),Z6139,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,Z6897,Z3175,Z3175⟩⟩,⟨⟨(R u90 Z488 90),Z4877,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1433 90),Z5658,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2393,(R Z6391 u88 88),Z2393,Z2393⟩,⟨Z3317,(R Z7081 u122 122),Z3317,Z3317⟩⟩,⟨⟨Z693,(R (R Z5014 u36 36) u100 100),Z693,Z693⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z5780 u36 36) u100 100),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2673 u36 36),Z6590,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3613,Z7336,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3984 u84 84),Z7610,(R u1 Z92 1)⟩,⟨Z975,(R Z5210 u84 84),Z975,Z975⟩,⟨(R Z2107 u33 33),Z6039,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2961 u122 122),(R Z6792 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z363,Z4738,(R Z7852 u122 122),Z363⟩,⟨(R u90 Z1264 90),Z5460,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6166 u122 122),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R Z3225 u122 122),Z6960,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z545 79),Z4910,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1500,Z5704,Z1500,Z1500⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3394,Z7104,Z3394,Z3394⟩⟩,⟨⟨Z720,Z5043,Z720,Z720⟩,⟨Z1911,Z5826,Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6624,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,Z7412,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4116,(R Z7642 u122 122),(R Z164 u36 36)⟩,⟨(R u86 Z1051 86),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2135,Z6067,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z6817 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z394,(R (R (R Z4774 u36 36) u84 84) u100 100),Z394,Z394⟩,⟨Z1362,Z5497,Z1362,Z1362⟩,⟨Z2345,(R Z6292 u122 122),Z2345,Z2345⟩,⟨(R u127 Z3252 127),Z7007,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z599,(R Z4935 u84 84),Z599,Z599⟩,⟨(R u90 Z1539 90),Z5736,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2531 113),Z6470,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,Z7125,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),(R Z5069 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 (R u34 Z1936 34) 38),Z5852,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u63 Z2820 63),(R Z6671 u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3732,(R Z7503 u88 88),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4448,Z7705,(R u65 Z227 65)⟩,⟨(R u86 Z1122 86),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2155,Z6096,Z2155,Z2155⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6868 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4839 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z5604,Z1399,Z1399⟩,⟨(R u38 Z2362 38),(R Z6357 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3269 63),(R Z7054 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4989,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,(R (R Z5764 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2621 113),Z6510,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3546,(R Z7169 u122 122),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z764 15),Z5131,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2024,Z5958,Z2024,Z2024⟩,⟨Z2875,(R Z6710 u122 122),Z2875,Z2875⟩,⟨Z3773,(R Z7532 u88 88),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7577 u122 122),(R u65 Z30 65)⟩,⟨Z935,Z5173,Z935,Z935⟩,⟨(R (R Z2077 u100 100) u102 102),Z6018,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2911 u88 88),Z6741,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z328 79),Z4660,Z7812,(R u79 Z328 79)⟩,⟨Z1199,Z5432,Z1199,Z1199⟩,⟨(R u44 Z2246 44),Z6146,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3194,Z6920,Z3194,Z3194⟩⟩,⟨⟨(R u90 Z497 90),Z4888,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1447,Z5662,Z1447,Z1447⟩,⟨(R Z2398 u102 102),(R (R Z6398 u88 88) u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3324,(R Z7086 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z697,(R (R Z5018 u36 36) u100 100),Z697,Z697⟩,⟨(R Z1791 u33 33),(R (R Z5784 u36 36) u100 100),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z6599 u122 122),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3617,Z7350,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R Z7617 u122 122),(R u65 Z117 65)⟩,⟨Z979,(R Z5218 u84 84),Z979,Z979⟩,⟨Z2113,(R Z6046 u88 88),Z2113,Z2113⟩,⟨(R Z2988 u26 26),(R Z6798 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z372,Z4747,Z372,Z372⟩,⟨Z1277,(R (R Z5466 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2318,Z6242,Z2318,Z2318⟩,⟨(R Z3229 u122 122),Z6968,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4918,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,(R (R Z5710 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2495,Z6444,Z2495,Z2495⟩,⟨Z3412,Z7109,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z726 15),Z5049,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1918 u102 102),Z5833,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,Z6632,Z2753,Z2753⟩,⟨Z3672,Z7470,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z172,Z4184,Z7665,Z172⟩,⟨(R u86 Z1058 86),(R Z5256 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2140 44),Z6072,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3068,Z6825,Z3068,Z3068⟩⟩,⟨⟨(R Z402 u88 88),(R Z4782 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1367,Z5503,Z1367,Z1367⟩,⟨(R u38 Z2350 38),Z6306,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3256 127),Z7013,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z612,(R (R Z4956 u36 36) u100 100),Z612,Z612⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5741,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2537 113),Z6482,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,Z7146,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z751 79),Z5090,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z5860,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u127 Z2840 127),Z6692,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3739,(R Z7508 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4500,Z7714,(R u65 Z238 65)⟩,⟨Z1132,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1132,Z1132⟩,⟨(R (R Z2184 u98 98) u108 108),Z6106,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u63 Z3127 63),(R Z6880 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4853,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,(R (R Z5610 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u38 Z2366 38),(R Z6368 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3273 63),Z7066,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4995,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1630,(R (R Z5768 u36 36) u100 100),Z1630,Z1630⟩,⟨(R u113 Z2632 113),Z6522,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,(R Z7307 u88 88),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5138 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,Z5967,Z2029,Z2029⟩,⟨Z2882,Z6715,Z2882,Z2882⟩,⟨Z3797,(R Z7542 u88 88),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3873,Z7585,(R u1 Z37 1)⟩,⟨Z961,Z5181,Z961,Z961⟩,⟨(R Z2081 u100 100),Z6023,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2920 49),(R Z6747 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4684,(R Z7817 u122 122),(R u79 Z340 79)⟩,⟨(R Z1204 u22 22),(R (R Z5444 u36 36) u100 100),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2254 44),Z6155,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3200,(R Z6947 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z507 u66 66),Z4899,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1471,(R (R Z5669 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6405,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,(R Z7092 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z708,Z5031,Z708,Z708⟩,⟨(R Z1813 u100 100),(R (R Z5788 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2707 49),Z6607,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,Z7395,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R Z7629 u122 122),(R u65 Z128 65)⟩,⟨Z989,(R Z5236 u84 84),Z989,Z989⟩,⟨Z2121,Z6051,Z2121,Z2121⟩,⟨Z3018,(R (R Z6805 u88 88) u122 122),Z3018,Z3018⟩⟩,⟨⟨Z377,Z4756,Z377,Z377⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z5470 u36 36) u100 100),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2328,Z6250,Z2328,Z2328⟩,⟨(R u63 Z3238 63),Z6974,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z573,(R Z4924 u84 84),Z573,Z573⟩,⟨(R u86 Z1528 86),(R (R Z5714 u36 36) u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2504,Z6458,Z2504,Z2504⟩,⟨Z3420,Z7114,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z734 15),Z5055,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,Z5841,Z1923,Z1923⟩,⟨Z2781,Z6647,Z2781,Z2781⟩,⟨Z3686,(R Z7490 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z4244 u84 84),(R Z7672 u122 122),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5262 u84 84),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2146,Z6080,Z2146,Z2146⟩,⟨(R u44 Z3087 44),Z6832,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z406,Z4806,Z406,Z406⟩,⟨Z1376,Z5507,Z1376,Z1376⟩,⟨Z2354,Z6336,Z2354,Z2354⟩,⟨(R u127 Z3260 127),Z7019,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4964,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5748,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6490 u122 122),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3510,Z7152,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z755 79),Z5099,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2001,Z5867,Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R Z6699 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3760,(R Z7513 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),Z4548,(R Z7729 u122 122),(R u38 Z256 38)⟩,⟨Z1167,(R Z5295 u84 84),Z1167,Z1167⟩,⟨(R u44 Z2191 44),Z6118,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3152 127),Z6886,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R (R Z4860 u36 36) u100 100),Z459,Z459⟩,⟨Z1413,(R (R Z5614 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2377,(R Z6374 u88 88),Z2377,Z2377⟩,⟨(R u127 Z3293 127),Z7071,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z669,(R (R Z5002 u36 36) u100 100),Z669,Z669⟩,⟨Z1655,(R (R Z5772 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u113 Z2636 113),(R Z6530 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3581,(R Z7313 u88 88),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z788 79),Z5146,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z2034 38),Z5978,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2886,Z6720,Z2886,Z2886⟩,⟨Z3813,(R Z7546 u88 88),Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33182 ok33182)
