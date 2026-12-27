import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s21063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482479200) (lf 57349) (lf 57349)) (node (lf 62125695688745) (lf 1080963973643681844) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995625029) (lf 1044940129527726140) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 8707800052675719594040) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 864776894657298456) (lf 13892706443) (lf 13892706443)) (node (lf 35737953542185) (lf 9298239982621621616704) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439179) (lf 8560090967907697573900) (lf 121510733439179) (lf 121510733439179)) (lf 1007735)) (node (node (lf 12550627467) (lf 963886874261880856) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288176160) (lf 1004417075508805644) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1941733) (lf 8117450179329202356244) (lf 1941733) (lf 1941733)) (lf 3162407)) (node (node (lf 1368103) (lf 9298239962830412316700) (lf 1368103) (lf 1368103)) (node (lf 14832771213) (lf 1044957720505810986) (lf 14832771213) (lf 14832771213)) (node (lf 7449731119) (lf 990895278289027120) (lf 7449731119) (lf 7449731119)) (lf 3539297))) (node (node (node (lf 4765048839) (lf 702640710196887568) (lf 4765048839) (lf 4765048839)) (node (lf 102816619585683) (lf 1080980466318344244) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785989) (lf 1062957277017636932) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950943288) (lf 7674737350748855124028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570207763) (lf 819750793317302296) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 8043744303011894837332) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725987057749) (lf 7674728317161321299980) (lf 68725987057749) (lf 68725987057749)) (lf 1958079)) (node (node (lf 121506572230805) (lf 1117024657037197336) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940565910645915652) (lf 1004406080929234964) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 7231952430489609371686) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 31339370061863) (lf 9150539916047970631720) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967755) (lf 120959097602096) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991998988336) (lf 1062970465587003440) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3342701))) (node (node (node (lf 5033517067) (lf 864770297587728400) (lf 5033517067) (lf 5033517067)) (node (lf 64325524332597) (lf 8043744286519220420662) (lf 64325524332597) (lf 64325524332597)) (node (lf 5839151175) (lf 1062972121162809418) (lf 5839151175) (lf 5839151175)) (node (lf 16980598971) (lf 8560181070686570725444) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004497941) (lf 119852807651352) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227823600260169882) (lf 1117010363385905238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 846758097833033748) (lf 1827031) (lf 1827031)) (lf 17249018097)) (node (node (lf 1319063) (lf 1134992876326256668) (lf 1319063) (lf 1319063)) (node (lf 663623) (lf 860285396503117862) (lf 663623) (lf 663623)) (node (lf 7315742795) (lf 7231952432688632627242) (lf 7315742795) (lf 7315742795)) (lf 3408193)) (node (node (lf 10994736881380117200906) (lf 837765194645454894) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6510223377) (lf 990896933328093234) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 9002920932959310135346) (lf 16577880275) (lf 16577880275)) (lf 3391869))) (node (node (node (lf 10537246859) (lf 954842292282884112) (lf 10537246859) (lf 10537246859)) (node (lf 135801968418983) (lf 9150512907644345892928) (lf 135801968418983) (lf 135801968418983)) (node (lf 991319) (lf 1062977068226936936) (lf 991319) (lf 991319)) (node (lf 139105067245805) (lf 8707854109065387671632) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 102261024309272) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 1004384090159480844) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 7748461254658811691028) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 4362346525) (lf 927827291588378652) (lf 4362346525) (lf 4362346525)) (node (lf 15772246155) (lf 1062972118746890278) (lf 15772246155) (lf 15772246155)) (node (lf 1639378441399517284) (lf 1044932977064558640) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342667)) (node (node (lf 129754989936780) (lf 9150548926545760272430) (lf 129754989936780) (lf 129754989936780)) (node (lf 120410953392339) (lf 1004423675531460664) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187076642734132) (lf 7674728341350577111096) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 117660831105048)))) (node (node (node (node (lf 90119) (lf 702640708586242064) (lf 90119) (lf 90119)) (node (lf 62126769446953) (lf 102261024309300) (lf 62126769446953) (lf 62126769446953)) (node (lf 46734814781461) (lf 1098983325056270396) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 8707809059874974351416) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 981870486713761816) (lf 1187857) (lf 1187857)) (node (lf 66524279119913) (lf 954876377143345230) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675210) (lf 7305739392490930634764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105591)) (node (node (lf 33537051025421) (lf 1117009263874179096) (lf 33537051025421) (lf 33537051025421)) (node (lf 9445602264933595545760) (lf 1044957718492545036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 8117513229723985657876) (lf 1892455) (lf 1892455)) (lf 3195179)) (node (node (lf 88859811084653856798556166) (lf 7895990182247599030312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906414733) (lf 1099000916034355242) (lf 15906414733) (lf 15906414733)) (node (lf 16175194287) (lf 891820483057057840) (lf 16175194287) (lf 16175194287)) (lf 3309923))) (node (node (node (lf 1630343) (lf 8043483056850111528976) (lf 1630343) (lf 1630343)) (node (lf 102266796662930) (lf 131948912312372) (lf 102266796662930) (lf 102266796662930)) (node (lf 117112149942421) (lf 1004413780866187334) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284712) (lf 8117477222917199183932) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 963865983540641816) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 981901273442500692) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492372788973043740) (lf 8560226075896518934540) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8658067569)) (node (node (lf 121508719730837) (lf 783712100559470620) (lf 121508719730837) (lf 121508719730837)) (node (lf 5839118407) (lf 1004413777510744084) (lf 5839118407) (lf 5839118407)) (node (lf 136905372803303) (lf 9002839861568947552294) (lf 136905372803303) (lf 136905372803303)) (lf 3359031)) (node (node (lf 12416524455) (lf 837765192095268910) (lf 12416524455) (lf 12416524455)) (node (lf 8191291231262545068174) (lf 129755190755376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1085498367919587536) (lf 6936804531906789441586) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3482023))) (node (node (node (lf 13624369291) (lf 1134986279256490000) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966136882) (lf 1135007169977778230) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804116066455) (lf 1044949475577888848) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 8560226106682844512324) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801187861) (lf 138546787024920) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311931) (lf 1080983764853325914) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 1044916484390125588) (lf 876645) (lf 876645)) (lf 3195139)) (node (node (lf 1269911) (lf 8043618171436002656284) (lf 1269911) (lf 1269911)) (node (lf 7047094341) (lf 860290894061338662) (lf 7047094341) (lf 7047094341)) (node (lf 109412288176133265261412394) (lf 9002839863767970807850) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3547567)) (node (node (lf 12550758539) (lf 7896071250339426730030) (lf 12550758539) (lf 12550758539)) (node (lf 14027448465) (lf 1062972119552196658) (lf 14027448465) (lf 14027448465)) (node (lf 16309182643) (lf 8707908135768241799218) (lf 16309182643) (lf 16309182643)) (lf 3359103))) (node (node (node (lf 1187981) (lf 981863890047156240) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 8855392024062220468288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967253) (lf 1099008064269221996) (lf 8120967253) (lf 8120967253)) (node (lf 141304224719037) (lf 8707908153360427843666) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429905047) (lf 963875879145439256) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1004396184787566604) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 9002839851673342902292) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 6509830169) (lf 954848889352650780) (lf 6509830169) (lf 6509830169)) (node (lf 15906513099) (lf 122606955397162) (lf 15906513099) (lf 15906513099)) (node (lf 1941739) (lf 891813885987192880) (lf 1941739) (lf 1941739)) (lf 3162451)) (node (node (lf 61026184060967) (lf 1080959575597514798) (lf 61026184060967) (lf 61026184060967)) (node (lf 133605092909203) (lf 1062972119954849848) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 9002893914660080746552) (lf 139104933028069) (lf 139104933028069)) (lf 138546787147800)))) (node (node (node (node (lf 1204359) (lf 864770297587499024) (lf 1204359) (lf 1204359)) (node (lf 11216124835161333678120) (lf 105559559241780) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241820693) (lf 909834889686761540) (lf 6241820693) (lf 6241820693)) (node (lf 16577781943) (lf 8707908139066776682552) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 1134992876326060056) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023577) (lf 8855401038958056620110) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 8117396131735627300876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056439)) (node (node (lf 51131384569877) (lf 1117010363385823256) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 1099000914021089292) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 801731996492890150) (lf 16040927463) (lf 16040927463)) (lf 3359023)) (node (node (lf 127005338443943) (lf 7822239234749645635624) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062970472298791052) (lf 105015977410608) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040911023) (lf 1098986069003108400) (lf 16040911023) (lf 16040911023)) (lf 3228009))) (node (node (node (lf 11342585991) (lf 9297861653864642740240) (lf 11342585991) (lf 11342585991)) (node (lf 1089973376620322962) (lf 7822284278442500816950) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134705007206549) (lf 1044957722384859206) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315186360) (lf 8560226102284798001212) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013723795) (lf 1116988373152940056) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 1117009263874277460) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832803997) (lf 747678905225494548) (lf 14832803997) (lf 14832803997)) (lf 8658034785)) (node (node (lf 8117414157133615939724) (lf 819740897712701468) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023044231) (lf 1044940126843371540) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899561) (lf 7674728331454972461094) (lf 136904835899561) (lf 136904835899561)) (lf 3359035)) (node (node (lf 1515689) (lf 1080959575597154350) (lf 1515689) (lf 1515689)) (node (lf 1712209) (lf 860288695843356722) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 9002839868166017318962) (lf 1990771) (lf 1990771)) (lf 3277173))) (node (node (node (lf 9887580933094851559428) (lf 9297996761853464100880) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 9298023806540972556346) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 1004423677276291154) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366109) (lf 9002956971651933814852) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10470203538) (lf 100062001020952) (lf 10470203538) (lf 10470203538)) (node (lf 35738221977629) (lf 9298276025712291807322) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 7674647256766074994708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 1237135) (lf 9297996768450533867548) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 1004411579695415334) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 8707746001783609655338) (lf 16846250155) (lf 16846250155)) (lf 3260741)) (node (node (lf 1548459) (lf 9298023799943902789678) (lf 1548459) (lf 1548459)) (node (lf 63228026200147) (lf 860290895269298232) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867093) (lf 7305757431078695960632) (lf 68727597867093) (lf 68727597867093)) (lf 3506559))) (node (node (node (lf 5301723147) (lf 1116971880478933008) (lf 5301723147) (lf 5301723147)) (node (lf 31339772813337) (lf 9150548936441364922432) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120868889) (lf 8560036924712169029644) (lf 8120868889) (lf 8120868889)) (lf 139104127525053)) (node (node (lf 3959660571) (lf 1116998268757737496) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 860288693293219852) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 7674692292762348781588) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 10805813393) (lf 963856088607408156) (lf 10805813393) (lf 10805813393)) (node (lf 13624713357) (lf 1004406082405629994) (lf 13624713357) (lf 13624713357)) (node (lf 1974509) (lf 990893079265738800) (lf 1974509) (lf 1974509)) (lf 3277149)) (node (node (lf 131403384971431) (lf 9298239972726016966702) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 1004410481660166204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 7748542339243313807416) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 963886881576763476)))) (node (node (node (node (lf 1409392645) (lf 79171279847440) (lf 1409392645) (lf 1409392645)) (node (lf 32439284441139) (lf 113256140750900) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 1004418178778546244) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 7674728343549600366652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14027071633) (lf 963862685005709336) (lf 14027071633) (lf 14027071633)) (node (lf 136901614297257) (lf 1117005965339394126) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555816989) (lf 7674692288364302270476) (lf 53332555816989) (lf 53332555816989)) (lf 2023663)) (node (node (lf 85837127663781805736280076) (lf 1135026961187029016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 122605479002132) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 936839987327270950) (lf 16577781959) (lf 16577781959)) (lf 3211569)) (node (node (lf 1035923583082487942) (lf 7896161319033439420456) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535523139655) (lf 122609103093808) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 1044949469739221040) (lf 62129722695761) (lf 62129722695761)) (lf 3195245))) (node (node (node (lf 1376400) (lf 783705506442493968) (lf 1376400) (lf 1376400)) (node (lf 33538661834773) (lf 927841585239539766) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364884) (lf 1004418179181199434) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8255135803) (lf 8707854098070271393852) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 105557411659800) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 8855419057754612645974) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 6936741465019331723284) (lf 794719) (lf 794719)) (lf 8657838145)) (node (node (lf 221207) (lf 963856087936040988) (lf 221207) (lf 221207)) (node (lf 1035945575395639430) (lf 1098983322371915796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 828755793683021866) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3506491)) (node (node (lf 1400875) (lf 8855256906177794457646) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 1004411580500721714) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 7674728338052042227762) (lf 16577896691) (lf 16577896691)) (lf 3449251))) (node (node (node (lf 1206980094371930116) (lf 9298023783451228373008) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 93696104730989123407855654) (lf 9298239979323086733370) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167513) (lf 1044957723861254236) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792889672658419772) (lf 8560226107782356140102) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 864793387331960856) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 9298276037806919712880) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 6936804515414115024916) (lf 1876163) (lf 1876163)) (lf 3244301)) (node (node (lf 1826959) (lf 8855301932278463594524) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 1004423674323501094) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930667) (lf 828760191729549360) (lf 68727060930667) (lf 68727060930667)) (lf 3195211)) (node (node (lf 15906201741) (lf 954858784957300782) (lf 15906201741) (lf 15906201741)) (node (lf 63228026183699) (lf 1004411580903374904) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434676557187077582389300) (lf 8560136028093227171896) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 107215269134360))) (node (node (node (lf 9731956871) (lf 9298275985030361579536) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 1080969471202164800) (lf 66524816023607) (lf 66524816023607)) (node (lf 991257) (lf 891789696731316236) (lf 991257) (lf 991257)) (lf 9445872513899808129212)) (node (node (lf 10537361547) (lf 113256140750872) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 882810539720867852) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 8707709960891962720276) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 352291) (lf 9298140883638609985564) (lf 352291) (lf 352291)) (node (lf 14832771269) (lf 945860936517435434) (lf 14832771269) (lf 14832771269)) (node (lf 7584211023) (lf 891816085010481200) (lf 7584211023) (lf 7584211023)) (lf 3440993)) (node (node (lf 1071961176664227982) (lf 954863182198259764) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 945860937725395004) (lf 6241820755) (lf 6241820755)) (node (lf 1135041812513980628) (lf 9002920936257845018680) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 117660831187030))))) (node (node (node (node (node (lf 90117) (lf 136352529055840) (lf 90117) (lf 90117)) (node (lf 35737416622097) (lf 1116992771199516724) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327672045651) (lf 1044957721713770556) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 9002947957855609290808) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 927827290380009496) (lf 11745222791) (lf 11745222791)) (node (lf 35737953542169) (lf 9298276011418640646208) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139091) (lf 9002812825677532119052) (lf 138003542139091) (lf 138003542139091)) (lf 974959)) (node (node (lf 14698111115) (lf 981901273039798296) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268019740704) (lf 1004418175020449804) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 9002893894868871446548) (lf 16443547845) (lf 16443547845)) (lf 3211559)) (node (node (lf 30239724216359) (lf 9298275991627431346204) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906513037) (lf 1062954526829281322) (lf 15906513037) (lf 15906513037)) (node (lf 16175194347) (lf 1044938474622779440) (lf 16175194347) (lf 16175194347)) (lf 3162467))) (node (node (node (lf 1171591) (lf 6862891436130552741904) (lf 1171591) (lf 1171591)) (node (lf 133603213631667) (lf 117654187327540) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206611) (lf 1062972120760156228) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775456441) (lf 8117459208518689669180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570224147) (lf 864786790262095896) (lf 5570224147) (lf 5570224147)) (node (lf 136351858475176) (lf 963886874932985940) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555767837) (lf 7748515293456293724172) (lf 53332555767837) (lf 53332555767837)) (lf 9445859000902036996286)) (node (node (lf 103914654638229) (lf 1135039055815114776) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369674949) (lf 882810540257738772) (lf 15369674949) (lf 15369674949)) (node (lf 8121098345) (lf 7453313359374526644262) (lf 8121098345) (lf 8121098345)) (lf 3309875)) (node (node (lf 57727649128487) (lf 963862685677174824) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967751) (lf 122610311200816) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991730552880) (lf 1098999263142838320) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3285391))) (node (node (node (lf 11476770955) (lf 927820693310439440) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 9298140897932261146678) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667603) (lf 1099000918181838922) (lf 7986667603) (lf 7986667603)) (node (lf 16846315739) (lf 7674755369545411149892) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 6442876952) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548349) (lf 1135024762163822678) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 882786895388868628) (lf 1827023) (lf 1827023)) (lf 17249018049)) (node (node (lf 1319055) (lf 7084369465202851627036) (lf 1319055) (lf 1319055)) (node (lf 7047094343) (lf 1004400584578973734) (lf 7047094343) (lf 7047094343)) (node (lf 7315742763) (lf 7453313361573549899818) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 12550791339) (lf 8855274920576303972398) (lf 12550791339) (lf 12550791339)) (node (lf 7583965201) (lf 1004423675128807474) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 9002947954557074407474) (lf 16577880243) (lf 16577880243)) (lf 3416479))) (node (node (node (lf 1155211) (lf 8855391997673941401616) (lf 1155211) (lf 1155211)) (node (lf 7010591510958326464662) (lf 7896161332227578953792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712729) (lf 1062977070374420584) (lf 712729) (lf 712729)) (node (lf 139105067245789) (lf 8707908152260916215888) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 1116994970222805016) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 860278797688422412) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 8117396136133673811988) (lf 1925315) (lf 1925315)) (lf 3522833)) (node (node (lf 6509830173) (lf 8855364982673246896156) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 1098983323579875366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868452) (lf 1098976173398310960) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359055)) (node (node (lf 1433647) (lf 981880382721572910) (lf 1433647) (lf 1433647)) (node (lf 133605092925651) (lf 1044940129259290680) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 8117450199120411656248) (lf 139104933028083) (lf 139104933028083)) (lf 13087014936)))) (node (node (node (node (lf 155659) (lf 783705503086870544) (lf 155659) (lf 155659)) (node (lf 62125695639569) (lf 1080966172666970164) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135158293) (lf 1099000917242314812) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 8560280143281303289912) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175854093) (lf 85768349646872) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524279119897) (lf 9150539936938691559502) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191345281055680184474) (lf 7453313345080875483148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105583)) (node (node (lf 33537319477261) (lf 1135023662652096536) (lf 33537319477261) (lf 33537319477261)) (node (lf 1153027620231151776) (lf 1062954524816015372) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274567) (lf 9002956945263654748180) (lf 7047274567) (lf 7047274567)) (lf 3244331)) (node (node (lf 88859811120682653817520134) (lf 783718700582027304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611341) (lf 105015306240048) (lf 15906611341) (lf 15906611341)) (node (lf 16040943823) (lf 936856480001851440) (lf 16040943823) (lf 16040943823)) (lf 3342691))) (node (node (node (lf 13355835527) (lf 702640713149677584) (lf 13355835527) (lf 13355835527)) (node (lf 133053390700723) (lf 136347495694388) (lf 133053390700723) (lf 133053390700723)) (node (lf 134704470319253) (lf 1004417079401119814) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445854497302812360888) (lf 8560199080687033729084) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403094675) (lf 981880382318559256) (lf 10403094675) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 9150566961834990714964) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853205) (lf 8707800028486463782924) (lf 14832853205) (lf 14832853205)) (lf 8658067553)) (node (node (lf 6936696433977169445004) (lf 7084333436405832597532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 1004417076045676564) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835915945) (lf 7674692302657953431590) (lf 136904835915945) (lf 136904835915945)) (lf 3424567)) (node (node (lf 1384615) (lf 864786790262145070) (lf 1384615) (lf 1384615)) (node (lf 8781650092566125297806) (lf 129757338239024) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731837136) (lf 7231952437086679138354) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3506545))) (node (node (node (lf 13624500363) (lf 7084369458605781860368) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 9150666024534118629430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 1044957723055947856) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 8707800059272789360708) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840614172431630340) (lf 864791188308672536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064504349) (lf 1117012562409160794) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 1098959680723877908) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 1269903) (lf 837755299040804892) (lf 1269903) (lf 1269903)) (node (lf 860229) (lf 1004406082137194534) (lf 860229) (lf 860229)) (node (lf 15906726059) (lf 7674692304856976687146) (lf 15906726059) (lf 15906726059)) (lf 3178821)) (node (node (lf 15772115115) (lf 864786792409727022) (lf 15772115115) (lf 15772115115)) (node (lf 16174948497) (lf 1098976173398417458) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056519836713138) (lf 9003056040948131495986) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707))) (node (node (node (lf 1286285) (lf 8855419019271705673744) (lf 1286285) (lf 1286285)) (node (lf 9076653868811560468630) (lf 9150539929242110165056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256153) (lf 1099008066416705644) (lf 6510256153) (lf 6510256153)) (node (lf 139104664527069) (lf 9003074078436385194076) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 963870385950048390) (lf 981890277923356696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 105012756086796) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 7231970434992514236436) (lf 7315726437) (lf 7315726437)) (lf 3293461)) (node (node (lf 4362346513) (lf 8855392004271011168284) (lf 4362346513) (lf 4362346513)) (node (lf 14027415693) (lf 1004400584847409194) (lf 14027415693) (lf 14027415693)) (node (lf 16175177957) (lf 909828284765110320) (lf 16175177957) (lf 16175177957)) (lf 3277139)) (node (node (lf 91277957943850287122169870) (lf 1116988373153349678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361344659) (lf 1098983324787834936) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028053) (lf 7453376419664914595896) (lf 139104933028053) (lf 139104933028053)) (lf 107214061436974)))) (node (node (node (node (lf 1204363) (lf 927820693310210064) (lf 1204363) (lf 1204363)) (node (lf 11216124826914795094032) (lf 1080969471201902644) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7852433477) (lf 1004413780731969604) (lf 7852433477) (lf 7852433477)) (node (lf 16577650871) (lf 9003056044246666379320) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940559) (lf 92362466721816) (lf 14026940559) (lf 14026940559)) (node (lf 66524279021593) (lf 9150548944137946316878) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 8560117989505461846028) (lf 1810525) (lf 1810525)) (lf 2056431)) (node (node (lf 51131384569869) (lf 1135024762163740696) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 860278798225293332) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 846767993437683750) (lf 15638257863) (lf 15638257863)) (lf 3457327)) (node (node (lf 100616656707719) (lf 9150404808059149271080) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062970471896088716) (lf 122608163455024) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040714415) (lf 1044943972181000240) (lf 16040714415) (lf 16040714415)) (lf 3342697))) (node (node (node (lf 11275468934) (lf 783705503489703952) (lf 11275468934) (lf 11275468934)) (node (lf 33538930286643) (lf 864791190456238134) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 1062972120894373958) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410180968632) (lf 8707800054874742849596) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161207443) (lf 1135002771930857496) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 1135023662652194900) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 6789149498030877360148) (lf 16980353181) (lf 16980353181)) (lf 8658034753)) (node (node (lf 8117414155484147122316) (lf 837755296490618908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575865442498) (lf 1044957719029415956) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803241) (lf 8560172046994641551398) (lf 136905372803241) (lf 136905372803241)) (lf 3391803)) (node (node (lf 15637881001) (lf 1135002771930906670) (lf 15637881001) (lf 15637881001)) (node (lf 6510223439) (lf 860290894866645042) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 7674692309255023198258) (lf 7852679251) (lf 7852679251)) (lf 3309941))) (node (node (node (lf 1206973497100812292) (lf 7896071233846752313360) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339772698647) (lf 954865382027067450) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1044957723190165586) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 8707908145663846449220) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14228299922) (lf 1080963973643681816) (lf 14228299922) (lf 14228299922)) (node (lf 68723839311925) (lf 1117024657037197408) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 8560090972305744085012) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 1564823) (lf 7822284264148849655836) (lf 1564823) (lf 1564823)) (node (lf 12175328519692063694914) (lf 909832139229970470) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 8560226092389193351210) (lf 15772246187) (lf 15772246187)) (lf 3342661)) (node (node (lf 1400973) (lf 927837187193028654) (lf 1400973) (lf 1400973)) (node (lf 50033483997203) (lf 1004406083345154104) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867061) (lf 7453331383668640809016) (lf 68727597867061) (lf 68727597867061)) (lf 3539327))) (node (node (node (lf 5301723143) (lf 1134986279256850448) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136309) (lf 981890278326222912) (lf 66524279136309) (lf 66524279136309)) (node (lf 991329) (lf 8560054939110678544396) (lf 991329) (lf 991329)) (lf 9445872513900345131228)) (node (node (lf 6107144219) (lf 1135012667535654936) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 1004403881369075724) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 7748479269057321205780) (lf 7315693637) (lf 7315693637)) (lf 3440925)) (node (node (lf 12953329821) (lf 981870487116922908) (lf 12953329821) (lf 12953329821)) (node (lf 15906611403) (lf 882810541734133802) (lf 15906611403) (lf 15906611403)) (node (lf 16980484325) (lf 1044936275599491120) (lf 16980484325) (lf 16980484325)) (lf 3318163)) (node (node (lf 855780147877691534) (lf 9298276001523035996206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 1004411581171810364) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 8117477220718175928376) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 116554675683363)))) (node (node (node (node (lf 4630618117) (lf 1080943082922508304) (lf 4630618117) (lf 4630618117)) (node (lf 92487031319406406334308386) (lf 1080977167783411764) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51132995510293) (lf 1004423676336767044) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131065) (lf 8117450201319434911804) (lf 8121131065) (lf 8121131065))) (node (node (lf 936836693155233932) (lf 92365419511832) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 136902151184553) (lf 1135020364117311566) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605909) (lf 8117414146134136815628) (lf 68725718605909) (lf 68725718605909)) (lf 2023647)) (node (node (lf 85837127663780156267462668) (lf 131948912312344) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 860285395295158292) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1098969576328527910) (lf 16577781927) (lf 16577781927)) (lf 3244337)) (node (node (lf 1035927981128999046) (lf 8043735271623384268840) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929465358) (lf 122609505796144) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695729) (lf 1062963868517138480) (lf 62129722695729) (lf 62129722695729)) (lf 3244397))) (node (node (node (lf 1138699) (lf 9150368766067990708240) (lf 1138699) (lf 1138699)) (node (lf 64325524299827) (lf 8855364996966898057270) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098995421161226388) (lf 1004423676739420234) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599027) (lf 8707908141265799938108) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 113254932578328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 9150566962934502342742) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 9002776801278559600660) (lf 778327) (lf 778327)) (lf 17249050873)) (node (node (lf 188431) (lf 981870486713958428) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 1099000914557960212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465768) (lf 936842186350526506) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3522875)) (node (node (lf 10994520702000933650442) (lf 9150404811357684154414) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750412305) (lf 1004413779524010034) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 8707746006181656166450) (lf 16846332147) (lf 16846332147)) (lf 3187075))) (node (node (node (lf 86321394720907) (lf 927820694518611984) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855638) (lf 9298276008120105762874) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794711) (lf 1062972122370768988) (lf 794711) (lf 794711)) (node (lf 114852675792889672658288700) (lf 9003056051943247773766) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 954865381221548056) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 122607492390962) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 7231952420594004721684) (lf 1925351) (lf 1925351)) (lf 3260685)) (node (node (lf 8191210140627507527822) (lf 9150449837458353291292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772278987) (lf 1044940128051331110) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314408036) (lf 846774590507466800) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244363)) (node (node (lf 1548429) (lf 8855392014166615818286) (lf 1548429) (lf 1548429)) (node (lf 102157552558725185994768402) (lf 1004413779926663224) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582258228) (lf 8707709980683172020280) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 116553869975576))) (node (node (node (lf 11745239183) (lf 783712100156669976) (lf 11745239183) (lf 11745239183)) (node (lf 31339772715033) (lf 1116998268757999680) (lf 31339772715033) (lf 31339772715033)) (node (lf 1794139) (lf 936825693676109836) (lf 1794139) (lf 1794139)) (lf 9335178535360133824700)) (node (node (lf 12550643867) (lf 1080977167783411736) (lf 12550643867) (lf 12550643867)) (node (lf 35738222010417) (lf 1004410478438940684) (lf 35738222010417) (lf 35738222010417)) (node (lf 1908965) (lf 9002857866071852417044) (lf 1908965) (lf 1908965)) (lf 3440927)) (node (node (lf 417827) (lf 1080949679992864796) (lf 417827) (lf 417827)) (node (lf 15906513093) (lf 1004418177033715754) (lf 15906513093) (lf 15906513093)) (node (lf 7584210991) (lf 909830483788398640) (lf 7584210991) (lf 7584210991)) (lf 3473761)) (node (node (lf 8781505959233624260750) (lf 963870381587218484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 1004418178241675324) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982748884) (lf 7748569360841078079544) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 1080981565829988387))))) (node (node (node (node (node (lf 286725) (lf 1117024657037197347) (lf 286725) (lf 286725)) (node (lf 62126769446959) (lf 1135007169977434164) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995624981) (lf 1062954528037240892) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 8117513249515194957880) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 954848888546885656) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023605) (lf 7896161339924160348238) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439131) (lf 6936804511016068513804) (lf 121510733439131) (lf 121510733439131)) (lf 115457138689183988937637950)) (node (node (lf 14698373275) (lf 116554675683352) (lf 14698373275) (lf 14698373275)) (node (lf 869299194305118368) (lf 1004423672578670604) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2007269) (lf 9002902902068126203924) (lf 2007269) (lf 2007269)) (lf 3227943)) (node (node (lf 56628540203047) (lf 6862972514117985091624) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906611397) (lf 1062972119015325738) (lf 15906611397) (lf 15906611397)) (node (lf 16175194343) (lf 1062952873400696880) (lf 16175194343) (lf 16175194343)) (lf 3228003))) (node (node (node (lf 1237127) (lf 7084252365015470014480) (lf 1237127) (lf 1237127)) (node (lf 133602945163411) (lf 1080981565829988404) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330785941) (lf 1098986074036666436) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641238713) (lf 8560181066288524214332) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570256915) (lf 927837185984806936) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261800) (lf 8855401042256591503444) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725987057693) (lf 8560172032700990390284) (lf 68725987057693) (lf 68725987057693)) (lf 2105473)) (node (node (lf 103914386137229) (lf 1135043453861691416) (lf 103914386137229) (lf 103914386137229)) (node (lf 125358554259650) (lf 1004410478975811604) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642281) (lf 7674674288259443916838) (lf 66528037642281) (lf 66528037642281)) (lf 3375413)) (node (node (lf 57728185999399) (lf 9150666016837537234984) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717255) (lf 127556167467056) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818464107210014928) (lf 1099005860212703280) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3375473))) (node (node (node (lf 11476787339) (lf 79171280076816) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299797) (lf 1080963973644025910) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839151127) (lf 1004418179583852624) (lf 5839151127) (lf 5839151127)) (node (lf 16846315707) (lf 7748569367438147846212) (lf 16846315707) (lf 16846315707))) (node (node (lf 46732801155093) (lf 131948911951896) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738222026805) (lf 9150666042126304673878) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321745) (lf 891794094777827348) (lf 6510321745) (lf 6510321745)) (lf 17248952513)) (node (node (lf 1564833) (lf 9297978754052024352796) (lf 1564833) (lf 1564833)) (node (lf 860231) (lf 860288695038050342) (lf 860231) (lf 860231)) (node (lf 8255266891) (lf 7674674290458467172394) (lf 8255266891) (lf 8255266891)) (lf 3506497)) (node (node (lf 11745452171) (lf 9297996778346138517550) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192721) (lf 1044940128856637490) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315731) (lf 9002956961756329164850) (lf 16846315731) (lf 16846315731)) (lf 3506557))) (node (node (node (lf 10537279629) (lf 963849491537641488) (lf 10537279629) (lf 10537279629)) (node (lf 9076653869361651925158) (lf 8043735284817523802176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885273) (lf 1099005865245966440) (lf 8120885273) (lf 8120885273)) (node (lf 139105067245757) (lf 9003056057440805912656) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 1135009369000722456) (lf 12282159239) (lf 12282159239)) (node (lf 16980091037) (lf 1004393985764278284) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 8560117993903508357140) (lf 1990851) (lf 1990851)) (lf 3178773)) (node (node (lf 2214797329) (lf 7896161312436369653788) (lf 2214797329) (lf 2214797329)) (node (lf 14027415749) (lf 1099000915765919782) (lf 14027415749) (lf 14027415749)) (node (lf 16980484331) (lf 846777889042399280) (lf 16980484331) (lf 16980484331)) (lf 3457359)) (node (node (lf 26941189349415) (lf 8855419035764380090414) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211795902611) (lf 1044957721445335096) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 8560172056890246201400) (lf 136905641320661) (lf 136905641320661)) (lf 136352529055768)))) (node (node (node (node (lf 77978150488493595035746308) (lf 79168327057424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446929) (lf 1135009369000722484) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820741) (lf 891820491177246788) (lf 6241820741) (lf 6241820741)) (node (lf 16577880247) (lf 8707854095871248138296) (lf 16577880247) (lf 16577880247))) (node (node (lf 44533509398541) (lf 1080949679992307736) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953443865) (lf 8043744299713359953998) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 7674674273965792755724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105567)) (node (node (lf 33537050976269) (lf 117654187327512) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 1062972117002059788) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 9003056024455457079316) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 100617059377319) (lf 9150368779262130241576) (lf 100617059377319) (lf 100617059377319)) (node (lf 990906280788394124) (lf 122607492284464) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943791) (lf 945863679390810160) (lf 16040943791) (lf 16040943791)) (lf 3178857))) (node (node (node (lf 13355901063) (lf 8855139796094808195088) (lf 13355901063) (lf 13355901063)) (node (lf 133053122240658) (lf 138546787385396) (lf 133053122240658) (lf 133053122240658)) (node (lf 134705007206597) (lf 1004418178912763974) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 7748569363040101335100) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 95663954444312) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 9298140914424935563348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 8560280119092047478796) (lf 14832853149) (lf 14832853149)) (lf 8658067521)) (node (node (lf 8117288054694580748428) (lf 783712103512260636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768159698950) (lf 1004418175557320724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 8117414160427787976742) (lf 136905372803301) (lf 136905372803301)) (lf 3506487)) (node (node (lf 15637749927) (lf 954858784151732270) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125265038) (lf 134153237332016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731804368) (lf 8560118010396182773810) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3539313))) (node (node (node (lf 7453250302387237781643) (lf 8855256889685120040976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716799950966136852) (lf 864793389479493690) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 999917328870719638) (lf 1062972121565462608) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 9002947964452679057476) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371454885892) (lf 954863182198259736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570860085) (lf 1135026961187078234) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 6789203541226405904404) (lf 942183) (lf 942183)) (lf 3227907)) (node (node (lf 1564827) (lf 8855274910680699322396) (lf 1564827) (lf 1564827)) (node (lf 860241) (lf 882810541465698342) (lf 860241) (lf 860241)) (node (lf 16040943819) (lf 7674728333653995716650) (lf 16040943819) (lf 16040943819)) (lf 3195205)) (node (node (lf 15771984011) (lf 8855301942174068244526) (lf 15771984011) (lf 15771984011)) (node (lf 131955422773392) (lf 1098976173398679602) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007157) (lf 9003074055346641010738) (lf 2007157) (lf 2007157)) (lf 3408255))) (node (node (node (lf 3154255887) (lf 9298140877041540218896) (lf 3154255887) (lf 3154255887)) (node (lf 1515577) (lf 963875879816708160) (lf 1515577) (lf 1515577)) (node (lf 991317) (lf 6789068428839538032652) (lf 991317) (lf 991317)) (node (lf 139104664527037) (lf 9003074085033454960744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3825410069) (lf 105559559241752) (lf 3825410069) (lf 3825410069)) (node (lf 516151) (lf 122604942131212) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 7305757411287486660628) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 6509830161) (lf 9150539909450900865052) (lf 6509830161) (lf 6509830161)) (node (lf 14832722117) (lf 860288695306485802) (lf 14832722117) (lf 14832722117)) (node (lf 16980517101) (lf 936849882931986480) (lf 16980517101) (lf 16980517101)) (lf 3293523)) (node (node (lf 91277957943850287122137102) (lf 1135002771931267118) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 1099000916973879352) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 8560181064089500958776) (lf 136905641205973) (lf 136905641205973)) (lf 131948912074804)))) (node (node (node (node (lf 1597587) (lf 954842291477086224) (lf 1597587) (lf 1597587)) (node (lf 11216124835161333628944) (lf 1116998268757737524) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5704818709) (lf 1004417079266902084) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 9003074058645175894072) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 864783491727163416) (lf 10805715085) (lf 10805715085)) (node (lf 106115288719529) (lf 981897974907617358) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555817045) (lf 8707691942095406694412) (lf 53332555817045) (lf 53332555817045)) (lf 2056415)) (node (node (lf 85835946946058649289785356) (lf 119853210615832) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 860280997248581652) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 882796790993518630) (lf 16040911047) (lf 16040911047)) (lf 3506479)) (node (node (lf 127005875314855) (lf 7822284270745919422504) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062970472298741900) (lf 107764957872176) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 8855513644349823500462) (lf 945870276460675120) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506539))) (node (node (node (lf 1179782) (lf 6715398548333900709904) (lf 1179782) (lf 1179782)) (node (lf 31339638579221) (lf 8855301946572114755638) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364932) (lf 1099000917913403462) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615707) (lf 9002947960054632546364) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 100059182432280) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 9150666041026793046100) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 6936723450620822208532) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8657969249)) (node (node (lf 8117414157133615890572) (lf 864776894657495068) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 963883583311200390) (lf 1062954525352886292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 8707745999584586399782) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440955)) (node (node (lf 1908905) (lf 6863008546213539004462) (lf 1908905) (lf 1908905)) (node (lf 7583965263) (lf 882810542271004722) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 8560136024794692288562) (lf 7852679219) (lf 7852679219)) (lf 3252619))) (node (node (node (lf 1206980094371930122) (lf 864770299735310352) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 65424767508519) (lf 1116994970223116346) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272597) (lf 1062972121699680338) (lf 6510272597) (lf 6510272597)) (node (lf 68727329235005) (lf 9003074065242245660740) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 116558702747794) (lf 1116992771199516696) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723839311901) (lf 1135039055815114848) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 8707664924895688933396) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 1826967) (lf 8043645193033766928412) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 1004413778718703654) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 8707800044979138199594) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211591)) (node (node (lf 1941675) (lf 9150512897748741242926) (lf 1941675) (lf 1941675)) (node (lf 63228026216531) (lf 882810542673657912) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329169461) (lf 7674692312553558081592) (lf 68727329169461) (lf 68727329169461)) (lf 107212048171024))) (node (node (node (lf 5301985295) (lf 9150666003643397701648) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558569) (lf 8855419045659984740416) (lf 35737953558569) (lf 35737953558569)) (node (lf 794649) (lf 828739301008605196) (lf 794649) (lf 794649)) (lf 9445872513900345131196)) (node (node (lf 6107389979) (lf 954876376337989656) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 860290892316508172) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 8117414150532183326740) (lf 7852564549) (lf 7852564549)) (lf 3490077)) (node (node (lf 12953329809) (lf 8855419025868775440412) (lf 12953329809) (lf 12953329809)) (node (lf 14832722061) (lf 1004410480452206634) (lf 14832722061) (lf 14832722061)) (node (lf 2072813) (lf 1062950674377408560) (lf 2072813) (lf 2072813)) (lf 3375457)) (node (node (lf 1071961176664260774) (lf 837769590141796404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 1004413780195098684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 8560199078488010473528) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1080980466318344227)))) (node (node (node (node (lf 4630683653) (lf 1116971880478343184) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 981901273039798324) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 1044942878508122180) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621024313) (lf 8560172059089269456956) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1204243) (lf 1116985074618007576) (lf 1204243) (lf 1204243)) (node (lf 105565532897448) (lf 9150666037728258162766) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398294557) (lf 8560136003903971360780) (lf 51133398294557) (lf 51133398294557)) (lf 2023615)) (node (node (lf 85837127663781805736230924) (lf 136347495694360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 860288693830090772) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 6789203551122010554406) (lf 15503777959) (lf 15503777959)) (lf 3309873)) (node (node (lf 1035927981531652230) (lf 954855486422417448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100949364644900102929432590) (lf 115461539381296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722499121) (lf 1098992666072973360) (lf 62129722499121) (lf 62129722499121)) (lf 3260781))) (node (node (node (lf 2885787659) (lf 9297942718657935556624) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412501) (lf 954863183003811894) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653250196) (lf 1044946177043005514) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599019) (lf 9003056046445689634876) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 116553870114840) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 9298140915524447191126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 801722100888240148) (lf 778319) (lf 778319)) (lf 17249050865)) (node (node (lf 86441664369572614215221262) (lf 85768349843484) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581701) (lf 860280998456541222) (lf 581701) (lf 581701)) (node (lf 1117024664621449384) (lf 6789203553321033809962) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3350935)) (node (node (lf 10994736881380318601250) (lf 7084387489496965791790) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62127843434513) (lf 1004417078058942514) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 9002893911361545863218) (lf 16443662547) (lf 16443662547)) (lf 3219847))) (node (node (node (lf 9731940491) (lf 8855364976076177129488) (lf 9731940491) (lf 9731940491)) (node (lf 101717107957927) (lf 927847082797678656) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967255) (lf 1098999268176199772) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792889672121417788) (lf 9003074066341757288518) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 963872580610506776) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 127558314950719) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 7453313349478921994260) (lf 1990887) (lf 1990887)) (lf 3293453)) (node (node (lf 2214830105) (lf 9298023790048298139676) (lf 2214830105) (lf 2214830105)) (node (lf 13893197963) (lf 1044957720237375526) (lf 13893197963) (lf 13893197963)) (node (lf 1639371844329750628) (lf 882803388063301680) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3260747)) (node (node (lf 1941693) (lf 963865984212058158) (lf 1941693) (lf 1941693)) (node (lf 102158438002440724053245970) (lf 1004418177973239864) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434528969722038816768052) (lf 9002857885863061717048) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 116553870237720))) (node (node (node (lf 13892722831) (lf 85765396856856) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136297) (lf 1135012667535917120) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 1044912086343614476) (lf 51133398278219) (lf 51133398278219)) (lf 9445872510601273245884)) (node (node (lf 12550627475) (lf 1117005965339246616) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241712) (lf 1004411577950584844) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443613413) (lf 7674728321559367811092) (lf 16443613413) (lf 16443613413)) (lf 3473695)) (node (node (lf 1876137) (lf 1116978477548699676) (lf 1876137) (lf 1876137)) (node (lf 14027366541) (lf 1004423674591936554) (lf 14027366541) (lf 14027366541)) (node (lf 7449960527) (lf 936852081955274800) (lf 7449960527) (lf 7449960527)) (lf 3490145)) (node (node (lf 35737416622121) (lf 981884780365135924) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852433491) (lf 990896933999181884) (lf 7852433491) (lf 7852433491)) (node (lf 8121147447) (lf 8117504242315940200504) (lf 8121147447) (lf 8121147447)) (lf 1135024762163740707))))) (node (node (node (node (node (lf 548869) (lf 1135043453861691427) (lf 548869) (lf 548869)) (node (lf 62125695688721) (lf 864793387331960884) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135158341) (lf 1062972120223285308) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 8560235107285029503032) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 963856087935844376) (lf 13892968591) (lf 13892968591)) (node (lf 31339638497305) (lf 8043735292514105196622) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003407855819) (lf 7231952416195958210572) (lf 138003407855819) (lf 138003407855819)) (lf 2105595)) (node (node (lf 1286173) (lf 1080980466318344216) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 1044940126306500620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876165) (lf 9002947938064399990804) (lf 1876165) (lf 1876165)) (lf 3162411)) (node (node (lf 88859811120685952419553314) (lf 7822203205952626606120) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832672909) (lf 1098983323848310826) (lf 14832672909) (lf 14832672909)) (node (lf 16175194319) (lf 1098981670956531760) (lf 16175194319) (lf 16175194319)) (lf 3260771))) (node (node (node (lf 1368199) (lf 7600761199080276983824) (lf 1368199) (lf 1368199)) (node (lf 133603213598867) (lf 119853210615860) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319301) (lf 1099000917779185732) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303956185273) (lf 7674755365147364638780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570453523) (lf 954858784151683096) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 9298122900026426048596) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 8707745985290935238668) (lf 68725718556701) (lf 68725718556701)) (lf 8658067577)) (node (node (lf 121506572181645) (lf 7822176177757792567324) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 1004411578487455764) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 8117396146029278461990) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424565)) (node (node (lf 57728186064937) (lf 819750793317351470) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125297862) (lf 127558314950704) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731837160) (lf 1099008059235991600) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3457393))) (node (node (node (lf 11476885643) (lf 1080943082922737680) (lf 11476885643) (lf 11476885643)) (node (lf 11363464596172608782356) (lf 1116992771199860790) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 118211661586583) (lf 1004423677142073424) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 8117504248913009967172) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465157) (lf 136347495333912) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738222026781) (lf 9298239994716249522262) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 936830091722620948) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3162371)) (node (node (lf 1826977) (lf 7084387479601361141788) (lf 1826977) (lf 1826977)) (node (lf 663621) (lf 1004403883113906214) (lf 663621) (lf 663621)) (node (lf 7181262891) (lf 8117396148228301717546) (lf 7181262891) (lf 7181262891)) (lf 3522881)) (node (node (lf 15772016811) (lf 7822284274044454305838) (lf 15772016811) (lf 15772016811)) (node (lf 16174948559) (lf 1044957721042681906) (lf 16174948559) (lf 16174948559)) (node (lf 16846315699) (lf 9003001997752602951730) (lf 16846315699) (lf 16846315699)) (lf 3539325))) (node (node (node (lf 10537279629) (lf 8855401004873196158992) (lf 10537279629) (lf 10537279629)) (node (lf 9076653869361651925142) (lf 954868680561950784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 1099005867393450088) (lf 794709) (lf 794709)) (node (lf 141304224719085) (lf 9003074071839315427408) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 954868679756480536) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730652) (lf 860280996711710732) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1089999768121016514) (lf 8707691946493453205524) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3227925)) (node (node (lf 4362346521) (lf 8043735265026314502172) (lf 4362346521) (lf 4362346521)) (node (lf 14832771275) (lf 105014769352746) (lf 14832771275) (lf 14832771275)) (node (lf 16980484331) (lf 882806686598234160) (lf 16980484331) (lf 16980484331)) (lf 3490127)) (node (node (lf 26941189316623) (lf 9298140893534214635566) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605361361107) (lf 1062954527768805432) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 8707746009480191049784) (lf 139104664576213) (lf 139104664576213)) (lf 138546786885656)))) (node (node (node (node (lf 1138823) (lf 819734300642705424) (lf 1138823) (lf 1138823)) (node (lf 11215908654132681310224) (lf 954868679756480564) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7852499029) (lf 1004411581708681284) (lf 7852499029) (lf 7852499029)) (node (lf 16577781975) (lf 9003002001051137835064) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907429036952849072140) (lf 1116978477548142616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 66524816023593) (lf 963883576398102606) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 7748461250260765179916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105535)) (node (node (lf 51129237020685) (lf 1080981565829988376) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 1098983321835044876) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 9003074038853966594068) (lf 6912794663) (lf 6912794663)) (lf 3326251)) (node (node (lf 96218610196615) (lf 864783491727261736) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062963874826322060) (lf 105015708942384) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040911055) (lf 1044942872669356080) (lf 16040911055) (lf 16040911055)) (lf 3211625))) (node (node (node (lf 13356032135) (lf 9150287701274697891856) (lf 13356032135) (lf 13356032135)) (node (lf 133053390676114) (lf 1135039055815114804) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510330671253) (lf 1004423676470984774) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933496) (lf 8117504244514963456060) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161191059) (lf 1080959575597105176) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 1080980466318442580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353237) (lf 9003056020057410568204) (lf 16980353237) (lf 16980353237)) (lf 8658034801)) (node (node (lf 8117414157133615939732) (lf 9150368772665060474908) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 1004423673115541524) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388457) (lf 8560136018197622521894) (lf 132506789388457) (lf 132506789388457)) (lf 3522871)) (node (node (lf 12416524455) (lf 95663954493486) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 134155384815664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011597586640) (lf 8707691962986127622194) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3178869))) (node (node (node (lf 1155085) (lf 9150404794865009737744) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 8855301948771138011194) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1099000918584492112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732019293) (lf 8117513256112264724548) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 117108525670547) (lf 963870381587218456) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723570860061) (lf 9298239996915272777818) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 6936777493816350752788) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 1826971) (lf 9150422815860589019164) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 1004410480183771174) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 8560172049193664806954) (lf 16846250187) (lf 16846250187)) (lf 3227973)) (node (node (lf 1053944579064422538) (lf 9150449847353957941294) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033618231379) (lf 1099000916571226162) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415221) (lf 7231970454783723536440) (lf 68727329415221) (lf 68727329415221)) (lf 3473791))) (node (node (node (lf 5301739535) (lf 1080943082923098128) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558581) (lf 8855401031261475225664) (lf 35737953558581) (lf 35737953558581)) (node (lf 696345) (lf 6936642381429482881036) (lf 696345) (lf 696345)) (lf 139104664395965)) (node (node (lf 10330428900450345598996) (lf 1080969471201902616) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 1004400582834143244) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 7453331363877431509012) (lf 7047258181) (lf 7047258181)) (lf 3424537)) (node (node (lf 6510092321) (lf 9298113862040845713436) (lf 6510092321) (lf 6510092321)) (node (lf 15906463941) (lf 860290894329774122) (lf 15906463941) (lf 15906463941)) (node (lf 16980517101) (lf 945857082320945200) (lf 16980517101) (lf 16980517101)) (lf 3342675)) (node (node (lf 91277957943849737030778894) (lf 9150666020136072118318) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8043744303020015894674) (lf 882810542942093372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 9002902921859335503928) (lf 139104664461525) (lf 139104664461525)) (lf 138546787147828)))) (node (node (node (node (lf 106662426919046) (lf 963849490866044944) (lf 106662426919046) (lf 106662426919046)) (node (lf 1466419) (lf 1135012667535654964) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 945863686705791044) (lf 7852433429) (lf 7852433429)) (node (lf 8121131113) (lf 7305793462074738245692) (lf 8121131113) (lf 8121131113))) (node (node (lf 14026940557) (lf 954855485616750616) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 1080977167783559246) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057755) (lf 9002839847275296391180) (lf 68725987057755) (lf 68725987057755)) (lf 2056383)) (node (node (lf 85837127663781805736280084) (lf 1117012562409111576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 105013292957716) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 891803990382477350) (lf 16040911015) (lf 16040911015)) (lf 3178801)) (node (node (lf 1035927981531660455) (lf 9150449844055423057960) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1695823) (lf 122608700391472) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 990906273405468720) (lf 1974385) (lf 1974385)) (lf 3178861))) (node (node (node (lf 1376390) (lf 7895990169053459496976) (lf 1376390) (lf 1376390)) (node (lf 64325255864371) (lf 9150449851752004452406) (lf 64325255864371) (lf 64325255864371)) (node (lf 990909030104334484) (lf 1004417079669555274) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615675) (lf 8560280145480326545468) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 102258474123288) (lf 14161240211) (lf 14161240211)) (node (lf 138001260044443) (lf 981902372954128470) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 9002758786880050085908) (lf 1826911) (lf 1826911)) (lf 8657969217)) (node (node (lf 270363) (lf 954848888547082268) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 1062972117538930708) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 9003056034351061729318) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473723)) (node (node (lf 15637881001) (lf 7084369475098456277038) (lf 15637881001) (lf 15637881001)) (node (lf 5436465169) (lf 1004410480989077554) (lf 5436465169) (lf 5436465169)) (node (lf 7718199347) (lf 9002857882564526833714) (lf 7718199347) (lf 7718199347)) (lf 3424633))) (node (node (node (lf 1206980094170578948) (lf 9150449830861283524624) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93694038668630720082395158) (lf 1135009369001033786) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120885333) (lf 1099000918718709842) (lf 8120885333) (lf 8120885333)) (node (lf 68726792364093) (lf 8117504250012521594950) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14228357269) (lf 1135007169977434136) (lf 14228357269) (lf 14228357269)) (node (lf 68723570810909) (lf 1135043453861691488) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 9002812830075578630164) (lf 1990885) (lf 1990885)) (lf 3195149)) (node (node (lf 1564815) (lf 864776896805077020) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 990896932522786854) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 9003056036550084984874) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 15906349227) (lf 7896161322331974303790) (lf 15906349227) (lf 15906349227)) (node (lf 50033618214931) (lf 1004410481391730744) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389332) (lf 8117414170323392626744) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107214061027352))) (node (node (node (lf 9731956875) (lf 9298239956233342550032) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558553) (lf 9298140903429819285568) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120967193) (lf 882782497342357516) (lf 8120967193) (lf 8120967193)) (lf 9445872513900345000124)) (node (node (lf 10537361555) (lf 963883575726948376) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 1004406080392364044) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 8560136008302017871892) (lf 16443580645) (lf 16443580645)) (lf 3522845)) (node (node (lf 319523) (lf 9150566931048665137180) (lf 319523) (lf 319523)) (node (lf 15906463885) (lf 1004413778987139114) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 1098979471933243440) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 1071961176664260750) (lf 864791188308672564) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1004417078730031164) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 8707773031077955321912) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 1135023662652096547)))) (node (node (node (node (lf 1105927) (lf 1134986279256260624) (lf 1105927) (lf 1105927)) (node (lf 92487031319405306755432466) (lf 116554675683380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 1044957722250641476) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121032761) (lf 7453376421863937851452) (lf 8121032761) (lf 8121032761))) (node (node (lf 3422724115) (lf 95661001654296) (lf 3422724115) (lf 3422724115)) (node (lf 1116998273120780456) (lf 9298239990318203011150) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718605853) (lf 9002857861673805905932) (lf 68725718605853) (lf 68725718605853)) (lf 1958111)) (node (node (lf 103914386186389) (lf 138546787385368) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 860290892853379092) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 9002812839971183280166) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326257)) (node (node (lf 1384489) (lf 8855392010868080934952) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 122609640030256) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 1044956066809086000) (lf 62129454063665) (lf 62129454063665)) (lf 3309933))) (node (node (node (lf 5033271307) (lf 819734300642934800) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286613) (lf 9150539923744552026166) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1044957722653294666) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 7674737355146901635140) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004465171) (lf 117653515960344) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150619963546) (lf 1080981565830070358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 828743699055116308) (lf 1827035) (lf 1827035)) (lf 17249050817)) (node (node (lf 1319067) (lf 1080949679992504348) (lf 1319067) (lf 1319067)) (node (lf 7047012421) (lf 105014500917286) (lf 7047012421) (lf 7047012421)) (node (lf 8255283307) (lf 9002812842170206535722) (lf 8255283307) (lf 8255283307)) (lf 3375425)) (node (node (lf 10994736874783047434250) (lf 8043618181331607306286) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7584096337) (lf 1004418177570586674) (lf 7584096337) (lf 7584096337)) (node (lf 16443662515) (lf 9002902918560800620594) (lf 16443662515) (lf 16443662515)) (lf 3375485))) (node (node (node (lf 9731940491) (lf 9150512881256066826256) (lf 9731940491) (lf 9731940491)) (node (lf 100617327796375) (lf 8855365002464456196160) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272537) (lf 1099000919389798492) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792886373586534460) (lf 8560280156475442823248) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 981886979388424216) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 860268902083624972) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 7674674278363839266836) (lf 1892547) (lf 1892547)) (lf 3326221)) (node (node (lf 2214830097) (lf 8043708243428550230044) (lf 2214830097) (lf 2214830097)) (node (lf 14698504331) (lf 1062954526560845862) (lf 14698504331) (lf 14698504331)) (node (lf 1639378441600868458) (lf 936846584397054000) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293515)) (node (node (lf 1941645) (lf 8855401021365870575662) (lf 1941645) (lf 1941645)) (node (lf 102158438020455122562727954) (lf 990896933730746424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676543674628493180980) (lf 7305793459875714990136) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 116561319460888))) (node (node (node (lf 11745222795) (lf 819740897712504856) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 9150666030031676768320) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626206978131) (lf 7231925394598193938444) (lf 67626206978131) (lf 67626206978131)) (lf 1056879)) (node (node (lf 14698111123) (lf 1135020364117164056) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 1004413776973873164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 7748515297854340235284) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 1867944) (lf 1134992876326617116) (lf 1867944) (lf 1867944)) (node (lf 15906611409) (lf 1044940128319766570) (lf 15906611409) (lf 15906611409)) (node (lf 7449927727) (lf 945859281344233520) (lf 7449927727) (lf 7449927727)) (lf 3514795)) (node (node (lf 26941189333009) (lf 100062001020980) (lf 26941189333009) (lf 26941189333009)) (node (lf 5704933397) (lf 1004423675799896124) (lf 5704933397) (lf 5704933397)) (node (lf 7986798647) (lf 8560226100085774745656) (lf 7986798647) (lf 7986798647)) (lf 1135026961187029027))))))
set_option maxRecDepth 524288 in
private def p21063 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba473742ff85d20bfa17ec2e905f90c86187832087bb0c541ee432d86220cb21edc31507b50e6e25e839a8e8f1d243a3473b8e921cea397c7490e5d1b8e3a486e2827b1dfc09e46f58efe1bd239ec77f0ecd003639e800c8e3f1cf438f46df8e7a1b7a36ec7730db91db63b9876c8f4f1ea43d347658f521d92389c7a90e251c9e3dc87268f631f0c3e047338f861cca3c3c7cb0f0d1b4e3e586d28ec71f2c3b147318f961cc2394c7cb0e511e8e3d187b08ee31e8c3b8475b8f6a1d6a38dc7b50e351b663da86d88e331ef438c47838f761e0a363c7bb0d8d1da63dd87688d0b1f3c34247958fa61a123c5c7cd0d091e263e886848f0f1f2434245498f2a1522268c78709a11e163c284d08f071e0c26846ff8f16134237ec78909a104f637f813c8df71bf409e46f98df604f2369c6f902790036369800c8d9b1b3400646c98d920032363c6c700191bc60b184b9098e1ddc3e186f101e2045c3e086370cb61dd43e58731047a0ab2155c2eb05550ab617582ac855f0bac157439d897a0e721abc31306ad0d4e189835287bf0c541ef4d09882a34222afc4bf0abd3bee0d58efa9def0c7477b4ec582da3b1276cc5471db13b2e0ba8eca9d7f172475f4e93861e3a4a07ac2eb01e907d617b81f483f70bdc0fd43af89860eba244c4bf09110d8e18d83628753130c1d443a789860e9a1d6c4c30759099617a826484d30bd4134426b85ea09aa160c2f305810aee17982ba85730bcc15c43f5863a0fd21f7c31d07dd0ce618c833888a71304229445189821142227c4c1089d098e17a826284cf0bd4133433786320cda199c31906650cd618c833487e70c741f9444b8982112a226c4c108990c1e178830686130bc4184430585e20c12248c4bf0921123625f848c891712fc245448f897e123a19dc31906750fb618e83ec9e3714140bf42e382e60b8a747c4c11d1d1bbe3dc86ee9e3302bc06a4f1789ba17ca395c7b90e5516262c485a69e2b03ec0954f13832e134c0bf4f118dd61eca19dc02f0a3a0cea03fc08300fe005a73cc1011cf13c3e1fe8417082633fa1f8c31d07e11bde3a486f69e1b11a422b89a29e1711c4234845712193c262c2858309cd1ede3dc87b69e0f29a453783cf14e9394668183ff1ca13c1634486910ce50fc62e483f09e0703e4030812a9e031af42b786749dff2cec62b8409184d0fc605c83f09dfb0c6c2a984e6857b0bcc15e4efb804e00ca387c73d0e1d3be67408e71079e2b0277bc0af07e53bd628d802703350fb625f84c107d9146e28d85170d453bce0e182ba843b05ec10e49cf840e273a778c54302f23a92777c31d07e11e3e18c8513066d1c463c7871083db01b40f642bf85e60afa776c2f30c820afa775c0fb02613ba635385d30cb507e617b81f89dcf0bc40b983049407280c50a41bb82f200f40dd4ee583ea3b8e2c8858d09cd28560bc803d0381280e3b586d4916b232c45a8a1513ee0a445014a1584ee09fc50a48b59196231c45a827911713b8634886870c613b7e354865a9dbb006c76a4edb85e616ec2df82ba9db305e402081c09daf17d42de84369dab13cc1904ed38a0e05fa768c5050be51bae3b986ea9d9f0a4c2ee46ed8e7a1bb2766c6bf0cf107ae2bd82ef040e01b40f54ecb80f6026a171c2e31d931afc1854ec78d5a0bfa762c4b90d6a0f142634ec382ea0c2a313c3190986130419d46238c46189c3514ec1808206fa390c7bb0e413afe05c83f484b70bb412d4ebd88be242a112c0171d0608941334ebb89823a1400b80f702b53ae63e587109d6f1ddc31ec7c30de118ee31e863b09cd0c3617886c3052e0c3275ac2f106193ace2bd82010b453ac62bd818303d90eae261808707550c0e25c816f0606131c757c7450efb1dfc3be4ead8d8618ec2f1863985c219d2181c16f060503d631c80f5055904d62e480b9045904ce099813f02693a962688ea50ac13aae02384df09b6073c07e80168c671904351462f8c661a243174ea98ca21582753c4d11d4b1e5c3dd87829d47166c2ae4ea18a82157274fc5430ab93a7638087969d371d3c3cdc7b50f353a6632985de9d2f003c01a4e95812e00d2749c4f5003a107c1904e91881602840664e8f8c2603a422746e98f461ba2746c10f00b10f1e1e385870b55158e0a1814103f21a64134455f8c7e1232264c5630992157a2d7c0a901a116a62d4868b0b5d3a2e2a08560815302ac054815a8cfb1c843dd87ae8757164c1d541f785ee07da33dc67b0d0e19f23afc4c307551c1e3af87068f1f1f2c3d247578f761d5a3b5c7bb0e0d1b3e367876a8d971b2c3c747558d961d52744c6d10e191d7e3dd87968e071ef438141f385ee07ca368c6d10ebd3a1e38187bd0e111c063dd8700864b0c5c192470b8f6a1c2a370c77b0f521b82742c0e301ce005a741c0e501c2005a185c2f1061528de39887cb0f7d0c0617483008bf700c400b45f58bf6135c2fa48cb9d0628dc1458273119528de7418a3704e223c2741c28504de0a0c46a4e8188d611a422a89109cff167c2ce8e109cfb02b473dc5bf0459088e0a081490261067626e8223033939e6347868703920afa73bc68f0d0e03ec15e4e75815a005c272822e9ce739cc2ce85991b0539ce6c2859f1c7520ee102820d107539c6738846908ae2ada738cacb08aa2aea684c3fb081a3422737c16f05fd) (ReplayFast.packedGroup 6 0xaa42a18ed9037a2d4c7e38fcb16ae195c528820509913f2e218812701ad3f1e2ab86970d1e0dd433c494596920bd41798f75168225145ab8fc7167a10c406b84b30a0a0bcc17b85f909c2073c7e4c01301a53f1e1548a158a8628524a2c04f0aae1a5c179868f028a053417a84930226195c0988679128a254410c89409f8b14140e88b3d03ba2d7c2a186df0f423f142ae84f31ea22d327e2cb3f053e166c0da8b5a9f8706c414f4fc196a6154c0e74fbf89ee17da164c93512660b244a04fbd8b6e029c1ee4fbb88563ee605780d29f6b230c460849711913ece2818f509f630bcc178856100ae3ebe326810705cd0a7e78d829e93ef2d241548b3c853f3df45a08ed3169a3eec7d882f505e22d8c14f8b131f72007420f8fb313ee16d410e87230e421bac3d780cb0bba0a447d74fb39efa08f45a0429f96c60bcc17a82f11eea3ed45a0817f046e13ec5a28fb3053d3eee78d8b6309ea3b4c5a64fb185ea0bc414e8fb09f730bcc17a809d013e08a45a04fb19f620bc47dc8b4489f313e41924ef78b7a3bda7dccfb904ea09ec45c4fb9912609dc4c74fb785ea0bc414e4fb596c60bd4178817f09f62d6c7d987d3053e18645a24fb38d1e0bd434e82f1053a18aa7d8c2f505e23df45a08f1b16c608dc7d7c29d16893df617982f504563d8e26b817e9e270bd417b8f128ee715ec7be45c785a61dca1f4c4dd066e0fa422945c38b8e170a32ec6370cb9071e00b807f1ec506460fb81f9038e06442734f3182861d7a03ac0751e613eb634486990b4d1f3e24b86350d56058c78f82d70f9d3eae033817102613ea6082864b091901e603b8079002d3e9e078863705593e9616e8eec9f470b7c1854fa182ea3e7614d8f9c9f3f1cac39a4f9d8d863ad2300c3bf0c013e6e1df83b312c53e667cc8e110c3639b27ccc6170c3e38527cbc46508e22a8a7cacf91123a3e4e230890c9f23118c23c8ac09f1f11cc23389089f1b11d4239888e922311d44884f8b81d2114a7c4c4971121244623980f788b6244205bc0f7025502ce05b80b302b53e1e492845d12253e1600780369f07059c16986ad05060bfa7b5c2f301f6056a54ec8570776298242fc925092e245a37cc4b1019e005a370c3b5153118061d98a9c8b27164c569887507762a722c9c593078a0ef454c459390e20ee442f40878b26021c1d640df81be3daa091c123015114f61e083b310bd14ee29d84d30a79023e370808e822b037c300813d0e5a096a077c3e1089d022e07882eb02be3e0c08a808b01de1be27c1c6f301df1bbc0774f8189fa17ca7b6c5931ed93dfe08b813901dd3df610385a09ecb3d9408b4f7b81c2098a3bdc7650ef53bae03582db1dd53de6258806b019f03dc067812c9eef086407a47a7840e1e9a397c0df0e5d3dd605682289ee703a422847cf8f9e196a397c4bb05d6180410c825b0e5e1e527b8c06f00da27527b7c07f03f13da67b483e10d22123218dc31d0636122a7b6c08703f13dae300825a9ed30f84245844f06be3a127b3c01101a13d8614a8eb50d121a2c7b04f658dea1ce2126c72704991bc625286f09ec707140fb40d985d61cc436982ad01b2085c1334f5f831a07d40f986991ebd3d860c681f91ebf05441344ef985b23be2515c08714553d760298f5b8dbe1d4a7acc6970cf13d5e32481cb057d3cbe1798f2e9eab1f2c00b4f538a320ce27a8c43306490c060b783009e9f02b40694f4d89aa13842fb4f4183923d027a5cf450f9a16a27a4c0fb03720afa7a3c6f50e893d160da85a89e8713ec78ec1b302fd3be678e81c3061604fc0a18ef88f8f1a4c3e34f418442005a79fc6c51d853cf607b80f90bf50abe07882ae9e7703dc07c8016855f0b3c1574ec982ea3b2279cc0f7019e04ba79bc6890d2219e279ac6df0f413cce30586a29e6316041cd4f2f8c8a0af42e1c5c30d453cb6362830a9e571a2c0fc4f298da21bf2793c01b00ad3c9601480349e4715440e74f218c920afa3d3c57b0eea1dec75c87a703d616840dc855703c11b8e036857b0dc515fe0af8f1f059e15fa78fc4a50d560d5278ec1c30d0e1a2c15f814b0f8d3be63e38693057d0abe31b82ae9de7124409a82bc9dcb140c1924ed58f621d02763c55707253b0674182689d6f15c42d4457f8c6e03c417584a50d56058c25c87750eee1cc431e87b1055e0ab408b81190cba196c3e0803d0a8616d404f855d0f2e1dac3908783037e08742ff857f0f0d3ac603d87c7838607da3a3c7470b411bde37b87c69d5f009c0cc47ad82c61eb2754c1050c96123a746c069013539be0b183549ca301ec0fb47ad9d8a3adc08c43018d720c0475783548e8f1d1c3d647ab8efa1eaa515c59303ed1f4e463847514551f4636787508f9f1ec43bb46ff8e1e1bfa3e6c4fb02fd1f2e011802502b51e2609e87888dc7023c2d086e30f591f263d184d08f031cec3c047c38172172411747c18cb613c432e422585ea08923decf0b1df11eee17b8ee48f733c3c72847b580323a323d4c4f11d510c0e1008eb085d30ba418141ed85de07b23bfc2f71de51dce1748ec68ecf0c3c76a45638a8e3b02263c1450ac506f60bc81bc838305e40e041bf82f206fa1aac4b9098d062e0bb818a830f05dc0c3418982ee0622176c31306a90966176825884af0bb412b41ef85de07ba10fc17b043d086e0bd821a8e93)) (q (ReplayFast.packedGroup 6 0xb3c2ef4adf83ca2282506c0a70b6e0f7a4d9c66b09fa17e210fc00b043d1fbe2a18560830b06ec0bb86970d1e0bd417b85cd0ca619d44d98ea5030a28122ecc7a30f390a7e23e83de834306847ef404383760bcc17a82f71eea3f84114822b1efa004c27081cf00862ce45878b8703b630245d681e5013a06c45f5409d85ee0bc411f8fe480870bcc17a82290456138417b8013039e16c404e80431fc23dd47e181bb15ea2b7c2ec81db15f22b9c57581e5053d17667ba8fe100860bd4179822b09c20bdc1148013039e2bd456f85b1013a155c7e18b130d2e1a3c33a85d916e62de45068b6e8bb3090c0dd85430bb2194c5f7829f03ca2e4214fc41f003a090c17a82f705e2269c14f89aa8bb306ec0bb82f505ee0bc44d98a17140a1fbc0c282790f061ebc2ec4adf8aae06ec34b868f05ee2b7c58a81db0cea2c7c58b824116152bd617982f5045208ac27082f70026073c7be80430aae3f847ba81bb0d2e1a843478af515be2c7458a81db036619d458f8b171662169c32981e50b3627c257ac2f305ea08a411584e105ee004c0e7809d1efa010c2ab8fe11f862c4c0dd86970d1e2bd457c8b7303b619d45f78b6317292c2e32981e513652bd62ab81bb0d2e1a3c17b8b0b03b619d457a8b9d17f22de45b1c1e5048a194c4d94b0b83622bc257ac5570d2e1a3c33a8a0d03622f42506c41f003a0bcc17882450ca63a645068a170f660b1c5b140439fc231a47ba8af5166a2c2c7f48be7048606ec17982f505ee0bc411584e10086076c5c18c051fce2ea257acf7503be2bd45788fe983623df257ac1dd15be090c0ea8ae703760bdc1788af515d63f9e0f28fe585f626aa7e1cfc309ea13c457c81df18413f0e17982f51f8613cc4998c69961e077c6344fe386423a6e74d855c9fc30bcc17a89329d33102c2d98e989f87085c7e14f7585e60bd47ba4fdf83ca0bec107421183ca0842021c2f305ee010a7eec6190bb91ea62a187a89fb700fc23e83569fb3015c24f8e8a9faf03b406547738e1a1b744a241bb8ee606ea7eac207041a228a7e9c5bd1ddd1bfe2a386ff1db11dce0d58f1283db081c3b9871103d93f4630c87d29f9b18c42f94fc589c217ca7e1c2f305ea30944998bb48087010c0e74f51807a014a788c2f305ee3b3e2a9804b039d3a562a1878296c71bac0664b5f8a8e0bb25adc1a902fd2d5e23b8ab6969b13b411e8b4c96a7117c5654b4d8b6a2cf25a4c02906712d16020854706ad2d0601f8056967f00a474a4b3d8c2e105c2ee45f18b7a17c2589c2f305ea2b8e05c85c9046127de2d683830b4d1c8e2838324853f09e413b81bc84fb16d404f827d043a1c8c39086eb0f5e3b3c065427d84f609f40dec0cb1e2217720ddc2f305ea0a7c0dd8b3f037a05f44fb8ae3003600645a68b1303623dd45a28b41046e3d445b149f7967e06f40dd8003053e0bcc17a81df03a6076c5af8b3d1692150c7e28b131eea2d0411982a9168a07040d9876b16b61e5c7e541bd853e06d45ad82f30d421a3c17a82f1037a3dd45a08b53140e27dc5af85a70b36284a4fbc1d503ba27da5a9c29f16a607740d88b4905f62d125a9cb5b0d421a3c5af85a70b363f0c17a8b53140106f65ad829f0d421a3c17a82f1037a2d7c2d3859b140206c45098b5396ae2d120ddc1bb16a63f327e7ca13040626c27e6c1bd1f862d1459f8b5f053e1a8434782f505e206d45ad85a70b3628045098b5784ee23125a9cb13053e2d4c5ab4fcb89d63a8a5a9c2f305ea08d41218b52837b07740de81df15c62c4c1798145029a0bc45a4812b021a0b247e2c2f305ea3f120decb1305e60bd40ee8b49037a3f16122823916a72d8c5a089338b7e08aa0dec1df15c62c4c0ee8b49021a05140a6812b05e224d40ef8b13028a053417b8b49037a04ac494856f167e081449f41bd821a077c57141bb85e60bd417b82f11eea2d040dd8b6316a63f145af81bd03ba2cf45a48b3f04760aa450389a912660b541028a0d0ade282a7e2cb5303762d8c17a82f31eea2d0434b868f05e2155c7e28b490cea08ec3298a1712823f1e1638a0c9f8b06ec5b184f116a60bd41798f7516820a7c17882e70c9a06f40ed8b3d167e2b8c2a1803d0ac21e5c3cf876b0dba06fc02982031f8a06c411b8b449f8b193427885430ac21e743d185b505e2177c2ec846914212d4e0dd8b6305ea0bcc7ba8b41053e0bc40de8b3d16a62d7c0ee8b49167e08ec1548a0705f62d5e0d88b4496a70bd41798f75168206ec0de8b3d020e2d8c2a18b5303b604a45718b57007a3f063d48fb19e6a015a5a9c55716c61a5c179868f169219d411d8653055228320decb63053e1a5c350868f05ee0bc40ea81d1167e2d7c33a8b490476194c50b89b305f608145a28a2f0366169a0ddc2f305ee06ec0de80d7020e2d4c59e81d315c6015c01d803f1f812d4e083894500d62b8a4a2c03d00ad06f64a28b5f03760fdc2198b4d09e61d9c3a5874f0ed61e6c0de81db03a22b8c59e803d0a863ec24a2c1df15c6075459e803d03ba2d240dd8057020e044c5ab843101ad06ee17a82f31eea2d040a2814d05e21b543b58fc5169225145af81d503be2cf459f8ae305523b640dd8b5306e62d5c09881131266251c10282d30ae215d44c049459f8a1b7c3d086d50ed606f65a482f505e63dd45a082f1128a2b8c0e98b3f167a) (q (ReplayFast.packedGroup 6 0xca33fcc670cfe105c599467f98ce11141fe8c528ce3005434684c10d3612fc314867116a62aea338c4c1097e11945ab45c78052189a1a9c54108fa0d4a2c0c12f067a30c2222c42907dd110e25f896f155a12645594409840a279a125c4bf098607ee025855306c5075e33784b480e716fc117401583ae092c3d58073102e075c2e386350496173425f80150c9a12d42498add0d3e05642608147029e12dc2618441088630c419d83cf120a23d435581fb081204ac161865b0f7e1e1c2c081f9114d102600a869f0d1a0e041c58c4b0b4a11120fdc69b0d1a075c0fd8631102e171c12584bf002a01cc32684b50252102460145c7897e245422a8902881309b42e68695029e0f3c48288bd0b8e0b3447388db052e39f415e424b83ae1a3434d86710c522ccc0fd83ef18a5075e40b845b03ae319c34d868d0c52231c03941d7802a205c2118c53088230c4097c4c109862faa039c1d7002a1a7c34684c304962ccc039812f096610241d885a5088a19fc44180c9117519fe1d983b512351116261890511ea0ee44834409802a01cc1258b3303ae318c625836707020de461f8b09183e0064279840906421d3c3cd8e8a80e7092c59981d718c60054249881715ba12dc25f84c307ee12bc25889190fce1fa447f891f112203cc0b186ad085a108c60f8c53003a1d9c0508441088a1d2c03886d30df61dd43b28073073a19fc1aa4073923e130c47f869f0d1a0ec41dc85a5124501c603880730d8d1ab600a84af0d1a1a6c314891f09823e1a125c0150d1a130434d824b095e10c448f86291f0d092e40b84bf07de314c1258919079e242a125c6ad002907ee40b84c1097e1ef412541d7802a07ec0eb84af0d5b12cc06b41fb83f62cca338cc67102e1a3434d8629082e092e484845d120907ee00a83850716307c58481d7095e12cc33884091806043444241d7802a0dfc625838b02b2051c26188ff123e0eec04d881e802b00547fc412f923e116c40b401598b212fc4448b79028e053c09781d718b212fc4448b7911b20b7c47586ad002a2e0446082c30b9a09b405e8125161207ec24b84a10e92240c3a1842b08661c9c6298c1f04962834279801b0fa107ee62c88d9097e22245bc812503ae155c5c08817122a126c482842b0866314c1c984411fe9075e62c84bf11122de446c82df11d60b6c1618b810b9a005413688170982130c63181d703f60cec6188741065223e23a0c6ad092e1d2446f87410c6e1ec432c48eb897e23b424b88ea91b3316425f888916f21a543468147029e300c098865718c623040ec82cd05a60c2c15f88d8970331646338fb51ff219440ee8c6283f72e0434f815916ba07ec7fd8497174e22b27fdc4bf11562e9e0f28ba69ff33ed40ee8c59097e22245bc869f02b21a345d385a71246074416f81f711e608144594fb598b2222425f8b791dab051c0a7806b0261230625f8fb491131a5434688c11112077433948899daa2ccc4608c59102e051c0a784bf03b62c24096810f1116222424a8fcd0bd611744474fcd897e3f327fbc4c1097e3a627facc311fe7130425f84c306660cd426d800f06c53b5646080151daa2ae606b869502aa1a3434d81dd01a219cc05685050bd60b845ad826b0541230634a868d10bf15d433c4015802a217c55c8c6690bf1a3434d80150c56319c62c84bf1fde217c7f984970ba623027f9cbe50d1a051c46482851d6a23ca7f7c91f118f230c2e9891c802b00544634b7996f23fbc48a84a512313fbe24c849f123d3f36481890509322212463cc59102e12fc46188c1092e125446488bd0bd61174463401598b23fbc00a81550d1a1a6c2828eb11fe6099c2df8fcc9fe700545f2868d0d3639f45e3823318060b7c7f5c631116900565f2868d028e1a6c25f8feb16f2300c0ed8b09021e2ccc0688631002600540088ed1044a3fc675a88ca9fdf316476a8be51fd6300c3468147097e076c5848fef1666043c4458889092a22142f5888f050a3ad44404fef82aa1a3434d80d10c6202b41708fed84ce22d27f5c23f04662ccc7c48bc69dab1a543468147029e0b9409881df0cf13ac60a3814f025f04b40ed812e902f130448688170d1a1a6c318891095731a5434685cd0ce6077433b4a9186fe169a204c41f0812319c3d5cf7d18a5168e35a83c51d8a1eac2d14a8f951e0ed455f4a8d87662a4247bc4c1097e130c55b8ab907722a3240bc4c10d3e1a3440b890f0ae2169a40bc4c10362226448684c311ee1a7c34683b90d6a2e9c10582010412205c45488e91d863ac416f88bf05860b8446e88870de2244a2e3c16f0d7218d424b82d30b8e3b5432d4fe98c2a130423b8f909fcf2fe45844fe5804e00da7f1c1e503113f7e26084bf0b6216cc5818fc3815e0fd27c5c46514450fbe26084bf07dd3e2605680d09efb16f41f643ef815e0fba74cc31d1d7d3a46280817e98d32bf419d8ae497f31304261833f15fa2fae0148334973b125c4b34b878c96041415f4b838a8213cc7f14b7991123e244454b6f884e0c925b1c6c10c6118ce35e8632967b13b459e4b398042062258ac78b0e660ab2589c4cf07bd2c3e34c85a48f6700fc02942ed807e150417646eb848a3a6408687b30dd63a42585c25d03351b2638186c895eb184c7c5471b8392040415c47058e361c123e8c7d106412bae23c897c95cf) (ReplayFast.packedGroup 6 0xc843fa8aa507aa0f5c1958ea50d9a1424206801f0c4e0de461543d389d613041e783d307a21fec3668ea5003e1424286850b0c4e029c5a8858183563c6a23fc4a90d1a13040a384bf18722e64621859b03ae3c6c1858bf51e0e0bec0d88bda827b1a7c34685570b4e0054275800d00e212a42c0813d187211fc5cc83150b66166c2db83791826101c19087f50e961d3c3c1879b0a8613245bb865303a22fd22dbcb99009e05642608147097e30dc04d808d0af904f625487230a8200fc189869f0d1a155c2d3801509d6130409e8c19081a2e5c2d9859b1d461e5c3ab878306ae1fd41e787fa8ac3150401f84bf0ea61d3c36f85608b0300540068071085e16042a0834b182516060068071085e0fdc00a84eb0952160461c8b9918260c542cd8e9b1db9160634d85cd0d1a00340388629085e1a7c2ab85a7002a12a4189834b09d630642068b970b66185c751859b0f2e20143c145618f36015c2b081070c9a12d22bec86310d60f3c433454998660cec5b041d7825212fc21881d68a8b12fc3358431096a041c02b8945007e07545bb44cf867e0d240978c2a895310941f744618b7e10c44d94071801a01c42308b25067e0052230c379002a0d0c595400d801a0e621ecc3d915550e661cc801487b32ac424c896c87330d14038c12f164d0036006807107b212a423080150d1a1a6c3148445073211f41a2812f18591186038800d07b212a422280150c2e130425f8c5708fa11cc2308ab6896f185c30f8bec895300541a2812f185111fe26084c30a1a142c5aa833b18510cae1eb832b0d8d103626084c30a1a142c5a7833b181d0f66038800d002a1a34260869b098618a409e8c13184e185c1cc847d18320d140528c0f09ba0cca1ccc4c1097e2aec565845f122d0d461a28c0e827b0d2c00a40a78982130c5b2833b1869029626084bf1f85028e014803680e30054028c12f068a30ba006c015001a3df4772805118a2306c1fd804f001a0054772807100a2306c1c9801b09de00fc190874b0eae02941ab85470145029605284fd002a13bc7be8c510626130426183990fe22a141a8813d014e0f645e187830b7e14242fc856509cd04f600a86c7027a0cfc617439987ae1b1c09e8441185d04f600f84c109860cd2052c179014707545be405180a20fe47be840d18310146027839300e200fc7be805108fa3064277801b06421d4c36f8057020e044c24f8bfb0cda110a028c04f072601c401f8f7d00a23064277801b06421d2c3ab83570a8e07545bd4051809e0e4c0a3814f097e01440ee813117e2044c4b34051898612fc5438aa9009e0e4c27e855700e200fc2e68147029e12dc277801b06421d2c3a987510eae1da436f87711fb61604267854507be028c052839912ce12a402881310c9a1aac037816d058619642fc87c50b7e2b6c09e4399809e0e641c940719efa013c61c8c3b182613bc00d840106421d2c3b485b7188213f41c68071141a2eec2df85750bf101c61d88c3b1efa30e42008c41003613bc190874b062a1304261847f0ce22a8c54487f307aa0f5c038812f1852142c19587830d8e15f401e839b0e7a1522338cc3b009e051c0a78497093215d44b781dd026116de0278ec6873312fc1cc8aa9094a15d45564399897e128c25385751599003600a83f7001a2cbc594803f07322cdc2db8427164a13bc00d83210ea61b7c02b811303ba2c822dbcb2f009e051c0a7812d165a11f434a868d028e053c25f81dd03aa2c8415f830b022625244aa82c51275160623e8a0c873300fc1fb801509d615041cc8b2d084e2c9400d83210e961d4c3a787570dbe1e6c2c083568733150400a8fdb0eae1e5c2a084eb1d462c62006c433073200541fb8433085619c433f803d02f21ab46288c3b18360c542a384ef00360c843a587530ed21b4c3728bc3014e16dc1ee800d0f06110400f85090c4e30ba356c01507ee10cc21586710cfe00f40bc814f0d2a1b9c61c8c1309de006c190874b0ea61da437d84cf0e821ab45dd4741885630e418a83f70982130c05383dd001a110400f833518511bee3b48315007a05e436986e51776029c2db83dd001a1e0c220801f0a12189c61446e78d2a053c2a386e7183211f47ed875d0d9e28345db86ad8d5a1b92373c54709de006c190874b0ed61d5c7ed86d30dca2efc0ee8bfb05523b62372c5bf0db302b411746d38d2a053c356c1dd057d19fe1a58b748ce310cc02781d50725160601f8fd88733013c1c940cd836205fa019c9451eb61d9a00ac0150b02307a00ac0cd00661a7c346842d084e3164629812f1862110400a837107120df461f85a5189611f447b4015819a00cc2138c53002a10cc599812f186211042168c590982051c0a78b09025a043c23a8970862f11dc7cb40cd806616047728c1e806700cc2c08c1f18ce1a5434684c1062e0e241c3837d01990c5e2318014806700542318c670b02307c33f8b090d361a343148671006630fc34a84c106da0d941b780cd98b2312c6318673098a19445614033825e30c400a803318b203346298441062e0e641bc8c4a862f13042618fe91525033600a84c1098610841bc8c4b07322a2c2328a84806700fc0978c3106220c5c00a84c1097e11f46298ebf088a2f1c599817b047a027c00c810f01da03345f286e50dce1b1c36c801f004201445ae8089035e)))) (q (q (ReplayFast.packedGroup 6 0x1a3434d8af307a609a457281d70c562c4430c83d501a9101e3c180710a822ba41258afe81ab075c58884a916060f5c51f825115de02b406a87d30252090457b43d7880e1c8c57d41d789522c0c26084bf0862075c73e8af715de08cc12889fd13f60f3c4fc43d5885e2fe457d43d395e60dcc58680150d3e1a3434d8aed034e169c2cd81ab1e3618ac588861913490dce7f3838515f501c60bc84eb1d29003600280150d2a1a340a7800d06e601c432686730cf23c6c0e881db033e3e941728ae9161a2bb4372854309d6166c577855b0f2e1c0455c8af307a206ac57243d18a1a0794128818680e30dcc0068005002a1a7c34a81590d1a053c25f807107a610240ed81d30b4e07dc15f83d107aa14143728b5b07ae316c5b08bab180e2e145e481e5055226fc24b89c087af053c34a82bf02b21a7c0fb83d717462f0c5ff8b7d16b210362cd82a903ca270a1ebc1590d3e07dc25f865717262d2c1eb8b708813005434f81590d1a12fc5828b0d0ca2195c5888af70a0a07445ad81f715d2169c5768ae507af07942cd89e5092e27a21eacc6b18be195c60543d38d1a051c1e985051d6a0f5c1ea8af317d22f840ed865717a50f5e346869b0c610f560aa869b0be616fc7f643d387a22c446358c5f0cae076c60543d187a2194432a8b0d03b6301a1e8cb0518b6194c0ed8bfe814b08b4160407186e6003400280150d3e1a543468147029e169c1e880a500e22c1462d81db03a6166c1858bff057e2a0452c82c5145d029634f81590d1a051c25f8acf0b362c340ed81d3061607dc2048a7680e30f4426084bf07aa166c2cf8b0d00e231340ed81d306d6301c5c28c4107a605e4189831d1d7e11140528bc9184616c415484ef0dfd0f562608ad5158e117c49143d1897e2bb45d58ba303b6074c2758b9316d20f545cc836b00d60f445cd43d58a863a2c02087970ed61d5c76c8357055211f45c68ff7173d0f4e620847d18a90f462cc8007800e26021b9cb2f001a2cdc0028ae1002a1a7c34a81590d1a051c0ed81d300d22c8433c8b1903ee169c18586570b362a044f8820310ed0036002800d03be3f9c57d837b16010036002800d03be2b82006c1d503ba0ec400a869f0d2a056434684c1028e053c25f82bf001a0dcc22283d103be2ba457b8b0315da07dc04d85ad0616167c1e986e508662bbc2308f070552080c4e143d395ee1a5434684c30cee2c4432a8ad507662a7a1e8c38916090dce0ef8afa801b077c7f34005800a00341b78369002a0dcc2678c1486e70dbc1b48373002a133c0278147029e306c0ee8bf10262044c1e8808d172d0f46027801502b2051c2b88b970136167c416421b88463df2006c399001a086c00243518ca2175a10dc21b002a0d2c7f9835084370054346869b0a0e3ecc391842f0c52086c1e880cd096d0f4662f8365002a1a7c34685a5189e16642628ad284371c8c02780150c2e1a6c7d9868d0c521a542178673002a1a7c2d3836502b2051c261809b0b26311c5cd86510b362b62006c015001a001209ec19f1da501c626084c30a1a142c2a4400d9fe60d146194007959e126456a4005801a01c42548015027a0014003801b04360e146098c19081a07745f883d307a20fdc2188c2709da16cc30b81d516ea151c37f84d10f46175c16685dc87a312a41c28c19002a0dfc5cb804f02b2051c60a809b0b3e0234230421b802a1a7c34685a7003612a41eb821b183204bc1bc8c2d0686311210dc21b09d6006c0038003000a13046098b97081a15042cd8ea30f2e1d5c3c183570b660f541e88c2708622a92230c4c1097e15f21ebcc23043710bc391413d801a01c425480150d3e1a3434d813d043617341eb8bab0b4e3154314861707fa0d2c611842f06f22ad42cf8c4c87af00340388385002a086c27684a9009e1a540ac814f07ae11846098c19172e103418985b303ba14045f881d5009a0afc5ba81790a8e1bfc3c282a90e162edc2b180ad1cea08a40f2817f03262d3a230c4a9002a13b423f801509da1a7c34a81590d1a051c0a781dd03aa0c2c0fb82bf0a8a104c19084610ea61b7c1bf8053011a2fda230c01509da12a419087530ea21b7c3d1805308c202342d9837f1889151601f803d16ed1186029805708c2151416a8a4f040e26f22a2c4610bbe0b442ba8a5088ff2e645cf803f0b66101c0ee832117261d2c3a987510ed61b7c3d1805703aa2da476c846185962b9a1ebc00d07a71a3434f837f0b59086e006869f0d1a086c54885ac86570c847ad805684370034038813d06560f4c1c28c2703ba3c6c0ea843108c215145f889b3035606c45ba8bb70daa16c45a78bd704660aa4128872104350f4e00a837f099d0cae25480150d1a051c34d8bab18aa31ac21881d71e36301c185832b0b3e31341bc8c2303622fa431883fb05f6187c535432b9756130425f8f0705f606c45f4413d80e2003400a869f0d1a155c2d3813d06560fdc217843118862ebc613859b17050cae254847f07a60cac2cc859b17360de41a58b9687a7150427584c3173e3a8c3cf86dd0f66022404683cd18890cae2a0803f09d61a342608147097e0cac5d781d706162e4c783855d0f2e1e7c3ab86dd06ae015c1688a21079e2892195c541007e0c4c27584c1097e3a8c2b087970f3e1e6c3ab86dd05da0d5c3d98057011a041c25a864d07a6) (ReplayFast.packedGroup 6 0x244c46e86f1110d2176454885d137e27ec22e890e90bb22a44e0885d11c922a64f089bf13f611744748205115126fe23b8465137d27864e088e508be2782543ce330b3638c2542c07d07510b1e1638a13149e0b2c4ac416f87ca113a0b4c16f02c605a44404a7788a22442535ca6b138211e44fd4a6b88ea11cc4724a5f8e82244252ec44f122123964728920949723dc4884a3f847236c2512cddd19b208f46d448e591e2081445848d791ae23947bb8918941b1a4c34585e70ce927ee48d89fb11d927f64ae849914ed27ee10288ac922324447ca422581ca089247bc31911ed254616282d105a625424f3c47311e127864f0820514e126fe4df89dc823b0b440b08f47023925360f082bd039d15262f78548858f253449f82c71415253616882c51299279616082e693832b4c53d820513d526fe55f820514d926ce2df8ed0805700ac19b486388e6218a480c45d1201269621b843d0b7a17ca237c47508de2ac24c7c28b131d25ae0a0896a87c70f8c7844635864e114a08bc635093e03cc08b42498e4a092213fc27f134d25be2de80e68def144429b416182c20b4417f459589ba13842ca4117822e1bdc774496d8282113a02ac5e70d261a2c02a40cf80ce12c404d80cf00f125ae0a8809a80ab15b402a408b8596022a4b3c3e3089d2526258813292471dc416780f11ec91ab63568af48a6b144429a455b8b1e156a18ec2830fa5039e227844b01ce0cda18cc31d0632112a47fc31d0b92139a263c2951ec2063426348f79d0a11423e2c4510f8a112a475c3cb0b510316248814908a5030e06280c3125117462e885d3117923661a78490918f03a413548c1918e230449f48c78182030c51048c1818a25aa45dc0290751224623a847915a5222628685268f8b038c1f947b788be2a923bcc0a901d51bd61da8a5c8de702d40ad46818cae194c707465f820a03f41f9462181d209a2158c50f167104de05a82b08237188408d8137023918862e986a90de61bd43db87c51dd2197c34086208ddf057c25287670ef21ddc377863d1efd220e66a859b19a518862cd862090d71aac3784083866e020c0f948639242217622f8ac4909f286c42383bb145120fe07e85fa901f213c41f880d04e6203a41fc27f051620fa427c84f0fa609c440e485b90b61f4c500827f1189216e42d828b04e6234a42dca4b04e2248240fce7f1c02166c6ff48179f22246a404c7c304d520164838475155d1ffe01781988ffb297c1d98a788ff71fec48d8469120d1fee23b8471155d0ac6158822e8fef11d47c7472f8c6e1cba2dbc59b1c9515f62be89110b6e2ac23f9c027004a09aa3f8ce8703111c16382820e80b305d475a4055895e19ca001c059000601523c7c0290f1d1fa603d81f28fcf1f9c3f48285050624823f4c7d3052223123f3ca7f14260a2c47747e182e204aa3e8c029066d1ef605a822c89770e8c356421d813e0872118c4d709a609745858011046109f6121827c83233b8c0c8411589760452371c2070dc5089627282248f6313b47ee43d183460f421a8c4f106a11bae27886ea83db15ec0f646f1859a1bc23d5cf131de915f6785857c811f05b404744cf8932133a14fc405053d18ce17986328f0f006c190467189e63a2a181c2ef0605039607286708ef7140c5b74771859e3e9a3b3c1631e3d1d961878edc8ac705e42b1400d817a00323aec42b1ded1d460538b5c8e9f04fc0a5809a8e9300f42a181be8e83184c7b9470b82e63e8a12dc5fd04b51bfe1aa877b07391bee016833487d3004407183e88da71b4c37d83b707862a5a37dc6d310b60ed443746e78a9a0d8a369c3c1077e0ecc42e46cd836e00e2356c515066d19fe015815a8ce3064c134466b836200e232cc50d0311189e0da87cc8baf1f84273416782c205ac0b388088b6f18547c88f928b4b16942db8a0f0182239a2dbc0c9018622e22d2c881126a03144a9458b858a0b1c49e457d9d0224747408459158115861708ec88ab7162c273408f840e01b41e2808f1d890ba635c82e88a931a2c34986728a8b0f2403e81751d19133e079811982c6046210ec5b504390a7e050829e896f266422e899c88ff16fc2f943d588fa2c4c7ed433b836200da053c345025e029a0cdc3b31451029e5a880a709a606ac0bf40a78d1a1a6c29085c716a2066c19d83d507a603542c080a70c5611861218fd0888b02841ff8fd68337171c5a8802702aa1a6c10b844504ce06ac0cd433b8982130c19d40f78a16143407b8509088b1304261833316a210260d88fe487ab04bc5a881af004e2c2a07bc52101ee035219dcbb906762d0a07bc50b0a1a0f4c076869b0a421a34318861f123a130407b43d38982130c5ec833b168d0e6626084c318d10dce26081d782523e2c461412988ba11dc45f40d58732003600680d5024e035c00680d5070210bc00a8129025e30ac1a48c0e82530d1400a40d5801a001400a8ae107aa035400a81d715fa142c1b98b0d09d60f4c09480d687a72c3458883d31fbe12a458183150d2a1a3426084bf0cea3bc4574824b15fe150475287ff0ffa0f3c3fb40d587ae03520ebc0d506e62c3400a81d716220f5e0d88f1a83af130c260833b15ca0f5427584a916060c547ef83d703ae1ebc1e984078c2e175a1e9c4bf0c9a194c25a812915ed075e286817709d6101a06ac01502aa)) (q (ReplayFast.packedGroup 6 0x22e15f87bd057501d612d81390559018e0ae820d0a5d015602a868b0e1601d40318aa513d101d647589cb00c723ac34580550e1601d202ac5110b0e1614349869900c615bc02a863902fa212c2fb896f0af9015606280630a2216142c1808b13d21f5c0be84e701b223b4234805511cd036610184731159031647589cb011723ac03ac47908ea01d2037c85905ae2102031c5110b0e018c47586930d16045c08e808b123a230c40c888b11f2247c7f788ad00de057c16b84bd05de036416c8307061604fc15e80db04da031206dc3b1011a15ac23f8c9e81b3230c48f888b05ae1a4c34585770d322384078863701b6234414a8eb501b204fc0a087bf04ce3ba43e18493091a2de206dc6370d4e17f410c878b0e661dc2062c2ef097a230c16b86a70d261a2c2bb830706160a5409f814111a217f4062890d01b604d415e88e101e218dc10c8b1481b71a6422740c591a2230c3498577018a0af439788e0818b23443498577042e04d406f81150e5a03cc39e891511b20e6a045c511022e04740b381690b0e01bc23c81650b0e25f454c80c5076e022a062c7d301821a4c345869904da09c41838eb5148e0b6409f814114aa099c10b87c31246124c24f848d1595022e2c38a99097a1a2c3e982d70182059434c80db052a0c1c75a82d90282295413380f10c6e022c10b87c3055a037449187391582127c39e80c51595036e2c38a99097a1f4c06086930d16291c06d808b14aa0b64185813f02820af410b813502d61c94123416b8aee1a64394876301be0e7431a8ac082d3161c56b897f145a2a6c14584bd02d228b4060828b0d261a2c34c8a4901b6022c52b82d9061604fc0a082bd026a11942278ac282d32a6c25e897f0d1628b40608699052a03941838eb505b2050452b826701161f0c06e86ad1585059e08e88eb08f221c208ec11708ea047423986ab0d1614442c388eb0fa614f444786f111c60b640d88306823b11cc49241178a22161c4758167022e2a4c47585110b0e059c08b847913dd03162bb839d07360c9c1a780c4822f23ac288858702ce15dc08b8169023a05ac4f3424d8042062a0b5c811040605ac43d88a50e8a0eec3be876682d315dc47585110b0e059c23b811782d21f4c4f4884d10923dc406082d70d56129408b8a61153a1bfc3778327116a117c3a08a70822f129435582d701820a0c08b808d0ddd059e40682ff10aa21c440c8873108a20ac0b387d90d66174c060824d0e850bfe406816913960bfc23b885685ff1f6435c82ff0e8a1df423b882f10f214f43b343e385a60f8a288c51111d61f5423985108fab11e454f451191d62484288847510a51446490847510e10e061c0851088e30b2c166895c823b22cc10188f280df01bc03689d280eb27bc438406380ea161c2c2869900c61f44525411b85ae295a08bc0c1023901d6035807511d61a4c40e811710ce2a7c08d847110961fec10389d882372a7c34984711096218208bc8eb00ea2a7c08d806302ca23ac03a881d0d3220843ea8207100225ec56a87fb1152030416b8e85022e03bc56447d588e227743f5892d13da276474280c105ae03bc08b89c082bb14bc10189f0823723ac03a881d009e1a6454f886f0faa20ac439884502ba030416b8117051611944e0811b10ca129c430806307c23a14227486791d601d441c411b85ae046a41ecdff0c2e380a40ec85310e114d624b8954899f20f442c407588e601d21f1c2cd149d0e0629a820d10cd01d61f1804f11d61a4c23a881d124222c44f48587125e23f403a8381124901d6345870b111e1f4c34986ab05ae1bc43b388e30eea1ddc16c87630c7a0c1c1858075099e0a5409f834f1de6245a1c0c56f05c216a41c08ecc925f0ec475b484d92b6080c497484b85c215d42578ecc909327cc1018a8287c71a2c0d983e303b60c1a410c9af040e28a2408c29104060a1444f43f381720fca406c80d1042215c145881090430a0c142881c901b1f4c4208291101914d64108a3487c70f8c29a4835840e24aa297ca81040e2742288c84b106a21321f1c5870a5e144434c8a7908de244418c83e301cd208610389b68fb31f6416982d510411f6641882d1109105ae101816b0d6621ec16a88b28faf1f6410187d690cf080c4dc4835840a20d2419c867106521de7e7820d040e26aa433c847040a2102429c9eb040e2b4a31cc6930d1618e241ec83d040a21da41bc86710a620da41cc9c91071219e4338207040629ba4e5ca7f103927264e7820d1395219e4e4820d13bd20e641c886e90a7214c102886694f323ac53c8a7f154b11cc549c8ed040622b253fc473103129e64f4881c93df27ac1018a7a93d323c410188b0939f29e410189e890772a4c41d8a7f040627ba41dc83b139d2a4e54988749243248445882071039202e5528fd51022081440549cb840e272a552c8ef1036080c4574a9f915a246c1038818952f12ac1fa843a907320e41028854952720ec42b446f88f211ba4eec47708ca2772548ceb513c70504134453582fa14d24e0c8691592081c4f140c58d261a64062456b8a5e15ac2d448eb938215c44e081b511d52a2e1368059116929ae1df83b511f1278648d8473124127063458a6b036201624dfc1c9009920fe080883e91cb06c40d582688d671acc17f48dd840a2762454c47708ca2afa094c45d0252) (q (ReplayFast.packedGroup 6 0xb2c45e420b82762424361806d110a129448584930932240c31f885e83df1b1418341af80da221448280bf102a15d40d7849309323b3431f8902835f03c476287ad0eea013c39881e103720aaa0c1c2e10de104ee30a8114817f02fc08a40c7805e1d0205fc1af1f421b0c0ba8ec305b20c3475a88db04da233445e821900da221416b80f10c6e0ab439a872b01be1cc43df87270e760bac0c1813b01121f743ed854500d223d425e81eb120e1aa476f85790cba1f042e787950ab217fc3c186fd1da61b543a5876d048e3a4c06380bf1ea20f7463f8135194507ae1e585711e9504ee0f582c30ac2242c0c1813b02ea01b444282d9061a236c45e86eb121107ae0f588a70ac2242c09d817500da221479f8907061a0c144848295117a17d42e8889705ae08046c341eb8ac2242c0c1813b02ea01b444288bd061a0b5c48485d10cb63be446d413b827606be2b0890a827723340ba806d110a04543618fa11d863ad444b88bd05b209b446d82af04321cd439b872b0e2604ec03488a71d960ec406c8904830701b444284a5120904ee0c1825704b204ec34181ee80db01b448486c30e1501d626984dd0bf101b60b982df05c6242c03688151d86019418281af052a22f4466807511b603ec73b8f4f025506be0b982df1e5a241c0368815035e229c17188970402241c44b85250c2a242c2fa85d10a7636920d7c17305be0c14761868b1e5a241c30a82e3121601ec77c81f9117a17d42e888db035e0b3444b853b0a4a38f2036c17305be3cb4483861505c6242c0368ef911b607ac44b820b117a17d42e882cd1b0d07ae26388cd117a01d6166807480db2414385868702e60b7c1828f2d120e1854171890b114e0bbc2bd820700da0a5445e85f50ba223346c385fd059a12e446d8f4903d501b60b982df1e5a241c45382070af624143858689078a225c292806d0b46233424980dd1dd614ba379c2970c1218c2298c52b0a62139a364c77902b5038617a80e10de6182413345399e7604aa29bcf090b4d144e3648188856308cc4fa41858a260ac40218bb5172a061429b853918420bcc350868f05ea0bdc60e85a70b36270c4dc82191361144e3b182b100862ed457c8b95030a14dc5b982f305ee076c0da8bef05522612158cb9503761d1c0c28b730a7230845ca85370e921c2438181bb056230343b38c11030a2dcc29c8c21172a14dc3a4876b0f2e150c3508fcb183a144c1cf878e8ecf06145b9853918422e5429b87490ed61e5c38686d10a860bb47e583970f1e30723b1cb9503761d1e0d1874680af00640868056830b14e461081d315f207445f78763030a2ed23b1c2f305ea2b8c7f08f75182e30940ae8b22830b07445f782f705e63b3c6088539184215041898763184a08ec2da81848ec714e46108b950d421a3c1788f1b0c4e06c460e85a717aa166c17d823314251d1e3138c1c8a7314e41618b95028a053417b81d503be2dcc29b8af90e8e2ed47f08f75184a2c8c0958245021a24a23a3c1bb05e60bd417b82a9136a09445ea81b11f6d1d0e00980d08a7307745f74537837607945b945138a2606d427d85370a721b042d5473d8152034a363c159028e130c04d86d282f305e401e86c68e7309c41c0405180a21ca631380148ba7169c1bd85ac87bf16cc1ef42498fe206fa03ac273043218dc2e982490e521cc403a473382823ad2397c60708951cb62f685e509cd1c5678485ac8207040c38a472592f60f0c415464b82ea0c12082c1050c960af2197c58f065e0eb238ac0ff002d191e321864709cd1c4621483248dff090c3d846f5836a028a2bbc4b30aed1bc635f83068ddf15041ab46a78d6a0d52342c17f0c9f134c75745a185ea182435144b98d6a0f1425c87151d721c4c3be87a50d0a3b1432785a0805f00bc28e83368b8317142e086a28cb71a9c31b82af146e196a375c637055e28dc77446e18b7616e435146b98a0a17e2359c6050c06139a357c6070c511ab636180588a231a4c35f856f0a210c0e35d867280db1494357806d1d661c4418146ab89923cd400144518c0e114231cc5190d4518d60d88ed28c4321dc4194027802e01fc01381f88c03213c1e183b51085161626e802a8b07008c01483ac8aef0b942ba867a8ad71a4c34385a68a7b12bc33d452f81d21d0474783f3101114b603581328a53060c68945179ce635f2288c5a70a5a14a431d40a7814e005217ec6b70e8e0bf2237c6c10b5911b64ab8a7d093e29ca234cac915aa127c4bd44659bc20d2c6ff415d80321baa093c12702b91056305896687d3182c1f443fb8c2618821f9c51d0ffd0616278818486370c6c7b443b7803a2e0a1d2c61b0c3e369218bc011006d037618b80dc82cb0594209841519950e761ce8e3f068a39221cec34b067a39621cdc33d06960d1c72c434f8f723c3c20a83fb1a15080e1018aae864f299c4a9849914c90bfe28a83a50fa108260a4848c83fb07f410489da832f145c0cb42038406241c12dc455121d080e23587b6833311644d1416b8a82150c6a1404180822d7a0b4c987132a08144cf41678a2e06620b2cd91082e330a0aec4251e3104e62e483f2823b04746c9833d1b1d04761a2834b1b11045e3fe83bf0de904563fb846f120a11b448e40f3948a09dc48d40dd9202241206dc069071d03663b38781055d031630086e115a5) (ReplayFast.packedGroup 6 0xca41e783d3094e128c2b68ac887a712fc1d98972879f125424d849d12fe15b44bd43298652127425f84c312be128c54a4399842e0b7c25f84c30732127425183b515290e6610b82df000a0ed4194c4bf0986258424a895e85bf0e6416f83ef081e2cec627841b06510e662018401189e0ca61bd8c2685bf315c622841906f6306210bc005025a15d4221412d800a12fc0968b9d12d104b625f84a5093e2aa2092c005097e287c50e8499126d03d61948a2281bb130406e40df8b6216cc2da83ed177d001600284931d61001639082e507de1c8409280bd01be04b424d80f5079e28b416f8b03000a085c5ee84c11586115c2078ad70c4a315a10bca7d0506247a096c0f501be1c842498147029e12fc03582df05ca04b45138a73042e0a0c48a4217897e289c56685d507de02f410b83f917ba2c0c62b86250009085e26084bf1ce103d606f87210942125407a84c1097e0b9455e40f588aa037e26084bf01be2aa422d8aa081bf1c8406f80f5042e130475e8aa6842f0b9439040f585ca2aca06fc7210586124c2608147029e125c551806b1dd60b7c0968a53143e299c3d680df147a03d41e98181017a085c1cc8f430009085e2608aa309860ca454440f582aa1a6c135821701ea1cc439f8f8312091ec67a1800c87a7130455184c31512055434d826903020ca41e947ad85062412390c4931da90f3e26084bf15862b341e78ab28bbf30647fb8bb6838316d427886530a86177c3d7876b0e4207023a4c74901c611323d4c93d093e289a3d3c6d512891e966848d008f2b0f84226467f805a19fa35ac6b51cdd1e2e0b8806709621e1e3b9812c8f03021400b477980ce1f823a4c44b0e82182c116420b84161d223b6c76d0f3d08c634c868b0c5506a60d4823102fd18e6057842901a50c6628a863885c30c64170456f863215ba3bbc3191edd14c618c85308e5b0c6439646478632191a29bc3190a6d040e18c81028a730c6429c40278632009a3b9c3191e751ace18c86b28ee30c64760476786323d023b2c319107d1d8e18c8f3c8ab70c642ad40cf8632033a0e3c319038d01e618c807883230c640c846f986321be23a3c3191dc51cee18c8f548e730c64784473786321eea39ac3191d7518ee18c863a8e270c6474146b186323a122fdc3190bf5005e18c801689cf0c6427341d783ae1f4a241c5c509060fd2342c65109910d462d987a90bb20d42256c4ad071d16b634985ac8cb7053438944f585f2196a078c4f501e111c60d5868480ff0c6403f41298d6204a2112c60d04490b161628470895b0e5425683628e6701f43af416d8d6a05b2184c26504c61a240a083088e570a6c375472784ca098c344873284fb007427a827c896f3c3425b47158d321a2c31446e38c0a147a253c49d094e128c56642cf859e285a35fc3190bca17b40c8416d82da0f1437145d78c1209a2272c6bf00b1138e19f8cc2850f0a1c14987d287ff0ffc72744df87f233fa26cc34d1c810c6626c87150631136622d831989b20c6426f847508f2200a26fc3190fc611cc3f244d98ff2139426c84e309be11d42eb471588c61f8a389c14f0d451c2e30482648e0f18bc3e946f381f60ae232ec6c31d85196e32e865a8de312c421a46eb8d860c1a366c4f31d411b162188392849b143c12643198c0e0c62354c1b51e351a9e6778cf508fa33ca341c0730f8602d42af465d85aa046232dc11912a23f1a32cc47908e6230a186c17506190b6e16d8f148c7f09a428c8613169118f608089be8c6f0f245f545ff8a32181c5a442b38aa20acc0e7431b89560c6a2fec5bd0bf11746460888d019223122e7c6870b9516de35d86308903120425a45a389aa3f122cfc1430d1607da294ce9f0e0e158a1e3c3c70a5209dc1388a128b3b11ac55f416f8c0e05ba2c4c6990d1618c22b7c5e30bd2139a2acc2df1dcd14ce299859f0b6d14ce724859d1ca514be36186f28a53231413788ee8a4b0d6c3af451184e226ea25ec2d714a112e67398a8687970b9c0f043c79402234c1418a3486ab07942a18659001206fa177c76500363d72175c73910150b8e303844e83fb07f44e3820114d10b86360871485932a5c21e42af8d1225b2156c06d11cd087e34486990b590706154821f03810aae1dd88fa84f301ec0fc416382c612641aa42598c26231a12bc7731429091e0e586490581037e16682191eee3e7c06f4211873e1bea105c7090e32084a0ffc1a30b361434275815f03ca1c2438186cb0e32061c2938279042106f60f18748835f135427085f8832f3b5c2f9415f83ca1d2209dc42d0e450466164895108e2251a078c4190f0d02fe2608f32811f16cc05081bc80db241404789070276242436180bf102a15c41e388f5077603c40f786cd027624240478907120a02fc40a86c30ae20f1c47a83bb01e207bc45e8297119a046444b806d110a1f7c0af85890b4e242c453819705ae07fc294415f8d8614442b78ead1e0217a429b4119920a023c483813b12121b0c299829b060e24bc078408f920a01b444280bf102a057c1e286b501e2082c04786a7009e1e9c45388bd1df2236c0368885017e20541e2886b12160b2c078813b12121b0c18381af052e086446640f180da221417082d9121622f443588da811f02fc40a83c500da22140af820b0d4e023c3bb88a70c7a3be446d80f10232))))) (q (q (q (ReplayFast.packedGroup 6 0x17066f1841f1c1d16d620c8ce2835306a419b45af8c22183427345918c8e040c247458d8b2216342a7c72d0e290fe62a78070861f09e41fc402d805a0c3a2d5c5fb00f201322d0c34b1b9d13e627c861f0c3638f22a5c54b1c3a0d1470b454b867a0d2c712452b8d621bea294c765057d146e359862a89f70c1418381431e5513e66ee86171bb10c4e18883131c3d13de12087d2804f004401344e98d221a1c31540eb81d60142268c22709cd130e0ba809a8983194432b8d86897f008c45d44b78a06109c2fe44a994063d42253ce5f1cc2166c6cb427f8fa609fc44f44a38cb21f4a250c04900a11276081848c82af05140ab809a88ab0efc22a449b8c8e122218cc025063200d224ac1110cae2502235c83708b620e222bc771116911561d98a3a873305dc1cc44499c0a043c6474443803200fc2a08fc087b706d4769400b8eae1da4377800b07b5105e358844c87fb1a74347862c81cf181c07343f9806a00443bb412f825e08b21f7c3b512c1066e1f783b503350fbe50d83bf14310fb62318ac287bf153c1b143dd9bfa375432b8e00879f0adc0e743998a820c4c27885b31d4e3a821bac7c31d523a6216fc4f10a820c4c23e85b30f0a13443ad86cf05bd0dce03c801707ea017c1afc10306be0132194c09b0e9e02ec03c4327820203f400b431980d225aa187c4491ea5092e77e854b071d08761dc88188437113c07180d2842f011c0284005800a19fa0d4c0050631066600286c88303001439e40e1800a03820adc0050b81056600286e082ab00142d0414f800a18ca097c0050b85048e0028122825b00147b540b3800a02ca07bc0050e7503d60028f2e81bf00143e540dd800a1eaa067c0050c45032e00285ae815300140544071800a1a8a028c00502b500760b880ce802b005400e899d08be266200ec46b0331005644b889908aa226a006c0050cc2199c2b2851b09cd0016313801506960014028801d070a0074096869f0d1a16ac0028051003a00341c3812d0d8d003600e800500a20db40968071189e313461b84f10a82032c0068c44819701c400e812d189e16cc0028051070e2c040978c2b08820ff406e801509f210bc59580a10032032c1ee40dd803a04b4097834518550036096812f18560c44006800500a212a47fb84211656037c5de84f902f6005407b87c91679007600684c109862fac607801d01ab116c23a88be80e3130448880d50c4a01c206ac3ed000a014410d8c19001a1a34260869b09860dcc3e986310f1e303c2208399117d01c61f68070819702842d983f7001a1dbc3b486ed0f5e085c06540a78b6a094410e867d0dfd01c60538014803b003426084c301ea2862006c01d001a0c3c34f81590362189c0e880cd0ea207dc327401d861e00343d8815501aa007434f868d098212fc06e8baf171a105c74c8b9f062a16cc0d8862703a23b4c0ee801516d210ec2d38bab0a8601c206ec1a9029e06a40c081590d3e07e406a800d061e1a34260869b0362189c0e880150c5203740d181e5131a262c22e8988835318d418740dd861e1ec406a801d0d1a130434d84bf16d63a640d886270876005431481a3079d01c606e80f7035201c43fa859b16d106a627580f70f0603763a5879701ba3f2c5cb414f861e1ec406a801d098212fc0a78bcf1d323bfa0a7c155003a102c20f85de825b00141bc805081ab0014028813b061e130419480a786960c9a006c01d000a0144053800d04363fdc5e7400d814e0c3c00e800d07ae2f3a006c627001a0f7c053812d01aa0064086830f0f6206c41eb8ed31d222e246138eff006631aa096c0150d2a053c00682bf014e0c3c002805103620f5c0bf8e91162206a42748c6b0ea20dd4096400d814e0c3c313801501aa0f5c125830f0f6206c47698e911dfe31ac006859b175d0f7e18783df014f0c3c05380d5048a00540d88ed302fe2fc4269833f0b8e2fca053c4fb1e3a0c3a00ec01d0472055200ec0a702aa08f400e8bd307bf0f5c605401d803a0c3e394852107bd00760aa8627002a03dc11e809f02f61a7c0ac81b107ae0744769817f03b607dc5c48c2709a62c445d78471007a0c3c00e85c716ca30d40f281a30042144a1f6c005027601420aac62701a9029e31380a6828f10c47a740a7814e09b434d8155030209a434681470c623fc2002c627000a0f7e34684c10d3618c448843d58eae1da41ea43d98f52129424b893a87a701a401c43b784e228ca1ccc47514450ca600a862512210c9e1a284c109862fac60742df8dde002c1ef42179fd21772002c1b1000904b65d78c431712166c0f28528824b20c4414849710550376277801d064100366138c6b076e310a002c7cd001a00142498ed31e3610f2002c329024a037400284c107a60354060896908be259206ec0dd097e0ca4002868d028e0fbc75a832707da0e6416f84c1098614ac092833307a60a0c5eb833d17b1037606e8fbf042d03761948217025a178c06e8329000a12fc1ec43ef87da06cc1cc43ed833e085c27b817e87a70ca40028fcc87330ca400284bf07310f3e26084b713410e66493899d0932266a194c3f9042e3df400282df1832106c06b8b2c85bf3b9410bc68d0d2a124c09682170ce504b600282df025a110a16fc4bf094e0b7c24a849b12fd0b7e25f84a712f212844b94217800a12fc10b82df0732) (ReplayFast.packedGroup 6 0x3b4c31381370976036409b40278b1a09e200aced31e36189c0b4816f004e0cf401c80990126031c20f862f07ce1c5414e82f10d8618a406e86030c0e09e42e1834f002a04b4100806d13b2117c4eb41698c4e107c01c816f061a009c06380a30e8218243178715067609741a0827902d105be0138114826f0a9412d40279e36189c0b780270c5d037e34e868f0c55036601c829d062e3e1419e8e9102fe3f9409b40278c4e009a067c8c910fa036445b402782de009c361831705e2033c78d871501bd033e3618f1b0d5d009e0b7803901460cf420f829d05ea1d047c28317019e009c748817f08e204de38984d7026d009e2c68027038d033e3128483059207f4067416f92223e140b7841f0a7600e405188f70d120164101425b8146080e14081a482df0a9417882a3067a00e404c809301461d040bf83d709ae059621d843d016612ac1fa412d84b6080a06fc1590591031e7c280c7062e037c0b980df0976037c01b8029083e14ec1408d73068a35a206fc0c7062e034419e80390126026401b8025025a05bc17880df023e0c2c34486c302ca0a8a0b7c0c7062e034419e80390126026401b8025025a0a9414e860902cb1b843f940c79da63c6c242816f00720cf41e480c702ca0ad4356862f04ea0ada15ac0c7053a1b0c15a8beb0f9a047219dc7f30675031e19e80c717d6189c08e42b58c0e189c31440c785ea03a474780c70d8e198209bc09901260bd4304826b0cc204dc11782b503c112163138f1b062e05bc19e8039013210f421d862f1f6e05fc19d84d70052009406f8451090905be08a8f1b02dd0a1e73d85bf016b02d40588659045505be769841f0a76153c151843b074a04d43e9854d050e3f940b7889c8a9f0bd419e80390132024c21e843b016605fc01b84d70052037c3a08485890a0fd2143c28704e2264a2a6ccbf1aee08f46ac43df806634e20b9c2f101a205cc1ef8ee68a231cb42b784b489771f340bf85050c5d0fe62a683f8895315342c7854e87bf047c07b43b380fa130a19ec6271da60cf218ec3df0dce055216dca6b11f60ecc48d42918a8612a2142c17105b50a06140828509760a4418e44bb931e265a24dc49b0a22362a24dc34706963662057c0af01a10cf6051828e843b206c10e881284fb1b0c304827c834b06946f2833d1bd906961a2834b1bbd05be0d28d8f1b4a33240b78d608497136c26a824a88b3195c08986aa834b06946888d15196205bc68d42b79ace1bd419e8d6884b70adc12d891a856f11642ce41fd89ae1bda0b4c1fd02d101c60e782f300e20adc330441d998e10746ce4481805212ea1f3c6910d0e18a2082c1051d9d01e603c84c285270e543678480820b04140fd427b87ce126a13ac29304ea28c413d82ac87df3e6c1f7897a8e53051409543a5874a35cc30b8d768777258c41683bb12f51c862ad83ac8dff1d1c0fc46ef9ba2376419f8dce8a271a44349851e88ef16bc3b8441f83d600e21a0c3f706810a5e2b18e89168909f614b8a90801b15cc00640a78486029a0e0c23b038105be20f827c8067006c01940e381c605ba094c477025112f60bb8512811f102c04740fd81fa12f2125c4e104951b3e1c783630d9312ac1ca40bb8b7e02ea135c7f304d50b5636486cf05a60b5449e46ed8e26099a370cf630db11b3e50882d712ad1b264bf8a7d05a228b2363c5c90cbe1f0a360c5af04d11a8e0e889e48583072416043b7876e1a7e34f88c304de234234fc277050627fa25ec4bd057d014605a805085270a4c44b428d8f663cd47504275851a09d446640a580260404052458b8d3e162c50882cb1499162e2c582d114111a7e4ab858b1295082e0f2820a8d3708a41f4822a8cfb1d9433e469591da118c53644d19116118c4b844bd8396134415e42cf859e281a162c2c50979089e0e482bd044e17ea346c6b1089d19fe2fd86b10166114a33ec047039d120e241843c8ccf181c2db46618132024c02840bf817e01c205dc5bd0175016e02d80168abf1a4c33c44d986c2139a245c9b31b6904c63b98130873b040c245439b82920134389434187e20d3a135c2f50e26005c02880b504d50ca64b5832885c31b0410f82e109fa18aa149c99504ee2642075c0df01d50a3e1ce839b06821362144c34706963122140c287051e0a0414488f0851f0a3c3e940c981c60322147c293051e22e21f5c3eb0abd196617980508c9f1a2458746498092040c1b14259864a10bc1c840c7818e0962142c893112a0a1444e4483890610ea306cc7d18ee0cfc63c44e39992138c66245098a12143428583371a2d14461a68d8e812b23b423c8a7a81230254048427f84fe08dc1218cd084ff341c11a8dc284e71834514415b84fe056c145851082b709cc45840c987ca1132048c091015217ea061c0c310f6032444f415982b2056c21d4007800e129424b89748a63191432485308c231a44308447388e611d447846338d3a054c53b4535894a14d2311c45b11d109ce13988a08c2315542d7460f91222782306c91b018225ea2fec0310675177e35e85a68bbb03f402880b1058117461ae875e8b5b1a1c2d6451b91821744483429b8536146a013c00f004d175609a8748876f28441db88ec817f02fc30784e68023004401a45c79ca21a2c02c45c381663bba2e0c61719251206240838e8837170420d841d1bd1)) (q (ReplayFast.packedGroup 6 0x1f1c3bf4057883e112a01bc33b01b209a2004c0890069000600081dd1b9a074469f854303b6320c6b184cf1b62189c6e581ff1f96347c3cb84710ed606f2000c0010c4e372a000c001190600246de8349067e370c59f8dbe801300046418d6303be37342cd852100120df42d44009899e36c40008c83001236dc6b182fb03be37341c38dc70cf6195c540400983de0c14375830702821a24133885a800300046db80891ac602346e186271b9600246de833f1e4a36fa004c6271b961c8c1bd836506f237346e08dc709d6166c2a0803f1d421e5c3cf87570dba3f6c02b8dc50852335a000c6271b96133c6d88001034e358a000c6271b9636dc2678db1179a2f2c0008015035606846b18d1f0e2e1c7438f82fb0a1a1c0436e87930f4206240c585b503ce07a412982551a7e07546e684eb0b363f2c00185270a7e042408540019b6e0024000801f00a61b5c38c80370343189c6e584cf1b6206ac6b18d1f05f6068410a8d3f0b3607546e6410b821618743c442e580d615dc2ba85d505ca12cc79b8223026616dc308842b14b918462be8fb9089d182e01f86711e6a3c9a199c333147e33a22f0cfc91e050f4e03583d30725018630480610446175a2eac1b50ba9176e0a687288bab3c6c2bb43df9aea31d41ef8d668af7251479a87ee8af315e42bd89d485430bd407b82a088ab1d8c00a421984322eca08fc0a9023e0662212c4251f710ed622d8a6286170c2c45f411783d60f1a079c1eb05b6045c13b845503d60b6c13b83b501e5107620a841c8ba3297c45a45cf8a1e00842da42498a1e09222afc68b0abd0bae17586208b8b3db41e645c18d12173a2dacfe303ca1c122d7cdc91f7a39a22cfcb7908f20c5a2cec43906f210ea260c6550982369a25ecda10ca6368a124c1e500420922188c31103ca008425e45158a2a2aba28bc15f1a6512e625c85168a6b18bc2db85f8879f011c32d8551079d04a650781291441145646e8a6688a70fd422944ed8d1e3d62268c5eb0a79132e7058ce5021e324a203c4ed080d0ed61da8a38848f0af412384ca898b14d44fe449780260f94346448d8e821752097c48d025d047e08f80d08807145431043eb82a21142158c25105610d566b884c51ad90afe1a28d7881fb004c07e81ce84430884268428583460d5207fc0ff07d501960328284844f089c15f42e185c216a214dc6c305350b7e20182de862f0c5c4be8983092e25da1e2cad715b20f1443c447386761b021ffc3070b3e0c121ddc307060a1a2c79841518292054423943b987760ffc1e283b88227163c089811118d90ee61dd83b907fd0c5e18b84a509322b422c7ccd91bae043c642415b82b6216c103c207101d07de19d826680ff01fc3a381f68b1b1a643b843f58d120fd229dc83d0c36187c73245138a76144a2c2c7d307cf0f9c512456f9c1e185c705454f9aca35dc11d8d588a7714ec665823f1b0d14ee12082431981145641d828b1015144e6b28d77048a32fa27ac051045103e607c804c883b1d7c1d4858f06710fce2e480b909e908361068834875710746cb408587560fcc04244f58102156c3af44df8fa6148c49f44d19cf2005a10dc60b0435133e0d880148997144c27344bb9c4638dc19f8e1a895b02041d644ab877e001a248c491108e0f04514449187860efc422448d85e608a2242c1fb0837005c04085d084b714545a441d7830204aa094c2051359020e0ea802e80c7018c267402f9456121401784d30105046e0eb825b0252046a1d3c1d5170d0b36087811319ed0b2e03f81f284b7096c4c182cd129d046e20d82cb02350c5e18b8ad682cf241c40a820d055902ae0688f8901560ae2042c3a9074e02140b34485945600bc39b858503e507d62c681f4859f3b6c7c042c585e20bcc08cc2cf023213d4162448389a211d422d8886859f13d41678118877b1c84369421d843a23e41de891a810302043c043b98772209a239c04d0d61117e0868cac883f1a2420f4139970e04e415d82b90b8a197a20fc6910d3202fa20dc97f059a252a1ffc3bb10560ef44b043f58d221a6434e80be85130a240c240b5816a08b21f3c3e7048608dc66743e799f608d46db424d9d3a093210bc63b0ce901be16a83c100dd0116022821687a73b3c0f0439b8d02385432a8e0c8733361c6c286511b0101be3ec806f10490e3e20d8cdb0b6a33a21a0c50d07310cf611e8daa867705441cd4333847609146664317893e2b2a186c69508ea188a06ac69f01aa11d422d830b84de233a16bc5e70bde139a030c0610ee10b2623a8ad6856f37d430b8df884c700bc13142b588661b12155c2370fa5098e1fd83330df61464134402d84ca00b413142a584b20e3a151c5af04c90a7627784f31c210a4e2f084cb0bb50a062e08c9684eb127c434426b83de0f3212ec051045d0256239809484b70b2c16b8a5a84071c040c342019a12080420884de840334241ff87a483fb33dc0e3c34319d905ce257839482df045c16883ee82d312b414941378c7a005a00ac3d3002904b60818490824308741e282aa81f7191c24640f78d3a1a3c31440dd85ea01447bd40d98d321842069c4d31e2d031e344830680db005c028c0b100a10056769806d05e2005419e80391f0a0c5c7f28093013205cc07b80d101a6048408f80fb06161a2436182a304d61b943e1843480db) (q (ReplayFast.packedGroup 6 0x33d46608557099e15d40ea8cb900c6010418383050ec21a94343813f0e1e1b7c247856300a6001c0f281ec80c700fc1cb8cc1197228ac020883900c61d8425286df1e4d00360218ceb19ea330404481d51972052c1c1836918de04cc677801b1ea21b5436f876b0eae1d4c2b18b4501e2079423d86a7005a32d42de800d000e2de410284cf0c9611d4236414b99e2051631382548277072c0e484768213070c15c814b021104ae0c782ca81ef05b40db40df9b3235b46ce8461198d035e7c68aeb1115013e1b283ae8087010c350868f07b6174c02183db099e1a743478631009e3c94319404f8112010c1ed84cf0d3a1a3c31880f7033e037c02781bb05ea0bc445a806917be2f8c0ab8af106f62f9c2cd84590416035c0e88b6c81ef3b4c02140df808604ec06f80f70086054c34e868f0c5a108452e40f783660bc4150404f809e133c5c740df8e46010a027c37305e60bd406f8b8b1266148406f8b8b1eea2c5c136804e81bf010c07b8fb30a4209b45d680df0c320aaa07bc1bb04a22c5c290826d0d1e0bd434e86310c3e03b446a404f809e2eb206bc2f505e22f44602809d8b360f1a021c04306960612027c0df08c1010e02781850656010c3138b7f03a62c1c17b82f31d9e30f434b868f03aa318404e864d09da19d43058431020e035a04ec32b0c4e0bcc60082f10232061419580430c4e2dfc0ea8c6109e60bdc1798ecf187a074c583803f18020514083860b034e08541fb81af0bc2073a027c32b0086189c17b82f316fe3b3c61e81d3160e30040c282f1009e2cc408681d518c2182c3268118809f01ac2ed404386560bcc0a2814d05e2010c027809d1722094c5d4409d81ee06ec0f2804f00860cac0a2814d05ee0bc404e8b3118c2077c0958b07099e04345f182fb125502760dd81e503660ac459a809d17cd0ac61798145029a0bc4129c1df025615d408c40f7865603da027c32b009e03de3138c00809f06ec195804f03ca3dd417982f705e2189c5e282a9137a133c17d8be2809f3dd40dd82f305ea2e945c88b8b03660aa41588b8e808706e41958557008603dc0f040438aae06e419581bb05e60bdc1c081b3174a300459881e506be013c021825317890e062ab81b9065606ec17a82f706e607941af804f00860e0458f8bd11766094411a89a6870306ec0f282f305ee0e0458e8bb104a708e4129438183760bd417b82f105f602744db825116350dce3138ba486bf0784195c627030a0cac00d8ba503760bcc17881dd03a231845bf84f302be1c343b586dd0f2e25147d787ee8657076c583430387ea1a32175c2eb0222043c64e42eb88be38da149c6530992176414942db80320a32163c08d05190b1630b8407099a149a048c0f701210b0617985dc84f7137413d410182020b02157c00f06bd089e322822684f7135c13d42958bd60c0a144c2630e8109d62b586bd0ce6179c29b419d833a139c0ca822c8227044c2c78c91021a338a133cfa91d9e0e7203dc07b0dfd097e2ad8732817f15cc31d80be8337189c24d416f80f60642062c25f00d20ec44b5801500620314079c44f089a146419b40c584ce00540f5806907621d3c12f8627036203147d0860701e6199c3178ee10a0a16f40cd8535026a3eec00e842307de1a8c0b7858e818b07ac062847905b5099e00a8069076225ac12f861311c9097e0f582db08c62a3c1df8a8c84ab33ac1a48cf6842719442bd40879eda14740434203873e1f42016c02d03d609547928d04805b189c686802d069a341a016c62719963434016859b1a1e0dec1a58d02805b00540d581b10c4e332c12a8d05005200d4049848103f202246868cb70a1a33a40cf802d197607944d88213115e09c41018716805b00540d881ab04aa341401480350132025c67481d119f6192c29c83c7058e1d9c01642558c4e0d14686423b833e0052112c1ab00290866646810f19bd08363588452800f001c23441f1894a09d20f4c305055e0c1a0e0c399098212f20dbcd5b1b0e08dc6b240c7852a3b9c3a18f89052a031c37640ab8de602aa0b6c54f046609040004127844a08ba07bc1db02da07c40f481530d3a0bdc17881b7024e113c42e83fd01ee06ce0d98fb6836f06dc0c281e90382104c5d641c182da013c0db804303a608345c58b9116ce07041c58ba8841b07a45d6416d809e06dc021818503e207a434b82f30d1e0bd417b82f103a6076c33b806902da0e0441c806303be188411d84a5041a01ac1628219104508ee62e8bc104762ff2106c2f305ee0bc4252820d07c630243288c04841b0f4c106416d8d1e1a5c33b82f305ee2eb45c58ba116ce2e4420c86550552070452b885114b205b44e24253855226a20dbc01504a609540f4868f0d3a06dc314425583d20ff4129c11502a61a742148a5c842b31943298c6083e31a84347862713ed07a6350868f1e36077c0f481b50b4d07a631381df03a6076c1eb8fb303d2025c14441e985ea39f40dd82f305ee07a40f88bb117c62f9c5b6840d171d07c634782f50d3a0bc47f541e985ea0bdc1788bd105d62e4206ac0d50619079e1cd8ddd1bae19446ed41bd838a07c42c641a780360caa0d0c03f1f610626059837281eb0c9c07a406d9e22012c036413780a2062409b825c831738046468dd51c06337c0ae8dfa8313014412f84a1002d042e1938eec8213) (ReplayFast.packedGroup 6 0x640878184808313c40208c911be600642a083db1c1615bc2cd8fcb051a1e6404486cb1df608ec4448d2680830104645813d0dbe1e84342859b07b637d209ec7b501120f6c77d8df5056e08ec691859b0a1a06f2020c65109e23a2c3cf879d0f321b743d186cb0082043c00c8b408083194427883db1926166c09e804082bb02740ae8c8f1c12381422484431be10616328818482bb0274050840b02ba383464a8df70032081e087819282bb02741ed84f102ba382c6b88c911be6166c00c828d01123bec1a08d2682bb13c42d9865102ba322c745876d053d057632884f10816028400c810f0af6057410383d51ba607446a142078daa1e5c5a086851ad6166c6fa4139813a0de4707837b1c2a0df41ed8365192e384c6fc8019021e15045a086df0f423f2c6bb409d8272082c1048c6d040e337c290809c8413082c104834b19b50826103837d19bd081e1d88207042a0f6c66d41398412086466f8cdb0272082c1c18c6d06d2337401f837f09de069c0ee8112827314041bf8ce30706336c1fb8401071e33840ee8cd9026615d40ea85f102721bac08c421999b608561a4820b8c4e3392104c37b07b6081a04ec09d19b60d2c672409d99ca339c275836506f233746718541002a067c0d58cbf1966166c7e5850d0f2e1e643ab86cb1fb6149c04e8ce0840f33941a68cde83fb3a5c0f8c26d0356115a0f6c5711e89076615f8d8280b705c479c805b0261075e0da856d0bbe152413a41c78a623b820e1c3f107f604d20dec4f10a4e1e443cd868483770fdc091834e836f1cbc2de87c483673eb45b141ad990e0d2c64941a98a320cc424b80168347008c1d7419d83d63c920ccc0ab08fd064e1ea86d51681049609281f110da1264439418f8fa624f422e893882ab042404980990eca0512055c66f0cca19b40c982950e4617a40ed85bf0cd2063c0aa855b05ba02ac1c94193831e244474782dd0f8502ae33786690b7e08bc34180aa831f0b74499418d843237f20c4c10f198d02ae0098363063a1354055418785ca0f5c2bb418583423a2a04dc09b00fa03120c0cca90b3632aa0bcc1eb02b2078c28a4005800a0cd20b6c1e302b3056400a416582ca233413788bc82cb0a0c13b89f882b306ac08a815704f2189c3458699036218c20a3c1d1028d055e453847513b1054e7d08014817f171c0e8864a8087010c05f414f808606220a6c04302c904de0218136808b010c022411f8086047a02bc04300ad052e02184f4828f010c0eb414580860972028c04300a1048e02185c28217010c33f410980861982075c04301d503fe021815881fb010c0d4400580860012078c043033103be021818081cb010c09140b3808602ca065c0430e69031e02180ca8153010c05440ad81de0f8410440ab80263d342fb80ff06c502463a38e50810b3d7c0c681bd04f101fe0bc87a680c73b3c1b581e080c3072400b40539b160f5c03081d100a63862030cde11e36353403080631c32076c0ee8ca11c9606d42c08e4903fe34c2030cf1b00c238640ee81b50a6501862cb8d4d1bc23c6c16182fb00c236e4154823300fe02141ff8109140d02160558a0713521cac325820680ff031c7af8a070c421c6c15c80910e9d018678d85050b7e39f4056814700fe018400780e5032611dc3048ed10ace3cda030c147015a39f42df86d91e361414193810b1e4226cc0ce80611f11018e78d850505860f5c6f0806305f616fc36c8e7d015a051c0638e47010a353403f8b870eba391407881b5043e16a41708739029e0b3a078c043139a29d40f28d3108fa09840ca81931c86139c11083f8810b1d9c0c9813a80c736e41618de105f608cc03181b503de16b42d481d5057635341548a0680c7284c063872b10b5014e6c581d51e360b0c0da81b10b023d142998de11a620bec0298db904a208cc50083091425014e2c08f1b036214142df86d9027639f2020c40f058900360318ceb00a633040428cf1001a33e42cd84eb00c633ac02083651df60df41bc8cef196a31bc2a08ea1007e068c28687970f321d5c36583570a4e1a9c04ec77b0c2e00b2042c04106863c9467640738ed61c0414240638c4e33dc19f8ced0052010401a405d89ce073c32280fc8083189c67b800d19f233042cd805d005a010467584f303d600540cf817d036206ac66c864b196a18641e3850d049e149c3c687910ed61c043cd8285030e1b3465c81e319de04ec767405d80c601740f5800d19f20f5c66c864b198201b62cd87e680bb07ac0068cf90cba3c6c660862719ee166c1eb8581006233641e386090ee21c2c2eb801300ba01dc039814103c201b431e40418082018e3138cf6808301a40068cf9008233c42cc852103d6018c0d581b112d6336432583c70c7e07f2031c04119e2028c0e34041808233b40068cf909d607ac00a8365036233040cf81ab19de3364325859b196a15041e3855d049e0932020c1eb001a33e41e480150362330466c864b04c60272006c00d00820dfc6784041828a0e14006c00d0082014e1ed8cf6808300341bd834d19e100362b88cf5198200340298cf10da601041bb835918de04cc046857509561c940f88872808300340298cf10da60e5c6608cef071a076465c80410ec21c3c2b181e5196a02140d6825480a700341d8838306d20f34637813319de00fc675801b072e)))) (q (q (ReplayFast.packedGroup 6 0xfc0d983cc808300841ed800f007e010406286d30c9e2d8a020c00f0e460f6c317842d086600342f584271dc2375471780ed008200a4792849d00b62de2020c3db014d003e00780410e4600fc01a864b03d610cc214842f07b613e402f867b0172079c06f8e3900da38da06fc42f006a016c488831702060c6a05cc2c91249017e00a819f044a00fc33d802107b6360c6c381c11b0a36046bf8509100e06f416f84b906ca35ea007c723008200a4214800f082e2442020c05f0052008419a87230fa206a402080770069017e0208023006a024c05c4041804200fc39180df0052098c19a87d1035204d402f864b116a010209acf2501bf005405c800b01be192c2e8411189d6166c16d40df8172008413580b900160f6c0ec83db007e037c74b81f11f5a100a06fc22503f21a640fe40b987b602e4053c0a71c6102e601083db007e16a405e4081875212a41d64021804202041b283c9009e00d2010c081072e00fc39186990d160e8c1d08587062602e41be855b06f216c413d8a0d07b6089431a86310042044406f8e391936388c7148d2d09d6142c2a082ed02ee3ca2088c22314ed00862d88313007e1c8c71d8c9d1c5638dc7128d2f0a820bb40bb850f00421d6436887550dfa0cb4278843f1c7a3ecc0b38949059a063a06fc0070a460c5a05cc3230e4502060408371097e01a401a40818c6a141c01f8723010210b41c8835d044a0d6c23b8fb300820f6c2d484b910b61bac1e34081807e0f6c2d4863507b618bc01f87230a0e0204152842906ba0d6c047c3031221020631a83db09f218bc283803f0e4600344a480410b0a023c040836d097e12e456983c110ea01f412f896b083902061c8843906b60d6405c88ff1d320204197408f8a7a38cc64c8e3509e203b400c8243011e38b421083f31c5e0d6418b403f86f60dbc01f84ff0e4612fc18c80350e662a1412f841504b500fe2b880bd06f600fc0ea8d4a807f0e241bd8c9906de389c01f801f070a38bc1ed8e310ad213fc0dc8547019a08946ea8d2b08e607940df82970e1211f43818e2d026a0f446d940bd818a1b4a053c3451c4101fe2c486e2809f00a40d140338102013a00fc0bd003e029c6ce8ee50335007e0cd80a71b3a10b406f8d990a0601fc66381ab019a00cc00f40df87b6066a05eced30335029e2e6819b00fe189c31a862f01bd01fe3138d9900fe3ecc2678d6d0c4e366405e8d9b1b3a185c08882411afa029c0e8850703b634ec12c87230e220db41fb8d9506a2365a088c6271b32367430b826d0e0d02f631380bd1b3a366430b81dd1afa04446b6862f09ed044628080cc817b1aa47d9849a814f148424d401f9b2e10440d88d6d036a36640d58d191abe029c6cb8251046a02f4088816b0e1627e450289ff094a007c498416b9ada357c11a816a822334646b68d5f04a208d4088816b8c3e1f4a088c70b0bd627e2053c0bd1b3a0eac05340339b2e35b428285bf006611fc2fb818703ae02ac6be823f0222137a03fc34b1b1500ce6cb80bd0b7e00cc11f8d7d03b607740e88c7b00fe366c69d801904ae0a9c117822b0162175a019c5bf1b2e02f40b586b907ee05c40ed81dd03a231ec03f8d9b1a76006401989451b161b6c25b86e9088a36520b8cd97017a1cac2968d7d022204644a0849507b20e9c6cd416b830e02ac2f58d7d038604446ca8405126d059e0b3816b1bb208d4245416b847208fc4d98dac82cf027400682331366334a0b2c465068e0d346f2415d848208fc016413d8ec63eaa050c165014204a41388a308273192c37584fb02b5048625f803481430284483820505590366090821c814305640b3407f831231ea00fc06b01b2252466381dd003a31ec00c84b1020e0e5421381d11b2a34ec18a80a100fe007c01a40d9998e31ec00c89490962365c0838d9d03ba07446cd8d3b09e2084a046c91308b6247a043c1710f0d01be06c82648083002c39183db129216a4020839102260784025855300de38046ff83dd1ada166c4c08f370abe19ec26882d712f6160428f81a910c501be1ed85a90e46021c037834d1bb1021e29e81e713020efc4bf406f87b616a403781e10722021c087881f011a2604416864b12b20b4c49f410f869a35ca043c04b0a0e1dec2a9830307b616a4391818309a20b5c1f7808710ba35d46b983550b32205a037c34d19250106391894907ee0f6c283800b013a0db4257842d0842062c0208c951926321464b828118ea166c1228292808316a400c8041097237746ed8d651ba613c41634041821a0fbc1dd84bf002a04640378327044e097a005c37b013a010409c83791dca1dec1be83f706ca0f6c0058019027a0f6c04e815d1ad637cc6fa810f0b3606147e584c902d6195c0e88dd2830b0f6c6fa879f0dba000c0448f25068a37aa0aec09d00320f6c3bd854102ba35c470584eb0b363f2c14687970f3e02243b587010dba3bec5a08d2702260a140e88d4682bb150400c810f03420574050819282bb35bc7e58e06801732446458c75192a323c649854108fa3f2c3cb875700160d4c21f8441072e2fac644413d992a37dc7048e0d0142081a020c5cd06ca0df41bd8139013a010464a8df700320de40ae8e0d021e2d0436d87a307b638445a68daf017217247698375045a06ac1fd404186f204e4278837d013a010463a8d711ad6) (q (ReplayFast.packedGroup 6 0x2fc63b8ca50b36329a05fc0030daa1dac3808769017e35747de8d8c817f02fc72985171a9d02fe2cd8d351aa20f446dd40b587be06b405a8de51bce35040b38d20816b0a740d340a5802a3e840378063012e189c0f085e505ce02940d88ee0815b01bc0318085012e054422780ab88460e4a026c0150062025c049809901561d8c056804d0df102b600a8763021200c404980990c4e0844056872d016a03c43c540b58532065403f40ad86c20054018809701321be2055c5e50bda00547d080630062025c04980990c4e02ac14c80e10c12162477085fb015a0b9c3b281010c7a042405a82110a3e1362056c06f012e0782055c015036200547d0806f00c6025c04980990c4e3b8405683ca80df02fc27e8063015617e430185bb002a00c41bf83690c4e133c03a859107920cdc0ea803700de3e840428093013206dc05680c281570f2405f806306d200540ea8031012e024c04c85e5015600540ea80930132018c1b4837f006e031c042843681870b9c08c84bb0dde0edc06284c50932129409b40bf80c613f41b4801503aa021404980990bea0dfc01b80c7134902ae059814f0b560fac07587d080f70894371406f86d2005426781d5012e182419d81f70b7e0552031c575002a01bc2f58ee50bc617a435d8561012602640c380c7012e189c0f581b1044a01ec03180bf0cde02ac38580c309b6039c06e83930406069410080a081cf178c2f586670245037600a80310c4e0f2407e811c818701bc00a81b10bd2189c35985b6817f025c0498099002a01bc2f58ee5044a17a42f1807b00c600c40f080bf00c207243b281cb00a2253205fc06f044a00540d885e3012602640a2870b03d6025c0c380c70bd63b942f4807b00c61aec33c84930ac200c431383c901fa02fc006809d0b16138c23380a0817f025c1d8862703d6169428d80c3040a02fc2c582e90c1a043406240bf86020edc6b240638cc619043328063072501be26780990126025c00a8031022a179c2f78575017e064425783c90ac2089407381d1020622d406e82a300de0d842fd4103879200540188575022a12bc2f385ef0126064404c8097017e089407386690cca03f40c380c70c4e002c0d240e78ac2024c04c8187018e025c0f08f37020a09941c988b5001502fe0cc814500a201840f040b183d627ea042c503019a049c081850307921dec042805701ce168a042c0151f66002c2818325012602c404286bf017e22d2058c503024e005404b803106f202647d98787025202c44884129802a0dec1b28031012e024c325800f0232078403087651eae18f402e41278206005431380d3035618d403f40b1802a3e8404b803101321e1c1b2809305ce1d9431e8109002e02c406680151f420b9c3b281c70d45049623a845b06160c32081c0150a060c941e48beb00620cdc0d4809706f202647d9878706ca024c31e80d31f42019e173806681d70f245f58519029203ac3bd844e81d714641e48beb0292005404b87630052040c07584db0eca1924049851d0132189c1c984cf04d2031c0ee8111023200340928dd905d60312092c00d0b4203b41a58b791c3503ae25a8423089d0396317853b107503662d08dd8818b031449a887d04ee24c2062c0c5110209bc43f40c5850609c44a1409f8d12278a04dc3bf076d02362c9860107720364060828b0139021e1a7815880fb023423a83ec80cf0464007403780ce00c422a8093027a021c07285aa805b01040ba8199065100663618156801307ac0b68128800300540d8800100820c143958307006a0504344802914ed000600a81b1030615640be8627044a08ec17c807d03b6074416c8009006e08c427486ad05361b0c13e862b006a00442aa812f0bfe3d9c000802d02f6027c04d82351a5235dc64b8d491bde00f400c81248137124404d859b06b6031204dc273141624fc4238a2f0fda15fa01bc07d05f2189c11280150362076c0e8800905b215640be823b006e166c0af8d4910b60fec4884037836208946bb812702ea026c00f8093018e00b40a5872707f600dc3e1836501d5052e0a58170824f35dc01a8e9700223d9c093802d045205c600082350945057e2a1859b02be00d474b80110052049c42d8d29192e37bc01e8248824f049c393415f8b3605aa004c23b1b4a34dc6578d5703ca057c01e85430e12092438c8e5b041e00a400440eb887615f2027c035009e0f32056c765058203aa03ec6271cda00540d88f990c5e38541a5834d068a39547338e5d0e460de473583791e4a0f2448882630fa222d4545851909ca156434380ad062d010e257851900860f243e8404380863c1428c82d70d3205c403e852482e314643e840438d12244428c8699008505ae0f5860e826b04d41f341578d6618c2061c0c302ad059e2a18fcb00e61e5a09bca4304ee246204dc3b1013504d60ae8332816b04dc05a40438aca010a092c50f062104460ee8304800f04941e1800681bf133c02c40c5879a1b4c00f40b987260f240fd40a98c4e18ba053c4d309ba181429a406d8b06106c0438010806700cc1e6405f867a37a202dc0a90bf50106267864a807f17f400a4021876201a404d400f8c6a0f6c01f8723001e18bc7708433084e10b42f5800d0082002c1be813306ca1224010808901da2de471c8e371b02326c0888e28804300841ed800f0082) (ReplayFast.packedGroup 6 0x207c4c040038a0e0c940018427000e0c64488844d089e010c79240078006109c28385f30b720c6452e400380061604213842d086617942f583db001a07d428380cd0b1211bc770831905c6175c003801d00d601b43698008800f141c06683db00ce120c7d4808b03ba076c003800b00260d3426540138136045a005c483031a045c00584a6801b141c06681d303a204cc007806705aa04ec0e581c90606120c0928112800f141c0bf81ed07b60024003846b069a367a004c46b003d000e1ed8507019a060c219842702fe000c16c800d03b6002479286ad005900364d9852f126500261ed8507019a10cc213817f0b02000c0ee85a903b615640c1842d0e4e00247d0807f0e5e3e7409f814301f602043698483031a002c72f83451cad002e03e848307b22de424f827108c62902004c507019a109c0c185a30019000e2ac8183001e192c0f7872b060a0c1c0f48f2508fe04fc0a186870d160af41d6808d0235000631380150006002400081b106f618bc1b4837f022a10d421e8037015d00060498009012e08940f980150006189c0d8862f006202641e48911022a128c14483f7001600044658013020e1d8c0658f790b5600ec1b280b4802705ac04a82050d6e128c08a89110762035c06381610b3a02743a283e101821df405881631155000600580030c4e025c00a8009036218bc48883c90512128c0b581e1012602640f5855905b20004063869b0026090c11b88828017000c3138097002a00240d8862f12220f2414484a303c2024c04c81eb0016156416c8001018e1a6c2a68243046e32f2005c0030c4e025c00a8009036218bc0b58093044a07cc1e483a50af204541fb89110512128c0f082c301320ec4044809511960bf463a8d39007a0bbc6b3800b06f20d9401b80c68027024c04c8559018e002c04e80090006189c0f5805f0a9a089408880011d2608f43a58dad1b5e34f40398d1c8013002400b8027002a026404980b30bf6004c1b280970c7a0de40ea800300ce074433d402786f200540188097013218e43c340138132133c009401780120de400b82c3002a00c404b80990262000c0498723018e10e200bc00903a2003a009c1d1060900260e88015012e06c404c80930062000c0138367001218f40548013084a1f0c09a84a28027002400a8003036202a400981150b3a1bc40684009808a0054313817d079200c40498099002e014400486910d0e1a4c2a882b31e460f3c03881ab01ea14ac12340098132024c00a8031002e02cc1e480490d1200243468bea801301243448003079202640498097002a00c4013817d008a005c02d805101660d9c0968047021606ec04c8015012600c400b80b300a2016c00186270362074409a811d0082000c2ce80088093005401883c901fa026404980970006009c1b38017016604b402d804909b6167404c8093002a00c400181d502fa025c013804d096a074410b404d802a02640498031002e016c04b81d1016d012600183c90132024c04b80150062009c0ea817d008a005c02d805101660d9c09680470cfa073c106894d00ca0b740a684b4808f07ac26e84e10b2a170402e81cf00ca0b7407f84b4808b0054001817d079200c4049809903c607140b7801700b6014405983e90b8201142e5869901fe021a022c0030126189c348869303f210243158910804f0f240ea8393004e07ec321848704ce05f40b74003844a000a013c3c90726012c0fd801701661272001c027000601bc0318085002a00c404b8ed10b7a16ec24e804501720782022c093002a0744018806300063b442de80270a0a16e40d889b30b460a8c0698085012e0264022844b089e080c0a84045823e065a013c063000617d42d180d308460f243e88505001b015c4884003802a024c04c800d00c6000c03780850062025c31380270532038477085fb0096011c02280e91fa604b41c981470969009e031800d00ea0f243e880151f42021431381b1034a0294024400d802a000c313800d0bda179477e872d0062025c03782b50f160f243e88fa100c602140e582e70232152a006c627099e162400683c90c4e2fac03d400d800601bc0318085002a025c07185fb0096003428e80ab0e5d00360f58027002a3e84001809901c617ec02280e9078e0edc023804b0c4e133c77081b900de018c04285cd0062025c1d8807f03a20184223812d056a0e4c3bc8493018a046435a800d0eea1cc407680cf11ae21ac3e788de804f189c2678003002a3e840378063010a00c404b822503a2009c0268eab00fe18dc07181a900c2012c15a877902320362026c6270006133c00a8063010a00c439681cd002e038c19c81a4800700540d88063000601d41e487d1009a06bc00a8093013203bc7d08085012e029407087410bf63f4c0488200814b189c0318085034a119c1db409186ce0abc07c8510809b000c0318075002a0214313804d07921f440d881a4809b000c00a8fa1009305640f181eb100a018c03a80850c4e0f243e8811d02f2028410287410769000e00a8fa100de018c04280970126026431381eb01120fdc2f685e50122013421f80e30c0e17ec01d80ad00920d84084872d01d20a1c0528107036208942c4851f088e02d41db83c708ea02fc1a580890006030c63e40038006069c36a84f30ed216ba061cc8118e231cc1288ade817f))) (q (ReplayFast.packedGroup 5 0x54c2b0807702221a2453b802b000a136c0b4868c80130004313831f051e07ac00a81b10002007c18c8225001a175c31380690016185400783c700620c7c00b80db05fe0c3c0508173003a1b24004848501c60352004c001003e01a40c0801b03c20b9c153802309de166c1908f5b0011008e00080891aa60a44731401783d600540d88001003e0c64112800d0bae189c034800b0c2a003c0ea81dd0aea00bc050801d069638c408c81c70a51003e0008089191a34946ff801b0a1a13bc19087530e9a1b7c3658f510a4e35140ea881e801b0c7c00083190c4e0032005c0010632189c18f800b001b0a3c1128015036218fc45a816480170004313831f051e0fdc00a817d03620004034874f063200c431385ff0c5e029c2c485350fa22d2420d80bb0b7a086a004c001011232ac7a88d54800f000c3138eb70016007c0038009010614ca004c00d0362001c005802f001a07446f0801f1c320bec0078a13098e1bac42d4007801a005c0d88de1000e007c23880090e560c1c182809f02b5005e00680171c3206c40048de0802f003400f80070c42003c0d88de0801f090411f8e4d00a633f2006c0a3001700540da828e8013007c23881dd036a076c0e88d311c96392465081ff1a99001e00381eb003e00fc00a81ab0c4e378469885330012074c0ed8d4d0fd2386432581e505f62732004c007003e189c2998e49002a06ac698817d007e37847258ca112d607fc6a6824b03a21b043258116800f022400f84cf03be07540ee8de112d600546a68e190c9606ac0cf82fb1a621fa42e781e5114638fc4d5863f04e226da001c00d002a002c00480070006141c06683db006a0044095800f01ca007a007c00d0e46141c06683db006a008c18c8f250016000c31789110a0e10541de400d844a00241ed8507019a000c3178723003a05ac04a89110946035c1fd82d1116a003c0ee881f021e007a005c3db1d6d00261ed8eb700161c8c1ed8507019a000c31783191222060c2ac8a77089a1e5424680c909461a2434c87110842167c02c84ad011a0022005c72307b6141c06680030c5e00a479283191222151403480f307ca01e2004c27f1bf9001e283832507b6141c06680030c5e00540ea85a903a2001c00f83a50fa6144c07b842f1f1219ec0e0813d0789001e1ed8507019a000c31781d103a60c64003801d12923c94214844d1221001e1ed8507019a000c31781d303aa001c15284290e86154c047400783a20754001853d07b6141c066862f044a003c2d481d3000e0db421080090316207c05e816b02410026317815d0945001e2d48391000e154c0258477027222d2003c1e70226) (q (ReplayFast.packedGroup 3 0xa4012801100661a642c48a768007000c0008035005200e40da811c800f000401a8029007206d40044003800200d40148039036a0024000866b000a08942e280010cd6001401a8029004a00e40da817d00061624228846b00320f341ad804e8007000401c8055044a00d4008866b036a00140be8029079a00cc02781a506b6000c0ad400583d600e40da85711f5a2d8c2b881eb007206d47d68e97033a292a001ce9708ed00060008627007e000c0b2800100d225ac01f82250c4e000c147863f000e004c002400980060a3a003c17500420016000800704760c7c000801500d20c643a781b10012130c1d9817501be) (ReplayFast.packedGroup 0 0xc000866b000e00e40da8005006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21063 : (runProg 6 (evenMask 217) (s21063,get4 s21063 0) p21063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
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
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4712 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1189,(R Z5518 u90 90),Z1189,Z1189⟩,⟨Z2141,Z6522,Z2141,Z2141⟩,⟨(R u63 Z3037 63),Z7671,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4910 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1405,Z5751,Z1405,Z1405⟩,⟨Z2326,Z6968,Z2326,Z2326⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z658 79),(R Z5036 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1630,Z6076,Z1630,Z1630⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7133,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3498⟩,⟨⟨Z917,Z5191,Z917,Z917⟩,⟨(R u102 Z1965 102),Z6340,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2826 63),(R Z7518 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4754 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1273,(R Z5569 u90 90),Z1273,Z1273⟩,⟨Z2167,Z6562,Z2167,Z2167⟩,⟨Z3093,Z7698,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z415 1),(R Z4953 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5838,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2360,Z6994,Z2360,Z2360⟩,(R u127 Z3261 127)⟩,⟨⟨Z704,(R Z5054 u76 76),Z704,Z704⟩,⟨(R Z1737 u38 38),Z6128,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,Z7333,Z2647,Z2647⟩,Z3553⟩,⟨⟨Z975,Z5296,Z975,Z975⟩,⟨Z2006,(R Z6386 u88 88),Z2006,Z2006⟩,⟨Z2883,(R Z7562 u88 88),Z2883,Z2883⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4815 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1301,Z5638,Z1301,Z1301⟩,⟨(R u44 Z2191 44),Z6624,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3154 127),Z7738,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z471,(R (R Z4974 u76 76) u90 90),Z471,Z471⟩,⟨Z1499,(R Z5858 u112 112),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7084 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z743 79),(R Z5114 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6242,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2706 49),Z7424,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3615⟩,⟨⟨(R Z1048 u22 22),(R Z5450 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2048 36),Z6434,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2952 113),Z7611,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z4885 u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1382,Z5730,Z1382,Z1382⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6702,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3208,Z7828,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4998 u76 76) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1541 86),Z6032,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2534 113),Z7112,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3395⟩,⟨⟨(R u15 Z761 15),(R Z5168 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1907 102),Z6288,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7498 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3670⟩,⟨⟨(R (R u86 Z1126 86) u88 88),Z5497,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2110,Z6480,Z2110,Z2110⟩,⟨Z2991,Z7645,Z2991,Z2991⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4733 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1200,(R (R Z5528 u90 90) u112 112),Z1200,Z1200⟩,⟨Z2145,Z6530,Z2145,Z2145⟩,⟨(R u127 Z3051 127),Z7676,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,(R Z4916 u76 76),Z353,Z353⟩,⟨Z1409,(R Z5819 u112 112),Z1409,Z1409⟩,⟨Z2342,Z6973,Z2342,Z2342⟩,(R u127 Z3249 127)⟩,⟨⟨Z679,(R Z5040 u76 76),Z679,Z679⟩,⟨Z1655,Z6092,Z1655,Z1655⟩,⟨Z2594,Z7159,Z2594,Z2594⟩,Z3519⟩,⟨⟨Z940,Z5216,Z940,Z940⟩,⟨(R u102 Z1969 102),Z6348,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2841 127),(R Z7522 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4763,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5581 u90 90) u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2171,Z6572,Z2171,Z2171⟩,⟨(R Z3118 u108 108),Z7708,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4960 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R Z5843 u112 112),Z1452,Z1452⟩,⟨(R Z2373 u38 38),Z7019,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u63 Z3266 63)⟩,⟨⟨Z716,(R Z5088 u90 90),Z716,Z716⟩,⟨(R u36 Z1770 36),Z6140,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2678,Z7342,Z2678,Z2678⟩,Z3572⟩,⟨⟨(R u82 Z998 82),(R Z5419 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2025,(R Z6394 u88 88),Z2025,Z2025⟩,⟨(R Z2908 u88 88),Z7567,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4825 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1310 u18 18),(R Z5649 u112 112),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2235,Z6642,Z2235,Z2235⟩,⟨(R u127 Z3165 127),Z7751,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z478,(R (R Z4978 u76 76) u90 90),Z478,Z478⟩,⟨Z1504,(R Z5863 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R Z7092 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3319⟩,⟨⟨(R u79 Z747 79),Z5133,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1830 36),Z6250,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2724,Z7433,Z2724,Z2724⟩,Z3620⟩,⟨⟨(R u86 Z1057 86),Z5458,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u102 Z2060 102),Z6444,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2958 113),Z7630,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4894 u112 112),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1392,Z5735,Z1392,Z1392⟩,⟨(R u44 Z2254 44),Z6710,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3216,Z7840,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z557 79),(R Z5006 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6044,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z7117,Z2541,Z2541⟩,Z3417⟩,⟨⟨(R u15 Z765 15),(R Z5174 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1953 102),(R Z6296 u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7503 u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3697⟩,⟨⟨Z1136,(R Z5503 u112 112),Z1136,Z1136⟩,⟨Z2125,Z6488,Z2125,Z2125⟩,⟨Z3002,Z7651,Z3002,Z3002⟩,(R Z4119 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4740 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1204 u22 22),(R (R Z5538 u90 90) u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2149 44),Z6538,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3062 127),Z7685,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4920 u76 76),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1413,Z5825,Z1413,Z1413⟩,⟨Z2347,Z6978,Z2347,Z2347⟩,(R u127 Z3253 127)⟩,⟨⟨Z690,(R Z5045 u76 76),Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6100,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R Z7307 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3536⟩,⟨⟨Z950,Z5240,Z950,Z950⟩,⟨(R u102 Z1974 102),(R Z6358 u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u127 Z2850 127),(R Z7530 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4767,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1287 u81 81),Z5601,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2181,Z6592,Z2181,Z2181⟩,⟨(R Z3122 u108 108),Z7715,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4964 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,(R Z5848 u112 112),Z1479,Z1479⟩,⟨(R u102 Z2392 102),(R Z7054 u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u63 Z3270 63)⟩,⟨⟨Z721,(R Z5102 u90 90),Z721,Z721⟩,⟨Z1811,Z6158,Z1811,Z1811⟩,⟨Z2688,Z7355,Z2688,Z2688⟩,Z3589⟩,⟨⟨(R u82 (R u68 Z1010 68) 82),(R Z5428 u90 90),(R u82 (R u68 Z1010 68) 82),(R u82 (R u68 Z1010 68) 82)⟩,⟨Z2030,Z6402,Z2030,Z2030⟩,⟨Z2912,Z7577,Z2912,Z2912⟩,Z3847⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4848,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1343,Z5662,Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z6660,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3194,Z7758,Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R (R Z4987 u76 76) u112 112),(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨Z1512,Z5868,Z1512,Z1512⟩,⟨(R u49 Z2524 49),Z7100,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3326⟩,⟨⟨(R u79 Z751 79),Z5137,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z6260,Z1885,Z1885⟩,⟨(R u113 Z2744 113),Z7451,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3637⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),Z5463,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2089,Z6450,Z2089,Z2089⟩,⟨Z2977,Z7634,Z2977,Z2977⟩,Z3885⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z4899 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1397,Z5741,Z1397,Z1397⟩,⟨(R u44 Z2258 44),Z6929,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3223⟩,⟨⟨(R u15 Z621 15),(R Z5010 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6054,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),Z7121,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3452⟩,⟨⟨(R u79 Z786 79),(R Z5179 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1957 102),Z6308,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z7508 u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3746⟩,⟨⟨Z1168,Z5507,Z1168,Z1168⟩,⟨Z2133,Z6496,Z2133,Z2133⟩,⟨Z3012,Z7661,Z3012,Z3012⟩,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4747 u76 76) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1236,(R (R Z5562 u90 90) u112 112),Z1236,Z1236⟩,⟨Z2153,Z6548,Z2153,Z2153⟩,⟨Z3086,Z7690,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z397 68),(R Z4931 u76 76),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1429,(R Z5833 u112 112),Z1429,Z1429⟩,⟨Z2352,Z6985,Z2352,Z2352⟩,(R u127 Z3257 127)⟩,⟨⟨Z695,(R Z5050 u76 76),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6116 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7313 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3546⟩,⟨⟨(R Z966 u81 81),Z5292,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1978,(R Z6372 u88 88),Z1978,Z1978⟩,⟨Z2871,(R Z7549 u88 88),Z2871,Z2871⟩,Z3811⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R Z4809 u112 112),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100)⟩,⟨Z1294,(R Z5628 u112 112),Z1294,Z1294⟩,⟨(R Z2185 u108 108),Z6608,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3140 63),Z7728,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4968 u76 76) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,Z5854,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7071,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z731 15),(R Z5109 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),Z6166,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2697 u100 100),(R Z7399 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3595⟩,⟨⟨Z1023,Z5440,Z1023,Z1023⟩,⟨Z2038,Z6416,Z2038,Z2038⟩,⟨(R u113 Z2940 113),Z7590,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z4858,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1363,Z5706,Z1363,Z1363⟩,⟨(R u44 Z2246 44),Z6692,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3199,Z7779,Z3199,Z3199⟩⟩,⟨⟨Z512,(R Z4991 u76 76),Z512,Z512⟩,⟨(R u86 Z1528 86),Z5872,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2528 113),Z7107,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3375⟩,⟨⟨(R u79 Z755 79),Z5145,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),Z6280,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2755,(R Z7489 u88 88),Z2755,Z2755⟩,Z3663⟩,⟨⟨(R u86 Z1112 86),(R Z5490 u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2102,Z6460,Z2102,Z2102⟩,⟨Z2987,Z7640,Z2987,Z2987⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4903,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,(R Z5747 u112 112),Z1401,Z1401⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6950 u88 88),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3227⟩,⟨⟨(R u79 Z646 79),(R (R Z5032 u76 76) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,Z6062,Z1606,Z1606⟩,⟨(R u113 Z2570 113),Z7126,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5186,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1961 102),Z6326,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 Z2814 63),(R Z7513 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩,⟨⟨(R Z1180 u88 88),(R Z5514 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),Z6510,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3016 u90 90),Z7666,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4680 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4716 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1190,(R Z5519 u90 90),Z1190,Z1190⟩,⟨Z2142,Z6524,Z2142,Z2142⟩,⟨(R u127 Z3045 127),Z7672,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4913 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1406,Z5752,Z1406,Z1406⟩,⟨Z2327,Z6970,Z2327,Z2327⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z659 79),(R Z5037 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1631,Z6080,Z1631,Z1631⟩,⟨(R u113 Z2575 113),Z7136,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3500⟩,⟨⟨Z922,Z5192,Z922,Z922⟩,⟨(R u102 Z1966 102),Z6342,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2834 127),(R Z7519 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4756,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1274,(R (R Z5573 u90 90) u112 112),Z1274,Z1274⟩,⟨Z2168,Z6564,Z2168,Z2168⟩,⟨Z3106,Z7701,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z421 1),(R Z4955 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5839 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2361,Z6995,Z2361,Z2361⟩,(R u127 Z3263 127)⟩,⟨⟨Z709,(R Z5055 u76 76),Z709,Z709⟩,⟨(R u102 Z1755 102),Z6130,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u36 Z2664 36),Z7335,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3560⟩,⟨⟨Z977,(R Z5299 u112 112),Z977,Z977⟩,⟨Z2009,(R Z6388 u88 88),Z2009,Z2009⟩,⟨Z2884,(R Z7563 u88 88),Z2884,Z2884⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4818 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z5646,Z1304,Z1304⟩,⟨(R u44 Z2192 44),Z6628,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3162 127),Z7741,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,(R (R (R Z4975 u76 76) u90 90) u112 112),Z472,Z472⟩,⟨Z1500,(R Z5859 u112 112),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7085 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z744 79),Z5116,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1824 36),Z6244,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2707 49),Z7426,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨(R u86 Z1051 86),Z5451,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u36 Z2049 36),Z6436,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2953 113),Z7617,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),Z4886,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1388,Z5732,Z1388,Z1388⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6704,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3209,Z7830,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R Z5000 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1542,Z6038,Z1542,Z1542⟩,⟨(R u113 Z2535 113),Z7114,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3399⟩,⟨⟨(R u15 Z762 15),Z5169,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z6290,Z1923,Z1923⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7500 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3680⟩,⟨⟨Z1129,(R Z5499 u112 112),Z1129,Z1129⟩,⟨Z2112,Z6482,Z2112,Z2112⟩,⟨Z2992,Z7648,Z2992,Z2992⟩,(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4736 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1201,(R Z5529 u90 90),Z1201,Z1201⟩,⟨Z2146,Z6532,Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z7682,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z356,(R (R Z4917 u76 76) u112 112),Z356,Z356⟩,⟨Z1410,Z5821,Z1410,Z1410⟩,⟨Z2343,Z6974,Z2343,Z2343⟩,(R u127 Z3250 127)⟩,⟨⟨Z685,(R Z5041 u76 76),Z685,Z685⟩,⟨(R Z1656 u88 88),Z6094,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2597 49),Z7162,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3521⟩,⟨⟨Z941,(R Z5218 u112 112),Z941,Z941⟩,⟨(R u102 Z1970 102),(R Z6350 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2846 127),(R Z7524 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4764 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5582 u90 90) u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2172,Z6576,Z2172,Z2172⟩,⟨Z3119,Z7709,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z437 65),(R Z4961 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1468,Z5845,Z1468,Z1468⟩,⟨(R u102 Z2379 102),Z7020,(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u63 Z3267 63)⟩,⟨⟨Z718,Z5091,Z718,Z718⟩,⟨Z1783,Z6144,Z1783,Z1783⟩,⟨Z2682,Z7346,Z2682,Z2682⟩,Z3575⟩,⟨⟨(R u82 (R u68 Z999 68) 82),(R Z5420 u90 90),(R u82 (R u68 Z999 68) 82),(R u82 (R u68 Z999 68) 82)⟩,⟨Z2027,(R Z6396 u88 88),Z2027,Z2027⟩,⟨(R Z2909 u88 88),Z7568,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1311,Z5650,Z1311,Z1311⟩,⟨(R Z2236 u108 108),Z6644,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),Z7752,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z483,(R Z4980 u76 76),Z483,Z483⟩,⟨Z1506,(R Z5864 u112 112),Z1506,Z1506⟩,⟨(R u49 Z2511 49),(R Z7094 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨(R u79 Z748 79),(R Z5134 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6252,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2733 113),Z7437,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3632⟩,⟨⟨(R u86 Z1058 86),(R Z5460 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u102 Z2072 102),Z6445,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2961,Z7631,Z2961,Z2961⟩,Z3881⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),Z4895,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨(R u44 Z2255 44),Z6712,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3220,Z7851,Z3220,Z3220⟩⟩,⟨⟨(R Z562 u76 76),(R Z5007 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z7118,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3418⟩,⟨⟨(R u15 Z766 15),Z5175,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1954 102),Z6300,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u86 Z2792 86),(R Z7504 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3703⟩,⟨⟨Z1153,(R Z5504 u112 112),Z1153,Z1153⟩,⟨Z2128,Z6490,Z2128,Z2128⟩,⟨Z3003,Z7652,Z3003,Z3003⟩,(R Z4356 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4743 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1205 u22 22),(R Z5539 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2150 44),Z6540,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3063 127),Z7686,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u68 Z386 68),(R (R Z4923 u76 76) u90 90),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1414,Z5826,Z1414,Z1414⟩,⟨Z2348,Z6979,Z2348,Z2348⟩,(R u127 Z3254 127)⟩,⟨⟨Z691,(R Z5046 u76 76),Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6106,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z7309 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3540⟩,⟨⟨Z951,Z5245,Z951,Z951⟩,⟨(R u102 Z1975 102),(R Z6360 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2852 127),(R Z7536 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u76 76),(R Z4799 u90 90),(R (R u68 (R Z188 u66 66) 68) u76 76),(R (R u68 (R Z188 u66 66) 68) u76 76)⟩,⟨Z1289,(R Z5604 u112 112),Z1289,Z1289⟩,⟨Z2182,Z6596,Z2182,Z2182⟩,⟨(R Z3123 u108 108),Z7716,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4965 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,(R Z5849 u112 112),Z1482,Z1482⟩,⟨(R u102 Z2394 102),Z7056,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u63 Z3271 63)⟩,⟨⟨Z722,(R Z5103 u90 90),Z722,Z722⟩,⟨(R Z1812 u100 100),Z6160,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2691,Z7359,Z2691,Z2691⟩,Z3591⟩,⟨⟨(R u82 Z1011 82),(R Z5430 u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u36 Z2035 36),Z6406,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2920 49),Z7581,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4853,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1349,(R Z5689 u112 112),Z1349,Z1349⟩,⟨Z2241,Z6664,Z2241,Z2241⟩,⟨Z3195,Z7766,Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z4988 u76 76),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z1513,(R Z5869 u112 112),Z1513,Z1513⟩,⟨(R u113 Z2525 113),Z7104,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3327⟩,⟨⟨(R u79 Z752 79),Z5141,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1892 u38 38),Z6262,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),Z7471,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3641⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z5484 u112 112),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2090,Z6452,Z2090,Z2090⟩,⟨Z2978,Z7635,Z2978,Z2978⟩,Z3886⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z4900 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1398,(R Z5743 u112 112),Z1398,Z1398⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6943,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3224⟩,⟨⟨(R u15 Z622 15),(R Z5011 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6056,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z7122,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3454⟩,⟨⟨(R u79 Z787 79),(R Z5183 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1958 102),Z6310,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2796 102),(R Z7509 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3756⟩,⟨⟨(R Z1176 u88 88),Z5508,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z6500,Z2134,Z2134⟩,⟨(R Z3013 u90 90),Z7663,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4657 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4748 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1257,(R Z5563 u90 90),Z1257,Z1257⟩,⟨Z2154,Z6556,Z2154,Z2154⟩,⟨(R u44 Z3087 44),Z7693,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4933 u76 76) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1438,(R Z5834 u112 112),Z1438,Z1438⟩,⟨Z2354,Z6988,Z2354,Z2354⟩,(R u127 Z3258 127)⟩,⟨⟨Z696,(R (R Z5051 u76 76) u112 112),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6118,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7319 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3547⟩,⟨⟨(R Z967 u81 81),Z5293,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2001,(R Z6376 u88 88),Z2001,Z2001⟩,⟨Z2872,(R Z7550 u88 88),Z2872,Z2872⟩,Z3813⟩⟩,⟨⟨⟨Z194,Z4811,Z194,Z194⟩,⟨Z1295,Z5629,Z1295,Z1295⟩,⟨(R Z2186 u108 108),Z6616,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3151 127),Z7730,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z455,(R (R Z4971 u76 76) u90 90),Z455,Z455⟩,⟨Z1495,Z5855,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7081,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z735 15),(R Z5110 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,Z6168,Z1817,Z1817⟩,⟨(R Z2698 u100 100),(R Z7404 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3596⟩,⟨⟨(R Z1044 u22 22),Z5441,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2039,Z6420,Z2039,Z2039⟩,⟨(R u113 Z2943 113),Z7595,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩⟩,⟨⟨⟨Z275,(R Z4879 u112 112),Z275,Z275⟩,⟨Z1364,Z5707,Z1364,Z1364⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6696,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3200,Z7795,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),(R Z4995 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1534 86),Z5902,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),Z7108,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3376⟩,⟨⟨(R u79 Z757 79),Z5146,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1900 102),Z6282,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2775 u22 22),(R Z7490 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3665⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),Z5491,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2105,Z6464,Z2105,Z2105⟩,⟨Z2988,Z7641,Z2988,Z2988⟩,(R Z4093 u76 76)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4906 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1402,(R Z5748 u112 112),Z1402,Z1402⟩,⟨Z2295,(R Z6952 u88 88),Z2295,Z2295⟩,Z3228⟩,⟨⟨(R u79 Z647 79),(R Z5033 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1617,Z6064,Z1617,Z1617⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7127,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5187 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1962 102),Z6328,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2815 63),(R Z7514 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩,⟨⟨Z1181,(R Z5515 u90 90),Z1181,Z1181⟩,⟨(R u44 Z2138 44),Z6512,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3017 u90 90),Z7667,(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4681⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4721,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1191,(R Z5520 u90 90),Z1191,Z1191⟩,⟨Z2143,Z6526,Z2143,Z2143⟩,⟨(R u127 Z3049 127),Z7674,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4914 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1407,Z5817,Z1407,Z1407⟩,⟨Z2328,Z6971,Z2328,Z2328⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5038 u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),Z6088,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7144,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3501⟩,⟨⟨Z935,Z5210,Z935,Z935⟩,⟨(R u102 Z1967 102),Z6344,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2837 127),(R Z7520 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4757,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1277,(R Z5574 u90 90),Z1277,Z1277⟩,⟨Z2169,Z6566,Z2169,Z2169⟩,⟨Z3112,Z7702,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z424 1),(R Z4958 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5840,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2364,Z6998,Z2364,Z2364⟩,Z3264⟩,⟨⟨Z714,(R Z5056 u76 76),Z714,Z714⟩,⟨(R (R Z1762 u66 66) u100 100),Z6132,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2665,Z7336,Z2665,Z2665⟩,Z3563⟩,⟨⟨Z979,Z5310,Z979,Z979⟩,⟨Z2015,(R Z6390 u88 88),Z2015,Z2015⟩,⟨Z2906,(R Z7565 u88 88),Z2906,Z2906⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4822 u90 90) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R Z5647 u112 112),Z1307,Z1307⟩,⟨(R u44 Z2193 44),Z6632,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3163 127),Z7748,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z475,(R (R Z4976 u76 76) u90 90),Z475,Z475⟩,⟨Z1501,Z5860,Z1501,Z1501⟩,⟨(R u44 Z2465 44),(R Z7086 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z745 79),Z5126,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6246,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2717 49),Z7427,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3618⟩,⟨⟨(R u86 Z1052 86),Z5453,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2050,Z6438,Z2050,Z2050⟩,⟨(R u113 Z2955 113),Z7622,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z4890 u112 112),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1389,Z5733,Z1389,Z1389⟩,⟨(R u44 Z2252 44),Z6706,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3210,Z7831,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),(R Z5001 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1546 86),Z6040,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2537 113),Z7115,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3412⟩,⟨⟨(R u15 Z763 15),Z5172,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1951 102),Z6292,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2787 102),(R Z7501 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3684⟩,⟨⟨Z1130,Z5500,Z1130,Z1130⟩,⟨Z2113,Z6484,Z2113,Z2113⟩,⟨Z2994,Z7649,Z2994,Z2994⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4737 u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1202,(R Z5531 u90 90),Z1202,Z1202⟩,⟨(R u44 Z2147 44),Z6534,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3057 127),Z7683,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z369,(R Z4918 u76 76),Z369,Z369⟩,⟨Z1411,Z5823,Z1411,Z1411⟩,⟨Z2344,Z6975,Z2344,Z2344⟩,(R u127 Z3251 127)⟩,⟨⟨Z688,(R (R Z5043 u76 76) u112 112),Z688,Z688⟩,⟨(R Z1657 u88 88),Z6096,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2598 49),Z7171,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3524⟩,⟨⟨Z948,Z5220,Z948,Z948⟩,⟨(R u102 Z1972 102),(R Z6352 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2847 127),(R Z7525 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5583 u90 90) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2179,Z6580,Z2179,Z2179⟩,⟨(R Z3120 u108 108),Z7712,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4962 u76 76) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,Z5846,Z1470,Z1470⟩,⟨(R u102 Z2383 102),Z7031,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3268 63)⟩,⟨⟨Z719,(R Z5098 u112 112),Z719,Z719⟩,⟨Z1791,Z6148,Z1791,Z1791⟩,⟨Z2684,Z7349,Z2684,Z2684⟩,Z3578⟩,⟨⟨(R u82 Z1000 82),(R Z5424 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2028,(R Z6398 u88 88),Z2028,Z2028⟩,⟨(R Z2910 u88 88),Z7575,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3832⟩⟩,⟨⟨⟨Z244,Z4835,Z244,Z244⟩,⟨(R Z1314 u18 18),(R Z5659 u112 112),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2237 u108 108),Z6648,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,Z7753,Z3177,Z3177⟩⟩,⟨⟨Z484,(R Z4984 u76 76),Z484,Z484⟩,⟨Z1507,(R Z5865 u112 112),Z1507,Z1507⟩,⟨(R u49 Z2515 49),Z7095,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3321⟩,⟨⟨(R u79 Z749 79),Z5135,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6254,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2738 113),Z7446,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3633⟩,⟨⟨(R u86 Z1059 86),Z5461,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6447,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2965,Z7632,Z2965,Z2965⟩,Z3882⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4897,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1394,(R Z5739 u112 112),Z1394,Z1394⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6889,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3221,Z7852,Z3221,Z3221⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5008 u76 76) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z7119,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3420⟩,⟨⟨(R u15 Z767 15),Z5176,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1955 102),Z6302,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2793 102),(R Z7505 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3704⟩,⟨⟨Z1154,(R Z5505 u112 112),Z1154,Z1154⟩,⟨Z2130,Z6492,Z2130,Z2130⟩,⟨Z3005,Z7657,Z3005,Z3005⟩,(R Z4411 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4744 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1208 u22 22),(R Z5540 u90 90),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2151 44),Z6544,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3071,Z7687,Z3071,Z3071⟩⟩,⟨⟨(R u68 Z390 68),(R Z4926 u76 76),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1425,(R Z5828 u112 112),Z1425,Z1425⟩,⟨Z2349,Z6980,Z2349,Z2349⟩,(R u127 Z3255 127)⟩,⟨⟨Z692,(R (R Z5047 u76 76) u112 112),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6110,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7310 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3542⟩,⟨⟨Z952,Z5261,Z952,Z952⟩,⟨(R u102 Z1976 102),(R Z6362 u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2855,(R Z7546 u88 88),Z2855,Z2855⟩,Z3808⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),Z4800,(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100)⟩,⟨Z1291,Z5605,Z1291,Z1291⟩,⟨(R Z2183 u108 108),Z6600,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3127 63),Z7717,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4966 u76 76) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z5850,Z1490,Z1490⟩,⟨(R Z2397 u112 112),Z7057,(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u63 Z3272 63)⟩,⟨⟨Z723,(R Z5104 u90 90),Z723,Z723⟩,⟨(R Z1813 u100 100),Z6162,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2694 u100 100),Z7360,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3593⟩,⟨⟨(R u82 (R u68 Z1012 68) 82),Z5431,(R u82 (R u68 Z1012 68) 82),(R u82 (R u68 Z1012 68) 82)⟩,⟨(R u36 Z2036 36),Z6410,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2921 49),Z7585,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z4855 u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1350,(R Z5703 u112 112),Z1350,Z1350⟩,⟨(R u44 Z2243 44),Z6668,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3196,Z7768,Z3196,Z3196⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4989 u76 76),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z1516,(R Z5870 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z7105,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3372⟩,⟨⟨(R u79 Z753 79),Z5143,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),Z6264,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,Z7472,Z2750,Z2750⟩,Z3644⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),Z5486,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2095,Z6454,Z2095,Z2095⟩,⟨Z2984,Z7636,Z2984,Z2984⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4901,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1399,Z5744,Z1399,Z1399⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6947 u88 88),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3225⟩,⟨⟨(R u15 Z634 15),(R Z5029 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6058,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z7124,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3456⟩,⟨⟨(R u79 Z792 79),Z5184,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1959 102),Z6312,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7510 u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3758⟩,⟨⟨(R Z1177 u88 88),(R Z5509 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z6504,Z2135,Z2135⟩,⟨(R Z3014 u90 90),Z7664,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4749 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R Z5567 u90 90),Z1259,Z1259⟩,⟨Z2155,Z6558,Z2155,Z2155⟩,⟨Z3089,Z7694,Z3089,Z3089⟩⟩,⟨⟨Z406,(R Z4935 u76 76),Z406,Z406⟩,⟨(R (R Z1441 u76 76) u90 90),Z5835,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2355,Z6989,Z2355,Z2355⟩,(R u127 Z3259 127)⟩,⟨⟨Z697,(R (R Z5052 u76 76) u112 112),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6122,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z7320,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3550⟩,⟨⟨(R Z969 u81 81),(R Z5294 u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2002,(R Z6378 u88 88),Z2002,Z2002⟩,⟨Z2875,(R Z7551 u88 88),Z2875,Z2875⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4812,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1298,(R Z5634 u112 112),Z1298,Z1298⟩,⟨(R Z2188 u108 108),Z6618,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3152 127),Z7731,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z459,(R (R Z4972 u76 76) u90 90),Z459,Z459⟩,⟨Z1496,Z5856,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7082 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z5111 u90 90) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6234,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2699 u100 100),Z7411,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3613⟩,⟨⟨(R Z1045 u22 22),Z5443,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2040,Z6424,Z2040,Z2040⟩,⟨(R u113 Z2946 113),Z7596,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4880,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1369,(R Z5728 u112 112),Z1369,Z1369⟩,⟨(R u44 Z2248 44),Z6698,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3201,Z7796,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),(R Z4996 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1535 86),Z5942,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z7110,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3378⟩,⟨⟨(R u15 Z759 15),Z5147,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1901 102),Z6284,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7491 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3666⟩,⟨⟨(R u86 (R u82 Z1120 82) 86),(R Z5495 u112 112),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2107,Z6472,Z2107,Z2107⟩,⟨Z2989,Z7642,Z2989,Z2989⟩,(R Z4095 u76 76)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z4907 u76 76) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1403,(R Z5749 u112 112),Z1403,Z1403⟩,⟨Z2300,(R Z6956 u88 88),Z2300,Z2300⟩,Z3229⟩,⟨⟨(R u79 Z656 79),(R Z5034 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1628,Z6068,Z1628,Z1628⟩,⟨(R u113 Z2572 113),Z7130,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3464⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z5188 u112 112),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1963 102),Z6336,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2820 63),(R Z7515 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3762⟩,⟨⟨Z1187,(R Z5516 u90 90),Z1187,Z1187⟩,⟨(R u44 Z2139 44),Z6518,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3025 63),Z7669,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4729,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1192,(R Z5521 u90 90),Z1192,Z1192⟩,⟨Z2144,Z6528,Z2144,Z2144⟩,⟨(R u127 Z3050 127),Z7675,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4915 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1408,Z5818,Z1408,Z1408⟩,⟨Z2338,Z6972,Z2338,Z2338⟩,(R u127 Z3248 127)⟩,⟨⟨Z671,(R Z5039 u76 76),Z671,Z671⟩,⟨(R Z1654 u88 88),Z6090,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7157,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3517⟩,⟨⟨Z939,Z5215,Z939,Z939⟩,⟨(R u102 Z1968 102),Z6346,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2840 127),(R Z7521 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4760,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1280,(R (R Z5577 u90 90) u112 112),Z1280,Z1280⟩,⟨Z2170,Z6568,Z2170,Z2170⟩,⟨Z3115,Z7705,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z426 1),(R Z4959 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,Z5842,Z1447,Z1447⟩,⟨Z2367,Z6999,Z2367,Z2367⟩,(R u63 Z3265 63)⟩,⟨⟨Z715,Z5066,Z715,Z715⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,⟨Z2669,Z7339,Z2669,Z2669⟩,Z3566⟩,⟨⟨Z988,(R Z5418 u90 90),Z988,Z988⟩,⟨Z2024,(R Z6392 u88 88),Z2024,Z2024⟩,⟨(R Z2907 u88 88),(R Z7566 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4823 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1309 u18 18),(R Z5648 u112 112),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2230,Z6640,Z2230,Z2230⟩,⟨(R u127 Z3164 127),Z7750,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z476,(R (R Z4977 u76 76) u90 90),Z476,Z476⟩,⟨Z1503,Z5861,Z1503,Z1503⟩,⟨Z2478,(R Z7088 u88 88),Z2478,Z2478⟩,Z3317⟩,⟨⟨(R u79 Z746 79),Z5127,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6248,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2719 49),Z7430,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩,⟨⟨(R u86 Z1053 86),Z5457,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u102 Z2059 102),Z6440,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2956 113),Z7629,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4891,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1390,(R Z5734 u112 112),Z1390,Z1390⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6708,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3214,Z7832,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z556 79),(R Z5005 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1549 u90 90),Z6042,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7116,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3415⟩,⟨⟨(R u15 Z764 15),Z5173,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1952 102),(R Z6294 u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u86 Z2788 86),(R Z7502 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3686⟩,⟨⟨Z1135,Z5502,Z1135,Z1135⟩,⟨Z2115,Z6486,Z2115,Z2115⟩,⟨Z2997,Z7650,Z2997,Z2997⟩,(R Z4117 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4738 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1203 u22 22),(R Z5535 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2148 44),Z6536,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3061 127),Z7684,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z377,(R Z4919 u76 76),Z377,Z377⟩,⟨Z1412,(R Z5824 u112 112),Z1412,Z1412⟩,⟨Z2345,Z6976,Z2345,Z2345⟩,(R u127 Z3252 127)⟩,⟨⟨Z689,(R Z5044 u76 76),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6098,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z7172,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3525⟩,⟨⟨Z949,(R Z5224 u90 90),Z949,Z949⟩,⟨(R u102 Z1973 102),(R Z6354 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2849 127),(R Z7528 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4766,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5585 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2180,Z6588,Z2180,Z2180⟩,⟨(R Z3121 u108 108),Z7714,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4963 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R Z5847 u112 112),Z1471,Z1471⟩,⟨(R u102 Z2391 102),Z7035,(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u63 Z3269 63)⟩,⟨⟨Z720,Z5100,Z720,Z720⟩,⟨Z1808,Z6156,Z1808,Z1808⟩,⟨Z2686,Z7350,Z2686,Z2686⟩,Z3579⟩,⟨⟨(R u68 Z1004 68),(R (R Z5427 u90 90) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2029,(R Z6400 u88 88),Z2029,Z2029⟩,⟨(R Z2911 u88 88),Z7576,(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3842⟩⟩,⟨⟨⟨Z247,Z4836,Z247,Z247⟩,⟨Z1341,Z5660,Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6652,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3185,Z7755,Z3185,Z3185⟩⟩,⟨⟨Z492,(R Z4985 u76 76),Z492,Z492⟩,⟨Z1510,Z5867,Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z7096,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨(R u79 Z750 79),Z5136,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z6256,Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z7450,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3635⟩,⟨⟨(R Z1075 u81 81),Z5462,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2084,Z6448,Z2084,Z2084⟩,⟨Z2972,Z7633,Z2972,Z2972⟩,Z3884⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z4898 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1395,Z5740,Z1395,Z1395⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6890,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3222⟩,⟨⟨(R Z586 u4 4),(R Z5009 u76 76),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6052,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z7120,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3434⟩,⟨⟨(R u15 Z768 15),Z5177,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1956 102),Z6306,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u86 Z2794 86),(R Z7506 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3706⟩,⟨⟨Z1155,Z5506,Z1155,Z1155⟩,⟨Z2131,Z6494,Z2131,Z2131⟩,⟨Z3008,Z7659,Z3008,Z3008⟩,(R Z4419 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4745 u76 76),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1235,(R Z5541 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2152 44),Z6546,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3085 44),Z7688,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u68 Z392 68),(R Z4930 u76 76),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1427,(R Z5832 u112 112),Z1427,Z1427⟩,⟨Z2351,Z6981,Z2351,Z2351⟩,(R u127 Z3256 127)⟩,⟨⟨Z694,(R Z5049 u76 76),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7311 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3545⟩,⟨⟨(R Z965 u81 81),Z5266,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1977,(R Z6364 u88 88),Z1977,Z1977⟩,⟨Z2859,(R Z7548 u88 88),Z2859,Z2859⟩,Z3810⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),Z4807,(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100)⟩,⟨Z1292,Z5606,Z1292,Z1292⟩,⟨(R Z2184 u108 108),Z6604,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3128 63),Z7727,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4967 u76 76) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1493,(R Z5853 u112 112),Z1493,Z1493⟩,⟨Z2401,Z7067,Z2401,Z2401⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z726 15),(R Z5108 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),Z6164,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2696 u100 100),Z7396,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3594⟩,⟨⟨(R u68 Z1016 68),Z5432,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u36 Z2037 36),Z6412,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2932 49),Z7587,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4857,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1362,(R Z5704 u112 112),Z1362,Z1362⟩,⟨(R u44 Z2245 44),Z6672,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3197,Z7778,Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u90 90),(R Z4990 u76 76),(R (R (R Z511 u66 66) u76 76) u90 90),(R (R (R Z511 u66 66) u76 76) u90 90)⟩,⟨Z1519,(R Z5871 u112 112),Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z7106,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3373⟩,⟨⟨(R u79 Z754 79),(R Z5144 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),Z6278,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z7487,Z2753,Z2753⟩,Z3661⟩,⟨⟨(R u86 Z1111 86),Z5488,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2096,Z6456,Z2096,Z2096⟩,⟨Z2986,Z7639,Z2986,Z2986⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4902,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1400,Z5746,Z1400,Z1400⟩,⟨(R u44 Z2261 44),(R Z6949 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3226⟩,⟨⟨(R u79 Z645 79),(R Z5030 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6060,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),Z7125,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5185,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1960 102),Z6320,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2806,(R Z7511 u88 88),Z2806,Z2806⟩,Z3759⟩,⟨⟨(R Z1179 u88 88),(R Z5510 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z6508,Z2136,Z2136⟩,⟨(R Z3015 u90 90),Z7665,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4669⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4750 u76 76),Z88,Z88⟩,⟨Z1260,(R (R Z5568 u90 90) u112 112),Z1260,Z1260⟩,⟨Z2156,Z6560,Z2156,Z2156⟩,⟨(R u44 Z3091 44),Z7697,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4952 u76 76) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1442 u90 90),Z5836,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2358,Z6991,Z2358,Z2358⟩,(R u127 Z3260 127)⟩,⟨⟨Z703,(R (R Z5053 u76 76) u112 112),Z703,Z703⟩,⟨Z1712,Z6126,Z1712,Z1712⟩,⟨Z2645,Z7331,Z2645,Z2645⟩,Z3551⟩,⟨⟨Z970,Z5295,Z970,Z970⟩,⟨Z2004,(R Z6380 u88 88),Z2004,Z2004⟩,⟨Z2878,(R Z7561 u88 88),Z2878,Z2878⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4813 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1300,Z5636,Z1300,Z1300⟩,⟨Z2189,Z6620,Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7734,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z465,(R (R Z4973 u76 76) u90 90),Z465,Z465⟩,⟨Z1497,(R Z5857 u112 112),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7083 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z742 79),(R Z5112 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1821 36),(R Z6238 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2705 49),Z7422,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3614⟩,⟨⟨(R Z1046 u22 22),Z5449,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u36 Z2047 36),Z6428,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2947 113),Z7604,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4881,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1381,Z5729,Z1381,Z1381⟩,⟨(R u44 Z2249 44),Z6700,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3203,Z7827,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),(R Z4997 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1540 86),Z6030,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2532 113),Z7111,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3380⟩,⟨⟨(R u15 Z760 15),Z5167,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1906 102),Z6286,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7494 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3668⟩,⟨⟨(R u86 (R u82 Z1121 82) 86),Z5496,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2108,Z6478,Z2108,Z2108⟩,⟨Z2990,Z7643,Z2990,Z2990⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4908 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,Z5750,Z1404,Z1404⟩,⟨Z2301,Z6961,Z2301,Z2301⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z657 79),(R Z5035 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,Z6072,Z1629,Z1629⟩,⟨(R u113 Z2573 113),Z7131,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3465⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R Z5189 u112 112),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨(R u102 Z1964 102),Z6338,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u63 Z2824 63),(R Z7516 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3763⟩,⟨⟨Z1188,(R (R Z5517 u90 90) u112 112),Z1188,Z1188⟩,⟨(R u44 Z2140 44),Z6520,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3036 63),Z7670,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4705⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21063 ok21063)
