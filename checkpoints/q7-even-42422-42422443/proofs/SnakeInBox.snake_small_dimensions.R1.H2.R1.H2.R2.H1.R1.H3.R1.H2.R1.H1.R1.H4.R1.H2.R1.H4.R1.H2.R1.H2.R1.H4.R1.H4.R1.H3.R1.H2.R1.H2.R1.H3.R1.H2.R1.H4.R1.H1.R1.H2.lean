import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s24248 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862945483724127797272) (lf 57349) (lf 57349)) (node (lf 15637881001) (lf 122610311954524) (lf 15637881001) (lf 15637881001)) (node (lf 118211661586583) (lf 9003056024455457079316) (lf 118211661586583) (lf 118211661586583)) (lf 141304224653501)) (node (node (lf 9597722763) (lf 819750793317302316) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 1099000919389798492) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 101167015542832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073)) (node (node (lf 13745439023113) (lf 1004418174752014344) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100906021021) (lf 8707745983091911983112) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250155) (lf 1044938479991849020) (lf 16846250155) (lf 16846250155)) (lf 3211625)) (node (node (lf 270359) (lf 1004423674323501094) (lf 270359) (lf 270359)) (node (lf 15772377291) (lf 9003074034455920082956) (lf 15772377291) (lf 15772377291)) (node (lf 16577880279) (lf 9003002015344788996178) (lf 16577880279) (lf 16577880279)) (lf 10469900316))) (node (node (node (lf 1089541) (lf 9297942723055982067736) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 1099000917242314812) (lf 33538124898317) (lf 33538124898317)) (node (lf 66526963769369) (lf 1044936279760633894) (lf 66526963769369) (lf 66526963769369)) (lf 2105595)) (node (node (lf 10537246853) (lf 105559559241772) (lf 10537246853) (lf 10537246853)) (node (lf 136902151184567) (lf 828743704423596040) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906709733) (lf 134152767569968) (lf 15906709733) (lf 15906709733)) (lf 3244337)) (node (node (lf 119309428007061) (lf 122604942131212) (lf 119309428007061) (lf 119309428007061)) (node (lf 11806492703664705601568) (lf 828743704692031500) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584210991) (lf 990910677626093656) (lf 7584210991) (lf 7584210991)) (lf 3424633)) (node (node (lf 1826967) (lf 972882534281707562) (lf 1826967) (lf 1826967)) (node (lf 1941645) (lf 846758097833033748) (lf 1941645) (lf 1941645)) (lf 136905775554745) (lf 14362001452))) (node (node (node (lf 2617319431) (lf 837755296490553372) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 909835989198389318) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510321755) (lf 8707809049979369701414) (lf 6510321755) (lf 6510321755)) (lf 8658067569)) (node (node (lf 12013756563) (lf 7896071250339426730030) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 9002776794681489833992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911015) (lf 1062957271447273520) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 14698111123) (lf 860278798225293332) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 8560054939110678544396) (lf 1630403) (lf 1630403)) (node (lf 8255332403) (lf 8560199080687033729084) (lf 8255332403) (lf 8255332403)) (lf 13087473688)) (node (node (lf 352291) (lf 122609640030256) (lf 352291) (lf 352291)) (node (lf 1089988771729391762) (lf 891813891221798932) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9445854496202495295672) (lf 117659958689846))) (node (node (node (lf 9740061028098481635332) (lf 1134992876326748188) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92487031319406406267060242) (lf 1004421478253002834) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 778331) (lf 882806693443436586) (lf 778331) (lf 778331)) (lf 3219847)) (node (node (lf 85772108734596) (lf 122609640030271) (lf 85772108734596) (lf 85772108734596)) (node (lf 4094124077) (lf 945857085945036808) (lf 4094124077) (lf 4094124077)) (node (lf 16712016101) (lf 1099005860212703280) (lf 16712016101) (lf 16712016101)) (lf 3359063)) (node (node (lf 103914386186381) (lf 1004421474092253204) (lf 103914386186381) (lf 103914386186381)) (node (lf 1777863) (lf 972878683977744396) (lf 1777863) (lf 1777863)) (node (lf 1024117) (lf 9002956971651933814852) (lf 1024117) (lf 1024117)) (lf 102264782405656)) (node (node (lf 100617059360903) (lf 972882534818578482) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852466245) (lf 7748515297854340235284) (lf 7852466245) (lf 7852466245)) (lf 68727329366077) (lf 14362083414)))) (node (node (node (node (lf 548869) (lf 9150341748868272947224) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 129757338861676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798002144061472918) (lf 101166210220070) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104664395965)) (node (node (lf 11476787339) (lf 1135002771930857516) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 1099008064269221996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 972875381952888880) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 10330573011789929414664) (lf 1004423672310235144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1135012671898730652) (lf 8560235080896750436360) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68727060930605) (lf 972885284000301124) (lf 68727060930605) (lf 68727060930605)) (lf 3178861)) (node (node (lf 86441664369572614215221262) (lf 1098983323579875366) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941707) (lf 7231871355800711905300) (lf 1941707) (lf 1941707)) (node (lf 16577650871) (lf 9003002018643323879512) (lf 16577650871) (lf 16577650871)) (lf 100066832859176))) (node (node (node (lf 1409392645) (lf 9150449835259330035736) (lf 1409392645) (lf 1409392645)) (node (lf 59927477755949) (lf 1004413780731969604) (lf 59927477755949) (lf 59927477755949)) (node (lf 136354006220952) (lf 7748479278952925855782) (lf 136354006220952) (lf 136354006220952)) (lf 2105535)) (node (node (lf 11745222795) (lf 136347495546924) (lf 11745222795) (lf 11745222795)) (node (lf 106115288604825) (lf 8707529810309797806088) (lf 106115288604825) (lf 106115288604825)) (node (lf 1941733) (lf 945859281344233520) (lf 1941733) (lf 1941733)) (lf 3391797)) (node (node (lf 7969822190145161576596) (lf 882810539720867852) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 141300197728441) (lf 8559955859918876213260) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856946281) (lf 1044956072177893468) (lf 62129856946281) (lf 62129856946281)) (lf 3187075)) (node (node (lf 1318945) (lf 1098983323848310826) (lf 1318945) (lf 1318945)) (node (lf 15906611341) (lf 945837291111579668) (lf 15906611341) (lf 15906611341)) (lf 141303956283609) (lf 16643981356))) (node (node (node (lf 10134560903) (lf 1134992876326191132) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622121) (lf 1044943978019749958) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869853) (lf 9003001991155533185062) (lf 6241869853) (lf 6241869853)) (lf 8658034785)) (node (node (lf 1220629) (lf 9298023806540972556346) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 882780298319101960) (lf 138001394393259) (lf 138001394393259)) (node (lf 9076870068535266164902) (lf 1098989367538040880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195205)) (node (node (lf 8043618171440365453450) (lf 1004400583371014164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 846753699786522636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443662547) (lf 8560280145480326545468) (lf 16443662547) (lf 16443662547)) (lf 12885426211)) (node (node (lf 1867944) (lf 127556167467056) (lf 1867944) (lf 1867944)) (node (lf 5973368901) (lf 990893083024130068) (lf 5973368901) (lf 5973368901)) (lf 16980599027) (lf 138550679928886))) (node (node (node (lf 10268778631) (lf 92366493286440) (lf 10268778631) (lf 10268778631)) (node (lf 133053122240658) (lf 1098993770618060882) (lf 133053122240658) (lf 133053122240658)) (node (lf 1827031) (lf 1062950678538584106) (lf 1827031) (lf 1827031)) (lf 3178761)) (node (node (lf 5838921751) (lf 860280996443275272) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 1062950676256882696) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925227) (lf 1062950679075455026) (lf 1925227) (lf 1925227)) (lf 3318163)) (node (node (lf 103914654638221) (lf 1098983322371915796) (lf 103914654638221) (lf 103914654638221)) (node (lf 1777861) (lf 1098979473544347660) (lf 1777861) (lf 1777861)) (node (lf 138555110105330) (lf 9002983993249698086980) (lf 138555110105330) (lf 138555110105330)) (lf 119856968712216)) (node (node (lf 1035927981128999046) (lf 1062972119552196658) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6241689621) (lf 9002893894868871446548) (lf 6241689621) (lf 6241689621)) (lf 114852675792889672658419772) (lf 917600)))) (node (node (node (node (lf 1106053) (lf 963853888912719896) (lf 1106053) (lf 1106053)) (node (lf 102266259726474) (lf 1004413780195098684) (lf 102266259726474) (lf 102266259726474)) (node (lf 8120901719) (lf 972868784883105830) (lf 8120901719) (lf 8120901719)) (lf 9445872513900345000124)) (node (node (lf 7453250302387237781643) (lf 100063074762796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 630578717843881992) (lf 135801968418983) (lf 135801968418983)) (node (lf 1089999768121016514) (lf 103366441533488) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3211559)) (node (node (lf 101715094462613) (lf 1099000913752653832) (lf 101715094462613) (lf 101715094462613)) (node (lf 516155) (lf 8707854069482969071624) (lf 516155) (lf 516155)) (node (lf 13429788193594314407980) (lf 1098986073566904388) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342701)) (node (node (lf 1564833) (lf 860285396771553322) (lf 1564833) (lf 1564833)) (node (lf 13624713357) (lf 9002758786880050085908) (lf 13624713357) (lf 13624713357)) (node (lf 113643749955258445950943320) (lf 9003074085033454960744) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 11275206696))) (node (node (node (lf 10000343173) (lf 963853890657894424) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 990899682979577924) (lf 26941189349415) (lf 26941189349415)) (node (lf 67626072694859) (lf 9002857875967457067046) (lf 67626072694859) (lf 67626072694859)) (lf 2056383)) (node (node (lf 5570207763) (lf 119853210615852) (lf 5570207763) (lf 5570207763)) (node (lf 864792845495894168) (lf 7231871349203642138632) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1892455) (lf 1062952873400696880) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 3959660571) (lf 1004418175020449804) (lf 3959660571) (lf 3959660571)) (node (lf 9445602264933595545760) (lf 747674507178983436) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13577380161132323242088) (lf 1099005864776204392) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3416479)) (node (node (lf 4362346521) (lf 14966784048) (lf 4362346521) (lf 4362346521)) (node (lf 12322920488879339913230) (lf 1062930883168043028) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 136905641107641) (lf 105564793733166))) (node (node (node (lf 13355835527) (lf 8043645193033766928412) (lf 13355835527) (lf 13355835527)) (node (lf 62125695672361) (lf 1099000917913403462) (lf 62125695672361) (lf 62125695672361)) (node (lf 8389369885) (lf 101166478655530) (lf 8389369885) (lf 8389369885)) (lf 8657838145)) (node (node (lf 237589) (lf 1135012667536048192) (lf 237589) (lf 237589)) (node (lf 9224227824150620029082) (lf 1062924286098276360) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642281) (lf 1062964968028782640) (lf 66528037642281) (lf 66528037642281)) (lf 3162439)) (node (node (lf 51131384569877) (lf 846758100181942292) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834057990151) (lf 972854491231944716) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846315731) (lf 9003056046445689634876) (lf 16846315731) (lf 16846315731)) (lf 16644595832)) (node (node (lf 1368103) (lf 134153237332016) (lf 1368103) (lf 1368103)) (node (lf 7852499027) (lf 7231970434992514236436) (lf 7852499027) (lf 7852499027)) (lf 16846315739) (lf 12885540928))) (node (node (node (lf 11342651529) (lf 819747498674798632) (lf 11342651529) (lf 11342651529)) (node (lf 7852236851) (lf 1044957723592818776) (lf 7852236851) (lf 7852236851)) (node (lf 12987084341976450695200) (lf 8560136020396645777450) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326217)) (node (node (lf 14429659287) (lf 105015709597704) (lf 14429659287) (lf 14429659287)) (node (lf 35738221912093) (lf 7969840191345168711688) (lf 35738221912093) (lf 35738221912093)) (node (lf 8255266891) (lf 8707908135768241799218) (lf 8255266891) (lf 8255266891)) (lf 3473761)) (node (node (lf 121508719730837) (lf 860285396503117862) (lf 121508719730837) (lf 121508719730837)) (node (lf 14564237449) (lf 9002857861673805905932) (lf 14564237449) (lf 14564237449)) (node (lf 2023543) (lf 8707908145663846449220) (lf 2023543) (lf 2023543)) (lf 138548666662936)) (node (node (lf 57727649128487) (lf 107764958822468) (lf 57727649128487) (lf 57727649128487)) (node (lf 48934106587207) (lf 8117513229723985657876) (lf 48934106587207) (lf 48934106587207)) (lf 139105067245805) (lf 16912449648)))) (node (node (node (node (lf 1138823) (lf 6715398552731947221016) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422538) (lf 1004423675799896124) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 66526426882073) (lf 8117369124431514189862) (lf 66526426882073) (lf 66526426882073)) (lf 1056891)) (node (node (lf 1206988891270258698) (lf 102261024309292) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9076653869361651826838) (lf 8707493781512778776584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258181) (lf 118759604551728) (lf 7047258181) (lf 7047258181)) (lf 3162411)) (node (node (lf 101715631349909) (lf 1004393985764278284) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564859) (lf 9003074032256896827400) (lf 1564859) (lf 1564859)) (node (lf 16980484325) (lf 1062960575082758218) (lf 16980484325) (lf 16980484325)) (lf 3539313)) (node (node (lf 1564827) (lf 882810541734133802) (lf 1564827) (lf 1564827)) (node (lf 1941701) (lf 7231889370199221420052) (lf 1941701) (lf 1941701)) (lf 13872528070710259417176) (lf 12214255660))) (node (node (node (lf 1220741) (lf 1134990677303361560) (lf 1220741) (lf 1220741)) (node (lf 131403384938639) (lf 1062957277017636932) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675210) (lf 9002893904764476096550) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958111)) (node (node (lf 12013707411) (lf 136347495825452) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120665752) (lf 9002758780282980319240) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 16040927463) (lf 945863679390810160) (lf 16040927463) (lf 16040927463)) (lf 3506491)) (node (node (lf 10537361547) (lf 1044957718492545036) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 765688905688498188) (lf 581699) (lf 581699)) (node (lf 8255348851) (lf 8560172059089269456956) (lf 8255348851) (lf 8255348851)) (lf 3383707)) (node (node (lf 12953329821) (lf 122608700391472) (lf 12953329821) (lf 12953329821)) (node (lf 133605361377491) (lf 8707664924895688933396) (lf 133605361377491) (lf 133605361377491)) (lf 9445854497302812360888) (lf 136351119769646))) (node (node (node (lf 7305658333200028598407) (lf 963856089681149980) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11216124826914795126824) (lf 1044957722653294666) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16980353181) (lf 1044928579018031146) (lf 16980353181) (lf 16980353181)) (lf 141304157634752)) (node (node (lf 702645114753925252) (lf 1135026961187078234) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362575931) (lf 846777894142705672) (lf 4362575931) (lf 4362575931)) (node (lf 13282196226605860028456) (lf 1062968266563715120) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3342667)) (node (node (lf 85837127663781805736280084) (lf 1004411578487455764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 1098955282677366796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007157) (lf 7969939303522319876164) (lf 2007157) (lf 2007157)) (lf 92369177608216)) (node (node (lf 96218610196615) (lf 1004406082942500914) (lf 96218610196615) (lf 96218610196615)) (node (lf 7852417045) (lf 8117414150532183326740) (lf 7852417045) (lf 7852417045)) (lf 16846119099) (lf 12885819456))) (node (node (node (lf 1812045835) (lf 864783493874843688) (lf 1812045835) (lf 1812045835)) (node (lf 169332575797298) (lf 1099000919121363032) (lf 169332575797298) (lf 169332575797298)) (node (lf 827459) (lf 8707746001783609655338) (lf 827459) (lf 827459)) (lf 3293453)) (node (node (lf 14429642887) (lf 882810539452432392) (lf 14429642887) (lf 14429642887)) (node (lf 8389107741) (lf 9002857859474782650376) (lf 8389107741) (lf 8389107741)) (node (lf 15906726059) (lf 891816092660973628) (lf 15906726059) (lf 15906726059)) (lf 3162467)) (node (node (lf 8117414157133615939732) (lf 1004410480183771174) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15638143113) (lf 9002956940865608237068) (lf 15638143113) (lf 15638143113)) (node (lf 16712130803) (lf 8117540285406610391122) (lf 16712130803) (lf 16712130803)) (lf 100066027552796)) (node (node (lf 11342766217) (lf 122609640865874) (lf 11342766217) (lf 11342766217)) (node (lf 135804250415315) (lf 8707836061681529323540) (lf 135804250415315) (lf 135804250415315)) (lf 139105067049149) (lf 7084252369413516525592))))) (node (node (node (node (node (lf 90117) (lf 7895963151853741735960) (lf 90117) (lf 90117)) (node (lf 15637749897) (lf 127556168122472) (lf 15637749897) (lf 15637749897)) (node (lf 135804116066455) (lf 9003074038853966594068) (lf 135804116066455) (lf 135804116066455)) (lf 141304224522429)) (node (node (lf 10403029131) (lf 837765192095219756) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544503578662) (lf 1062977068226936936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1892581) (lf 846774590507466800) (lf 1892581) (lf 1892581)) (lf 3375389)) (node (node (lf 48929945346057) (lf 972882532000006152) (lf 48929945346057) (lf 48929945346057)) (node (lf 139101174472861) (lf 9002893888271801679880) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772246187) (lf 1062952878501363772) (lf 15772246187) (lf 15772246187)) (lf 3228009)) (node (node (lf 270351) (lf 1044940128051331110) (lf 270351) (lf 270351)) (node (lf 1053962173196812426) (lf 747678905225494548) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880247) (lf 8707908153360427843666) (lf 16577880247) (lf 16577880247)) (lf 136349911810076))) (node (node (node (lf 872488965) (lf 7896071238244798824472) (lf 872488965) (lf 872488965)) (node (lf 59927477723179) (lf 891820491177246788) (lf 59927477723179) (lf 59927477723179)) (node (lf 16711885015) (lf 1062950678270148646) (lf 16711885015) (lf 16711885015)) (lf 2105591)) (node (node (lf 85771370446980) (lf 105560632983596) (lf 85771370446980) (lf 85771370446980)) (node (lf 101717107875993) (lf 6936642379230459625480) (lf 101717107875993) (lf 101717107875993)) (node (lf 16443580645) (lf 882808885621522480) (lf 16443580645) (lf 16443580645)) (lf 3309873)) (node (node (lf 119309428072601) (lf 105015709630476) (lf 119309428072601) (lf 119309428072601)) (node (lf 96718788228421268288176160) (lf 6936642381429482881036) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943791) (lf 1044953873154637912) (lf 16040943791) (lf 16040943791)) (lf 3449251)) (node (node (lf 1564815) (lf 990896932791222314) (lf 1564815) (lf 1564815)) (node (lf 15906611397) (lf 882786895388868628) (lf 15906611397) (lf 15906611397)) (lf 136905775456441) (lf 14630469676))) (node (node (node (lf 4764803079) (lf 864776894657429532) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365801) (lf 1004418178912763974) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725987057755) (lf 9002956955159259398182) (lf 68725987057755) (lf 68725987057755)) (lf 8658067553)) (node (node (lf 14161240211) (lf 864786793483468846) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 801715503818473480) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781959) (lf 1098986069003108400) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 12550627467) (lf 1004393986301149204) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 8707628891700623392780) (lf 1663171) (lf 1663171)) (node (lf 7718199347) (lf 8707773033276978577468) (lf 7718199347) (lf 7718199347)) (lf 548908)) (node (node (lf 417827) (lf 118760074313776) (lf 417827) (lf 417827)) (node (lf 1089990970752647314) (lf 909828289731313684) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8389615707) (lf 12214599734))) (node (node (node (lf 1188972293469052934) (lf 783718697226567720) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 133603213631667) (lf 1004423677276291154) (lf 133603213631667) (lf 133603213631667)) (node (lf 778327) (lf 972878685991010346) (lf 778327) (lf 778327)) (lf 3252619)) (node (node (lf 1237015) (lf 860264503768612872) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 972878683709308936) (lf 4094124061) (lf 4094124061)) (node (lf 136904835899561) (lf 1099008059235991600) (lf 136904835899561) (lf 136904835899561)) (lf 3424599)) (node (node (lf 88521223348365) (lf 1004423673115541524) (lf 88521223348365) (lf 88521223348365)) (node (lf 1908935) (lf 990893082487259148) (lf 1908935) (lf 1908935)) (node (lf 139104933028083) (lf 8117540277710028996676) (lf 139104933028083) (lf 139104933028083)) (lf 105563317338136)) (node (node (lf 819750800968704134) (lf 1004421476105519154) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5973254165) (lf 7969876226739257507860) (lf 5973254165) (lf 5973254165)) (lf 68727329235005) (lf 14362214486)))) (node (node (node (node (lf 90119) (lf 819738698689380376) (lf 90119) (lf 90119)) (node (lf 90068884532266470469812234) (lf 134155385372788) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9076798001593970114710) (lf 846767993437683750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104127525053)) (node (node (lf 13624270987) (lf 100060793061420) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 1099008066416705644) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 1044932977064558640) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 10330573015638421454856) (lf 1044940126038065160) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 138551150198940) (lf 9002956938666584981512) (lf 138551150198940) (lf 138551150198940)) (node (lf 13429788193594314408036) (lf 990899682509815876) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195245)) (node (node (lf 1319067) (lf 1099000915765919782) (lf 1319067) (lf 1319067)) (node (lf 1663117) (lf 7748380189865518874644) (lf 1663117) (lf 1663117)) (node (lf 9150697582724241866934) (lf 9003056061838852423768) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 105564391079976))) (node (node (node (lf 4630618117) (lf 83569326800920) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 945863686705791044) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794139) (lf 8117414160427787976742) (lf 1794139) (lf 1794139)) (lf 2056439)) (node (node (lf 11745222791) (lf 117654187327532) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184553) (lf 9002677715489687502856) (lf 136902151184553) (lf 136902151184553)) (node (lf 16443547845) (lf 972880879511109680) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 7969822186296669536392) (lf 1004410478438940684) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197728417) (lf 8707529812508821061644) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129722695729) (lf 1062970470687408220) (lf 62129722695729) (lf 62129722695729)) (lf 3219847)) (node (node (lf 2214830105) (lf 1099000916034355242) (lf 2214830105) (lf 2214830105)) (node (lf 1062970471896088716) (lf 972858889278455828) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 141303956283577) (lf 16912449580))) (node (node (node (lf 11208302727) (lf 7896026204447548293148) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688745) (lf 1044957722384859206) (lf 62125695688745) (lf 62125695688745)) (node (lf 8389402717) (lf 8707908129171172032550) (lf 8389402717) (lf 8389402717)) (lf 8658034753)) (node (node (lf 1946361877) (lf 963875879816708160) (lf 1946361877) (lf 1946361877)) (node (lf 138001260109979) (lf 945830694041813000) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908841) (lf 972892974139195440) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 1286173) (lf 105015709696020) (lf 1286173) (lf 1286173)) (node (lf 1876165) (lf 882782497342357516) (lf 1876165) (lf 1876165)) (node (lf 16443662515) (lf 8707854098070271393852) (lf 16443662515) (lf 16443662515)) (lf 12885450816)) (node (node (lf 15302197380) (lf 127558314950704) (lf 15302197380) (lf 15302197380)) (node (lf 7852466259) (lf 1044936278552674324) (lf 7852466259) (lf 7852466259)) (lf 16980599019) (lf 12483035194))) (node (node (node (lf 92919001325701) (lf 1134999473395957800) (lf 92919001325701) (lf 92919001325701)) (node (lf 133053390676114) (lf 1099000918718709842) (lf 133053390676114) (lf 133053390676114)) (node (lf 12987084341976450695256) (lf 1098979475557613610) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3211529)) (node (node (lf 10268893331) (lf 105012487651336) (lf 10268893331) (lf 10268893331)) (node (lf 4362575917) (lf 1098979473275912200) (lf 4362575917) (lf 4362575917)) (node (lf 8255283307) (lf 1098979476094484530) (lf 8255283307) (lf 8255283307)) (lf 3375457)) (node (node (lf 121508719763613) (lf 1099000914557960212) (lf 121508719763613) (lf 121508719763613)) (node (lf 1908933) (lf 7231970430594467725324) (lf 1908933) (lf 1908933)) (node (lf 136355885498596) (lf 8560280149878373056580) (lf 136355885498596) (lf 136355885498596)) (lf 10201333784)) (node (node (lf 1035927981531652230) (lf 1099000916571226162) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7852498965) (lf 8707754996888236507156) (lf 7852498965) (lf 7852498965)) (lf 114852675792889672658288700) (lf 16643981408)))) (node (node (node (node (lf 1138821) (lf 83569326522392) (lf 1138821) (lf 1138821)) (node (lf 128655344124075) (lf 1004418178241675324) (lf 128655344124075) (lf 128655344124075)) (node (lf 5973401625) (lf 1044926379994775590) (lf 5973401625) (lf 5973401625)) (lf 9445872513899808129212)) (node (node (lf 1155085) (lf 1116992771199516716) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 828739306377019400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 107764488110128) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 119307280507029) (lf 860268902083624972) (lf 119307280507029) (lf 119307280507029)) (node (lf 516151) (lf 9003001974662858768392) (lf 516151) (lf 516151)) (node (lf 13429788191944845590572) (lf 972886383511928902) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3457393)) (node (node (lf 1826977) (lf 122607895920682) (lf 1826977) (lf 1826977)) (node (lf 15906611403) (lf 765693303735009300) (lf 15906611403) (lf 15906611403)) (lf 13872528070710259515496) (lf 136350717116456))) (node (node (node (lf 1122437) (lf 981868288093667352) (lf 1122437) (lf 1122437)) (node (lf 96218744414351) (lf 1004423676336767044) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033349713947) (lf 7748515307749944885286) (lf 50033349713947) (lf 50033349713947)) (lf 2023663)) (node (node (lf 5570453523) (lf 1135026961187029036) (lf 5570453523) (lf 5570453523)) (node (lf 1116998273120780456) (lf 7748380183268449107976) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7047274567) (lf 1098981670956531760) (lf 7047274567) (lf 7047274567)) (lf 3506487)) (node (node (lf 6107144219) (lf 972882532268441612) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231151776) (lf 6936723446222775697420) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13577380161132323242032) (lf 1099008063799459948) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3441021)) (node (node (lf 6509830169) (lf 105015977410608) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 1098959680723877908) (lf 1728595) (lf 1728595)) (lf 141303956054201) (lf 117659421818926))) (node (node (node (lf 11208417415) (lf 864776896805077020) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446957) (lf 1004418179181199434) (lf 62126769446957) (lf 62126769446957)) (node (lf 16980353243) (lf 846770192460939306) (lf 16980353243) (lf 16980353243)) (lf 17249050873)) (node (node (lf 86321931657363) (lf 136347495694414) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150619963546) (lf 1098953083654111240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282196226605860044900) (lf 1098993765584617520) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293511)) (node (node (lf 51131384569869) (lf 1004406080929234964) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736546106338197510) (lf 990868890009862156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846315699) (lf 9003074060844199149628) (lf 16846315699) (lf 16846315699)) (lf 107212584615960)) (node (node (lf 88859811084653856798556166) (lf 134155384815664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241804309) (lf 7305757411287486660628) (lf 6241804309) (lf 6241804309)) (lf 16846315707) (lf 117660629778496))) (node (node (node (lf 756688309476966532) (lf 837761896110571560) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7852154901) (lf 1062968272133914712) (lf 7852154901) (lf 7852154901)) (node (lf 12987084341976450662432) (lf 8707709972986590625834) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3178765)) (node (node (lf 12282159251) (lf 122607895642120) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 8117414143935113560072) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181262891) (lf 9003056040948131495986) (lf 7181262891) (lf 7181262891)) (lf 3490145)) (node (node (lf 121508719730829) (lf 105015709843494) (lf 121508719730829) (lf 121508719730829)) (node (lf 1908953) (lf 8560172032700990390284) (lf 1908953) (lf 1908953)) (node (lf 8121147479) (lf 9003056050843736145988) (lf 8121147479) (lf 8121147479)) (lf 92369446043676)) (node (node (lf 57727112241161) (lf 122608701341764) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038939215151126) (lf 8707809040083765051412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105067245789) (lf 138555109113976)))) (node (node (node (node (lf 1204359) (lf 6862972505321892069400) (lf 1204359) (lf 1204359)) (node (lf 33538393350187) (lf 1044940129527726140) (lf 33538393350187) (lf 33538393350187)) (node (lf 8120967257) (lf 8560090982201348735014) (lf 8120967257) (lf 8120967257)) (lf 1056887)) (node (node (lf 9887652997285959254020) (lf 102262098051116) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653868811560468630) (lf 9002641686692668473352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 120958627840048) (lf 7852630117) (lf 7852630117)) (lf 3309867)) (node (node (lf 119307817394325) (lf 860280996711710732) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564855) (lf 6124985642184786214924) (lf 1564855) (lf 1564855)) (node (lf 138554371817700) (lf 972892980581695570) (lf 138554371817700) (lf 138554371817700)) (lf 3252619)) (node (node (lf 1826971) (lf 1004410480452206634) (lf 1826971) (lf 1826971)) (node (lf 1613965) (lf 8560054943508725055508) (lf 1613965) (lf 1613965)) (lf 13872528070710125199448) (lf 12482723884))) (node (node (node (lf 1613957) (lf 1116976278525575192) (lf 1613957) (lf 1613957)) (node (lf 855780147877691534) (lf 1062972120760156228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 7969885243834116915238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1958079)) (node (node (lf 14161191059) (lf 138546787516460) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 828755799051681800) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 972885277557686320) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 12550643867) (lf 1062954524816015372) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 828755799320117260) (lf 614467) (lf 614467)) (node (lf 7852679251) (lf 8707746011679214305340) (lf 7852679251) (lf 7852679251)) (lf 3441023)) (node (node (lf 12953329817) (lf 108864469516336) (lf 12953329817) (lf 12953329817)) (node (lf 120410953375891) (lf 9002812830075578630164) (lf 120410953375891) (lf 120410953375891)) (lf 9445854497302812229816) (lf 138550143057966))) (node (node (node (lf 1122313) (lf 981870487116922908) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1062972121162809418) (lf 1466419) (lf 1466419)) (node (lf 138553297944732) (lf 1062942977795948586) (lf 138553297944732) (lf 138553297944732)) (lf 3162371)) (node (node (lf 85772108734610) (lf 1135026961187209306) (lf 85772108734610) (lf 85772108734610)) (node (lf 35738222026797) (lf 882806691161735176) (lf 35738222026797) (lf 35738222026797)) (node (lf 16712016103) (lf 1098997064119550000) (lf 16712016103) (lf 16712016103)) (lf 3359055)) (node (node (lf 86322065875085) (lf 1004413777510744084) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630405) (lf 828760197366693900) (lf 1630405) (lf 1630405)) (node (lf 8389599349) (lf 8117513256112264724548) (lf 8389599349) (lf 8389599349)) (lf 10200907800)) (node (node (lf 127005338443943) (lf 882810542271004722) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241853509) (lf 8560136008302017871892) (lf 6241853509) (lf 6241853509)) (lf 9298289549712696230074) (lf 136352327729216))) (node (node (node (lf 2885787659) (lf 864783494948585512) (lf 2885787659) (lf 2885787659)) (node (lf 1387172460931465236) (lf 1044956072647655516) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 876647) (lf 9002893906963499352106) (lf 876647) (lf 876647)) (lf 3326221)) (node (node (lf 14429905047) (lf 1004410478170505224) (lf 14429905047) (lf 14429905047)) (node (lf 68723570745373) (lf 7748515291257270468616) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943819) (lf 945859288189517884) (lf 16040943819) (lf 16040943819)) (lf 3228003)) (node (node (lf 8117414157133615939724) (lf 1004411579695415334) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1044953874094915720) (lf 9002983962463372509196) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712130791) (lf 8707836095766389784658) (lf 16712130791) (lf 16712130791)) (lf 105563585773596)) (node (node (lf 15637749927) (lf 118760075100248) (lf 15637749927) (lf 15637749927)) (node (lf 119311441748119) (lf 9002983966861419020308) (lf 119311441748119) (lf 119311441748119)) (lf 141304224719085) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 155653) (lf 756688306724732952) (lf 155653) (lf 155653)) (node (lf 1044936279962468488) (lf 127558315606120) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9076798002144061571270) (lf 6936741474914936373286) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664527069)) (node (node (lf 11476770955) (lf 864786790262095916) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544503578646) (lf 1062977070374420584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925349) (lf 882803388063301680) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 48929945329673) (lf 1004421473286946824) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565801365660) (lf 8707773004689676255240) (lf 105565801365660) (lf 105565801365660)) (node (lf 1941613) (lf 1098981675520393276) (lf 1941613) (lf 1941613)) (lf 3309929)) (node (node (lf 221207) (lf 1062954526560845862) (lf 221207) (lf 221207)) (node (lf 1663173) (lf 828753600833699860) (lf 1663173) (lf 1663173)) (node (lf 16577781975) (lf 9003056058540317540434) (lf 16577781975) (lf 16577781975)) (lf 11274649640))) (node (node (node (lf 1409359877) (lf 864774697781821464) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 1004411581708681284) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564384921) (lf 7231970444888118886438) (lf 14564384921) (lf 14564384921)) (lf 2105583)) (node (node (lf 5301723147) (lf 1116998268757737516) (lf 5301723147) (lf 5301723147)) (node (lf 136901614297257) (lf 8117233999950018412552) (lf 136901614297257) (lf 136901614297257)) (node (lf 1908965) (lf 891816085010481200) (lf 1908965) (lf 1908965)) (lf 3162419)) (node (node (lf 6789122479188201341064) (lf 122607895674892) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806492703664705503264) (lf 7231790286609372577804) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040911023) (lf 1062968271664152664) (lf 16040911023) (lf 16040911023)) (lf 3506553)) (node (node (lf 1826959) (lf 1004423674591936554) (lf 1826959) (lf 1826959)) (node (lf 14832672909) (lf 891794094777827348) (lf 14832672909) (lf 14832672909)) (lf 136905775325369) (lf 786476))) (node (node (node (lf 4765048839) (lf 85768349777948) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622125) (lf 1004421477447696454) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332555816989) (lf 8560262118987189125158) (lf 53332555816989) (lf 53332555816989)) (lf 8658067521)) (node (node (lf 14161436819) (lf 9298140893534214635566) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 101164196954120) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577781927) (lf 1098987168514752560) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 14698111115) (lf 1004396185324437524) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 801717702841729036) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 8117513251714218213436) (lf 16577896691) (lf 16577896691)) (lf 1597484)) (node (node (lf 15369314437) (lf 120959097602096) (lf 15369314437) (lf 15369314437)) (node (lf 8929206034056095482002) (lf 945857086750343188) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615675) (lf 12214730806))) (node (node (node (lf 1188972293469052932) (lf 837761893560320040) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 102266796662930) (lf 1044957723190165586) (lf 102266796662930) (lf 102266796662930)) (node (lf 778319) (lf 990893084500525098) (lf 778319) (lf 778319)) (lf 3293443)) (node (node (lf 3691192343) (lf 860268901815189512) (lf 3691192343) (lf 3691192343)) (node (lf 8389107771) (lf 990893082218823688) (lf 8389107771) (lf 8389107771)) (node (lf 15638241449) (lf 972878686527881266) (lf 15638241449) (lf 15638241449)) (lf 3490135)) (node (node (lf 103914654638229) (lf 1044957719029415956) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630345) (lf 1044936278015803404) (lf 1630345) (lf 1630345)) (node (lf 139104933028069) (lf 8560262135479863541828) (lf 139104933028069) (lf 139104933028069)) (lf 10201186328)) (node (node (lf 1035927981531660455) (lf 1044940128856637490) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7852466197) (lf 8117450179329202356244) (lf 7852466197) (lf 7852466197)) (lf 68726792364093) (lf 136353804124246)))) (node (node (node (node (lf 155659) (lf 864774695634173976) (lf 155659) (lf 155659)) (node (lf 102816082649227) (lf 882810542942093372) (lf 102816082649227) (lf 102816082649227)) (node (lf 1777753) (lf 882796790993518630) (lf 1777753) (lf 1777753)) (lf 9445872513900345131228)) (node (node (lf 11476885643) (lf 963870381587218476) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 5460866824533992112136) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 1062947375842476080) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 10330573015638421438472) (lf 1044957718224109576) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 138551351550108) (lf 8560262102494514708488) (lf 138551351550108) (lf 138551351550108)) (node (lf 110016824881924623630630956) (lf 1044942878038360132) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3244397)) (node (node (lf 1319063) (lf 105014769352746) (lf 1319063) (lf 1319063)) (node (lf 14832722117) (lf 8560036929110215540756) (lf 14832722117) (lf 14832722117)) (node (lf 2039929) (lf 9003074076237361938520) (lf 2039929) (lf 2039929)) (lf 117659019165736))) (node (node (node (lf 4630683653) (lf 1116976278525296664) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723149) (lf 1004418178778546244) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133398278219) (lf 8560136018197622521894) (lf 51133398278219) (lf 51133398278219)) (lf 2056431)) (node (node (lf 95667109314694) (lf 117655261069356) (lf 95667109314694) (lf 95667109314694)) (node (lf 136902151184537) (lf 828753600028393480) (lf 136902151184537) (lf 136902151184537)) (node (lf 2007269) (lf 990895278289027120) (lf 2007269) (lf 2007269)) (lf 3359031)) (node (node (lf 7969822190145161576584) (lf 891817738975625228) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 869299194305118368) (lf 9002677717688710758412) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 70926084186161) (lf 1098999267706437724) (lf 70926084186161) (lf 70926084186161)) (lf 3375485)) (node (node (lf 4362346525) (lf 105015306240048) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339946054) (lf 990873288056373268) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 136905641238745) (lf 100067235512366))) (node (node (node (lf 13355786375) (lf 7084387479601361141788) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446959) (lf 1062958376529264710) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510321693) (lf 9003056034351061729318) (lf 6510321693) (lf 6510321693)) (lf 8657969249)) (node (node (lf 1946361877) (lf 105560633245760) (lf 1946361877) (lf 1946361877)) (node (lf 7010609527555859234970) (lf 972852292208689160) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66528037642343) (lf 990907372917112880) (lf 66528037642343) (lf 66528037642343)) (lf 3293509)) (node (node (lf 33537050976269) (lf 122607895740436) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613957) (lf 891789696731316236) (lf 1613957) (lf 1613957)) (node (lf 16577880275) (lf 9003002003250161090620) (lf 16577880275) (lf 16577880275)) (lf 13087801408)) (node (node (lf 15302197380) (lf 129755190755376) (lf 15302197380) (lf 15302197380)) (node (lf 5973368853) (lf 1062950677062189076) (lf 5973368853) (lf 5973368853)) (lf 16980599003) (lf 12483166266))) (node (node (node (lf 10268778629) (lf 7084333443002902364200) (lf 10268778629) (lf 10268778629)) (node (lf 1089973376620322962) (lf 990910678095855704) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12986944728738600517664) (lf 7231970447087142141994) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227913)) (node (node (lf 10268893319) (lf 860285394489851912) (lf 10268893319) (lf 10268893319)) (node (lf 4362575901) (lf 7231970428395444469768) (lf 4362575901) (lf 4362575901)) (node (lf 7315742795) (lf 8707746006181656166450) (lf 7315742795) (lf 7315742795)) (lf 3408225)) (node (node (lf 103914386137229) (lf 105014500917286) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613961) (lf 8560136003903971360780) (lf 1613961) (lf 1613961)) (node (lf 138554908754148) (lf 8707854102468317904964) (lf 138554908754148) (lf 138554908754148)) (lf 10201464856)) (node (node (lf 1384489) (lf 105015978426428) (lf 1384489) (lf 1384489)) (node (lf 7852302357) (lf 9002920916466635718676) (lf 7852302357) (lf 7852302357)) (lf 114852675792889672121417788) (lf 16912449632)))) (node (node (node (node (lf 1204357) (lf 1116976278525018136) (lf 1204357) (lf 1204357)) (node (lf 128654538793098) (lf 972882535489667132) (lf 128654538793098) (lf 128654538793098)) (node (lf 66526963769431) (lf 1062940778772693030) (lf 66526963769431) (lf 66526963769431)) (lf 9335178535360133824700)) (node (node (lf 9887652997285959254020) (lf 1135007169977434156) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653869361651925158) (lf 6936606350433440595976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315726437) (lf 111063023042608) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 119309428007063) (lf 1004384090159480844) (lf 119309428007063) (lf 119309428007063)) (node (lf 516143) (lf 8707908112678497615880) (lf 516143) (lf 516143)) (node (lf 13429788193594314358828) (lf 1098987173078532166) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3482023)) (node (node (lf 1269911) (lf 860290894329774122) (lf 1269911) (lf 1269911)) (node (lf 14832722061) (lf 828755799856988180) (lf 14832722061) (lf 14832722061)) (lf 13872528070710259515480) (lf 138549740404776))) (node (node (node (lf 10000375941) (lf 9298140881439586730008) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 1044942878508122180) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 8560172046994641551398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023647)) (node (node (lf 10134659219) (lf 136347495694380) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780440) (lf 7969741112153366380552) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7047274535) (lf 891820483057057840) (lf 7047274535) (lf 7047274535)) (lf 3522871)) (node (node (lf 6107389979) (lf 1004423672578670604) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 8707610877302113878028) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13577380161132323209264) (lf 7453367414664683094076) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3506557)) (node (node (lf 6510092321) (lf 122608163455024) (lf 6510092321) (lf 6510092321)) (node (lf 6107619411) (lf 6936777493816350752788) (lf 6107619411) (lf 6107619411)) (lf 136904835801273) (lf 11677728814))) (node (node (node (lf 13355901063) (lf 864776897878818844) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446953) (lf 972888583004946506) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853149) (lf 882798990016774186) (lf 14832853149) (lf 14832853149)) (lf 17249050817)) (node (node (lf 86321931657349) (lf 981902374027870294) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227823600260169882) (lf 8560090965708674318344) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282160193960349040680) (lf 990910671452045360) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342663)) (node (node (lf 85835946946058649289785356) (lf 882810540257738772) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736550504384708614) (lf 1044912086343614476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16309182643) (lf 7453376426261984362564) (lf 16309182643) (lf 16309182643)) (lf 13087014956)) (node (node (lf 88859811120682653817520134) (lf 105015709941810) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852417093) (lf 7453331363877431509012) (lf 7852417093) (lf 7852417093)) (lf 16846250203) (lf 119859653066816))) (node (node (node (lf 1138699) (lf 837761897184313384) (lf 1138699) (lf 1138699)) (node (lf 7852236821) (lf 1062972122102333528) (lf 7852236821) (lf 7852236821)) (node (lf 843877) (lf 9002857878166480322602) (lf 843877) (lf 843877)) (lf 3195149)) (node (node (lf 14429642899) (lf 860290892048072712) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 8560136001704948105224) (lf 4094009373) (lf 4094009373)) (node (lf 16040960235) (lf 9003074055346641010738) (lf 16040960235) (lf 16040960235)) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 122607895887910) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1777801) (lf 8707745985290935238668) (lf 1777801) (lf 1777801)) (node (lf 8121147447) (lf 9003074065242245660740) (lf 8121147447) (lf 8121147447)) (lf 10469343260)) (node (node (lf 57727649128457) (lf 108864470450246) (lf 57727649128457) (lf 57727649128457)) (node (lf 103367511432038939215052822) (lf 9002956945263654748180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067245757) (lf 6198808653873847435288)))) (node (node (node (node (lf 1204363) (lf 7895990173451506008088) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 1044957721713770556) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510288921) (lf 846777896155971622) (lf 6510288921) (lf 6510288921)) (lf 1007735)) (node (node (lf 1206988891270258692) (lf 1135009369000722476) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106115288719529) (lf 6124985639985762959368) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315693637) (lf 127555697705008) (lf 7315693637) (lf 7315693637)) (lf 3178801)) (node (node (lf 101715094446217) (lf 1004396184787566604) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564847) (lf 666609713886167052) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 990907379091210322) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 1237135) (lf 891817740988891178) (lf 1237135) (lf 1237135)) (node (lf 1941725) (lf 801722100888240148) (lf 1941725) (lf 1941725)) (lf 136905775554793) (lf 12885426220))) (node (node (node (lf 1105927) (lf 756690502258327580) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 1098986074036666436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 8707773021182350671910) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445859000902036996286)) (node (node (lf 12013723795) (lf 1135043453861691436) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 6936741458422261956616) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 990899676335603760) (lf 15638257831) (lf 15638257831)) (lf 3375425)) (node (node (lf 14698127515) (lf 1062972117002059788) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 6936741460621285212172) (lf 680003) (lf 680003)) (node (lf 7852679219) (lf 9002893916859104002108) (lf 7852679219) (lf 7852679219)) (lf 3506559)) (node (node (lf 105563922071704) (lf 111063492804656) (lf 105563922071704) (lf 105563922071704)) (node (lf 1089990970954113218) (lf 846777894948012052) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9187586568371679461560) (lf 105565330604086))) (node (node (node (lf 1188963496369373188) (lf 9298140883638609985564) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3959873587) (lf 1099000918181838922) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 1098971775351783466) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 83572884127876) (lf 136347495825504) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738222026781) (lf 891813890416492552) (lf 35738222026781) (lf 35738222026781)) (node (lf 136904835915945) (lf 1098999263142838320) (lf 136904835915945) (lf 136904835915945)) (lf 3440975)) (node (node (lf 103914386186389) (lf 1004418175557320724) (lf 103914386186389) (lf 103914386186389)) (node (lf 14564253893) (lf 846777894411141132) (lf 14564253893) (lf 14564253893)) (node (lf 8389599349) (lf 8560235113882099269700) (lf 8389599349) (lf 8389599349)) (lf 95667712540696)) (node (node (lf 100616656707719) (lf 1004410480989077554) (lf 100616656707719) (lf 100616656707719)) (node (lf 7852499033) (lf 8707709960891962720276) (lf 7852499033) (lf 7852499033)) (lf 2072701) (lf 138551351017536))) (node (node (node (lf 5033271307) (lf 963862685677174824) (lf 5033271307) (lf 5033271307)) (node (lf 169332575715348) (lf 1044957723861254236) (lf 169332575715348) (lf 169332575715348)) (node (lf 942187) (lf 8707908131370195288106) (lf 942187) (lf 942187)) (lf 3375385)) (node (node (lf 7896026202252887867526) (lf 891817738707189768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115557187741) (lf 8117450172732132589576) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040943787) (lf 972880885953790012) (lf 16040943787) (lf 16040943787)) (lf 3309923)) (node (node (lf 8117414155484147122316) (lf 1004418176765280294) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 8707908114877520871436) (lf 1663051) (lf 1663051)) (node (lf 16712130775) (lf 9002984000946279481426) (lf 16712130775) (lf 16712130775)) (lf 10469621788)) (node (node (lf 128105521160359) (lf 122610043519064) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311441649815) (lf 9003001981259928535060) (lf 119311441649815) (lf 119311441649815)) (lf 141304224719069) (lf 702645111196188696))))) (node (node (node (node (node (lf 286725) (lf 756688307798474776) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 129755191378028) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 8707628905994274553894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104664527037)) (node (node (lf 13624254603) (lf 95665028186156) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544503480342) (lf 1099005867393450088) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990885) (lf 909824986230177840) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 10330573015638421454868) (lf 990896930509520904) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 138551351550138) (lf 8117513223126915891208) (lf 138551351550138) (lf 138551351550138)) (node (lf 62129722712109) (lf 945863686236028996) (lf 62129722712109) (lf 62129722712109)) (lf 3342697)) (node (node (lf 188431) (lf 1062972118746890278) (lf 188431) (lf 188431)) (node (lf 1810635) (lf 6936723450620822208532) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 9003074072938827055186) (lf 16577781943) (lf 16577781943)) (lf 95668786282536))) (node (node (node (lf 4630585349) (lf 864774698855563288) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350157) (lf 909834889686761540) (lf 33538393350157) (lf 33538393350157)) (node (lf 16711884953) (lf 7453331373773036159014) (lf 16711884953) (lf 16711884953)) (lf 2105567)) (node (node (lf 5301723143) (lf 1135012667535654956) (lf 5301723143) (lf 5301723143)) (node (lf 136901614297241) (lf 8559955857719852957704) (lf 136901614297241) (lf 136901614297241)) (node (lf 16443613413) (lf 909830483788398640) (lf 16443613413) (lf 16443613413)) (lf 3375413)) (node (node (lf 7969714099905612644488) (lf 1004406080392364044) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115557171361) (lf 7305577262904345001996) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407344877742) (lf 1098997068683182168) (lf 131407344877742) (lf 131407344877742)) (lf 3539321)) (node (node (lf 8191210140627507527822) (lf 1044957720505810986) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906414733) (lf 909808493555744788) (lf 15906414733) (lf 15906414733)) (lf 141303956283625) (lf 917548))) (node (node (node (lf 9597689991) (lf 85769423519772) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688749) (lf 1004423676470984774) (lf 62125695688749) (lf 62125695688749)) (node (lf 8389369947) (lf 8707854085975643488294) (lf 8389369947) (lf 8389369947)) (lf 8658034801)) (node (node (lf 7748434236364146507923) (lf 864793389479493690) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 846751500763267080) (lf 103916399583387) (lf 103916399583387)) (node (lf 15503777959) (lf 1044946171204288560) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 14698373275) (lf 122605479002132) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 101164465389580) (lf 1613893) (lf 1613893)) (node (lf 16846332147) (lf 8560235109484052758588) (lf 16846332147) (lf 16846332147)) (lf 13087719478)) (node (node (lf 1376388) (lf 122610311200816) (lf 1376388) (lf 1376388)) (node (lf 6241853523) (lf 972878684514615316) (lf 6241853523) (lf 6241853523)) (lf 8255135803) (lf 136351656640566))) (node (node (node (lf 92919001325703) (lf 864783491727196200) (lf 92919001325703) (lf 92919001325703)) (node (lf 133053390700723) (lf 1062972121699680338) (lf 133053390700723) (lf 133053390700723)) (node (lf 1827035) (lf 1044936280029069354) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 5838675991) (lf 1004384089891045384) (lf 5838675991) (lf 5838675991)) (node (lf 33539064438813) (lf 1044936277747367944) (lf 33539064438813) (lf 33539064438813)) (node (lf 16712016041) (lf 1044936280565940274) (lf 16712016041) (lf 16712016041)) (lf 3490139)) (node (node (lf 121506840682645) (lf 1062972117538930708) (lf 121506840682645) (lf 121506840682645)) (node (lf 15638143175) (lf 1062950676525318156) (lf 15638143175) (lf 15638143175)) (node (lf 1135043461982863588) (lf 8707836088069808390212) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 117657945423896)) (node (node (lf 1035923583082487942) (lf 1044957721042681906) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7852499013) (lf 8707745989688981749780) (lf 7852499013) (lf 7852499013)) (lf 114852675792889672658419804) (lf 14630649946)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83568118562840) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 1004410481660166204) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510288983) (lf 945847186716229670) (lf 6510288983) (lf 6510288983)) (lf 9445872513900345131196)) (node (node (lf 13624500363) (lf 100062001020972) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 6272523563778688778248) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990891) (lf 1098976173398310960) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 84122774184073) (lf 1062954524547579912) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 8707836055084459556872) (lf 532543) (lf 532543)) (node (lf 13429734148749317144620) (lf 1062957276547874884) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309933)) (node (node (lf 1319055) (lf 122606955397162) (lf 1319055) (lf 1319055)) (node (lf 15906463941) (lf 8707610881700160389140) (lf 15906463941) (lf 15906463941)) (node (lf 66528306077785) (lf 9003056064037875679324) (lf 66528306077785) (lf 66528306077785)) (lf 11275075624))) (node (node (node (lf 9463472261) (lf 963853889584152600) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1004421477313478724) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 8707709970787567370278) (lf 67626206978123) (lf 67626206978123)) (lf 2056415)) (node (node (lf 3422724115) (lf 1117010363385823276) (lf 3422724115) (lf 3422724115)) (node (lf 136901614182553) (lf 6936723444023752441864) (lf 136901614182553) (lf 136901614182553)) (node (lf 1876165) (lf 1044938474622779440) (lf 1876165) (lf 1876165)) (lf 3408183)) (node (node (lf 7969822190145161560200) (lf 1004411577950584844) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1153027620231151800) (lf 6272640659568023879692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 70926084153393) (lf 1062977067757174888) (lf 70926084153393) (lf 70926084153393)) (lf 3391869)) (node (node (lf 6509830173) (lf 12819300400) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 1044916484390125588) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905641238713) (lf 102266258800686))) (node (node (node (lf 11208351879) (lf 837755299040804892) (lf 11208351879) (lf 11208351879)) (node (lf 35737416605737) (lf 1062972120894373958) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725987057693) (lf 9003074048749571244070) (lf 68725987057693) (lf 68725987057693)) (lf 8657969217)) (node (node (lf 204821) (lf 1116998268757999680) (lf 204821) (lf 204821)) (node (lf 9224227824150620029098) (lf 1044909887320358920) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642341) (lf 1044950569250865200) (lf 66528037642341) (lf 66528037642341)) (lf 3342661)) (node (node (lf 51129237020685) (lf 846758098034458644) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687948871) (lf 945832893065068556) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577880243) (lf 8707908141265799938108) (lf 16577880243) (lf 16577880243)) (lf 1597552)) (node (node (lf 1867908) (lf 129757338239024) (lf 1867908) (lf 1867908)) (node (lf 6241804357) (lf 1098979474081218580) (lf 6241804357) (lf 6241804357)) (lf 16980598971) (lf 136351925076026))) (node (node (node (lf 11342520453) (lf 783718701655769128) (lf 11342520453) (lf 11342520453)) (node (lf 4094058517) (lf 1004423677678944344) (lf 4094058517) (lf 4094058517)) (node (lf 106390194929471084095537184) (lf 8117414162626811232298) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3293449)) (node (node (lf 12282175639) (lf 1004400582565707784) (lf 12282175639) (lf 12282175639)) (node (lf 8389140541) (lf 7748479262460251439112) (lf 8389140541) (lf 8389140541)) (node (lf 7315742763) (lf 9002893911361545863218) (lf 7315742763) (lf 7315742763)) (lf 3440993)) (node (node (lf 121506572181645) (lf 122606686961702) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638143173) (lf 8707709956493916209164) (lf 15638143173) (lf 15638143173)) (node (lf 138555110105316) (lf 9003002007648207601732) (lf 138555110105316) (lf 138555110105316)) (lf 136349643374616)) (node (node (lf 26940786663433) (lf 122608164470844) (lf 26940786663433) (lf 26940786663433)) (node (lf 1761367) (lf 7969939277134040809492) (lf 1761367) (lf 1761367)) (lf 114852675792886373586534460) (lf 16643981424)))) (node (node (node (node (lf 1597573) (lf 1134990677302935576) (lf 1597573) (lf 1597573)) (node (lf 128655344099466) (lf 1004421476776607804) (lf 128655344099466) (lf 128655344099466)) (node (lf 53332287348761) (lf 1098969576328527910) (lf 53332287348761) (lf 53332287348761)) (lf 9445872510601273245884)) (node (node (lf 1206988890263601156) (lf 864793387331960876) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9076653869361651925142) (lf 8117197971152999383048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852597349) (lf 115461069619248) (lf 7852597349) (lf 7852597349)) (lf 3326247)) (node (node (lf 88520954912905) (lf 860278797688422412) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581247) (lf 9003056017858387312648) (lf 1581247) (lf 1581247)) (node (lf 16980484331) (lf 972888582535184458) (lf 16980484331) (lf 16980484331)) (lf 3506545)) (node (node (lf 1269903) (lf 1004406082405629994) (lf 1269903) (lf 1269903)) (node (lf 1810629) (lf 6936741465019331723284) (lf 1810629) (lf 1810629)) (lf 13872496543863466164312) (lf 11677319212))) (node (node (node (lf 1155205) (lf 83570400690200) (lf 1155205) (lf 1155205)) (node (lf 131403384971407) (lf 1044957722250641476) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439179) (lf 8707745999584586399782) (lf 121510733439179) (lf 121510733439179)) (lf 2023615)) (node (node (lf 10403094675) (lf 138546787385388) (lf 10403094675) (lf 10403094675)) (node (lf 1116994424628641944) (lf 8707610875103090622472) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6912794663) (lf 909834881834975280) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 10537361555) (lf 1044940126306500620) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 9002758782482003574796) (lf 565315) (lf 565315)) (node (lf 1990771) (lf 8117450201319434911804) (lf 1990771) (lf 1990771)) (lf 3359103)) (node (node (lf 10805813401) (lf 107764957872176) (lf 10805813401) (lf 10805813401)) (node (lf 7718264915) (lf 8560090972305744085012) (lf 7718264915) (lf 7718264915)) (lf 9445854497302812360920) (lf 11677859886))) (node (node (node (lf 13356032135) (lf 9298023790048298139676) (lf 13356032135) (lf 13356032135)) (node (lf 11215908654132681343016) (lf 1044946177043005514) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 139103053766813) (lf 972870983906361386) (lf 139103053766813) (lf 139103053766813)) (lf 17249018049)) (node (node (lf 702645114753925252) (lf 117655261151318) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548349) (lf 9002812823478508863496) (lf 1548349) (lf 1548349)) (node (lf 13282196222757368004648) (lf 1044953867785797680) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162443)) (node (node (lf 85837127537679366701088780) (lf 1004410478975811604) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15503909063) (lf 1062926485121531916) (lf 15503909063) (lf 15503909063)) (node (lf 9224480056519836713138) (lf 8707773037675025088580) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 85772107743256)) (node (node (lf 100617059377319) (lf 122607895986226) (lf 100617059377319) (lf 100617059377319)) (node (lf 5570600981) (lf 7969840197942238478356) (lf 5570600981) (lf 5570600981)) (lf 16846250171) (lf 12885688384))) (node (node (node (lf 1006739467) (lf 7896071247040891846696) (lf 1006739467) (lf 1006739467)) (node (lf 169328817618964) (lf 1098997069152944216) (lf 169328817618964) (lf 169328817618964)) (node (lf 876645) (lf 8560172049193664806954) (lf 876645) (lf 876645)) (lf 3244301)) (node (node (lf 12282159239) (lf 1004406080123928584) (lf 12282159239) (lf 12282159239)) (node (lf 8389107757) (lf 8707709954294892953608) (lf 8389107757) (lf 8389107757)) (node (lf 16846266603) (lf 882808893406216252) (lf 16846266603) (lf 16846266603)) (lf 3539297)) (node (node (lf 8117288054694580748428) (lf 860290894061338662) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1908873) (lf 9002893890470824935436) (lf 1908873) (lf 1908873)) (node (lf 7986667575) (lf 8560262136579375169606) (lf 7986667575) (lf 7986667575)) (lf 95667980976156)) (node (node (lf 12416524455) (lf 122608835559494) (lf 12416524455) (lf 12416524455)) (node (lf 119311441748167) (lf 8117540251321749930004) (lf 119311441748167) (lf 119311441748167)) (lf 139105067180221) (lf 702645107706527768)))) (node (node (node (node (lf 873778601320824964) (lf 9150368770466037219352) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 59926672416811) (lf 1062972120223285308) (lf 59926672416811) (lf 59926672416811)) (node (lf 8120901657) (lf 972878685722574886) (lf 8120901657) (lf 8120901657)) (lf 115457138689183988937637950)) (node (node (lf 10537246859) (lf 963875879145439276) (lf 10537246859) (lf 10537246859)) (node (lf 106115288719513) (lf 666607514862911496) (lf 106115288719513) (lf 106115288719513)) (node (lf 7852564549) (lf 129754720993328) (lf 7852564549) (lf 7852564549)) (lf 3211569)) (node (node (lf 119307280490633) (lf 105012756086796) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 6567707499954620760076) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 1098993770148298834) (lf 7584211023) (lf 7584211023)) (lf 3408249)) (node (node (lf 1564823) (lf 1004418177033715754) (lf 1564823) (lf 1564823)) (node (lf 1810573) (lf 101165002260500) (lf 1810573) (lf 1810573)) (lf 136905775554777) (lf 639020))) (node (node (node (lf 1006706695) (lf 756690505747988508) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260750) (lf 1099000917779185732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 8560235097389424853030) (lf 1810525) (lf 1810525)) (lf 8658067577)) (node (node (lf 14161207443) (lf 9297996778346138517550) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 8707628889501600137224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 1044942872669356080) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 12550627475) (lf 1099000914021089292) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 7231889365801174908940) (lf 1614019) (lf 1614019)) (node (lf 7986896947) (lf 9002902924058358759484) (lf 7986896947) (lf 7986896947)) (lf 3539327)) (node (node (lf 319523) (lf 122609103093808) (lf 319523) (lf 319523)) (node (lf 981902380672499858) (lf 882806691967041556) (lf 981902380672499858) (lf 981902380672499858)) (lf 9445854497302006923448) (lf 12214452278))) (node (node (node (lf 1188972292462395396) (lf 1134992876326617116) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3691405331) (lf 972892981051457618) (lf 3691405331) (lf 3691405331)) (node (lf 794719) (lf 846777896424407082) (lf 794719) (lf 794719)) (lf 3195139)) (node (node (lf 85771907383428) (lf 138546787516512) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311931) (lf 909828288926007304) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257833) (lf 1062977062656868400) (lf 15638257833) (lf 15638257833)) (lf 3490127)) (node (node (lf 121506572230805) (lf 972882532805312532) (lf 121506572230805) (lf 121506572230805)) (node (lf 13356277897) (lf 882806691430170636) (lf 13356277897) (lf 13356277897)) (node (lf 991349) (lf 8707809066472044118084) (lf 991349) (lf 991349)) (lf 100065759117336)) (node (node (lf 127005875314855) (lf 1004418177570586674) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241853461) (lf 9002857866071852417044) (lf 6241853461) (lf 6241853461)) (lf 68727329366109) (lf 786510))) (node (node (node (lf 5033517067) (lf 1116985074618466344) (lf 5033517067) (lf 5033517067)) (node (lf 169332575797268) (lf 1062972122370768988) (lf 169332575797268) (lf 169332575797268)) (node (lf 942147) (lf 9003056036550084984874) (lf 942147) (lf 942147)) (lf 3424537)) (node (node (lf 1253401) (lf 909832137216704520) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 8560172030501967134728) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846250187) (lf 990895284463304764) (lf 16846250187) (lf 16846250187)) (lf 3178857)) (node (node (lf 8117414157133615890572) (lf 1004421475300212774) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175328519691862294538) (lf 9003056020057410568204) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130743) (lf 8560280157574954451026) (lf 16712130743) (lf 16712130743)) (lf 10469769244)) (node (node (lf 12416524425) (lf 120959098355804) (lf 12416524425) (lf 12416524425)) (node (lf 135804250415255) (lf 8707908119275567382548) (lf 135804250415255) (lf 135804250415255)) (lf 141304224719037) (lf 756688303235072024))))))
set_option maxRecDepth 524288 in
private def p24248 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3141e042d186320b42729c18b032a0492039c033009601ca728c19303420492727c0bb0785393623484289c97012c0f44e4988ce11a41de44c5898a130431e4e47836e0492722c34501760f02721c5cf05a1390627781c10446198a71fc345078138f6259804309ae38ee0308e398e0a19be374866e9c6f12f40f242d386320b4a71ac3190b9e0b4a719c13b02f538c6281808f042d38be31f855d0bd5090618e82409c5b0c5c0dc832c967b12b40e74b3996722d0c59e821f16dd2d0e6ca821b16852ce659c8b4904462d5a639c22718e538ae24c84d69c531e1c3c5824d0f21389e11e8e258a4a148c248420b838201ec1054e2386b20dea710c1f7052e07aa70fcb9f158a041464c4abb95762e540828c629c3b00e406b4e1b956e2b440f88b149c3330340f98cbe9c2f03c42034e158632151c2a582d49c27062c0ca81269c23070403f820a8d9b1ba43664e0f831606540964b07895e2c1a706c4ad0acd382e01b81c69c1300dc0e74e078c1215a2583c03b03952bf65838b1307aa2bf22edc485090e176a6d8c4c71b61381620d846e9c070c0c32a83328c8b19141904e0180f6043a6e3c49b1b8d37fe2e586530c7937f61a0846906b11a9639486a4825f00e40e6412b825606340974dfb818a0f12142c313050937e6013834900ba37d62e086c89bcf12940e546d7861e1b5a6f0c0270691377e1a0805106b1377625280370395376e3768d218e621a1268dc0f10259172e2e585c90921345e27d8526866b0c5c32b82a10669339618b83348e57117c0da86d708e21c3636086f38dea1bca36bc1b5064919ae01a8dd3003d171e07781bb053e04b209ac5c7026a0afa0bfc555018a09a20bec17d031605fa331c4811bf2144a32ec4b7008a0d522e0c72b0cd5013602684a51a4511fe02b837a809b013457184af1a12197423f8d170676124c2548d2506921b2c331870d09da12b46938c990a56142c28785df045634841cf8b608b7b170431185bc8cbb009c6f3447f9bce12b469383ed07ce0f545e38d211a3602ec6ed447d8bbe144a087c023012d01366f384ad1a4e37d42568d27009a00740878ddb1a2d043e02684ad1a4e339429d8d1b08fe11f403a801d09261224243810f0d8e197436b837f08560f0a6edc489090e0f546ee4ce59bbe01342568d27092612bc6848337021e1b1c32e86f919ca345c0478c63038213bc24084b306ca344a087c337069200ac5b08083021d3396276804d095e342419b801d095a349c24986f906ca344c25984811bb607046728c6319fa17840428513045a2d82672c1c10386318c6f08ce49bb70cdc03a801d0912121c384865d0dae0dfc21583d51bb537e638487290df13796295850e84b313b4287404d809a12240198259003d37062f0847684b312bc68484ad1a4e09645e380bb07aa346a34cc033038d1a3e29584d484b312bc68484ad07da349a026c0111bca12a4692804d19fa12bc684802b005a2d845e3816d014501360258c1f009a07c464c404d892612b4693803d0096307c0268d130966006c6f2825918c6088c27785e10d1e19746e0468f844613bc00181bf090e1a3c34c81d5041609c414082bb04da339212cc04b183e12b469384850952349410a822f04b137de051815b02c6069a12ccc9903e209626f9c2c7034d37966f28c630096307c2578d09009a344c2598339007a00442498df3069137d61f38d209be71b1c32e868f037e121410a822f03a607b40e34df19b761c226f2c4af1a1212a469284ef009a344c19c84ad1a4e124c6f28cfd044617846f7c3490a2637ae3658de98e361c326f2c04b183e12bc68484a91a4a13bc0268d13037e0ce42498de91bd62d8403d83490d8e197434c8de5041137ae0248047002227ec4fe8deb034e37b60b080a29bd705a40514de9843e32626f3c4af1a1137961188c989bc7162407d82969bc3121c161826a9bbf12a46924ddd9a3610dc1e14ddb8786346a08bc39b16c1043e19b83ed178e007400989fb13fa0d241f3802b004e34845b08ae302de020406c8117021e069a6ecc58901f6101a6ebc59d0b4e18f26eac6810dea1c9228ac18f031a0904319829881c312940e440db81c2005406d4511810a028a23bc51508ee144234fc69f0232035a34fcdd3034e044406b466189da144a286cd0303ee30ba12cc52b092a08a42f082590d3e1a8433086630e161c0c286847b09a9374e05b80b5034d37460fb81c69b9712d46e6869789ae185e6e5868e847f0c7411f46158c2a188430b46678cce1a5a369c6e90da536fe6df86989b9f1ca436b46d18cba1b426e6c007000212d40e94dcb8e521bfa6e4c7290d31371e2f085129b8b03c40d3435389660d4a380c6610e01370e2c78b589b831c242894dbf8e521c22348c72b0d2136f625284af095235c211dc31d047536ee394868e9b7312d426b4db78176037a07cc0f501f2007a079c0f701e6007a6dac0ed01d6007a199c317066536ce2e6813d087536c602b81e89b5f0bf40dc833286470c3c191456f817209a22b4c56f090e15a2639c22b043a31ca6d6c0b91b57152c1344da9831a06540bd4da7836e03bc0964da5831e065c0bd4da387ce0f3c68f4da1891a098c0f54d9f8c52188409d82d09b3b18a43138d9b809e014c0d34d99849a1ee26cbc03501bd3656116822904462ce26c9c1b50641) (q (ReplayFast.packedGroup 6 0x163c6994f058ae63bf439286f30dca11cc0c083f28a6b134429a4f038a1217ba780c0fb08153a3e0d98e8e9dfb15cc2ca488d81ca039c446413781ca3bf2061c13702e902fe06180bf034d3bfe0bd8e330272085a77ec64903661084747464585de191277dc3190276069a754c13b05a50e0609e8381087936866d08ea89df301bc0e74ef7869a073a76ec0e91db93bd600981ce9de705946e94ec99d920d22778c4f904293a9e1808ea69cc306d47304eef8a9615aa0f0c0ab03c20902776c02f01453bae02081d49dd3140410b4ee78f2609443d44ee1889606cc7704ee581720992771c0f108113b8620e86b588de37e42f5461f8d6a187a76fce6904813b762bb82849db7006c06b4ed3853a339431186251da53b6609080da9daf010425a8de09dab00d40514461889e1182768c1d7047a08ec3198ed09da7075c1208ed1833a0a62767c3491d9b025c33d86ce9d971b3c1a44ec989ae3b1e38086c89d8b016c0e884cb0409011e0188047003d3b0e6fc846e9d8319fc35f83249d7f128c2b54e59836a396275ec485091e15aa75dc4ad03913ae60e381c90026121410a4eb7894a382275ac0331d6712a40e74eb1894a08040974eaf831e0cca370c6e10dd611ca756c04b003d3aae09b8139003d3aa614782689d4f04ec71a4e7588e639d408644ab895615aa752c67b0e213a8e0fd8e789d43160431e454f8a9e18f274fc6151d3b00e459e4e9b8072073a360c6c11d331bcc2394e978a8a15aa238c44f0c8611c274ac4f9042537162348dc49d270354069801e9d231c5c2994e8f88e639d40854e8d8476090429182169d1706740924e8983760aa46724e8781de0a5a742c48704d13a0e0c7819d024d3a0607782989cff012c0f34e7d842a0b5273dc4a90391399e09e843c8647193c1914e618ca20c8a72cc6510646389e38684708e331b0c38c4e218066379a38bc71708e51a0634086c08a6b147c29a47178de61c5a702cacd15920f8456944358b8610d2700c19d025917b623785ed1bf31bf43764df78d9a1a226f7c0391bcd01260dc8ce4808f011c02481a69bc3003c3444d938376339262cc643089e11ba5f1c3d517452d0e5aa8cdf044a316239fc511014602a411d473d818a1554135473b8022006c06f4239863a08e239cc0351bed0d0e1a18e228e6f38840f34731866e37ba397c44d1cc11cae18e8e268e530cdc6fc47239716396238dc22716851c563248e0488fb126c23e430f861e1caa37ac24f17c5191618786448dd30cdc6f046e7844a380228ac1910a290d4e19c8352864b0c3c192420983820822238c45f08e10d5619c8354850f0c4c14341d5837e07520e9c1bf03a50a0e189828284c3070c13046c5861e364a190c30f06410d2619b8348875f11941d746c38d8a1b0a35ac6c50d69062637a81888dbf1bd436f46bb8dea1b9a340c6f50d0119ee35d867a8ce31aec338400f8dd2003a33cc6e90cf11c4e38a87128d571c8c35546e38e461b8a37ec7310e5d1aa639886a88d1b1ce434646658e721992370c7390dc11b6e39c86da8d6f1ce435b46ad8e721ab2350c71b0d4119de38d86768d171ca4345465b8e52196a30fc73f0c3d1bee39e861e8df31cec30f468d8e6e187a240c6fb09011a2e37c84808d131bf424041898d1a0622342c68b031119963448188801f1994007465f8cbe003a32dc65b001d11860d7845f08e21bb439886850262056439785c50bd61bac39c86b704e60afe18882be85830c44160443588c210d21f9c46307e50fd623183f4875b11941d643b188ca0ec21bfc33b06fd11be22f846e88d7117c235446d88be11b272ec1b51ccd393e18c8e5c80e707e40394e1788d2385a721c3191c8538461a28e4e8daf194436b44f389e638426fdc5551bf504d618881348cbb0ce432e4db388ae36ca6e8c0391ba108f618e823c8873119c21c438386860e0a14ac31b05290a6618d829885370c6c14d43bd868a0ef216ac31905a90b3e18c82ce859b0c6416643c5868a0f121dfc345077d102e234840a881311a4204440788d2101a149c31b05250a5e18d82969b5f0c646d7435986820d621e1c345078510162348404865f0c5c1974331862e0cc2196c317065910ee233843a887b119c21e4e6b868239aa724c3451c9139e6256812e9c0706e47014dd988d237626f1c31b1bc539de0838e758dde19fe391867e9ce71a0c0ac4e7182ba069a737c48d0acd1b9637a86e48d631c8c3584b9183c6079400881ca97132e245c84e6d83720cca23fc04b08fd08e631e8239034d39ae02b84c706b139a605580a9003d399e22f865108dd30ce5d68cad029a2d4a5f1c2510fb12e2e5c583cb07ca0f845f04b8b97160f641ea8be297172fbc1f68d5887830d141e04b8997122e2c1f68c3297130f641ea8b888397120c0e54e6582620562731c3d91ab51a1e324841b089a2a940d786f70d0e0562730c64908362a940d786f71cc21a1e36286869cc3056411681569cbf1e1412987909cbb173c167447388be11ca417c41f083610444174e5b8dde1c863918720954b117c0d7844d08dd2a5e72d8a9702a2054c5464a97954a053454b4e5b95462a540a78af29cb32fa46b483cd1ac1310e5fe8d6f07ae360261cc6230c5618321e0c55507812e465c88c4307ae30e272bc96b14d60f5c51f4e5599862ecc1eb8cd28783) (ReplayFast.packedGroup 6 0x69423481f704822074408824710612e460f68e78878b02ec1e24a69972229a448a4b919722129c74d4b91949a24c41ea893e949b11a42338a4c950702e470e4a6987da0f5c49f893114af15247244a4d81760efa524c3451bf524be0b8845a923324bc7358918948312a474d4a358c8617ba518c5d9028e0b4a513c1bb055a3392511c45f0896156c38a8a079cb61652501c2a3053127d676384d493e307d4347499d808a074a4b4c4bd126d048e03e8096822b048c08a81a6927701f4021865a841713bc112820a926f0a240f4492d896a3baa491c6910cbd247e14482689237162478046a18d421a4a487c319062e05c448749178462270a489c5b11c0d243e30483089217129c2b6421980ea086247ec10500c123e6277851291e316c42b548e98d861c9a471c4851e9d199e33386ce8a8325cc2a088e511d2238c4b483d714d123a618c831b04ce121c2a088e91c12244a474c3190636099c24383ed1c1224a2472c31906363d1a471c25b11f9150618c831b1dc9078e277847c80ff017c71c84d4809738dc48b804b11ca01fc49b8f1d0046242a03fc9171e3a012c47288e3122e12bc03f80250046244c74c892280ff1504475852b03c601fa472c04b121e23a4013802d11ca245c6e888f091d323a41c589171e66246c47c839b1445246e1cd8a2691f3150427684b3121e012c010839b073e23e451889b7092a07d429584d50e0637a428585df167a28f2487cf1d122d150602589171e3a1504487839911c7238c01380231251238e47c802b11c5243e49d8023121d15061cd89171e3a1504013802d121e23942548e9911e115061d08a388097245c025807f0a820e6c4f848e99c6e0e6c51a454180fe07b40258e37122e3ccc4748f1d0a8228d4524890b13922a0c49b804304560e1452b870b80fa025c33a85c100bd150648b81f7140e1c2c27784ed123626342a089bc923714ac0f1c91703ee3d2c0f189d48e17245c0fb870b135e125448b852b0a1e087c1158985123523fe295822b0a1d1c2e48b81f703da3ccc387870b0cf21c0448f88ff135e1254295822b1376245c799899d0a82025c03e8a40923f125448f892d0a5626ee25984d491ff1c3c33c807b044a025a474c07f00960e644f889168d373cec0e5c69b0cf23cfa03fc1cb122d012e48b8f1d068e38dc48b8a031376242c475804b06921b3c364867b0e023d5c26a852b121e25041c483a111d223fc03f88e29377245c18d831d1722245c1a38e3714061ba436786711e6627d47ad89ba93eb3d6448b83471c6e280c37486c90e021b3c33d8f331eba29344fa899c949b261448b49f5922e3ccc18d831d149a135425881e503ee27d2526c9171e6614ac526838907422904496807f80fe087404b4f5d922e0d1c71b8a030dd21b3c3388f5b8086017a7acc917068e38dc50186e90d9e19c47998a490086017c48b8f5786360c745c8c1ed172138de48b831b063a07ec71b4f558a9238fa0f1c31906361f3412e87c483970c6c18e81e30022072a478cf1d11e1072e18d831d039607924c2c31906360c7410989850421280e501831b063a07dc5c84a0394060c6c18e8499172227c60fb89f09e3b07e478e40b38166196a6eacdd5020d3d4e21b83bc9ea3010c0304f4f891e159a798c0ff1e61025632d867301293d36008801b01b93c9e18d83171e4d3d2e18c831b063a099c132848d003607aa47ec319063628f47a389da8dcb01ec04b404b9e660c6c18e84b1096607ac02588fc86a7009c25980430672070c27683490d8e1b3c36486d10d1619c41a9454186320c7429fc503011e08621a9c70106a60d542a185410a7e018426a84d70a3e3c3c32386e50df53d16277868a9d3307dc09746b39d321aca7a0c7e50ede105c3f54f3386360c74790c4c700ae07aa4c2c48b130700640f5497780fa026a4b9c319063625c6062855504d925b618c831d1e65250618c831d1d29245e7a0894112e23d044bb8f45122e18c418c8629062e382418284ad02e6183248bc96d12ee26147908917045625cc10089831e9314ac3d34f4586320c5c1834989892a37924bbc319062e2624183894112e325dc18c831b12e126264a0831906363d144bb897184ea09bc4c489711e8f152c1334f459e860c640c88199062e182c79a4f43895238227a0ce9d13120c6c18c8ee512e23d047a18319062e0c127a1ce9d06360c647728971007218c43148317039e12a47a181710c1a0c1a7a1c9891e8309c44bb4f3f80f6026a79ec5dd0ad93cee15e84ef04153ce60b78d969e6f18142b44f3582ee0c12799c08504213cc62c682b49e5f12cc02183549e5b12cc7154f2b81760372793cf2705653ca62a48e109e4f18a418d8637062e16e42db812105613c8679089710c520c6c31b83171e4e2624139894112e604bc15882b309c204842db4f27833e064418d83171cf212b40e6803312e60ac415985b1024d3c960198f23895a0732790c3190636099c1328f1f890e00540e64f1d86360c7402581e29e1f106478743118622171434646bd8d5a1af22a7c5530a9d3c6e07881269e3306ec1964f17828e176421d46b58c861ad26cec6251b3a090278ac57701d20a1a785c2ab1e153c4e1208e8d0c4a36ba788c2fb05d2226a787c0e70ae60fca786cdf90bdd3c2e32b8ce48cd702143354f0981ca15d41434f079a5e))) (q (ReplayFast.packedGroup 6 0x10ce053800712ce10cc1a48a3b0fcf12bc74d4433870a1b243808967086628ec42584d70fce1cba42cc01d01bd1f9e2c687e714ea37f4504484b949a299c0f68e7907aa2a2a219c469096a12cc21947e58d9e19ec37247e189de3724345820b0a8614ec15d89dd1e7628fa1dbc44511bd0d4e51d899b09de3792004c0b901ad001e50288ff06a60e74053802b149a1f8400383971459001e1cb8495005600240018007145226e454284ed045637943848dcf0d160edc1bf445d88d2119c22e47e1872e28ea1a9c8ff06a61f843f28039149a299c0e784af07aa28ea3f3c4690b1e38ac79684b508651f9652088fe8fc323fc1a98a410e5f3a74545471189323b3a1a9c8ff014e0d4c38880390e5e2cf44e9472f89da12541158de50e1e19e40914711949a11a42338a53137e14ac22e4353940a23fc52683530e22294c1cb83d514511c46053849508ce13b4091867b0e22144c6e38de50bba24bc4da46d988ce1b3c365867b0db10d4e2ac88ff140a18e40d2822b045a08944df89b5131e00e40b880df039e071c00e8485095e07b410a82411ba207e40eb83528db337a404d851302961fea294c4b5008207cc0e9445d8fce0ed43f14433949e39ac4c3443182e2119c46a43538c4e18d42dc84ed00fa029c24a8a0511fe293421f81a10326036c06f80ff025a02e4206836106a61b641bf8433086211a422e83b50fca1f84324872f08d6216442586eb0a520c4c2ba868c8db31b646e786710d8e0d245128f5111f50d4e24a845d11c228b4521890106a6277a77bc4f9042d256e0da8651064a1c3472e48ff940a256c1cb89570056029c24c83490d9637a41ce896709da23fc4a34ecb869229be367867100bd28165028a6f12c63a664b58a87950e0f9c4ab494388d212d425989431cd62562543c96b06d20f744b04a6f940a29bc5438369149a3a641e383dd14d53a6653c83d114c137f60908e4c950f29bc5028a87149a37f41f38a6a9bfb29bc50283cf150d2e460098216950f293451f83d114592a1623484b5096629f64bc8e6b14492916735837a92ff11a44bf8e6b14892946234898b1cd62942538c46908ce0f12537ca0515022934531809314e20eac1b483cb14dd29c65388399146529c65268a6587aa298a4c0c469096a12cc4c08e6b148d281674e8a0494b300ac525c09b0cf63b2a51bc4f90a35281652b896312ba279e1e783c712ae0da44b04965843a251a49cc0b904d520ce25683f18066073a053c0a714e220cc51b839714fa0fc452b83c714c9029e05383f090670fc452b8a65079229c4053c469014e03fc4f3842887e320cc1f88a36906b11a423383bf1c92006c2468dfc87e32a1c41a896507ca0fc241aca87149a20d4532490d86660ae243bc1b30c9211bc72d8598906305c406d481d81ce06cc20b8643072339dc237435f890a085a053c93906be28dc24e839114b213b4053881d10ee20c44b28a87149a29941da83c914e2047c48680270dd22e4436386cf1b9e19c41bf800b00c120ce543883187da0f54419896486bf20c4532835f150e20d61e583f09063119c234835f150e29344b2833f10690d7e418835f07e30da4538435f814e20740d08193081a0fc4525835f1d3a049a49cca8512720e7453e8399146e295c1e78a6493cf16c45024939950a24e453e8a41150e279c4b248359bf620d24f3c3ed074628da49cca8713ce24e44b249e7950e29341e88a6492730fb451b869b895e3bda0f1c22503c50e4623484670722299434d8383003a0efa34dc39114ca123c72443918d3624e41c883951e011a6e74c89650d36279c53e4a1d80321cda4f3ce9d07a22a1a4d3c49d0e611a6e0538e9912ca3c7434d8171134e1824543838d07aa28da4d3c46708b51a6e5428f4b0c5e066c50e82d31eae3d2c4d3822500f613bc233845b071a052c0698a370056026c34d867b13ce1c441358dc70a962a1a7abc62f0c4e3a743074f4b88ce3d1e047850307053cee05c8f338a9609aa78ec38f07263c0651b83cf14f93a661eb8a37071a0f4c53e48d58c12116a3fdc5dd08b5029e3fd80a714b11fee1c387fa814f207446a8a651d3228dc05389390ff63c041ce8a849e0301f4015849d09da0d243638dcf076a0dfa74cc3970ff5029e46a8a6508ce1fec05385dd08b60e940b78a3707ae259246ace4908d229344b28549150e0f0441ac27313cd20ce5268a64814f20cc4b287fb10ee0e5c51b40a5814a029c32d4833903a119c5268a6510660ed441a48338ff6116406d47fb8ff629f42258a7d08ce111c4194839895a38223fdca7d08ce1fec41a844110711fee53e862f0c4e064c0cd88d512ca1fec3068f43127205dc0a787568ff723544b28a7d0326066c23384ad1c1224e40bb87fa939711a42338a4891af0a6c15a48d58c5e189c52088c19d3a18323fec0b901b91fee0a787fd08821fea3f0c4690fc1207640e8a04915b109c2b4487787da0f5c543883194ae2992336c6770cd9207640e8469139620c445588d704a2094c43e82a9119520c64e5846908ce20c445688d510ee0e7c2208a7c90ef11a423388d50326066c49c822b150a29041ce817714fa111442c4831903a11a44e5883104a2094c123887705521e3243bc639034a11a443b88c11c6f07dc120483188d21e8240ec469103a200c408883104a2272a40ec9cb0c72) (q (ReplayFast.packedGroup 6 0x211e45d889b05de0be44518daf108d29464dc84b514d1226e45d889b14a20b7c73688a294df009c4dc804114dd29a676389f094cf08d40f380190429299649b8011038d297631682cf05a208d4046821494b708d41094a539cda1dd43cd82e90f5529464238f1111751c460158710949f12647644a43836639d2513c4151e0928960158348930318fc4c049f1892a27c2511c0531b4128663208f02941f190c770446185ca11824b7c4b912dd20be4178f408dc310543704661893a19824cfc0ab1b391c5622f871492c308944cf40f781ee2582496c1f31259280e0778a02870311541c04471835e11c2362c6510d8928162338db293ef0c1c4e7c30d02760b524dcc4990dd126ae2578e08934b14ac434499f80f613bc104499b9d1a08424c7c03902e2037a4c3cdd301bd12ee25c84bb0c79260620d8a2292ff15d4142497d894a08122e8c13d08750ee62e883b892f706540c68176877304f41dc8455087525e627d838292df13d4250849092cb01440d3496183ba0a624a3c4b503a525161018e20928739e409784a51e4d24f60d8810690971054425492f883a11345fb47f981a2033c3fc492183661faa187c651061d2476042821692331894316860c888b194c2db413582620b8c32481af088a11bc37786eb0dda1c8435b8d210b3604d41398158922b195c513433183720cc247fcdb502491c3e1e683e507c61c3c51f48f1835e056246dc2530f49212e3248efc8daf1bdc36186d6906b29747a589aa8e5f07dc73d46e18c9206cc3708f0e8e1f295c51646d58a96159a33bc4ad03ee07321a2c4cb010e1a6c265870f0e5e03242348467068a1b541f68e570cee262a36ac46908ce25e4516867783ee0efc78f8e48868b03240d084690c6a119c36a8979147e28b41f283451bf60efc7248a2f052e006c246884b0ced1b5606481a108d218d423383ed07c6395c4c58a79068a37ec7248677052e123436a472f8e1e295c4be89f9095a07dc0e4470f8d360f5c1e983d9079a28fc5198a2f13e616c43738e070a96283c13789dc8dcf12b447846d987d60f7c53c467987be0f4c53046778c4e11a431a8e510cf10d76265808706ba19dc38788da8cef25ec397867686bb132c04388350db21b9c1eb835d12fd23861ec808686bb0d7446d48df8602184246dc46914f9231605c80de8dcf0f941e686e691830324043484b83f207a2398c1f91e490e961d287308fc3006c13447318996021c25984b50fc229444bf873107da2a123f0c4b3096a25fc425842d0fc2250a425c4b3096a19da3f0c731150a295c1eb86d88e6312cc25a867706ba12cc25a897b0e5f07dc583470f87da0f5c373ca5114ae1b6229dc6cb1bd2142a1d2c4b3096a14ec5288a57074a1b641e48a848a77132c1f28086874b12cc25a84cb14ae1b641e683c7000e26041d2853a8db311a44be8e6b14851b560fc8e4a8cf316e4214467788d227dc73589748a7711a448c44819b7619a222ec03501b910ce0428214885b16c46fe41e38ce21b52043c087073e021c003891503c624f45268931014e2484295845c876f13b434543538da219720f1ca69074624aa0e0c1c1092a3d12043c62f0c4e078c1a988c106a6078c0038087085a120429d80390c4e064c59e843306660eda29dc6390c5e0694313819b02da38247058dd104820c341858485090e3a2414e8e1d0ade007473e4481926a24f42ef8e9d127d10ce5458a810bca2882216ce9d085a189c0c9893f15162a042f28a2102da3394186442d8c4e064c67283b7885a177c2f1893d076e287a216c93514fe178450c83b782da0c321c7c0b91d0a3a6a1c6c26905a9021e1a981e3000e029c04389b1071a14ac504438d9402119c46d844111bd021e01c8b3d1ba23a6c2498485090e12bc5388087150229945194087834a18e4120838d010e274a1c6c1a50c720904233838d08660e3c1db852b127a0e2c21643b7876e2182219c3e713710e360d286390482021c49089cf137225bc4e0816d013e0cdc25a853b136a0854720898e810f119c1c7838d1e960e0c043893d123a14ac10f88ba871b0e34216ca5b085a299a1c7c8b311b6091c462435392c6078c4b3835312d6177c31786270c1a259c0538947071b14ac3f84353800e20e448a41e3800e29047a18914800f029c0038f4b03c60e3c520894512ae126401583490d9e19ec4b286e483c7001c053843306a6078c7a58945092a0e344ab802b0ced078e1a986d912c2001c7a589450866258c240896b07ce078c4ab870f06e219e437388e68903029c2198353000e3d2c4a2896309020e144ab4481895a13bc1128943092a120236cc353000e1b644b5872f07ba258a397c96b071a0f844ab46d9800e0d4c36c8a5712ba0e341e489568db30d4c36c8a5712b91b661a983c712c5120601584810e6214dc79e43538866001c1c383528cef0d24277822500f600ac36c46639d8e38aa1a9c7e71e960d4c4d2899b149a0f3c4cf4353844a07043f380a7092a3d2c526872f0cc619dc516833d0fc21c241a989b88cef029c3f38a4d0e5e212c74e83cf14d5198e05384b509663a74528448180560cdc277822503821204331867708a23cfa425ce9d15011cbe39783e714c91cbe2778225038212545168a8514660cf42ef853b0cc510ce05389670866125c3974433800e10cc01583851475) (ReplayFast.packedGroup 6 0x18b431282d511720c2a1c6c62d0c4a22ec0eb82350a5e18340b980a3060a0074041838c8a5f08d431686390c4a18cc183830d027605a452982388a1b14bc28682ab03fe07dc0f684ad095e1ea42af8a5c956f05b406b8aaf803a028a297c09d0a1a07fc0fb84ad095e14bc144c8bb045e0a242af87a88a5f143416b82a5055e12b425286330c4a16dc206852f0f3a1e643ad8a7d81ca06c419086bf0cfe29d6067810694e315743d44a5d9aea313c5378b1894a7297416a48bb8f2e09343ce48b9873e1832286c50d0f0a222626887a88a1b120c25281c7002200cc34982a103d21e1416fc1f51c350a266ba8c4f163207c4468409d85be143404e888904520a22444c2df0a1a0274444489d81f6075c14c489b83ae280a444c6250c5a12b430787ab095a129414485e11a610a262528d00813b12b414440998aea1662001c09d0006026230fc5750c3d21a60138eca8d271e7412a8784851318b4312860f092612bc252828903da07dc0ff8693045234e4430cc2d15ea211e01380411d951c2e01384931d951c166fa86e88d2718b4312860f0d261eaa378ce5b08e51a4e34986250de239b438246f185de1e72349c4a50f5615846a84289894a0a2411582291c162db2144cda1094a12bc144879d0de21c2c12a889a8513129431286930e16294c14481c700661c4c2f087aa8e2731340f78b168d2712946a884a5095e34e46d086928de3354469c869387da2f6a286c2df095a14342528d2e8a1b0b7c28686930c5a189430784a5038a36443788227043621845be8c7d04a621a473685108de31294243871311121bc2389c6251cda1eac382c2f90ee91bc6453827504e215745ff8cf1114a0a942b7469385be1a4c28645318de21c4c2984693894a36846c8827517fd14362528d4e85bf0b7c2868693108d136626c87050d9a26e2349c4af113a07b410f8229045614ac242849319ee2d7462f8085042a08bc11a86931839227610f8229045614ac242849319ee2d7462f808514ce085460e822f03e21a4a423c4ad108d226e17788ba908f14ac31284cb0c5a18cc30785b9117622e4423855d1a090b7e25682df0a1a1894316860f065e340c430886b84a621a617b87dc85bf143426586330c4a12b42dc862d0c1e0cbc16f8d03108e2194434897d10d6222617787aa90d7132c45388a51e0e15741ba8d8c90d318b443482ef049a0bb44448849046a3aa2434c485090618b445382f910863aa411a852690cb219417782d91139219644b82e5114d0b7e26586330c4a12b42dc862d0c1e0cbc68182df10ca29f40f88c2290cb12b43128d030c5a183c2448a6705a6050c09f886903ea2ba40198eac85bf226c16f84d104aa229216fc86710d60b7c4324a698ac2157c45e4a5d817a09a2468c027008214a4240805e8e17189443582ef05f21c2a434c86b10d221940c5813b066629d2434c2df05d21c2e4338e6d10791a4e25a853b89aa1bfc3828dbb0d9a37341a44289890e12143168a6714ba0b4c14480c104d1143643486930a1a08ac114821f03da12bc25681f703fe1c2c1cf853a8e172dac5998a6f152914ee295848509260e2c29d870b15da34f469b8d3518da177c27680850a160854384822f1b7614a2385ca6f15f20f9c579453b984a2abc5388c27137213b429d450d8d2621a40f6862d0c4a12bc25681f703fe183c286822710c223441cf870a91a32dd459a8a6f1531218617b82f505d6218473688d08e1712bc0ff850d0c5a1894256860f03ee07b4129870b14d235b46ba85e3090e09c413a8ced17ce15bc14e87dc94d329bc588470b989e30dc1f38c468a1b07b469d850d14de2bda349c8690d261c2c295884694a300ac4fac9f50691211e3168625095a183c423470b94a21a4c0f6862d0c4a12bc25681f703fe183c5348387156e30dc5ba8b011aae008c020870a956f0e1c55b8a6f15322c14015807d1d9a124c5124ab7966a2a1461e4a69890a120c293822f156e29a458886679372199c2944b1196320f9c5884a518d2618b4312839f0736184c5b7852b117617842f284ad03ee07fc6b78c4914a22c4a5b7c62d0c4a0e7c3098693095a07dc0ff839b073e07b455b8a6914de36743d54a699ada29a46ba4ab7989e311c534c5e30f551a4e3498f4914d129e6333834894d32dbc2578a791a760e1c388807d1a851a4e3168625073e0e6c1c5861314f214ac34988ba94cb12d426a469383da121425681f703fe29a453884b500822adc5328085042a08bc0e986950d261b346f489b9131213b469a4ab7896a08c427781d31be2262253ccd3b1a9612b41f38d5290d321a470584af095a368453c8229044e2dd45c083ed165529e66d084ad095e29e41158b7116d60fb45914a67890a120c5334a6598de177c63a486990d22adc5324db389da269a55bc62d0c4a12b4307878503e207d455b852b1176178434c8ab8956f1a6455b4da18072071a6cecb190bc62c42532c8690f0a07c40fa8699155d21a65328868950b01f43884a65890a120c3168625095a374434c860f150a07d46ce852b1136299452e4d9d963209d45544a858c4a21ac17c883d1cda29f672f886690d312bc2568dd114fa14ac43481f50d322be457683ed154529f66e88a799a76354c1f68bdc94eb21ac41e82f310cd29c661585df18611f8614487e1126d29a657c85df15e5)))) (q (q (ReplayFast.packedGroup 6 0x90c1178ce5037618cc25784ad0b721bd4533851505be1e443f487ef0eda1f143c5813685bf0b7c115852b16c92226181888912f9230e1618a1d042922263c482350deb1bd45b3821d18d121ee12987db10eb157c438cb69045634ca37ac22b043e2cea1c6c133013a0e34705897d0c4a33940dc818b090e1214241862d095a00dc37a839f12320c2c16a8a5d11111ec63bb80cb0eb90e36099809d1c1625f42438485090612b41c685268f131e2412982470f6121be3c58ae703e22ab23c5c1f503de308216fcd2f15d2343c16f88d118451e1e0418dec8deb247417e85108487090c12382510f0d0c0e18186f504a61e2a099c13310db07fc34c482988a61832122c24504a6091c128886c849f20a420e88ce848b093c43d824510dd219e6fa8064907702a45884807896a14a430b84d48643192c0d88320855b157c067841f17f504ce099809d094a12b407186250c660ab440385b70fd21fbc43382d70fb2106c29648379076107c20d88369077237420e883a900f02740718133055a0b5c312840d100e1fa43f7852d0fb2219e744829d1185201e20682ab0fd214b43ec42ad894a12b425786250c6636840e38e0b0022005415685b70fd21fbc20d855f16f608ac6c642ad86060b5c2438483055a1fa43f78791100e1db414f842503d238fc5c4855f03e21c4a403c649081a219a156c24306060c9c24384830c7618b431c82a1055a108c0f4826901fa38fc14481a7046e0b54403876d0f8a1f340678b8904ba07c45db480790e2201c43a80cf04ba2c7c1158bb8960b300c1158b2c8513065c144823a9243051c09e830a84871e4412187b691871db43e2870b83661c2a3c4c7d9048a1eda385c4210aea03943248b6e849f093c12188c286071bd43c84133813a038c312878903ee2c140998e89053a129425684af06061c2c20f841b0ed51c2e3b7841d0fd50c0e1238251090e24843858b130ebe1dc418182ff0eae036c133876104ba157c0688bba96df11cc3778b178cfe1ac43908b1692431f1c3b787eb1242039432688629627191c16b88670fda0c0c5894b1792fe041c13985949627036c5894133813a038c582878903ee09441238253094a12b425782d70c5a18943ed87d70e161f74306845908a61dec3ea80d102661a1a433c1b308e61bbc3558866960b1e2412984a5095a189431982ab054a0abc2db840d0ec61ef458287d6962b09744bf470b8a1215743858b19189e23446ba478984a2094c25284af05ae12242418da1038e00443c4878b064e1e4c58a8b171e36388a58bc647081a10943c7878d0abe212c51387250e3e1bcc354846b07a609fa58ac793094a12b43ac8b13819e157c600852b1805219e06788668f13129425686250c6616dc20684270f160a843c4878f0eb22c160728ab78c9a1ffe0d988628e1714242ae8d908da718fc2ae85948d7b204c20a8810882f205445a8417115d092e3c2824b0f2d1a8601a8ab68cbb1a54369865c8a5f074c35082568a5b06d429743219e121af41904289858e02347464101858e085a071c7a701c61c2c25284ad0c6618942dc87a90abe34c2071c2890e16027407187ff055607fc25284ad0f522c4c3ff82a90eb61ffc155829d0f5214b408084a5095a107c2af8d8a82030b5c582871d0e3e1ab435488670202032c3cc877512fe097417e879a9627157c58b48678abe09fa071c09d05121c2c3ff81f710ce14b416b80e30f3a1d6c15187990aea2c4c19086bf0e42157c2c94b13836a1e92588c0850475038e2c682d70c6603fc15a879d03620c8435f867f0d56033c13b825b0536038c07d8107083310643d04b05881a157c2cd4ad5831e05a4288823a90cf1ffc29684a5095a0b5c4334a7d9cee11ca433c6250c661ea42db82a5055e1d6c206879d14fa1e62431c473019e39da3ffc4a5095a121c6d081c700220054019869310c62b543ff829f10cd2b5658b8aa70aba09cc3d58ad515e70bfc13548678eb6157c25284ad019e3002431c4870f520a8413487ff15aa2c5c1398aa68fff121c24181e904d21e140f78713171a09cc60d42558ffe093412a88628fff219c12588848e173d24144c4a5051234bc25287ff03fe2c540fb8c4b008207b43858dbc9173374c06b488984ce09a417e8aae8fff12942568d91090636840e38bff002200cc58a878503de09cc625893719e10a2614487a68d83397438686c48a5f194436086c48a1b38e402f4289813a1434144438d8c5a18940eb88b90a5d0a2625284ad0c6618942dc84af11120e343ff828903f22bcc783871095e7343c6118b67150b00ac41ec4b5149d0a26257838d107a0a22529c04310d120f61c38d0f16ce2a1468c4289895e12b4252838d0ffe25f4144862519ca06e40c58487090a120c48c830b0a4e18b40eb823505aa0eac134817f003a3c5c4bc4289895a129431986250b721ea478382890e230dd40264289895a129431986250b7222ec257838d051208d46878c6916ce01ec38847ff8c6618942dc88890d2633940dd81b9107a1ffc06d80cb17990e3625284ad0c6618942dc8485090600dc705838d03f2294c6728a71831e05a4288823b0a4d294e31686251176294c30681730e7d294e3d58a711a650e3631284ad1c1600dc2438485090625f41c68ce5031605a4051801d14a609a452ec1d70a4d294e01b8511095a) (q (ReplayFast.packedGroup 6 0x191c29784f1111a0eb452e44f1807e189409988bb1d121d6c0178633053a3394197818d09e20a5a297c03f14ce189409988bb1d12186c50e8647036614bc2678a5c8a5f00fc3128133117600bc31980fb053a0a5c19784f185ae299c45d8a0f0f562bcc05c856b019e157c5e744cf81ca0eb201fc03f0f4d0a1e392871d0dbe1ab41d8865d050d095e07d8257123513365f983c917cd0fd617c884281d31c8407485591df90eb62ba831f819e157c58a42578aaa0a6a04cc1d900b100fe01f809911b6228204ccc2101320c7c12b434f855e1894319834e86a3075c1528204869f139c5dc431f8c4a18cc3ad84e71835095e04c803f04ae30842918525005e18cc3d4875b0e8a226c3cc831f082a1e8218fc5750c9a1e740da87a111ba1bbc39080e90ab2165212bc25708361ea212bc099007e30842918525005e18cc3d4875b0e8a109444d8e170f3215242ba879d036a18b4312852d13020b5c3d5860f030f0e743084099883a02640c381b30c9a095c3cc4187984200bc0eb82a509ce3be4102409981fe026420c8187111a2ada04cc51d045e30840f6818707de026212bc0e510c502660d9864d08be1ea43cf87990aea04dc210831301ca237447f8a7d0dde1bac0df865d0082009439086db0d1a0eb402f80990b2a14e427887430cd2133c266868a830f03fc01f8187083206cc32687a904ae14b461887a084af06cc46e86ef0e421934370889e830f30840eb85230a4a00bc31980fb05361ea4210879d0e8a14b413182d90f3500fe3128c210a4614940178633030e00fc78582ab031606e419782570eaa139c53885bf0ac60c2c70a8375046a081212bcc210c4a3a24326875b18420aac312863304ae103444e42579842311c4468f0b0352218a01fc7a5030e308462386251d120c7c0f6822f0c9a00fc45788151152105c44980e7036615dc23986ef0dc61ac41fa8351069e14bc78a403f8c9a061c6108c470c4a3a2418f81ed0a461494117802f0a3a095c34e86a31b7619bc01f880f10161d4c40884150c3215642ae80e9102e1bbc70188dd035e1fda01fc419036622347478a7d004a017c01f804300821e2a623c29d1da630f60eb8514830f30840c382ab0c4a18cc211889d89ce16fa0c3c1870c66308444e86251d12205445a88930fff1934072841d0ffd061e3d28c210c6622743128e89030e1d6a611c8ff026e3b1404c47538ea612423aac7550921227614e889c81d315dc074862d0c661b8c3588c22821706cc2108b1102161bba618cb110dde1c8421080e71dfa09d453e4c2d883a06cc0668e7715491b8620e80e70dc23bf41ec8a7c984f033c06887f698470fcc76e83b304b6155a30dc41f0836204a2cdc5490ad5165e2cd861b0b2d1d163a28490984300bc0e44c1b855e2ee621385be827b04f40bb471f815a069a349c1af0ef5186632485750b2a1c9438e86f30dbe1ab4239818303020ec434982868b2709742ba82790b261a9c0c28bb88b2709e435386a90d6e1c7c15f86190b252ee6356897e976f1bbc37687210dfa165430e8e2e9713022410a4b818366039452146179a7e354469e8c310d26185c79645e98aba17a2503c575140e11aa507c1b31302156c30e8a0e96df115c7334b1f8c3a179a58acdd50b292c4e14e85950aea1d7a588c4210c9211ca521ce7708d928d607d829a8f7f3b0c51a44718c92157423845318eb609443ac438d85ea0e32238c44f08e20be4786438d8aba0b7a085c0e50cfe1c8408581f50131078e312851d1b5e380c3e587ed0b8a0c442ae838c830f1c2c3cc41558c9a14740aa87830f8e032c072841d14f90556326870b08421de43df84730a62032c17a86eb0dda29f452186db1a42061c0c280e70762055401181e2961f0a842dc41e380863cbc0f1805e95ab1f143e680e5162917a62f4861d0b2929c63128633055616e2533c7a90f73091c3dc4a5d8f32296e12387ac943b1ed412387a48cbb19743494a198c86112c2374531836614c245dc789117526ee072897e933b194471386c49243192447fc1b304a923763268472910f193423546b38abe165212acf0908421aca124c78911761e9a122ce29048a09544518249110d00be254802e91a30a240d3450d8a1a26ea298c64d0a6211ca3c5c4730dde1bac35886db07621e2c45448cf961a14ac58748c385da1b02445c48911fd04fe0a3813f0785222607d829890f737244b047919c0615a23c5cf0911151dce12e879a8deb18b431283010c251a4e25b899c8833106420b44af890214a2086c9210879042608681810211118609880d10d0d09ee12d827a871b1cb42f442df889e11c46fc8a1884971dcc12887748267090c12587a681c70c0c34987a6813b190c230402f813a038c09982df0dea00bc3128ce5031a3a2431984ad094a00cc0fc85b9095e0d941ba804d08120e347a044af8c4a3394242848314e100be071802f02660b7c25286330c4a12b42dc887b095e1fba017c09d01c604cc16f802f0de91c463f780f984a61f6a017c4ad03f21e2425286330c4a16e40388365005e12243198375009a03e40ce8409105d03e656a82890c7618e411d81a7010a03e441746f58d320b7a257c711071b21c4783858f04562d9216fc13301c60274312838d111233940c682df12fa1bd424284830c7618cc11a88c314b50b7e25288890c4a) (ReplayFast.packedGroup 6 0xa1a3a9cdb502591d46374802710cd1d3e3a78d671aea0f2c6af474f8e9e0f241f08d868e9f36341ea8d7a818b155406242e785ce214a3a4cc53044a32c2110c2211b2a316a173c8c705ce2282127c24f083e1d223a6c0bf077d1d2e5f883d517c90c9632783248e93106c41245338c9e14ca3a3cbe317511c363268e9088e7033449742dd836a1944239870d1cc10b6e16e884f05b6211216ec2f105ba226219fc341067e0dea3a0c649082a1bc4425471180e2081237cc195033a02446da42bf92fe061415f46eb8836230a370c3fb01f91b7639e891a8db72c7c36946bf836a11ca126c24d0fb9031606283c2849b1eec12687f08d671ecc3e9824d0fc51a8e35187ee8d5f1db43b1824d0eb91aa62b987c08d4736643ed469d85a609aa343c6490c962332337c49d14a5197600e826a80b3006400881dd01e6016231dc7370409187e25a8c3a8bd3388c25f837a8b331274434451d92f20eaa217c54b1c190ebe0418081034d0df631d8639046a08dc46841a98c7618e40d48b891be502960528c20850f13f410a4183811a069a074c4251dc5029601f8625014a3a243c48633113603a412987ef0f8a1fa420d82530fd20bac36286bf0e4215d432486b281d300bc01f8625014a3a243c4874d1c4a18cc44d822f03da166407c87d10f7a1f5c20d857506261194324862d0a3a0a1c07486dd0dde1be446e8887030606bc21f83af0ef60df42178e670fa90a1e2ba86490a3a0a1c35945998c4a029474487d88a73109468d45318972130410243ad8ae60eb2297c1eb0a2b00440e741578176035a0aac0cd08a2190c20e852e814b00fc0aa80a5048e1db2052c0a50eba055601f80a50f12055c0aa87ee862b10742268a4282af0c540aa87e91c06055c3c044618d4e09e218ac31502aa1fa218ac15708c20554052864908be0c54312851d0f021fc409981b91b5e33943e6829d0b8a2b5430f87c484ef09dc3574461814a1ed423080a502ae380c3bb415782ae00fa267c4210ea51186052803f0f6a1a743dd41578c92055a0aac0a502a90ec610f8b40835313f4109415594ce287401f82471176055470187770c8e055e21081b3089a06a40668aa5185a089c37681851a42055a0aac03f048e1eec21081b30c8e055446e438d803202ac74640a5814a0e320f1c57301ce37542cc40a5807e094c0f180a50fad078e0f180a50ed5078e0f180a50fd509de354827683c7078c1c6c0a50fd1078e01f838d188e02941d886251cda0b5c70186470fbe1f0c3f684650aea14240f143b1871a311c05286470f861dfc0d5841f099d0e3601f8251014a1e3a18fc0370a2109f6178878a84f709ec114821b18d109ee62f821f1a0509566398b38849708d428a41a9985a06140d441558dda1bf4377872105ee05520d4c0cd0d0d055628485e8814b05543f781550eda09ec0aa803f014a1f143ec84210366192409b82eb0d7e1b12052c27b0c920554052862519ca06e43e286a30f010556052803f0c4a09440aa80f90f26339462381b90f061dbc3e380e50cdd055601f8253014a18940aa876319ca0cbc0dc875705ae0e343b882ff08c21d820aac1a9007e094c052815506061d0c3de4155835200fc1288154835300fc31981a90606075c13e41a9988e092a052c0a50fde1924052831f0eda1f140d98421099d04de0728575162d029618f80a50ede1ffc3e340a58c9a00fc129831f0a6207b43a0822f0a3a06a43b187bd0e921f443a581b30842039409b8b1104aa29f402086ef0dd6009435880e90db6017c4bf865d076219a405780a48353193401f831f0a6207b43a0815508361d7c2ba83130eca117c31686250a3a14e43b380e90dba1bbc37c847308d6060c0d481af087e0ebc199875706fa10bc701810d0ed114e63af85750eca07b4117851d07de0a1c2af8b12850f1c943798473030606041434155884206cc588870b0dde1c842af869d0b2e1f242958e0302a90c7e298803f188e1c4413dc6330a62311c0eb803f04fa1db401f86490c6606cc21087d905d61b1435f86ab04f61f8c2b980e7063d09ee07d829b0abe033c13d427d8c92094c3b181b316221bbc355872104fa1b843e9427d81f60a6c2af80cf04b609f2298c24b0eda00fc12587f708421924071869d019e1e54701878105ea1d52125c03f0a621fdc0d98b110dda348421080e30d3a1e54701824b05ea113429c4741984200fc017874f1c4a1d443a3870b0e811d3e6238e250e9b1d3c129874c9017092c3c047f79dce1fba3cac7f104a21e5234ec1b30c861074225846f0dde1aac17b80cf0d391c5647486d28def06d422587150dee1b0c32242d985da0b64420478b889a1b023aac44d0a5d0e4632183908ea7190c065844f0a5d1a36316863304c61a3414d474383662c4472d8742807f00fc3d3474591060b64442474388421924611472d83160cca36fc3610815186e30d8815083a22d2351c0e518591a762b0827e872306cc20e80cf08960e42346c19505a919be3268c2c8c3313d428d45779cb6165a29cc1b3019605640c28a42875b0c442e282e90e5a17aa01fc03f0c4a04cc45d8e890eb60eb478582ab03720cbc50e82d70c9a10743ba844d019a14be55286ed1a4223c40c28c2c8a4f00540e743ad807e0eb4278c48d091e149a1d6c03f0c4a04cc45d8e890eb628740d98a67083e))) (q (q (ReplayFast.packedGroup 6 0x5e2448017039d2c7e6a38d49079e34e2540cd791ac60f546c44a7f9b3e39b253bcf4302f929ce150832e94db0a842bf8297031a0cd2531c1b71df504f60db813c94bf129c5254827836606d4413488f8a9a0f0a38fc899057e223a27bc4f509ee18f2267c3af0e3d0be617c84ce948f158420e8a4694ab188c6724a4b9c4a124427c823e948f112c2304a3d8ca616fa51cc9fd065218f24b0c01d01b903d607a8960946b16fc329856c946715241e14a2b8c6618942df4a158ac615942484a0d831e08fa3edc6570fb503e63f780f90f51280610a82110a020b424f0c86d179d276e261857d06b1082610f823109de251c0058208938707fc79249b7805e073a4d0ce9d0b7925ce1148dc092c315f4203495f848224ce017861891cb13e44724917833a0902487c02d0691240e60f823118c523e624c84b513e9026e113809a91cb3bdc10980890481236e39e8de28e3713e448e422185ae2ce438d82208cc7162451a420b8cc626e20e5c1cb041521ee6718b59044a3172384c1bb1135054e01181528dbb109c44046818afe1a022f7c2a91e31144e17c855d0bdd13ce11185131b7e13ca29fc6dd1bc50c26242848f0ad9068e0d1869b04d9068e29f895f0612024c0d18a7310f6285438489e111ca09d453b4709834629cc18480930a7e1c2443dc3190322066418b830511b60c1a384c53f12be09bc50a453f834629045394309834629cc7a189328347068c4b9883914ed068e499802b034626844b98a77093a14fc0a58309142a053474e895e861308940258319062e0c242ee88f913861c24118887a8a7f08940258f3f0ce6372448b89608347068c015896d1265068e4b98a77093a067c0d18191033214fc73c88ff03da012c0ff8847120514fe4878a15063a0c6429f8a5512be25b424e8933045a01f40a68a4a921f0c7418c853f12e629dc282834712da243c4db86090755243e4b98a77063a0c6429f896d121e257c1eb8a5f0a9206440cc8177138f182449749b786320c5c184490f92e629dc3188199121e10f45368f29079e297a4b9c3d507da0f9c52f895f14da25cc05d89e104e2263c50a499988d23a824b8c0db098103ee07d85891bc60a6c0eb82b88807100c1ac49559ba6037406f81131ce124a60c8819f024d0b96241848d0ad90afe17282be8307084404481828fb70a842bf85be8fab1f543ed492383623b02484c49d0932127c6c8488387920f845bc488180e204aa3a2c92303a5026e014814d013509b618c89b70e8a28e4440896d12520c74109848f0636084400e826d13b608ac3cd825d0f3122063a28a39136e0c6418d831d1332242410f88831102255477289c692ab0c6c18e88810632220c4aa8971138f09744ed497186320c6c4b888e514560f6451e4745936e0c6418e8317138e25044cc890904361d124e3ca0d126b0c640c88199062e290418383051e86236a484c04b04622662266c4cd17f2359c1eb8d7a899b13341f183cd1abd05460d8876a829f053c58e815116911efe4e38087121228cc3df83d7126a2a024e3c4a5039208045004963894a3a6a49aca5714c52426484836b014d242649a836d121124d649a835b148d24d61cd89350996021c014839914fe054c4e347bf87da0f544b18a4d14c51ade76686e888c3190c3df42bf84ba17142ae84610d5a1adc15f46b5889e06bc35a4b1785fe390a589c18d19c9051618e85250c7905060a28140962303c42ecc1b7024d051e0a385d905a105060a0801e961700dc0514af3832a101a56ac16f1da92ade020805e94e31b447974a678caa0cba52ec01b03ba0992529c4ed06fd290e011805e944b03844a284a51d360804095499d836a2672511c31b0afe18f2507cd9b03d510262c2840893fb0b24774454d8aa2153431e49fb8b5e3afa4c0c20101c125fe2a385450c7924be256856c9237173c16a45e78b86111c2f348ff93fa27ec0d348f18af615e42484681854e3a02192c681064923a626d84e10b952376329860c91b7182c0bb48d1936e270c1ed89c480cb158c222406380ca000403148cd99b633741ed8cc2918f130c31e48bb9c2605da454c3cf07ce361244ec0d501a60c7473481a702723a4a04cc0670131226e07781249097129c7a7851a8f6715241de479390961ecc3c944c1898232f466e83ed175922261f48cb88917120c245851a910f333c65f83d7175d221665e8ccd07ae2eb2431c4f70a3514361a280a682a7010c295849503ea14320a7c14f02a62e821a0c34110c52146226844110a121f624e8a2490cf02f451146878c8e1a1a12bc58904ad1af62e68b6e8bd3162444443818baa0e0219fc33f1c45106619f85e8882f105c20c86bc90c712fc248484f8c9211ba3f2c02b0fca0d22425c79307c20f8c5d9478b8e462e2c1f183c917e90d4e1a986c68e8f1e2c3a38e54898313045d983e7174513061f583e91985079626081e48a6714cc1924841882621f238cc91b08510c565628c9d03e63022173c1af019a0c5216dc2db05cd0c8e19185338e3214ca408c3cd07be3602407c3e507ba0f2c5f847ff87ce0f3c58547e38462199a3edcbbf179e0f545e247d58faa0fb41eb8d1e8fab34441ec8d068f8f01040f985988f67336c1f68baa8f27330c65d83e517451e2e72a83d907da32e23b2cacd19ae07cc6084755892a12746b24287846a) (ReplayFast.packedGroup 6 0x27a41bc8a4906de0dc40434379825a276413a894886df0dbc1b8c27507b2284a1b7c1c1040227a4583885f12ad07060e08a0b06de27bc13a894d12c6021a1b7c36f025a275c31c81a5094a0dc416180e1039e07ec009824104210dc61b784a51c12264c4928639034a03840fd8975048226c4118821d0f2d0dbe2338469025a275c52489f9038223845054367876e1b1a0e0c12d13ae152c31a81a1038214340e88299068b09a400a8b3c8433139c07041c188ce11a409689d7149227e40e0894d033606940d0819306e10706096895d13ad04b60d281a108d2064c0cd81c104e209bc1a28219129a39e4043894506ce23fc09684e7105d0d9e0e0826f04e20d1410c8087128a23cc4a6885d12ea010400387bf0b5a0dbc7268f3713e603fc3848a08868b25ac4f888c08433001c3df80870b5e08641bc842d06ce39344738f3712b203fc1b7896700861c244ab4219810e16bc16b81a10c4e064c75889c304020e4a0e0c25b038618bc0cd887f015e09cc1a289ef05a2288452b89c3142623dc2a180250892029c28681c1079a285a0e0c9c311ee01040f983a5000e1efc52b8a13067a16c472686e71e6e03fc2478a1f00c219a40e08219132d112606485af04020dcc4e181a10c4e064c1c9c12712190d1643f8273019206940d0819303360e4c5058a5713f20d14053837198e60dc21a2c2731416295c4fc81a50342064c0cd834506e30f3447f4345868a001c3df8a5713f2381c2c6844906e20f5c4f9444983a20e9426588f303e6082c4f98205160d0e4e436887f1302001c3df8679122612b40e481931072068443f80c9024e143452b80a7015e070c0f6869b10b60e4c38789048727001c3df80410e6a11e424c8495125628bc51d88c7072619a42248a288e6b01041d284690e6a28bc08288c70ed61d9c33884150e0e135a39ac3e307ae298233cc981014e09cc488867903da07dc4c58a6f0d3628fa33cc981014e0e94139825b160e39ec51f873513721b24380867890ff21fc4a68a4d9302021a516c0111db527c67588a0a92bb129401c8ea318d1217e1ea895c8a4f00440f340318a4e09a2004c03100e2002242ec4a503f604ba42dc85b005a009c473485b92ae009447d46d9897a2fca33cc9f113a5196e27c86070a35112603e865a8883137c248400788820dac00383d3010d110600383cf078e0f4c5178373010d001e2208a57000e112451640078882295c33c836b0736001c49846798882295c1b4867888930fa474e895c8883110421f862f0c4e293430644418db2119c224885b0882111c42f485b88ce112442e844b10b529366788a8b149a33b41f58a8699db25ac1f48cec99e30f441e78ced873228fa545ca6b07ce0e6451649e7890a073a36cc43f0336064c43f81771072279c54586d898eb121c0e749e790fe11a423389e712ba1ecc74c4c738342064c2d68e4d06f20492545c43f0336064c43f817715160fac1f4839b147d2a2e043896b07ce0dbc4ab406980d2007a322c1b5082a15cc32249e99d622302459c44b088222ca43fce9b094a2302073c0e714f91cd64f4827315150d76020804306b91b8e51689cb13b91aee20d8aa48d030a9c2bf86810b7e12f473f81e70256369c39d43b58e6a1aec39986e30769202628b851911e1107e20f841b083a202220fc805083e21fa469c41f083a234a637c1690a2131a677780b91b5a1a0406e4c5b84022c1a36ac4a30b5e1b52414c5cd105130ce380892d050230ca331c663056930ce26b8f3100c1259602a89648647094c191408f811e140c10a44c583a2131425e850c949718242a4813f1c8523f631986250b71231e01288fc8e2b12fc46342199b76251c32d822f0431191638a8644802f005c5254a5f802e297a50ac01714292f1600b8ede8283005c0a04bb7802e3aaa474c01711d123c600b88f0913b005c44e4753802e1d4a37cc0170df1016600b805892df005c4b74a75802e3a4a335c0170cd529ce00b8e24808f005c023472b802e1caa3f7c0171bfd172e00b85ca81e7005c07947b9802e36d200fc017003d124600b84908e53107453a45df8f721fba23bc5df08ed1c2624e87288217192408546bf87ba30ca1bec1bb17890266055809883530df40d446518ca21afa261c65714e5100e26184028af30a7c3844151836a0542032c57900c9289e00b8e6885f718fc5db41a989fa06a216fc2fb05bd20463248a2687cb0f94408450b893a142a629c6251d5d313648d8304852b113c72c4293852a0a4c3118b1297cb167c2d4863c97170fa41eb8d1c8f1718cc31285b68e472e2c391878b17c930ce1f083cb1ab523661ee83db078e3582224c44908a2113446c414f829e30ca192c1af035a1f5a0d8c1b1064a24f236bc6510dad312e1cf81749877139c10246d38c5a1842237c64308dd10d6013870487e715d436943b5876a0fcc0c28434986319242354c2d9a6e0f546a244638c5618421d6c4630759308e32a8e888daf1b5c35f4a7d836629f2610c2e91cc9306e1f08cb88dbb0abc36e4bfb82760b325fcc657065d2fce0fd81e897e312cc10547058e0a01825f2cbfb07ae35f25f1c62b0c1d1e2e206878a978b0a7c39682c306592ee622c83aa96df085c53fc2fd14fd2d26135872c94ab06e4785472d83760a7c0778a55052d1c3628f870c8913195417f872d1c85)) (q (ReplayFast.packedGroup 6 0x2af20c3cc6d043e34ea02fc1fd00be00cc0ff81cf09521d34181878880bf07b4124818703fa08bc39f869b03fa089c402805f106b2bdc1158a9480bf017c0e9802316d5089e114822715322cd40e98b748e7f00dc39f4187830e0922257cb6d00fe2daa11cc21b044e2cbc5a08a8f00fe2cfa0c3c4a903fa08e4395823d0c4a18b405286190ac6061a11cc4a9039e00845208f430d3608e41ce81fd095e08bc02f8a970f02094c3bd44af970e30941f48c2a80bf01040e9805f095e34e211cc2270952073c0098ef709f20c741178021002a29047a1869b03fa1fbc2e78239032e08dc16888350bf61c540cd869f0b0e124241ac83510762a6c13a8a8c907701040e9805f095e2dca41acb1b04ea2cda412c229044e2a645be8b3516ea01fe333824700fd208e602821f185d2016599822b185d020e04180a28e0f301410e8b3287fb028c00e83af07fa03f234ec0410d3a009402f86710e0e201463f83ed18ed201625a807f09aa125c63d469d973601fc5cc44898a4a13d2181c83b1dd9095655e821d152907f60fe81fb01c107f60fe84890d3a201412a81c70392004c01c8485042e16fc181480583fa39ea3dfc197031e29040ba448983fa090c0fe869d0f7e202c2448a67065a0cbc0c78625047e1d343f7c4a9146d122673d82550fde1e540e381c90022004c2418485126e122410b4803890607a23f7c2f5038e07240088483095a07a426187f70aba2dc41158d528f7f0c0c0fec69d03ee07f43a6476b8dba109c4d041fd8952073c00981f70d3a07f4778874a83fb290434d81f903ee07b40fe8ad91a0233dc5de849910d20f8c0218cfd06c233e20fec1db148207dc34e822709ea1d2c590823309f207f413a8b688e9b1d34114822716cd1da61f38d508e971d2c10d822716751a7670581f70ed21a7471682488d3b38242428433090e120c01b81d10096028c00c801d01061e24197832d0c4618840c6869d0e6d1da67a181f707360e7c41c876919ee33fc1f38d048ed320e411481d1009609ec699823300a609d45e647678ec6094c3b6474d96ba08ac681474b96ba087462f474583ee382a39ec02f1c111ce66998d2b07d62f3239ac197031e05e2029c08500a63b5227ac6330c4a00bc05284f50c3228542dc423992be0904312862d014a149450a818683fb0c742538a5f0e2a146a029c08503fa058c029823886430c843e247338f7211e238ac5fb076d11d632a856883a70104013805f0cd219c46dd86cf03a611d4374470f876e1242384c49913e901fe02084b503ea009c24c807e8dc7126452846d5862e195434f84888d6f2edc0c946b58172007a359c0cf01a21d5a353c01d17891a7e1b782688d0313fc1c144f389de13ca0a1c143003d16ee0c78e8a89c30c6c077819289b7273c16742a7854e15fc2138653147a16ec26d84e109ce28540e085230d011a56161873c8d23014c02781928cf3009c35b466b892e36e232fc3790c7b056c0c946398c7218f45fa83e717c118f61e783d117d118e63a58bfc8c6b173c17f861088d30c5c146828b08d218be04681928c4f15fc58745eb8b8a0ba435a45bf837204ec17e81748b5f0abc09545ad8afa108c2df4007800e25922a7c0070e2915360038be48a1b001c45c44cf800e133a27bc00709ed12ee003888e88f3001c5314469800e28e2233c00712a9045600381148307001c0c14145800e0512224c0070e9910c6003889c875f001c1d7442d800e15321dbc00712fd0e960038a0e8727001c5114379800e261a1b8c00709750dbe003854e86bb001c7794279800e3bea11cc0070cd502fe00380be808f001c0234207800e08e20fec0070e71070600387ee834f001c6eb41a5800e1a7a0d0c0071ba5066e003863c8327001c0d34097904a103c411400d801a1074420400d9006103c4024005801a001404b412d886602c62428e08810f006c19f400f891a15aa003c69b038227a4003812d08d2119c00789eb1492395a007c1c1149a04b41ec83ed0dc5001e00780070f7e182404380a78a9624ba043c559025a003c16b82790d561ccc04380070f7e182421881c1122606840c9846713c6270c09388ef020a1dc43b4876b0b86190c2f54087801e001c3df86090862070409680870daa252204ac1fd12d1003e096836f001e295c4e589ea801f04b400789df012a1a6c4ee4095838227a409683d71291003e317819b001e0b4c1b7869b038227a472b81c10a9612b41b8400f801e0dbc0e089e90326066c0d2817506f2029c0438095095a072405889310d360f5c49540b18382270c0f68087016224041eb869b11f502c628680a7074a021c7a5835d040e02c44df4207810e05341138774816301f419d8029037e152c4e080b10cbe1a447758281068902560d28207038227a441a893f012a24440ff8392812b0534014807d14d602c419e81c113d20d741c981f71316274c0df822701290e4e5838e5686f326040e0400f86de07044f48a1312a6288419e80b10a9627ec1bc81a5124e3d2c508807d038227a44a9836f1442270c47b8025025a09e435386ad0c4e11a40c980a70a1a0e941ae81f3037e1d14007822f0d2a3bac76e89b506661aca1bcc36f144212b42a581c10c5e066c16983719e66099c00a81cd054a3bba0d2c037038218e40d281cf1c1612140fb824108650dbe23384690382) (ReplayFast.packedGroup 6 0x3ec05f83011c6213347048bb8899b017c1808e31090a24745dc435d80be0c04718869b06a200dc5dc4351839e121401786a7042d02fe3b3869b06060c7402f83070586083c16480bf06ba00e40198037038a08141a882b50aae16c42d58a730a92033c266885d04561b865468b2500fe2ca22abc2530dc21d9a1aec0bf00be0c1c164825301f60c0c0e784ad06ba25f442d81cf095a1a6c02f81730d421d342b08bce86bb21b40e7802f178a12b43b3869b06ba155c370c0cf0ac221745558be900fe30022abc05f02e202ec1d585d11e8d0d760e784ad0ece017c0b986a10daa033c2b0844b17f902fe02f830701f61d9c18181f703b208cc05f8039006e08de0678824817f083402f82c30d360c740e7801f095a0d7405f814590d621c205fc05f06ba31bc05f87d481f71a6c181805f060a0c34161820f058e0b2407d8011002a00cc0e28851040a0d4415a8145046e22e21a8c3510b06029448b829a846f0c7415a829911e208dc53989190aae05ac370819290a303ec0e2831f00be0c1410782c3061a0c740e881db03ae08d443f88510e1d03ee18f805f060a0b241618303039e12b407d81ff10b503ee0e7802f095a21fc1208bc50036120c02f830d0d36081444788b9056a03ec6ef837a9173111444ec9db06f5223e18e8299056a03ec214487f860607dc43880db10d720941398ce904562d6a30bc6171c11217e2ff83b690bb2c6c1158b8e84f700cc0fc827b039d216e1ba88418b7a210407c483580be0eac301819b085a20d2428c65306411c1e05f8e3e86431d9c07c83210e0e1ef2420c871107608ac3df483b96c2163c5b2483587f220a41de482795522ffc5f58bf117cd2096590822b179906f6627822b166d05ae0b581bc9047106c61842538fba094c3f84805836e05da3e0c01d01d627f4063819b085a162a3dfcf071a491d363a683e907d634423a6cd0b07da34b2397c3e7179112262548ef50e990c0e18184a900be3d0c0e780130e9a1cbc300877b09122834672477b83ee0aac052823c8e5f017c25481cf00261d3430c851b047a08fc247872f031e3c2c2b384af0d851d363f782ff1ded15c626d85711576041410e8a928e972e6c10e8b288e4f2c9410e8b988d8b2d7c10e8c608d872da410e8c6a8b0f319410e8b628ae3318c10e8b6089b72c8410e8b9486073ad47a1805f148212a418e8303091208140ed81d70d36073c00a8571047e065c0c7858702ee182c28d830710c6123c13484da8b0f0c1418686010d3e246a2b8c48900be290425487ef0cb6100c3ea43039e86017c52084a903ee0a2434d81cf0022004c00a857106a20abc3b383030bee182c30380cf0c7205fc2c3823b05aa063c79a45878c0e18042fb831d09f23bdc47883010b6e066c0de842301fa06a22b8c4a900be290418e82d7014a03e42aa8241047a083c164818f033a1fbc300830103361b5434385710b060ad429d8127081a165439287270de61b0c55286c50ef5160e2c3858309211cfe18e820d058e1ee40c94141828210f20a2c6530b42051450a44ff89fe066a399c05f05ae103429687bd0abe2144503470792421b563f482530fad185e242891c8b5716842d5819a8b4b08cc10687328aab239411e43038ece017c28282d706061fa44138a470fe114ee2af80f88643017c16b825306410d360ce819708060d340638a268a131f143b689210fd1039e38580e70f8112be2b0855f0fe5100e18e86010a2e1464216849087ff17dc300819a853316942d9819a84f700bc120425583ea1c22114c0890159089e0db817483fb23c42dc41878226046c0c9405f80be2c1c70581c90d320384254822680bf017c0c38e2d049208a402f818703fa09ec2528e9b02fa09543a6427b8452017c0c381fd05321d32114c1871c123d0c2428229086609ea114c1fd030e38244be84a5092620e47a1869b00be38b40f6822f07fe08a46808c1d19ee12d4295853a87ff34bc6998375009a16f42c780f885331efc244824084733414680858f19f9061e02f81fd040207fc34d8187044e12a452081cf02fa004c12a8ef1047109563df845912bd061e34d81ff0402017c0fe8e091e8612140178187123a10cc09d8241031e09541cf817884ab382401b82010d3607fc7a1818703fa00bc2428433048202ac0ce8bc5045e017c48e813b010a124c41c81ed15aa02e453a80bb0c2a29fc6cf82d10ece18ac14d82b50b1a16dc1b082550c2e0a641818b1f096a201c6e5870915d90c0e12987d70fba06cc2848a46853330941ea8c2884ab124c34d822904aa21ac14c84b5100e372c3848b00853336f46c183d51b21095661b8c4107aa313a10dc40307fe0dea02fc1fd00be086c252820109ce0cb419780a5031606340c786230c42090414c8e09039e004c00a874b13360854168848f04d1086e02f81fd043609541028033039e12a43a642558d3607f414e82ab03fe02941138303047308e43838255095e0874638807f18d90c0e25481cf002a239436a87ee844f07f44128835100a12bc1158d4f00fe34ea10dc0370a221a6c7a1818703fe09ea0c3c1fd0436208c113818700fe31c410f8d4e8437086c1148c0718fa2afc03f8c7880bf07f402f84a50402137c27380a504920c7439f8241047a065c3a68e9b0d36029427c87ef11ca124472187150aaa1f52113caf7043e))))) (q (q (q (ReplayFast.packedGroup 6 0x8545c4801d034902ae5b0822b1a4900be12884cd005e055405580a505420b22055c02f099a055415b805f0caa042c055823d047e065c0c7819d0152339414682070bf217343408e0b160e0eaa15bc65502160c7402f85f70c0e189c052823d047e066c0c7828d19c90556266802f0216055439689150af2029405c823f0072289a0aac4cd005e055432b8a6d014e189a0aac2b7099a042c055805f0f2a1fdc2ae8155065215a410f41558156042c05282b7047e063c0cb802f047a1fdc266831d00be3394146819b1c1607240e3803902aa0bf40bb84550bb50ade0558e7a8513160c0cd41e98c560b1414b402f821602ac0e481c7090600bc00881e9047909460558698821702ac34c84cd00be042c48a81bb014a09441be829f0af203bc0f08ce508620bea128c4cd02162454055841308ea1fdc02f8b07056e1e540e381c90aba004424184ad03d206f2125c4251621042e02f84cd0216094432b8a6d0c4e0cd412582c3037217d41854251899a11d420980ab00be1fdc15b828902ab1e54405835f04a205543b6435f90161e543ac81559b4207242ae80cb095a2c12085c4cd08ea104c055805f02160adc3ca815505130bf414442b785fe0a260e381c900260d7a0aac80b00be0b5c14482510eda05543f4428990161d6415b82890f1d0ade583837b1b62071c0658039017d0a2640584230775042e3fb8289056e09443f487c502161db2144ce0305110ade3ac82b71016071c065803910490a263ca87f700be0bf415b82890aba21c2125c657066a0a84125839288d30c9c23444cd8156038a264c1c70392004440144758156382a164c5250591104e3f780ab0a3207221ddc0cb089e20743c643b384660a6a1abc043096637821a2c3e90c710c8631c83ed18850c0e4cc8585092109ee247821681f70d5c2644097812e107420988ca81570c0c055834504f603ec3bd8a551c060c841aec56907750c8641c84af043f31ac10f8d3281f702ac1a2827b0606017c07d8ed1040a07440ed832106ba08fc316802f11fa29cc164854b13ed0d761ae83b30b7608dc3b343b38d36017c01c8e9d02e2289c05d86c51b46161a1aec0a9031e017c01b88391c1205cc0b6888b0ece033c39c8351843e2e52190c05f014a08fc0cb818f01520c841a88e9d1c0e05da190c05f006e38240b6888b064103ee34d80ab068a0c0c0fb823d005e029439e8e9b055e1d9c06780bf81f608ac05f4345806607e44db823c84f702ac181805f04f61dec10281db068a3c2c0c5818f047e00bc47e8a7305923854185434580be029411f8197031e02a46728b0b0c42195418582d5068a16ec01c88c4868b2a0c1ae427b8d3602ac181831d00be0c1418685cf04f63b4410281db059208fc0cb80a905aa05fc585834506a2194c34f80b90fa90d1670a834486a321d407c42c9814a148c50a88fc84f7017c18683050b9e02ac18182d703ee08f4312802f014a14942918a730d1a0abc50a80650ece1834206843f0daa1b043fc8b810f79094e2eb84908157017c055825305fa09ec01981f906a109ee055825314aa017c17e8e030512185c181827b07750a2625688e31722073a13dc0ab00be094c17e86170d362954701830303ee0d44009821711c612bc0dec1bd04f608ac1448d9084f72ddc5bf807f1535094e055830300be094c1648205006609ec0e78351031e12b417f8f0b063e0eea164c23503b2076c0fc80ab04a61a6c181831d00be0c7c1648e9d095a073c00989fd0766195c2a685ad067d0ece1ae84751d110b2605581f904a61a6c18181ed076608ac16484cd0b1a24542de86b306c2209a266c31f04a602ac181835d1d1219541ddc4af10e10ece05581f9063e1a6c18181ed0766163448a86b301b62cb45948b2b151a2c9424d852b09b10ece16480ab063e094c181835d1d1219542578b6886bb1acc41242c9815608cc18e803905910bee32a830a8593036c0dd837884a702ac0fb82a910da0c0c129822b063e1a6c06d86b3017f217405f8aa900fe2f9a144cc4f1aea01fc58c4253860602ac43681f70552036c18f869b0d6603ee370885c818f2ca45468b2717e22c9205fcb2904562ffa055c30300be1a6c07d80ab060238c430b8bb8815702ac05f805f060e1c44106805f058602ac07d80bf0606076411985a514ea11e401b897b0dba381c0a240ab817e03ec0db830300be0b5c43681f705460abc144835d014a03e412982410aba06740558431024e10340638177087e0bec41186d4818f06dc218830705920834161831d006e382400f8483018e19640cd83f90f8103ee05f830300be0c1418f82c301f60ecc1028033039e12b4420811f02890ece18180bf01f6017c182820f05860c7c186831d03b608d41d98039038a124442f8144876708cc18180bf01f6017c18282c3063e073c39f84ad1082046c0a240fb80be0c1416482c7063e0c3434d886d03ee0a8c15780a501f209040c7819d077600e409380fb08a61b54343873281f7103407c805f05ae0eac7a386d508760ecc29684250a7603ea1ddc1f7055e0294120819d031e03e402f886d060a0b2416382c3063e0c3434d81cf178a12b41dd812701761d3c2af822b16ee220c5bd43bb855e0294120819d01f20c7402f82d7081a048406383b3106a3d1c1dd86d50a7614b407dc8110fa502fe34d830300be) (q (ReplayFast.packedGroup 6 0x177c03784db01ce055405f80c6820301fc02f8a41001207ec4c084a1128213e451b865b091218042fb878906e2124427380a5080609041b7834d0fa90236046810080ff0024070800909ce01fa055c4a5128a07ec74d85bb048101fe0048201014a01fc00484a5128a07ec74d8241047a063c0ce85bb03be33943118655038202ac1b980088157017c055882f080e1a542b4814483bf00244a284a51d3601fc05281fb048216ec3b38237001225140ef41558492084402f407f801225140aa824900fe245400484e30556295474d821a82ab01fc00484e31c1101fe004820104920874744865500fe188431181fd0bbe002402f84a503f63a6c7408e53018e087c17e8154843f0024252807f0bbe017c0e7830b0aba004c438842f11c639f210ec1fd0bbe0924004805f094a07ec74d821b1c060bf403f810b0292157415f821f018e10bc149421b81ce20920fec009040207f2108ce0305fa055403f41fd8012077e0fd81c192fa382207ec0e10011035e16a85d304a501be75b8008805f24640e0402189ee146a004c02f02660084038800903fa00bc3c48a550556039c07e8009004200bc3c482ab14aa01c403781fd01ce0842004c02f0266077c010806f00e207f4017805f0f12380c17f80e701ae0a741088825001207e4149421180be1a8410883511799077e010806f03fa00bc3c4807f0bbe077c2ae821b106621c210dc05f042220e410f42118a22021417e821081af00bc02f82d701ae177c07380c70292097413b89ba83fb3ad401041e98cae16b20efc86d0041077628c85170b0506f62168e3e82ab0afc0a4c7cd048e1eba085c2110426004c4f340c794b61f1203fc7f1048e1eea010c15500be008417e807f018e15e43968e9b090e24e2063c02f02aa008403f824300be1a6c14e820514aa0bf4063853f08520dea05fc243053a295402f8e0305fa12a452087ef0a36073c2bc848f002a035c13585711bc610a203fc02f048605540108a551c06077403f810b06b901fe0aa831700be0084701802f04862954052832903ba0bf403f82b703ee1a6c15485df037a157412887f080ff05540108e03005e090c154805f14aa177c17e869b095229043f7851b11c6094417d82a0804300bc12181dd02aa0c5c03f86551d12039c010829d040a077c05f80fd81b6209206bc76d048e1d72063c3611cd6236c6ec40bf80be146428b85f709ea0a22010c15500fe0774017824300421a6c32a8e8901ce07b405f820503a23c8415080c6817f055402f807f03ba00bc12180210d36195474480e7062e0c9c0fb80d7017d039e10e822a8043055403f865500be00bc12186070a32145c01082ab03f9008603f805f02aa1954017824300420c9c13182048043055403f865500be17dc18b80a5033600bc1218e890bbe0bfc28b82130a32182c0f681dd0d3629040e78011002600540108389015a0a441bd840d01fa064c0a4843907f210b42c584b101ce1db40f487270e121d2a073c2470c8e08743da80e70eb903f610d80fc85230d842a7833f0b021242131c02f0bbe090c0aa8e8903a20a82115c76d03d3032c3c0410b891607a203fc05f0616055403f810b14da0b24131892e821700bc2ef807f02160554121829d03ba08ac3f8855d058d08ae12382c50aba1eea085c155005e090c14e81dd126612a452087ef0a36218c2bc810b0cae0e4a085c02f0bbe238c26d821d0fe21574361407f8d3600bc12181ed03ba055403f810b0522163448a86b3018f036c413822b018d0a460ee829106b90b1e2b48870858b091c3bb87bb05be1ed2148c02f0bbe029412181dd02aa0c5c02f832706520aa415081d101ae02fc10e87f10aba0b1210ec2470f61042e017824302aa122c0f482ab021507a610284a90a5d042e01785df0d36090c0ee815505520a842548a410fde146c47186b305f608743a5407f8d3600bc12181dd02aa0c5c02f8f21040a0ca415582a9014a177c150807f021607a410e87f105220b160de82b7876e3832148c02f0486055410282ab0aba177a10ec2470a561ddc3dd84710f69035e01c850d01ae28b40d2410b805e090c0aa82050552017c18581dd062e0b1c08586b3017d01fe34d81dd14821fbc2b486b3095e1d2c393807f155507a60f483b116f907a610e822b18f907760178155056e017c12180370f0e0a7410281dd062e07a40dc809f01e6133a0f4c155056e017c017824310720b2405280370f0e0a7410281dd03be0c5c2888b0b003a0e841cf8e09090e07a4185826b0caa30e4589873683d30c5c0f4862106560b120f4c31719ca06340f4819b05220b52164c6570c4d0b161d7886705a90ade4d58155058a380c5858019003a00bc12186551d120c5c02f8e09090607ac1028327075e03f441c86a1006e0e7c16483fd056d0b1601b805f0f0e00bc1218155062e38242418335058a0aa40dd83a504090cd61558a551876260c58542c580be1a840178e09090a10cc0aa88390bbe0a8416282fd04a20bee017824303da12bc3db82310d3a2b02128c2470f6a1eb43858250858b017c0aa802f0486177c15081d1040a0c9c350839f10720c5c5858019003a0ebc07e82c505930dec1fd86b30c710b161b082b788021c8a150c509048e1ed43ae89210f59094640f881910420afc40d41a5803a02b20aac02f0f11042e01c8e9b090a) (ReplayFast.packedGroup 6 0x20dc0a8851f11a620b420d882a827f04fc40b42e180121eaa0c7c2410aaa065c721409d813a39ea0bdcbb702f50276520809c82fb0bd410d82e1109904fe45e88950e1622da07dc2eb05c20bdc464409d8d3619640c7839d013a14642c886550c22172c26f842903ee03ea04ec659031e0e7414e83a102fa09443f7813f013918ee15f879a831f196418b8a67065e0cb43118621031606340c78277091612a40e78eb50fde005c008801505a609ac1b9863a8cb30e747a1865782fa130400480f90eea157c0688bfd17be113432b82f505da228232bc84505d6214a31fc0b5081518e66d18d10849f093c6614635901a1b5c4094269807e08f412440c184d2099c0608e3488af0a8c44d406d88ae0f0a034c06d00d115e62bc8afc8c5f2bac56d83d515c10de601c83788c4f324465082711901183e6488ca104ea2e7a305c1f317050f666668bad07b233722fccbf71b120f646bc448d9b862d521e5c015123e123449b424f8796306a0a8c83702a2093a2ebc3290cb10be611d8c530479027617c809d0fd5174e0c6840a84af10a412b82b48a670f24669415182a214ca04ec7830fe602743e742f98ba6175c385877905f21f222f6c4990e09179e513823a8bbf07c40fa8ab88bb730641388c488baf1fb43e182bf0f95174e3af876f0ec20afc3b841a58e760de40d280de8b2b2b1c6578c0b03e616522e6ccb919860f4465e45b9910a16de1e988888b5b002c33c43bb877615aa2d2c663085116566578ac71946111c605447f953e2b0c1398ad282eb065c0c7817483d711fc0f543c7878e32e22c9c55301ba03cc05c829a8b23189436944638c46118a2c1c583080d064e088819282cf059c0af81928aa7004c4b042cb9dca15bc2a98ea8817b064c16580bc86bb22a42c842cf86ba0b3a2c8cd5d07a235ca2c5c7691a71161e6c78d6b07aa35fa2c2cc2d1a9915e63ff8afb07a22c0a1aec8d906ba0f9c2bc435d91b20d746b440f181e2101c2a8c6230b0904fe51880c5027d0b3e54086bf1ade0f246c0413f859e0b342a8813e8b0b18ac31982468b0718ac3198637048d15e61e88d588ae3153c248450f94ea391a266c4cd0a1d155e0b88c388a97009c020870485df0bbc2f3453f8102061a1dcc3810772124229dc6490de219242c845358b96183a297c0070326022400f4527889a256a289c0890c5d144600a8aae8143028404f87b88a1b044c284c3af1da913fe625817889f7229c36b88b689eb00245d88b93044a2c72278c74d177e1cbc5e744db8eb61ea43d287430f3113663ce86d70f4913366f58348898b0f5457744b19d3e05f2075c00901d512be0dd875289133b5400e8d9688eb063c700423984723684095447180123304651822d169510de6618ba304e6321202ec02700b9107e28b8490865720ec5b44239886e08e430d8470847308e421b883708e108e6195843708e2107c7058ebb039203846d0876f095213447838b651a622f2c139822d044a339c11c82b718cd11c602681c8883f00246d08e1e8657107c19541dd83ba0ffa20fc437083d111e25a820a886f3aec07085bc8657002464c40bd817a09aa07ac26902fe03d20a3cf1702fe051a141c741113d09de247832a82c305a40b08192817b02f413b425184a218e41f582828863129c27b85f10a3510be0ee85f1007e066a216c52b1acd104e0d080dc881f17cc2e68681075510065d183cf17510ff65cf8ca104e63202184c4a706110fe61f183c917510fd632985b887bb181c53342218caa08821ddc4f1076d0ed627d84fe8763130421b874686070c0c016802b16390c26184851a86fb18ac31085b686df32cc5d083ed19450d7e655822d16a10d761e78d7c86a332845cf83ed19250d366498b9f068b0f5c64b4335919a0cd465d83e719a90cd61f083dd19790cae243851a8643326464e858f19410c56539824086072d2c0148ba2817f02fc64142fb99c22ebc1398c8a80a7261402942a786360a9a177c44707690b7e0d9872885b306dc21842d580122d0a10dc2eb05b102ae055821a858f00244c442c5835e3162076c6550c6902660768098856f0b0c24384850cba085a0efc1d103bd0a863238534839708940e542978c7e144a149c1b711750a460f98806807f002401f428981e60a5a141c3d3068a358213bc0c10325098e0918ea504b1097664881f515b1094e437831484a3310c1908e630c71091e181819a8437086c1fa88a6848715d43588721050609c42ca42378c92157c2bb86ba84570edc75f42218b9a066a10fc6d711690876316861284370bbc17688488423084445a84111155084620d840f115d07f6626830c83bf012c26241c1888e22c20aac6430bd903ee2c280fa82932854307405580aa03c41ac41458392071c24185268203120c73740fd884221da075cb47193e08b464840e7844200243a48b38818f00245aa822d19bd02fe6598273174102ae17582f505ee215a052cc5516960894660407f89321254660406f801221ea02fc00918a2327c1128b46801303f400489450012260400484e70012017c03780a50155017e03f8009094209240378e890caa146c24789150bbe017c3108623055206ec05f84cb05ae07ec5208a03024a394c06380eb095e09a42c982d5029102fe51b8e9505fe0922037c07f001226040fd8a410202139c052823d0492))) (q (ReplayFast.packedGroup 6 0x3cac2e6800910ca33dc2bc835d0b0a0f9c12a8d52817b024c0ad81630d2205b401a8bfb05963aa435a828f010202f21e7c37500a3014474d8e0b079e07fc02643cf8912027c0b1815b12c61a6c04983cf14ea001c1bd43cf89123a740b783ce80a300d4028851101bd01460288e9d02de10341e7c69b059f00d41674051813e058c20689631c161a6c0498a75014216dc2e5805106f50f1e1e783c719750c666058ac700820c62279c6c70d9e1b246dd867118650f3e1e783db19950de66548cab0792328a18ccac71962328c24e8434859b05bc30a4255804e095215ec379059908c615a82b903ee164a0ccc6230c5618cc2fb409381261f9c1188395033225b42a0826d1d3a0c7418b83a9049226cc4e889ad131a27344de849f057a17842794231833225b404987e70a823a7432e8eb7046227444d68271136508c6136804b046227944ea89910fc6250c0ff88ec8333024c3f38541033108c613686310c52184418c82310bc617945208a888633012c4ca8a1b13da1f8c4a181ff11e908c61188271135108c60258319063a08c415e88be8cbb1f9c1368eb7009627144b689a3046229ec33389070d3207fc4ff419992da066418b816d03f9070645981c1116d196e0f9869712590de618c818b032e04ec1bc4551879e325a061c0c307d20f8c66a40c397560f6c5d64069836e089c06180691c25118636e8eba808f011c3a942cb82760b2c1664415835e113c20a8460880b15442024643928a08e2047c22f011d187e23d82c68a1b046c286460b81a61442012cceb0d36027430f8cf5004a3ac4679886d15ae009c3054025804a26046794025804a187e34d8cee8c1b08046f3402599ea21b456b8bbb004a182e12a8c8e899b127426642558a561254004825508f61332300c0091349177e2ef87128bef066c2a68e968bdb00e479545358ca6137427185348bab188c5f1400f801e12b438745d3923a174a02cc2b500b20ae22e9c08d02ed17267948e110b9218322e6c5cd0cf2196a2dbc06714e9168624384830fc1160e30a89fd11b90b7e07282de8aef195c25bc69904710a863268717054109ee32486431179099e10a81fc84cb1e4406d401d84ca099c00e827a843b189410e414785fa051a23cc8cf1599085e2ad85771431014e119805282871ee410b40898226035406981b7042e006404482d90285085e10b8215144e11e2193c4b70c3e35da0b5c32702d515c61cc809c8a8b1b7c214425788b2185210fc5010429060e6d48e33030503ce07982b4831f18042fb818e8437087c452417d843605f412b43fb87f61c1a28bc2d10c560df446b44b7896612dc6224029804600a454f451589361254670449790521a04306419382ba064a247c0bb1e71114651a85bc887332f46b5852b1ad910c65d7860b153d10be03e8a52885b2e3461f83d718690cce199844d0896212220fc26504ce102e00a8c7486b333ec68283d519ed015e02b801e866722dc22888448343342c5c58bc88287044c0d081870286060a17bc1d10096226c72983a4801f120c007429992120a646b9849b1ae10a6624a84971ae90a2e2168d6484af225c171884284a318ac3108430848f3c5c71882170baa10e20eec5750d5105460f98ce081fb1e643d485750eb61e9407e87a8821b00243d4409d9cf607fc032c065094e043404e82470ad6152430285fb1cf614140ee831b053a0a8c2178151197633541e78cca848f18142f885fb094e39ec27382ab0b42158c1bd81bd11a2107a0eec09d021a019473d81dd056a091c5208928848f39ec04e8065094e15ac2a28549021a077415a8e170e2a080428a841883bb129c2b58549091e3bbc2fd8607062e0aa470183330e2a036c0c6803f0b0620bc32e418f8a2e091a04ec10d00ca18142f885fb0c0e129c73d81ed06e60d842d8856b0a8a15241d0809d031e03fc09081bd0606221444385b7153e2e8c5d280430bd906f601f8249063a066a0c7c25708520ad4145840a813b0aa419985d30851019673d810d013a139c032810d013a39ec1ce818f03472904260418f855600fc124818f0b9e07dc2aa418f807e092418e8298813b29041ce8e7b013a0aa40c78e83098200fc71b8248831f04341ce809d1cf60aa42128121031e0e74260418f807e092412883c1063a12a40fb81cf031e005430081bc813b15c4086839d013a036c70181dd066902761ce809d03ba130204ec10d073a0c5c0d1809d0bee180425482f6834715c441781a31cf6027408685f70c0212a410081cf06f600442a783588ae310a4086809d0bee18041ce84a9148224d417bc517048e00fc26041dd84920c7401f810d05ee077415a410d84ee242c1ce810d04ee39ec25481f70fde290439584bb84921302194c71f1169043673d82a905560ab41948317073a0e242548a41039e218c30c8015021a12ec128441f89ee15c2032c065088a15ec28c841e8cf30f9c1e78cd28cc707cc6074339866e0ce46aa465f87a6341a32eccab175609bc644465b999a0f5466e458789ce37ba114c23304510d761ae85868cb320fc20e87f48caf139c2de420983e2082207dc0fb10c9088618b82208b9700d432f4237883608da0a4c653029109560138254855b1a6c04ec4a9073a027419a80091d361ea4156875a89bf291410242f7873a12a47a18e9b0cad0b3e79582ce82a3) (q (ReplayFast.packedGroup 6 0x12c2fb4405809610120c7c04b031d060e02581828777012c1dd41938096064a1fdc04b07f500be025802e82cf012c0b340f1809603c20d2c04b034908ae025822a881f012c2974251809609420b0c04b02c10ed602583b487ff012c1ff41878096061a1f2c04b0b550ede0258714800f012c00343af8096153a1d2c04b0a990e3602584ce86e3012c2334115809604521aec04b08910ce602583ae863b012c1db431b80960e9218bc04b1b890b0602583708567012c39b41a78096069a0cdc04b033509fe13f8427088909fe13f82af1d7503060608e4e8563004c42c427f884e28f2137c26f07c909b602581b70d6d09a6025837103be081210acebd042909865a5814d1945094e66182751945082e65083e11931082614c8c9d181232846498b471902327c62881bf096a0cdc01583490a7a13bc6fb4203884a0f020f8c33900c9062613c838c80ef01dc04ac1ed0d3101de04a807703da06240fa81ef04a607c45c680391cf2177c1f083d5188a01e461f41f1868e03241f683e3085a177c0a88c448313025403b818904a607c455383ed07c60f5c2ef8b0d02a22c220f8c1ed007239e42ef83e107aa2c3403c8b088313025403b81ed03e2094c0c48a9d007239e42ef83e107aa2ad403c8ab283130fb41f183d70bbe2ad40a88ab2812b01dc0f6809503ea07bc5838c34812b01dc0f6809503e22c1c558409583da2c1c57f4077812a07b45838e19012a094c101843107da0f8c1eb80770eca05440c44203812a094c0f680391cf201dc1f083d50eca01e40c4c663199d02560f68253160e2b2404a8ad31cf210c41f183d7159a2b2c0a8c5490dcd02560f68b071592156404a83ed0861040e1168dc6812b07b41298b0700ee00e456483d51c0a2b2c03cc1211e5501de5698151182d01760fb85a10399008602584a10b4e167426e84f7142a0082002ce870aa50006000869b17a100060008b23000a2a8c1ba8bd707b60e7c5ec400180ba2f6c1018bdd174214ac0028aa3000207e4019836517a612cc1ba8bd7093a21f4364870109a63c8c2c7806480032e841018bdd00ba2f6c2958b8703e212740008b9714ca1bfc6e48dbb0411000602e8bdb17422e1c25a820317ba14ac0f8849d14ca1b8c47c86ff0e062c8c0008dbb1bd2251c163822f09d210ca02ec005128a2a8a002c20317ba2e84002825517b500162528ba10416009c1018bdd093a253c4a886e90d8e1b3c36586a50ce219ec6f482691646043c002800302461b94122800b00f201dc5ea8b97170e017428184bd035612445de85370c1a004436c809505022ed4130837317ae040c3328e730d0a062435586b904fe0b04275847c84d300dc3068bbc848b01041ae420b80122e82101c399013a2ef20dec04b04d1067e25a865a832307ec6ee412780fa13b476b4125924624f2025c69b037a26bc43681bd0096049425a826d09320c6c18b88eb008207cc1058f310869049615882b3081e049c0cf8191063a0c5c1228203024a1abc067894a881f0ac44d781278402049a159c963056327240dec6310c5218dc18b81bc824f067c0c8831b062e3ac44a282b1056616d4093406380c619b408742658082231c2c7840e833300e409085b104ca066411844138082163c521840f9c720f3a1f2c27100c90f3e0f9866a878b11ec26943a983e623e21d3c22d1905098e295826286bb07bc2cc40b381660f941f583d31af90d2e2c78c12867b2e841118b9286732eac1a5833187c22e8a02cc33d00b1024e049850c84b3127412c428f89ce0a3a114c04f0451058e19d8338806b00d40518163012618f217cc1b50d250b3e2f8840e8523024c284428f855e1daa134c5130429091e15785bc82eb38e4463416f89ca11020a1c0710bb102e639a83a902e902ce1f285f880cb05bc0328c03176602e46008143016507062158a5280cb050c5e789e100c902f624c80bc82872f3c62d814302df27845554143976630040a18b2d074e300c0adc52b02ab00243d341439802050c1cc8c02828714ac24a80230012098c1c28bec817b16b443440b993022f3a059c25517d102b62e1844302a9022631685d112f101660e180b280a7014c31c8d2c80a7014c68e83d51a15014e6d1828e80a33a740498e0b12c63a6c2428051063e10cc02980ad03fe0164044808588ba3d0c34d8051063e05bc74d84850866014c70580ad01263a744b181ff00b2022401a8f2b010a091c117816d02b6247424981ed01720b4453f862b0462163430a85cd001207042bc835d0b0a176c14884b5041610e202cc16302da056c48e8085012600d402c80b9016a182c53f851680b3289c0a1801f178a3c4c003878b00b102b60288e9b090a0c7c0b7869b1d3a02b41678e9b090a014421980531c160dd44be40ad82c6056c0428093006a182c044804680a312240b1809302b6382c0b680bd04d202b4154805102260ebc287803d0662188474d848701fe3a740b7849303da1a6c1c5843d084a0f142bc84351a22342c147c3d11a0d09a60ff8e2c815b382c244816d017a09a40b18093006a154c2098f4d015909a617c81f71c5902f60288e9d091205bc705869b006a02f40fb81211e5609a42e640bd879e0144244816302b63a6c705809312fa1a4405e853f14e902f674e869b1e86258c74d8487091205bc0b683cf1c1625f405e8615006a) (ReplayFast.packedGroup 6 0xd2436486cb0e0237a40998bcb0a56187c26a413386ee0d8c550866f1781038e1cd8bbf07422e7c5e680950266038c5504133928a07e40994147876e05ba09ac00903ea02f2099cbcb06ca2f04259836d177e2f340998b21173e002429582270e0637a412c838b178504ce5e584b310fa1b243808227173d038e5cf82551d6e2f2a065c0db00c9025600480e3012a051c3c2409580121e1400481550f4a1fdc268813301c600fc065875b037604d43d5855d02d21dd40bb85970e4a1c7437986ad02f21e6414f81e101de025416c889a82f306ec0048575057e1e6c6d782fd14fe04ec196825b133e0a14043818102f210fc237417780121e9420d87f682d300240aa87f708ba1e9209ac00902aa1fdc3d284d101db001411b8774819705543fb80090f4a134432380e3007e03fc0d9842101da1e640b487ab000a19543ba80cb03c61e842c4819b0442173c3d181350f3505a600481550f4a06cc3fb84d102cb106c10b4161954207bc5c2414783da04f607081ed00ee3aec16484c882730fb465f4107878217a40bf40f783e6099206fc039125e001406f40f381862e8c1ef8cba818b1ea43cc80ed0f4902c60da879c8127076416c40358226046c19c8093006a013c53a40a99c12039a04fc56b0afe0a9400d84508113325c1e68b9e8037139c75f401983be079a007c0110032006c0238f4c800b003c75d8004801f001400786050c0e3a7453b408782220b62036c3d90621019e1ec86fa807b17fc2fa819a801f11640078005107212b434d83f1039e12c400885ff0bea0c74017842d033622742b5400f80ce12e400284a3007e1894319800f08b200f41b583ab076a12442a480890aa604da033c0051072019c22c8005095a3a7401f862d0c4a18cc37a897b10662cf434d8269040a004400a8f33056629cc2a4834c80cf001459e8459007a1bd400280151e66004c3128633001e380c74e869b03ee25ec1d5829b076a022415a8a151eaa054425f8408807b20e4002400f800a20e422c81b7000a3a7434d84b100ce05dc09e85ff055e04e475e851d001d00be0d3822a800b1164002803d1c061a6c25d4005807a00bc0368e031482185461c810706021a6c74d81c50216121c49c809f01ee0014043409f9d36120c252816502ba092418d8208810f1ad4144403d810e00f422c802f00da027c48c80b1015208f2058c06d005e00f422c8087013e185471880c500ce06dc05885d2818b05b4059c69b0755021e01e81b708b204ec7538301041a021c0bc899f14e9027e04f80b3013e00f40db84590c6618943168591018a05b40ae80d301aa179c10383890df1031622c803d005e01b47a18067836e05dc4bd819700ce394a059c03d005e01b42aa80a9847e07640ce80a900e2143a04fc03d036e116427c871b1dfe02345208176807b1164017806d007a189448c85230b22021c04f8ed1187a29042e9409f805e00f422c8625010e246401f8a41013d021e2e788de807b021c01e8301016605b422c806d0d360eac718823f01523a6c0e284851e5628141c140b3805e116434d84f0813f32845cf8273083e3202043c03d06021164036855503b6021c5208519031e100c21480b2810f00f440483fe807b00bc22c806d0c2a118c15684e707e900be2b882570602116448c869b00da07dc0178e03007a0eac718823d097500f62b882570602116448c8c3900da080434d829903ee07fc0a3802f1c0600dc30b838b1c121e1c11e86bd0906121c124809f02c200f474182b5053603141358dd9010d027e04f80a101e500f60b481ff03da0e3401e801b078609ac2a2847f086e03fc21a4199808212d427941478ae21a6c036802f1c0607dc22c84bb123208f412080a90b0502761df840b077900be036809d028e06640d5802f088906ae3f381ab013a095c0b28193023a06640ae8459020e0eac0458a75000e3ac41bd41ab813a051c70181aa833302740908e030332051c0d5c0390461066604e84590242041c3f383ab0ca6154c24b41478aae1752017c53509c613742d18171005d02763f3809c80db368470180e3028e1a6c0e381c909820054243806c828f11640cc41378b721004442410782da0b32076c6490eb610840d980e50aea06ac09b86ef109e10fc0a387ab1c061dd40658107162a19f42ac86ad01da1dcc4dd4147909e10fc14082c508861dd43d181470c7504de3248421036604da0d5c79d0c9210840d981370dde19420c2c58d09b50426004843d089206ac06687a505ce113420e846d030a1bbc376867f1a4204240ac82d708be0bb43ce445f8012130c14e87a90f0a07d411b4449887a00243d2844d0eb60a7c232443d801210f43c284490f4a11343ad845f08cb1e74176899c88bf002448a87a70f521176268823688930024224443d801210f4224c44105ce03943cc444180121e9221ec0090f4a002421c844d055e0aa43d486eb0f3910e6004875a87d70024087425184a218641d2884a87b3119422f87de844f125403b868e80d729c43344069844e04e4034406780d6019c13643a3874602721e8c2ed05d61dd2074c61b01d208420ccc3d903322ea41e8806487a700fc11f824881670f4c059880f00c906b63ba81ad0f390f4e05985f900ca0f445f7419987b20f4c1f58cd28097012c0cc40478096011a218c04b0a25003e025800e885b)))) (q (q (ReplayFast.packedGroup 6 0x10ac3fd418d831a05fc0ad8ac6831b0dcc4b1800115e20dac1f18aec82e70cdc6fb887c822b2b6407f849504ba1d42051cebb19c5020641c803700a21a6c704848702d2064c3c384c10f261d1c0b9818d0146020408a8338832702c40b4c69b1d6e3d0c028883901c6064c00487a7073e05a40e981bf02b60fb468641d39a66056c69841bf87ce343a0c9c0510d3620e41a8418985c2157408641858c4201240da40fd837e03f20c1c3d707c62bbc0a88af082ff34044368af51a0215c46a781830d3634e443e86cf0cf606140c181891a9201f40bf41898d36162c0c48001007234042b88d4f0d3634e424e8e79138619dc0f6886083131a6c0c4418396da060c1cd8d3883070e7c0c18051000106261f48d38830b0fac657418387d235220bfc3871a81029600480a481e713c47aa80f282f701c404a405d83ee01720bbce9d194105be016883c80cf15d4033416d90fa1ba4549416b83e6104a0b4cd29193614ac69541578c9e05fc45240d981b2055c31f842882bf120c74d415d96962dcc2958b7482a70614086413993022fe2093c3731302013208fc54705a1047614188a481e705dc07140d58c3a14ea010c02115d2049c1b9804d02de3a7409581fb155a2b1400484e706d60d8c56d8add082e127448783ef06a50086010812681a7139c15581e88197001c723408b80e2022a061c007052502ce003824a813329a406540938c420cba048c0c301e632f2045c0070b5d0086010869b1d3a022c4b7803f0a9204da045c4e7109617ec11540878072231400387fc80d3001c0344075800e118202ec05d00220f2a035cddb1841018e147809480c32c745ac83ed1695013e6708139175d011e08c8111052100d613a8b9c801f09bc05f40079b42003c02383a30d36003c15780050ad2034c06a8111008e057c79c803505520474151812112c607b40db80ff06f6001c2078a750596039c03a80fb14d22dc40318af8808f00d400782a9055e06dc00280470492013c02885691c66060c07d80e714d232ca027c571001d011e007811101a603540db8a27010e024c0c44035801e064c0ae811d0242258c0db8035011629d40038168806b05c40b68a410165003e06980d5036e00d40078a270bde33940b8816d05fa189411f8e310d363acc1d5400f809e00d44b180d301aa06dc0288e9b0d36120c242806102ba0bf40078047042601c423a8d1b06860242030cf190069013e01a85ef009e034c01a82fd1d36121c5a4404f836e057408f89631d36120c0274035806a258c2138e9d048d013e18d8204806b001402780350ad2157c5208d32809f29040b5804f0226026401a86a3193d013e0b5807112c61a6c1bd403582d601c4002856912c607b40278035009a03fc2b08d1515d634c424a8061004601445b44061808638f4030841100d500d60e9804f02d601c40028569006a258c2b08d1515d634c45b481531941013e00287dd000a1fb40ef841b000a074c0b5804d022602640f0804d006a03540db804f03c605ec21f824d12b5078e16b852c83c306dc0b581130132074c002856901aa0dc4136827914ba093431341df800a1fca0b5c071036e14e40b541d380e2258c102416b80e2258c73582048133026416c401f803e07645e24115822a05aa0cec027075106360ce818c832704640c9418d831a0fea0e2c48d16a106d61838005060906ae02683e301c506861e38ccd19aa0f2465e4197833a0eca09fc00501b5049e04a8ac48213009c24e8a7881fb0cec09340cb984e032a058c09501ca042415582a9053a002430d8a69027e02c43d2800904f6112c23586ef0dda19fc39086fd0896002407e82df07e6205207ec0091122224c29586da81cb025407e80f9055e10e4152816501ca1104084839105c103f607e810905c10596004879881fb110437b80090f3902c600487a500120254058829d055204fc22580fc8163002417080f901620592084c009000a04243ba418f84861bba0c0c39706f505fe3258647114505be1008e9d01c5051e01980390255049e0118495024d01e601c807881bf02ec2a480de809712b402540218c0a0084425412d81b61fe4071411781b6038a02dc30f1019013602d8ae3009a0fc205ec22f0259016e34d8d09022e349405e8d2300b608e40b781ed183e211c0e98c99093e240c01f8d270fde13e40a34117817a348c1b58d09017a348c0b78c1f048a326205ec0bd1a4a326408b835b04aa342208bc0bd1a4a132c02d8d1306f6054c08b40bd80b608e464c800903da0e6468483a1017a2d820bcca4101c505de0d08b8b0cbd05be0fd864282d30e141bd4161884e195a09ac5b30bad04ce16083af06f5043e179829481c7038c0878397177d043e071810f073a2f32087c0e3021e0e7c590410f973e04cc5e580e300120e1c5e184ed021d04ce1bb813306e608e2099c377154207ec5cf82451709043e015852b0999038e5cf80e31642043c099836b070a2f0c5e6800917960db424a8aa10046098a099c399021f038c5908bbf02663ad455081351796043c0aac1fb0129043e0718b21001204cc75a8aa1177e0e245e1807d021e19d42e0802b170a058455b4133977e2f34099849d1792038c590802b06921b2c6f4815506e60f6c5e34155979200245e5807704aa14ac55084770e620192099cbbf179a12740718b210056) (q (ReplayFast.packedGroup 6 0x84363818d1b9e05c40e088d4804312741a3816d0d9637a40058021158a00ec4b98aeb01be00c2010c49d02da1b2c6f48a9300422bac08184ed15be0f9c1c38ae48043008401e400b868e038c04d800a803b0b0c00e810b056e072462381b48137026c75b803c81370644573815b158900fe56d803f15c20f5c02880e2807f123c010839515be13b45738adb093a038c48786cb1bd20b1c562403d95ce2b1403b82050c01002e0648a9315b600ac24e83ed07ae0fa40d58aeb15c22b94010854915ce0d2436386cf0da2373c33d803d07de0fdc56e84b306aa002c4e3818d01362b1201ec3bd1ea610ac2178ade80632a4c5628031007714ac0aa8ae68063002456d802b15c218bc1eb802101c62b9c73c81ed099a11ec371401b801a058200cc0a509ea0fb4037400d8ca6003400c8017003623a4309401b80320dcc0068031012a006c5838090803700641b98031012a167401e85630aca29cc32985f50582345c00b800d000a1cec01c869b0282006a018c4e70031006e2e481a0803315940e7809f002200ec00c857b0afa167c19f4019803200e401d800d007a006c01f80908037158c2b28019007a29cc30380390076027c00685b1084603ca00cc03b002600dc0068653002e0b3c309400d801a1824002801b084e006200dc03100360ddc4e18a2a803717cc30286090ca6006c0a483970265006e2b1803109fa006c4c085650c6600343028609000a09fc06d80010152309a00dca2b003608e2018c5f30ca6066c1f281a70afa027c018839709bd00c62f98653033615f40068609012a114c1cb8030813f15941f840318f660de200cc0db0d660002006c00d00620d3c00c8565025d0066006869b0c12158c2b2803114e61814002858d00320d3c153809503ca0e7c1c38303013e030407a84710ee903d61f1812719ae304403b883c818309840a683e316a1027e1818bb117462e9c58e849d069201f411681be812f0bd40688bb1174636cc5d34019884e003600c80cf001a001406d8031007e038c2d88baa803300143ab82f50eb5003609482ed001a1d8c09482ed001a025c20680050ac6159401885f30c12194c20e82db003221e404f80c101ea13f45258341080904a60028757083a1dfa00cc1ed0032260425b401994e607b4319845100ee00640088676801b10342b18565006218cc304800502721144155800d0cb2158c2b280310c1204e420687db14e618cc22882ab03ca01da006c2e30062182409c840d0fb6158c2b28a730c66114415581e5001a03d40968077025104b65258af3162d04a6400841d10e500360188609027210343ed85630aca29cc31984510556079403b800c806318242f983e50062194c1974031800a0f442b285f30ca60e941f283930c12158c002817d0062390c096819503163a7409441438b1e0f3a08ec0070285043621281e0810b011c042408b884e022a010c9810041011e00380468203018c21c40d583e60662066c087057902b606181b708aa001c7418b1106ba1a6c3914063812a018c15480e480c7018c05640b9800e04aa056c0cd03c603e4220841b00121e9c05c80cd03c6025405680050eea1c440eb816503a211040ab80f901aa063c55240d5819a078c22080f9001200140d68775089a157c360804d084a0472066c0cd1e320b8407c855d0172005c2b481d2819b0334056803f012a01c444084750072001c11f830d0616083425740cd802e02e400488ad14d2074a056c249001202543d38a1d03c63c6416b8915019a103403881010eea02b417082c50dda1bf4227810d03120a5c717815b01a9040605c8095040a092400b891503c6057c00382f7020206240e940cd819a057e0dd8248819b02e404a817b08ea383c095820509c2057c18d40b986e62892033c31300cd02b60d787a4802f073400b80ad0d3602e41ce81a28173129c12840ad819a02b42b8839d002e1a6c05c85050fd21f7c28f8179064a1f5c1788322819b02b4002877e815b02b40668017017200140e6840d03ce215417582dc83cf005c0e68005015a033417c840d0a0a1c343be40cd8ae20e7400b869b02f102b600b80b9039a0e7434d8005081a113413e81e7015a1d8c06680db1759079e0d78571081a14140f187d90e1a1f420f1c6551b2505e632a8d93015902e60e6840d0f4e1e9400287750a0a06bc00b870d0f3d02b6002857107ba25c200bc0090f4a005c3ad81b3039a103425480ad0eea03342b88178815b00242b88505000a146c51b87ab07021e8c05682d71c5a290405c83d2802f00243d38095039a10342828427084a01c425487a90f4a1e84323857303c6122c13b851b0f56156c00b838105de1e8a00bc095001214143ba8017082a0b5c2f741e3801202540028775089a308c00488c30f39005e12485710952005c52085ba839b078c04a8571039a290444041cd83c602542b881cd0cae002430d8571009907360f18a41073a0c242b88095039a00240028775088211cc21c41e3873a0e6419a8e9d0121073674e8880829717740a5830a81e738241d58d170a62073400a80f2834b00e40d241e183760aa40388d1a831b060c576818d07322bda0c1cad903c22bc40c18001009601e42628af883072b641f6818315f107861e483e307c22bbc00080df15f1077e03e8977029606fe27686c70d96373c6f4837f0cc2) (ReplayFast.packedGroup 6 0x73c15782a90022004c00a8dab00c206d40378e151236159a037ce83042a0c54120820f0a9203c420c406181ce28044cd811f0629007e004869b003e1e4a027c1f70991007e004803b00ae1a6c2b88029000203fc01c8da11ba2044408c8e9b03da1214030801f1696330c5648c0d197e008c0208e3b0285007e00f83e100dd007e0048431035206f400f80bb009d01860f68571000203fc0048471017e0c6202bc03b005200040958e9d00ae002434d8001002e00fc23880bf022a05fa02bc03b00520004095869b0172383c11c82051d36120c242805703d6171c04382b104cd015e01d8029000204ac74d848709063a7434d814708ea383c11c820503b2075c2b78057062e0cfa02bc239040a002434d80010172383c09581bb036a07f41bd820d00ae02ec127804f87c214ca01dc029000200ce0388698805300a4436804c805301340048b51159a00a400b803f044a315c66b869b1976007443e8c890d9a00cc66d8ebb03ee1f1c60840338386002434d8cbb066e335c24a853d04e62eac6e88c11006600ea014c009005202a2019c4b50a0e1a22014c00906bd009600480391d3a01ca00cc505003200cc00c802500120f9c0308077009e0dd4014809a809f006401283e700c20e1c027406180122d4c014822d1959013e00c80250012145428283ab00c2013c4188009010e0e9c5a240618012031c014817e809f14f40e1807700120f544dc86c71b9e0d84030804f169d01de000800916a208b44188caa80c31414004802900f203aa027c003001208b40278831194d013e276842f02e610ac259845b02e2329200cc02500121454282804f09821d1c00c8061045a0dbc34a80af07da2e740e1853d070e2e9c03b84ed174a12cc0b940af8a0a0094004874700320184116836f0d2a1e4c1ba84c1009e14545d18ac9190a070c29e80af070e01841818cb700ee0cec276807d06ae32d204dc0090136060a019c00908e200a601c8072804b002428a850500de2d64661822d196600a401c803300ca1d1c56986950dd2009436381c3015e2b4c5ac84c119860cdc0158077070e331449d8cc8805300245ac822d196600a4039c8311e561732014c00900f50006000840d001200a434c894500e61a6c43681ed06422d1c6498c9d150a302205fc009007e08b41f08b5880530304252869b0012000405f8e9b0051034e548822d0319030600080bf081a002434d80c11b4207c40e440c1801210340008e05017e000400480c101a6330c5a58cbf01c205ac60640e18012374464940d38002002406980df87c23382069c00107c2002400b803f01a607dc3e38c1681a7002465040c1801200a61988064800302fc206800300123a7475d84ad163a005c01f88330d362cf40148a9f1746005424e834901a62ebc1bd80010182036410284df098e0ee451983f881b307dc06a8b8280033a74116800110663aec060830c81a7260407140c18ad20aac06984de817f02fc064840d0d3600243c940bf80060f341f184ad00121a6c2b68549197102a600b803e8007000c00286b280bb0e7c04086148007001406d80e3000a17740048571027e00fc02e80030012020418f833c800700242b8803f00f6126c0018b1d09ea000443689810d36007454f82fb17462e744dc81c30a7a1b2436587011bd202a4285855f078902a60048ba3007e126c283817309662e9403bc3610f2501760048571007e04fc4c08baf10da1a6c75d8a9f174607dc3e38b82801f3aec03d40038d3601ec13a82d70c1e00fc58e822d09360c0c5d183490d9e21b433d800300f6003c0a7827500ba2c745c1802913022ebc25a80a900ee0e5c5278ba28153157c03d40a5814a260407081fb020e1d1a052c98107f901ee34d8cc3014a338424c8065015201ec307800f00ba305c43680c115a501ee05f8c5d00ca32842b8803f09de1a6c66180a519c21264016808116b201bc06c807b134e0aec0a58a5881b3330c0168b5901a2072a05fcca101521a6c66180a519c21264032886d15a602fc60b80c18082033c21a40bf90da2b4c2b8803f01521a6c6618065005a07dc3a284c9028a01740e38b59051a065c11a801310fa11a44fe86cf033619c406083e31ea2336c1b08cc481531a6c66180a519c212640f680770152003c7058e7b194202fc75c81c7099208d4009828d13fa066c26087930c0604d2060c0ff020a0ae42d98cda817f2d6403787e518b902a6052807700ba3282052c0e104023282051c4b5008205d426b403598220d2c60b400f817e003c01a8024813f076c248409b845a2a42010cf19004100fe01f809b15a100fe04f8e9d0146027c01f8cdf19c6163c64f8cd900f2334434d83d51981028e64f869b1982027c0288b57004600e401f8cdf0146338c73c867703da20f460a40a38d36330404f80a319b201e41ea8cd081471a6c1f08cc0813f327c04f898119bd027e64f809f00ba32340fb8bb104e6028a04fc69b00fe026c2658cc115a2305403b884681371a640ff8c9e807f260464f403d84061d1a01dccd719762b340ce8c108063025426c401b855e006a010cbf9065e188c06c400b80161a6c56d400b8016005c574400b8042002c575402180420f9c572400b9d3a002a010c021068e18bc01f80308043002c05d809b131e00840c64031868e18bc549838715be01f4005849d02da))) (q (q (ReplayFast.packedGroup 6 0x20e402183e3008901262c6807b007b008c00a869b001207dc1f0803c8047002434d81f7000a07b465d8c1102de2eaa002c00500120d8401182b502a21c62002c01900f600242b8803f0a2a008c1b4840d0002086c2ae84fb000a01743598042804710340048001054a108c31a80cf0045002600080090d36324c1058e9d01c6002c1f48048801310340008008809703e408084210881012602d8812808b2b240518c0c80870c0c00a8a9f175e2c745d180d910f900f65648c0d197e03dc5d140339592067c6064007845e001a017c241006500a611d8032804b1494019400980120092005c00b01c5008603480290186381c056401b819e0092003c0010f0a008400d8021000e00f40218001081a08440388017008a03a4311862b0c6616040178c39144a0602017c4ab005e0dea022c24906b602443c985fd095a0eea021c249000a0ac40d28e9b010e3a740c58119090a099c313403d800e000401080050eea09243ce85270f490086003800100220084038808b0f5602cc3ce87a50f5219143d04021800e00043ba803d0f3a001c1248001021e1e92003c007002300043c24007800e308c00f4007803e245400980110002001c0218774800f001c0104043821a0aa410880d100490046008803d80021eaa008c033007a0044000879a802300cc000804300e2043415480450eea001c0658e53009210fc0508010809308442e2864d0a421ea43cc80670de630c2022c0430c9a148408682a9035e113c1748131008a220406481590d061ea40ee806c808b103453485ea808701c415481bb01de115c2e380cb01921034000877506660b140d7806a807b1484038810d055200f407780cb00021dd419988b7116a2264455855b0c820eb201ec7ed00020ca2005c04d020a002a01cc2ab01fe033c08b40378366007a019c0010f2d0096026801901c5003627380950b0e0094006892f0a920224093402586d60292011c7a70c6a223401281b10c9a228200cc0190046005474d897d1b41008e05880228033374434d80230032018c06d40199d3a00e40038f2b01ba02d400c816700a5006601c8361002e3a740288033075605c400c81710072001c79580050452033407d8358806700e400380dd016e154c7958051070e369474d848507063c5c0c2843a80471a6c01180390066001c6db40338bda008e019802319361544649403380f23a7401183690b99008e1cb8051002a005c01f89630002008c65f8b55093a00ec0198387198d008e1cb8361070e058c00b807f010e014400a803f000200dc65b8ac9169632d464284ed004601f401e8673024500f60e1804309661b4434580591e5e14dc65c83ef1c8900de0288015002e00fc01d8037007a33240258c94807b021c6438c95024220c41388ca6807721f43748a90806f005c01f84ed010e014400a80010d8e1b2c3688de90cc217740198a91168a2d340e184b31e5e1a2c1f785370a7a150c4978e4516f100ce367867b0056077a014c42700ea02b2012c12514fa2282010c5bf1c1605a401282fd05fe0aac154800100410096012813b00a206e427f4025804a0c7c01b808301260b4a012c29d05520aac00080c4804315a404c401f80021d6a005c00b002b20cc1ba8017002a1a64038836510da25142de83210f7e00043d3815b03f207b434d861b064e0a2c6bb8c45008a007c195887d0d8e36ec0ea828102a5007e0c98320802b0dd443689450b7a00043d4401380021e9a008c00710090026067863480070e1c10e4001800601440008009002a004c0908113023603ac02f8e9b1b421214388808d0022061a009c00300a2002400980010072007c07580e71ba23b6474d87fd0aa612145b785a4803f000c34d8024803338b4010401592c6000a004ca41000700240018029002e005400c8981175e338416a80c704e6007c0bf4019801200a40018032802b000c34d8029002a132c00c403381c63284075803300bd00660048351003215c401f403384e60074640402981020024001869b0052094c5d140299c1605a40fb886d1c12129424281ed00123d0c01f800300520fb454f8baf17060cf40208109017a251a014c00915a6338460b8cb3008204244a38223045e10cc62e4003802a000c1848015000620e40098568802b1a6c019801710723aec0f68833095a002401f80ff007607dc00a802908e2127421a8041181608b459840158066005c25688390076000400980091226005201dc013001203ac7038014806700cc34d80090f26002403d84250076005c4c0800906c200f417d804907da10da024c009007e260428a8a9f174601945ce8ba5066e070c29e84b30e8e02741d88ba706ce1ba201ec009007900ee00480e31942324c1398c8104060d12014c00901a5007e00e8c8a802b166c09b4013800200542d88373001a16a40148ce500922fe40c584ad10662cf40e48013003e0c2a014c015000200a407384ad0b520dcc2d888331d76073c1028013050e0e9418e8501013e087a014c5a9001a0dcc2d88833167a0c1c0098ebb061a04ec00fc205095a029c172892f01ae0a1c18e4015801200fc000869b084e086400c4011846606f2000c01112c600444a28981001204ac0008c9880230024014800100ae1a6c00882a31d7636843c9401180ae1a6c2b8803b00520004027801f1d3a12b475d8e131d06) (ReplayFast.packedGroup 4 0x292c04840158d3600140318017001201c40fb80ff03da0c340558318801b00043d38c1108f21d542a58cba8013002c0028a25001a0004002800b001204ac0318e9d06421ea2006c00500160024095800d1341002e0028001081a018c26c400980e2001600280e500120014026810100163a742bb804a80130014072840d000a006c08040058012260400481ed000a00540fb869b004600b4042813f1d3a15c401f851500021ea401a8027197e2b3c66b8ce10a96157421088b6804f00d40e28571007e1454013858f15a6330c01580d510f9009e2b8803f00021e9c65d8c1108f200ec01380d4805b1a6c0028045001215c401f849500460ad4140869b000a00540fb81ed005a00cc03d883900860f8c6068ac9008224b424088c680670024002801503ee1a6c016858f007900b62b8803f092a00043d38cbb18222eac23c802d01aa243a011c69b000a005400481f70ae207b41528023010a04fc74e838f006632fc06f8cd680671634024837d007e145400087a7009e330c606815d15923214019866b04e214f412f86ff0b2a03f46dd89f7196e023c294404f8b1a00fc01d86c90e0238ac25a83e1182d012600087a719763044223847880471a6c0028023008b32fc5d783e319ad008e2c6869b002a00240fb8571007e07b424a80230092)) (q (ReplayFast.packedGroup 3 0x2543c282a10f3d00360018001003e1e9400287a90842031414e801a800b00140018a550072007a005cda10aba003a004c00305522202003c8ad00f50016001813d0021000e00180951d7636845838793081a000c0008030800700140058a25000a002c0388003023a02840104003800a018c005800900e207dc34d8001055e1ea400180471d3a009c2af8ce0800700542ee80010eea1a6c005800500c6005c004807103ee03fc0f680071d0600a4017831f0606003418c8003012d003600481f7000a03fc0f680070d36002c0318017007e01c41bd8e83005e009402a8633005200341578001036a007410884070f26) (ReplayFast.packedGroup 2 0x400180130f4a001403189150f52001c3c284d1001603b43d540078006000400289150f52018c74482a90caa1eac2ae800702ee0022003c0030002001474486550f5624543d4855d00c600640034005802600043d2801f006e00143d48421001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24248 : (runProg 6 (evenMask 217) (s24248,get4 s24248 0) p24248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h26 h28 h42 h82 h86 h88 h90 h100 h102 h104 h106
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s24248 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4925,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1011 82),(R Z6480 u28 28),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2230,Z7171,Z2230,Z2230⟩,Z3218⟩,⟨⟨(R u65 Z221 65),(R Z5314 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z6700,Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R (R Z7489 u28 28) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨Z567,Z6008,Z567,Z567⟩,⟨Z1536,Z6846,Z1536,Z1536⟩,⟨(R u113 Z2744 113),(R Z7640 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3794⟩,⟨⟨(R u15 Z727 15),Z6280,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1905 102),Z7036,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3056 127),Z7839,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4765 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z35,Z4965,Z35,Z35⟩,⟨Z1084,Z6532,Z1084,Z1084⟩,⟨Z2261,(R Z7340 u28 28),Z2261,Z2261⟩,(R u127 Z3248 127)⟩,⟨⟨(R u102 Z291 102),(R (R Z5369 u86 86) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1427,(R Z6736 u28 28),Z1427,Z1427⟩,⟨(R u113 Z2568 113),(R (R Z7511 u28 28) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3547⟩,⟨⟨Z607,(R Z6048 u88 88),Z607,Z607⟩,⟨(R Z1629 u28 28),(R Z6889 u28 28),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u63 Z2815 63),(R Z7678 u28 28),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3860⟩,⟨⟨(R u79 Z753 79),Z6330,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z7084 u88 88),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3101,(R (R (R Z4793 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5076 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1180 u88 88),Z6570,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2349 42),Z7386,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z449 65),Z5458,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,Z6792,Z1471,Z1471⟩,⟨(R u113 Z2633 113),(R Z7529 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨(R u79 Z657 79),Z6106,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6943,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2930 49),Z7709,(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6380 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2133 u106 106),(R Z7109 u28 28),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3123,(R (R Z4832 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5191 u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1261,Z6656,Z1261,Z1261⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7424 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3320⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z5930,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u26 Z1505 26),(R Z6823 u28 28),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u100 Z2687 100),(R Z7565 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3716⟩,⟨⟨Z705,Z6152,Z705,Z705⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6977 u28 28),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u42 (R u26 Z2984 26) 42),Z7758,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z960,Z6430,Z960,Z960⟩,⟨(R u42 Z2150 42),Z7131,(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3195,(R (R (R Z4890 u8 8) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4935,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R Z6488 u28 28),Z1046,Z1046⟩,⟨Z2240,(R (R Z7308 u28 28) u88 88),Z2240,Z2240⟩,Z3222⟩,⟨⟨(R u65 Z232 65),(R Z5326 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,Z6710,Z1369,Z1369⟩,⟨(R u113 Z2528 113),(R Z7496 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩,⟨⟨(R Z589 u28 28),Z6016,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1549 u90 90),Z6871,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2768,(R Z7647 u28 28),Z2768,Z2768⟩,Z3810⟩,⟨⟨(R u15 Z741 15),Z6290,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z7058,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z3063 127),Z7845,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5010,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,Z6540,Z1091,Z1091⟩,⟨(R (R Z2291 u106 106) u112 112),Z7347,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5395 u86 86) u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1437,Z6746,Z1437,Z1437⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7516 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3564⟩,⟨⟨Z614,Z6062,Z614,Z614⟩,⟨Z1645,Z6898,Z1645,Z1645⟩,⟨Z2860,(R Z7682 u28 28),Z2860,Z2860⟩,Z3866⟩,⟨⟨Z758,Z6346,Z758,Z758⟩,⟨(R u102 Z1970 102),(R Z7089 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3109,(R (R (R Z4797 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5087 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,Z6590,Z1187,Z1187⟩,⟨(R u42 Z2355 42),Z7394,(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u63 Z3270 63)⟩,⟨⟨Z459,Z5662,Z459,Z459⟩,⟨Z1482,(R Z6796 u88 88),Z1482,Z1482⟩,⟨Z2645,(R Z7545 u88 88),Z2645,Z2645⟩,Z3633⟩,⟨⟨Z669,Z6120,Z669,Z669⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6948 u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),Z7727,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4005 u8 8) u72 72)⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z6390 u88 88),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u42 Z2138 42),(R Z7114 u28 28),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u127 Z3151 127),(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5205 u86 86) u120 120),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6670,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7432 u28 28),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3351⟩,⟨⟨(R u15 Z531 15),Z5970,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R Z6827 u28 28),Z1510,Z1510⟩,⟨Z2700,(R Z7576 u28 28),Z2700,Z2700⟩,Z3756⟩,⟨⟨Z711,Z6166,Z711,Z711⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6981 u28 28),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7762,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R (R Z4746 u8 8) u72 72)⟩,⟨⟨(R Z967 u81 81),Z6444,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u42 Z2154 42),Z7136,(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3199,(R (R (R (R Z4898 u8 8) u72 72) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4946 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6504,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u42 Z2245 42),(R Z7315 u88 88),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3226⟩,⟨⟨Z244,(R (R Z5349 u86 86) u120 120),Z244,Z244⟩,⟨Z1382,(R Z6717 u88 88),Z1382,Z1382⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7501 u28 28) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3500⟩,⟨⟨Z594,Z6028,Z594,Z594⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6879,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2777 u38 38),(R Z7651 u28 28),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3817⟩,⟨⟨(R u79 Z745 79),Z6298,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1957 102),Z7067,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3092,Z7852,Z3092,Z3092⟩,(R (R (R Z4781 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5044 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,Z6554,Z1130,Z1130⟩,⟨Z2312,Z7352,Z2312,Z2312⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5408 u86 86) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1441 u90 90),Z6769,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨Z2594,(R Z7520 u88 88),Z2594,Z2594⟩,Z3575⟩,⟨⟨(R u15 Z621 15),Z6080,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1655,(R Z6918 u88 88),Z1655,Z1655⟩,⟨(R Z2880 u40 40),(R Z7686 u28 28),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3875⟩,⟨⟨(R u15 Z764 15),(R (R Z6356 u28 28) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2002 u40 40),(R Z7093 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3113,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5143,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1195,Z6600,Z1195,Z1195⟩,⟨(R u42 Z2367 42),(R (R Z7399 u28 28) u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z5751 u120 120),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1496,(R Z6804 u88 88),Z1496,Z1496⟩,⟨Z2665,(R Z7555 u88 88),Z2665,Z2665⟩,Z3642⟩,⟨⟨Z690,Z6127,Z690,Z690⟩,⟨Z1783,(R Z6954 u88 88),Z1783,Z1783⟩,⟨(R u113 Z2955 113),Z7731,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z917,(R Z6398 u88 88),Z917,Z917⟩,⟨(R u42 Z2142 42),Z7118,(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u127 Z3162 127),(R (R (R Z4851 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z5244 u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u26 Z1295 26),Z6680,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2478 u40 40),Z7441,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3359⟩,⟨⟨(R u79 Z545 79),(R Z5982 u28 28),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1514,Z6834,Z1514,Z1514⟩,⟨(R u49 Z2717 49),Z7630,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3761⟩,⟨⟨Z716,Z6242,Z716,Z716⟩,⟨(R u100 Z1859 100),Z6991,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z3018,Z7766,Z3018,Z3018⟩,(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z977,(R Z6454 u28 28),Z977,Z977⟩,⟨Z2191,Z7159,Z2191,Z2191⟩,Z3208,(R (R (R Z4902 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4953,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1075 u81 81),Z6520,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2252,Z7328,Z2252,Z2252⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z5359 u86 86) u112 112),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1392,Z6729,Z1392,Z1392⟩,⟨(R u49 Z2544 49),(R (R Z7507 u28 28) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3517⟩,⟨⟨Z603,Z6040,Z603,Z603⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6883,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2796 102),(R Z7665 u28 28),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3832⟩,⟨⟨(R u79 Z749 79),Z6310,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7072,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R Z3096 u28 28),(R (R (R Z4786 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5053 u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1174,Z6562,Z1174,Z1174⟩,⟨Z2342,Z7361,Z2342,Z2342⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5415 u86 86) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1446 u90 90),Z6778,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2621 113),(R Z7525 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3595⟩,⟨⟨(R u79 Z646 79),Z6092,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6932 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2917 49),Z7694,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3881⟩,⟨⟨(R u79 Z787 79),(R Z6364 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2121,Z7105,Z2121,Z2121⟩,Z3119,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R Z5180 u120 120),Z139,Z139⟩,⟨(R Z1205 u8 8),Z6620,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u102 Z2394 102),(R Z7408 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R Z507 u106 106),(R Z5865 u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u26 Z1501 26),(R Z6818 u28 28),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2673 u36 36),(R Z7559 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3670⟩,⟨⟨Z694,Z6136,Z694,Z694⟩,⟨(R Z1817 u103 103),(R Z6958 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2965,Z7754,Z2965,Z2965⟩,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z949,Z6408,Z949,Z949⟩,⟨(R u42 Z2146 42),Z7124,(R u42 Z2146 42),(R u42 Z2146 42)⟩,(R u127 Z3166 127),(R (R (R Z4856 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5264 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),Z6688,(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,⟨(R u49 Z2512 49),Z7451,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3378⟩,⟨⟨(R u79 Z556 79),Z5990,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1519 26),Z6838,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2733 113),(R Z7634 u28 28),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3765⟩,⟨⟨Z720,Z6256,Z720,Z720⟩,⟨(R u100 Z1864 100),Z7026,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u127 Z3045 127),Z7833,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u82 Z999 82),(R Z6472 u28 28),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2218,Z7165,Z2218,Z2218⟩,Z3213,Z4910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4931,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z1012 82),(R Z6482 u28 28),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2235,Z7172,Z2235,Z2235⟩,Z3219⟩,⟨⟨(R u65 Z225 65),(R Z5315 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1363 u28 28),Z6702,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2525 113),(R Z7490 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3451⟩,⟨⟨Z574,Z6010,Z574,Z574⟩,⟨Z1542,Z6847,Z1542,Z1542⟩,⟨(R u113 Z2745 113),(R Z7641 u28 28),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3795⟩,⟨⟨(R u15 Z728 15),Z6282,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1923 u103 103),(R Z7054 u88 88),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u127 Z3057 127),Z7840,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5006,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1085,Z6534,Z1085,Z1085⟩,⟨(R u100 Z2276 100),(R Z7341 u28 28),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5370 u86 86) u120 120),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1428,Z6737,Z1428,Z1428⟩,⟨(R u113 Z2569 113),(R Z7512 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3550⟩,⟨⟨Z610,(R Z6054 u28 28),Z610,Z610⟩,⟨Z1630,Z6890,Z1630,Z1630⟩,⟨(R u127 Z2847 127),(R Z7679 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3861⟩,⟨⟨(R u79 Z754 79),Z6334,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1967 102),(R Z7085 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3106,(R (R (R Z4794 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5077 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1183,Z6580,Z1183,Z1183⟩,⟨Z2351,Z7387,Z2351,Z2351⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z450 65),(R Z5461 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R Z6793 u88 88),Z1478,Z1478⟩,⟨(R u113 Z2634 113),(R Z7530 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩,⟨⟨(R u79 Z658 79),Z6108,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6944,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2932 49),Z7710,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R (R Z3987 u8 8) u72 72) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6382 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2134 u106 106),(R Z7110 u28 28),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3127 63),(R (R (R Z4834 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5193 u86 86),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1274,Z6660,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7429 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3322⟩,⟨⟨Z512,Z5954,Z512,Z512⟩,⟨(R u26 Z1506 26),(R Z6824 u28 28),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2688,(R Z7566 u88 88),Z2688,Z2688⟩,Z3719⟩,⟨⟨Z708,Z6156,Z708,Z708⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6978 u28 28),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2992,Z7759,Z2992,Z2992⟩,(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R Z964 u81 81),Z6432,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u42 Z2151 42),Z7132,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3196,(R (R (R Z4891 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4939 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1048,(R Z6492 u28 28),Z1048,Z1048⟩,⟨Z2241,(R Z7309 u88 88),Z2241,Z2241⟩,Z3223⟩,⟨⟨(R u65 Z233 65),(R (R Z5344 u86 86) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,Z6712,Z1375,Z1375⟩,⟨(R u113 Z2530 113),(R Z7498 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩,⟨⟨(R Z590 u28 28),Z6018,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6873,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2774 u38 38),(R Z7648 u28 28),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3811⟩,⟨⟨(R u79 Z742 79),Z6292,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7062,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3068,Z7847,Z3068,Z3068⟩,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5032 u103 103) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1092,Z6546,Z1092,Z1092⟩,⟨Z2295,Z7349,Z2295,Z2295⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5404 u86 86) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1438,Z6747,Z1438,Z1438⟩,⟨(R u113 Z2575 113),(R Z7517 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3566⟩,⟨⟨Z615,Z6064,Z615,Z615⟩,⟨Z1648,Z6899,Z1648,Z1648⟩,⟨Z2872,(R Z7683 u28 28),Z2872,Z2872⟩,Z3868⟩,⟨⟨(R u15 Z759 15),Z6348,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1975 102),(R Z7090 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3110,(R (R (R Z4798 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5121,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1189,Z6592,Z1189,Z1189⟩,⟨(R u42 Z2360 42),Z7395,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u26 Z471 26),(R Z5739 u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1492,(R Z6800 u88 88),Z1492,Z1492⟩,⟨Z2647,(R Z7552 u88 88),Z2647,Z2647⟩,Z3635⟩,⟨⟨Z671,(R Z6122 u28 28),Z671,Z671⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6949 u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2947 113),Z7728,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z6392 u88 88),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u42 Z2139 42),(R Z7115 u28 28),(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R u127 Z3152 127),(R (R (R Z4845 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨Z181,(R Z5207 u86 86),Z181,Z181⟩,⟨(R (R Z1286 u81 81) u90 90),Z6672,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2475 u40 40),(R Z7433 u28 28),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3352⟩,⟨⟨(R u79 Z539 79),(R Z5974 u88 88),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1511 26),(R Z6828 u28 28),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2705 49),(R Z7577 u28 28),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3758⟩,⟨⟨Z713,Z6168,Z713,Z713⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6982,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7763,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R (R (R Z4747 u8 8) u72 72) u112 112)⟩,⟨⟨(R Z969 u81 81),Z6448,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u42 Z2155 42),Z7143,(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3200,(R (R (R Z4899 u8 8) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4948 u86 86) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6512,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u42 Z2246 42),(R Z7317 u88 88),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3227⟩,⟨⟨Z247,(R Z5350 u86 86),Z247,Z247⟩,⟨Z1388,(R Z6719 u28 28),Z1388,Z1388⟩,⟨Z2541,(R (R Z7502 u28 28) u88 88),Z2541,Z2541⟩,Z3501⟩,⟨⟨Z595,Z6030,Z595,Z595⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6880,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2778 u38 38),(R Z7655 u28 28),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3829⟩,⟨⟨(R u79 Z746 79),(R Z6304 u28 28),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1958 102),(R Z7068 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R Z3093 u28 28),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5047 u112 112),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1167,Z6556,Z1167,Z1167⟩,⟨Z2313,Z7356,Z2313,Z2313⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z426 1),(R Z5411 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1442 u90 90),Z6773,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2597 49),(R Z7521 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3578⟩,⟨⟨(R u15 Z622 15),Z6082,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1656 u88 88),Z6921,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2883 u40 40),(R Z7687 u28 28),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3876⟩,⟨⟨(R u15 Z765 15),(R Z6358 u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,(R Z7094 u88 88),Z2083,Z2083⟩,Z3116,(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5144 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1197,Z6608,Z1197,Z1197⟩,⟨(R u102 Z2382 102),(R Z7400 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3291 127)⟩,⟨⟨Z486,(R (R Z5833 u103 103) u112 112),Z486,Z486⟩,⟨Z1497,(R Z6805 u88 88),Z1497,Z1497⟩,⟨(R Z2668 u36 36),(R Z7556 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3649⟩,⟨⟨Z691,Z6128,Z691,Z691⟩,⟨(R Z1788 u36 36),(R Z6955 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2956 113),Z7732,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4060 u86 86)⟩,⟨⟨Z940,(R Z6400 u88 88),Z940,Z940⟩,⟨(R u42 Z2143 42),Z7119,(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u127 Z3163 127),(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5254 u112 112),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u26 Z1298 26),Z6682,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2479 u40 40),Z7442,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3372⟩,⟨⟨(R u79 Z550 79),(R Z5984 u28 28),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z6835,Z1516,Z1516⟩,⟨(R u49 Z2719 49),Z7631,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3762⟩,⟨⟨Z717,(R Z6246 u28 28),Z717,Z717⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6998,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z3024 63),Z7767,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z980,(R Z6456 u28 28),Z980,Z980⟩,⟨Z2212,Z7161,Z2212,Z2212⟩,Z3209,(R (R Z4903 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4954,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1078,Z6522,Z1078,Z1078⟩,⟨(R u42 Z2254 42),Z7329,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z272 u38 38),(R (R Z5360 u86 86) u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1393,Z6730,Z1393,Z1393⟩,⟨(R u49 Z2546 49),(R (R Z7508 u28 28) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3524⟩,⟨⟨Z604,Z6042,Z604,Z604⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6885,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7673 u28 28),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3854⟩,⟨⟨(R u79 Z750 79),Z6312,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7079,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R Z3097 u28 28),(R (R (R Z4787 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5054 u120 120),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1176 u88 88),Z6564,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,Z7365,Z2344,Z2344⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5416 u86 86) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,(R Z6781 u28 28),Z1447,Z1447⟩,⟨(R u113 Z2622 113),(R Z7526 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩,⟨⟨(R u79 Z647 79),Z6094,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6934 u28 28),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2920 49),Z7695,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3883⟩,⟨⟨(R u79 Z790 79),(R Z6366 u88 88),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2122,Z7106,Z2122,Z2122⟩,Z3120,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5183 u112 112),Z141,Z141⟩,⟨Z1235,Z6624,Z1235,Z1235⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7409 u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3317⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z5867 u120 120),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1502,(R Z6819 u28 28),Z1502,Z1502⟩,⟨(R u100 Z2681 100),(R Z7560 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3680⟩,⟨⟨Z702,Z6140,Z702,Z702⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6959 u28 28),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u42 Z2977 42),Z7755,(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R (R (R Z4735 u8 8) u72 72) u86 86)⟩,⟨⟨Z950,Z6410,Z950,Z950⟩,⟨(R u42 Z2147 42),Z7125,(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3175,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5265 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u26 Z1311 26) u28 28),Z6690,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u49 Z2514 49),Z7452,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3380⟩,⟨⟨(R u79 Z557 79),Z5992,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1520,Z6842,Z1520,Z1520⟩,⟨(R u113 Z2738 113),(R Z7637 u28 28),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3769⟩,⟨⟨Z721,Z6260,Z721,Z721⟩,⟨(R u100 Z1868 100),Z7030,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z3049 127),Z7835,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u82 Z1000 82),(R Z6474 u28 28),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2219,Z7166,Z2219,Z2219⟩,Z3214,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4933 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1021 u88 88),(R Z6484 u28 28),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2236,Z7296,Z2236,Z2236⟩,Z3220⟩,⟨⟨(R u65 Z226 65),(R Z5316 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1364 u28 28),Z6704,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2526 113),(R Z7491 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452⟩,⟨⟨Z580,Z6012,Z580,Z580⟩,⟨(R (R Z1547 u86 86) u90 90),Z6861,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2753,(R Z7642 u28 28),Z2753,Z2753⟩,Z3799⟩,⟨⟨(R u15 Z731 15),Z6286,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7056 u28 28),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z3061 127),Z7841,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R (R Z4768 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5008 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,Z6536,Z1086,Z1086⟩,⟨(R u100 Z2277 100),Z7343,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z315 15),(R Z5371 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1429,Z6744,Z1429,Z1429⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7513 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3553⟩,⟨⟨Z612,(R Z6056 u28 28),Z612,Z612⟩,⟨(R Z1631 u28 28),Z6891,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u127 Z2850 127),(R Z7680 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3863⟩,⟨⟨(R u79 Z755 79),Z6336,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1968 102),(R Z7086 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3107,(R (R (R (R Z4795 u8 8) u72 72) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5084 u86 86) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1184,Z6584,Z1184,Z1184⟩,⟨Z2352,Z7389,Z2352,Z2352⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z452 65),Z5502,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,(R (R Z6794 u28 28) u88 88),Z1480,Z1480⟩,⟨(R u113 Z2635 113),(R Z7538 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨(R u79 Z659 79),Z6112,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6946 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2940 113),Z7719,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R (R Z3988 u8 8) u72 72) u86 86)⟩,⟨⟨(R u82 Z906 82),(R Z6386 u88 88),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2135,(R Z7112 u28 28),Z2135,Z2135⟩,(R u63 Z3128 63),(R (R (R Z4835 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5196 u86 86),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6664,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7430 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3325⟩,⟨⟨(R u15 Z518 15),Z5958,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1507 26),(R Z6825 u28 28),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u100 Z2689 100),(R Z7573 u28 28),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3722⟩,⟨⟨Z709,Z6160,Z709,Z709⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6979 u28 28),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z3002,Z7760,Z3002,Z3002⟩,(R (R (R Z4743 u8 8) u72 72) u103 103)⟩,⟨⟨(R Z965 u81 81),Z6438,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u42 Z2152 42),Z7133,(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3197,(R (R Z4892 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4941 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1063,Z6494,Z1063,Z1063⟩,⟨Z2242,(R Z7310 u88 88),Z2242,Z2242⟩,Z3224⟩,⟨⟨(R u65 Z237 65),(R Z5346 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1376,Z6713,Z1376,Z1376⟩,⟨(R u113 Z2531 113),(R Z7499 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨(R Z591 u28 28),Z6020,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6875,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2775,(R Z7649 u28 28),Z2775,Z2775⟩,Z3813⟩,⟨⟨(R u79 Z743 79),(R Z6294 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1955 102),Z7065,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3071,Z7848,Z3071,Z3071⟩,(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5034 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,Z6548,Z1096,Z1096⟩,⟨Z2300,Z7350,Z2300,Z2300⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5405 u86 86) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1439,(R Z6767 u28 28),Z1439,Z1439⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7518 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3572⟩,⟨⟨Z616,Z6066,Z616,Z616⟩,⟨(R Z1653 u88 88),Z6900,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2874,(R Z7684 u28 28),Z2874,Z2874⟩,Z3873⟩,⟨⟨(R u15 Z761 15),(R Z6350 u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1998 u40 40),(R Z7091 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3111,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5127,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1191,Z6594,Z1191,Z1191⟩,⟨(R u42 Z2361 42),Z7396,(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u42 Z472 42),(R (R Z5747 u112 112) u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1494,(R Z6801 u88 88),Z1494,Z1494⟩,⟨Z2652,(R Z7553 u88 88),Z2652,Z2652⟩,Z3639⟩,⟨⟨Z688,(R Z6124 u28 28),Z688,Z688⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6950 u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2952 113),Z7729,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z6394 u88 88),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u42 Z2140 42),(R Z7116 u28 28),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u127 Z3153 127),(R (R (R Z4846 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5211,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1287 u81 81),Z6674,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2476 u40 40),Z7434,(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3353⟩,⟨⟨(R u79 Z543 79),Z5978,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u26 Z1512 26),Z6829,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2706 49),Z7595,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3759⟩,⟨⟨Z714,(R Z6238 u88 88),Z714,Z714⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6989,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7764,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R (R (R Z4748 u8 8) u72 72) u120 120)⟩,⟨⟨Z970,(R Z6450 u28 28),Z970,Z970⟩,⟨(R u42 Z2156 42),Z7151,(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3201,(R (R (R Z4900 u8 8) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4950 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6514,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2248,(R Z7318 u88 88),Z2248,Z2248⟩,Z3228⟩,⟨⟨(R Z268 u8 8),(R Z5351 u86 86),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1389,Z6720,Z1389,Z1389⟩,⟨(R u49 Z2542 49),(R (R Z7504 u28 28) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3505⟩,⟨⟨Z601,Z6032,Z601,Z601⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6881,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2779 u38 38),(R Z7659 u28 28),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3830⟩,⟨⟨(R u79 Z747 79),Z6306,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1959 102),(R Z7070 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R Z3094 u28 28),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5050,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,Z6558,Z1168,Z1168⟩,⟨Z2318,Z7359,Z2318,Z2318⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5413 u86 86) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1443 u90 90),Z6774,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2598 49),(R Z7522 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3579⟩,⟨⟨(R u15 Z634 15),Z6088,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),Z6930,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2884 u40 40),Z7689,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3878⟩,⟨⟨(R u15 Z768 15),(R Z6360 u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2084 42),Z7096,(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3117,(R (R (R Z4809 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5145 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,Z6610,Z1200,Z1200⟩,⟨(R u102 Z2383 102),(R Z7401 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3294 127)⟩,⟨⟨Z496,(R Z5854 u120 120),Z496,Z496⟩,⟨Z1499,Z6815,Z1499,Z1499⟩,⟨(R Z2670 u36 36),(R Z7557 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3651⟩,⟨⟨Z692,Z6130,Z692,Z692⟩,⟨(R Z1789 u36 36),(R Z6956 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2958 113),Z7733,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4300 u86 86) u112 112)⟩,⟨⟨Z941,(R Z6402 u28 28),Z941,Z941⟩,⟨(R u42 Z2144 42),Z7120,(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u127 Z3164 127),(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,(R Z5255 u120 120),Z194,Z194⟩,⟨(R u26 Z1307 26),Z6684,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2509 49),Z7443,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3373⟩,⟨⟨(R u79 Z551 79),Z5986,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1517 26),Z6836,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2727 113),Z7632,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3763⟩,⟨⟨Z718,(R Z6248 u28 28),Z718,Z718⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6999,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z3025 63),Z7768,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R (R Z4752 u8 8) u72 72) u86 86)⟩,⟨⟨Z989,(R Z6458 u28 28),Z989,Z989⟩,⟨Z2214,Z7162,Z2214,Z2214⟩,Z3210,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4960,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z6524,Z1079,Z1079⟩,⟨(R u42 Z2255 42),(R Z7332 u28 28),(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z5362 u86 86),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1425,Z6732,Z1425,Z1425⟩,⟨(R u49 Z2547 49),(R (R Z7509 u28 28) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3545⟩,⟨⟨Z605,Z6044,Z605,Z605⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6887 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,(R Z7674 u28 28),Z2806,Z2806⟩,Z3858⟩,⟨⟨(R u79 Z751 79),Z6314,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z7082 u88 88),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3099,(R (R (R Z4788 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5057 u86 86),Z88,Z88⟩,⟨(R Z1177 u88 88),Z6566,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,Z7375,Z2345,Z2345⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z446 65),(R Z5417 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,Z6782,Z1452,Z1452⟩,⟨(R u113 Z2624 113),(R Z7527 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3614⟩,⟨⟨(R u79 Z648 79),Z6096,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6935,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2921 49),Z7696,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3885⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R Z6370 u88 88),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R Z2130 u106 106),(R Z7107 u28 28),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3121,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5186,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u26 Z1236 26),Z6628,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2401,(R Z7410 u88 88),Z2401,Z2401⟩,Z3318⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5869 u112 112) u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1503,(R Z6820 u28 28),Z1503,Z1503⟩,⟨Z2682,(R Z7563 u88 88),Z2682,Z2682⟩,Z3683⟩,⟨⟨Z703,Z6148,Z703,Z703⟩,⟨(R u100 Z1846 100),(R Z6971 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u26 Z2978 26),Z7756,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z951,Z6412,Z951,Z951⟩,⟨(R u42 Z2148 42),Z7126,(R u42 Z2148 42),(R u42 Z2148 42)⟩,Z3177,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5299 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u26 (R Z1312 u18 18) 26) u28 28),Z6692,(R (R u26 (R Z1312 u18 18) 26) u28 28),(R (R u26 (R Z1312 u18 18) 26) u28 28)⟩,⟨(R u49 Z2518 49),Z7486,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3432⟩,⟨⟨Z562,Z5994,Z562,Z562⟩,⟨Z1529,Z6844,Z1529,Z1529⟩,⟨(R u113 Z2739 113),(R Z7638 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3773⟩,⟨⟨Z722,Z6272,Z722,Z722⟩,⟨Z1871,Z7034,Z1871,Z1871⟩,⟨(R u127 Z3050 127),Z7836,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4760 u8 8) u72 72) u103 103)⟩,⟨⟨Z1005,(R Z6476 u28 28),Z1005,Z1005⟩,⟨Z2224,Z7169,Z2224,Z2224⟩,Z3215,(R Z4917 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4934 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z6486 u28 28),Z1023,Z1023⟩,⟨Z2238,Z7305,Z2238,Z2238⟩,Z3221⟩,⟨⟨(R u65 Z227 65),(R (R Z5324 u86 86) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1366 u28 28),Z6708,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2527 113),(R Z7493 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩,⟨⟨(R Z588 u28 28),Z6014,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6870,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2757,(R Z7646 u28 28),Z2757,Z2757⟩,Z3800⟩,⟨⟨(R u15 Z735 15),Z6288,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z7057,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z3062 127),Z7842,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5009 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1090,Z6538,Z1090,Z1090⟩,⟨(R u100 Z2288 100),Z7345,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z318 15),(R Z5372 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1430,Z6745,Z1430,Z1430⟩,⟨(R u113 Z2572 113),(R Z7514 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3563⟩,⟨⟨Z613,Z6060,Z613,Z613⟩,⟨Z1644,Z6892,Z1644,Z1644⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7681 u28 28),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3864⟩,⟨⟨(R u79 Z757 79),Z6340,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1969 102),(R Z7087 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3108,(R (R (R (R Z4796 u8 8) u72 72) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5085 u86 86) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,Z6588,Z1186,Z1186⟩,⟨(R u42 Z2354 42),Z7393,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u63 Z3269 63)⟩,⟨⟨Z455,(R Z5659 u112 112),Z455,Z455⟩,⟨Z1481,(R Z6795 u88 88),Z1481,Z1481⟩,⟨(R u113 Z2636 113),(R Z7543 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩,⟨⟨(R u79 Z660 79),(R Z6116 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R (R Z6947 u28 28) u88 88),Z1712,Z1712⟩,⟨(R u113 Z2943 113),Z7720,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z6388 u88 88),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u42 Z2137 42),(R Z7113 u28 28),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u63 Z3140 63),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R Z5197 u86 86),Z175,Z175⟩,⟨(R (R Z1283 u81 81) u90 90),Z6668,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7431 u28 28),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3328⟩,⟨⟨(R u15 Z519 15),Z5960,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1508,(R Z6826 u28 28),Z1508,Z1508⟩,⟨(R u100 Z2693 100),(R Z7575 u28 28),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3739⟩,⟨⟨Z710,Z6164,Z710,Z710⟩,⟨(R u100 Z1852 100),(R Z6980 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z3013 u90 90),Z7761,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R Z966 u81 81),Z6440,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u42 Z2153 42),Z7135,(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3198,(R (R (R Z4895 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4944 u86 86) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1064,Z6496,Z1064,Z1064⟩,⟨(R u42 Z2243 42),(R Z7314 u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3225⟩,⟨⟨(R u65 Z239 65),(R (R Z5348 u86 86) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,Z6716,Z1381,Z1381⟩,⟨(R u113 Z2534 113),(R Z7500 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3498⟩,⟨⟨Z593,Z6022,Z593,Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6876,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2776 u38 38),(R Z7650 u28 28),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3816⟩,⟨⟨(R u79 Z744 79),(R Z6296 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1956 102),Z7066,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3085,Z7850,Z3085,Z3085⟩,(R (R (R Z4780 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5043 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z6552,Z1129,Z1129⟩,⟨Z2303,Z7351,Z2303,Z2303⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z414 1),(R Z5406 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1440,Z6768,Z1440,Z1440⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7519 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3574⟩,⟨⟨Z617,Z6068,Z617,Z617⟩,⟨(R Z1654 u88 88),Z6917,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2877,(R Z7685 u28 28),Z2877,Z2877⟩,Z3874⟩,⟨⟨(R u15 Z762 15),(R (R Z6354 u28 28) u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),(R Z7092 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3112,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5134 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,Z6596,Z1193,Z1193⟩,⟨Z2364,Z7397,Z2364,Z2364⟩,(R u63 Z3273 63)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R Z5748 u112 112),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1495,(R Z6803 u88 88),Z1495,Z1495⟩,⟨Z2658,(R Z7554 u88 88),Z2658,Z2658⟩,Z3641⟩,⟨⟨Z689,Z6125,Z689,Z689⟩,⟨Z1782,(R Z6953 u88 88),Z1782,Z1782⟩,⟨(R u113 Z2953 113),Z7730,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R (R Z4040 u8 8) u72 72) u120 120)⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z6396 u88 88),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u42 Z2141 42),(R Z7117 u28 28),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u127 Z3154 127),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5219 u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u26 Z1294 26),Z6676,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2477,Z7440,Z2477,Z2477⟩,Z3357⟩,⟨⟨(R u79 Z544 79),Z5980,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u26 Z1513 26),Z6833,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2707 49),Z7596,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3760⟩,⟨⟨Z715,(R Z6240 u88 88),Z715,Z715⟩,⟨(R u100 Z1858 100),Z6990,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7765,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z976,(R Z6452 u28 28),Z976,Z976⟩,⟨Z2189,Z7158,Z2189,Z2189⟩,Z3203,(R (R (R Z4901 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4951 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6516,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2249,(R Z7319 u88 88),Z2249,Z2249⟩,Z3229⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5352 u86 86),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1390,Z6727,Z1390,Z1390⟩,⟨(R u49 Z2543 49),(R (R Z7506 u28 28) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3506⟩,⟨⟨Z602,Z6038,Z602,Z602⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6882,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2787 102),(R Z7662 u28 28),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3831⟩,⟨⟨(R u79 Z748 79),Z6308,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7071,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R Z3095 u28 28),(R (R (R Z4784 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5051 u112 112) u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1171,Z6560,Z1171,Z1171⟩,⟨Z2326,Z7360,Z2326,Z2326⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5414 u86 86) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1444 u90 90),Z6777,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2610 49),(R Z7523 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨(R u79 Z645 79),Z6090,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6931,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2912,Z7693,Z2912,Z2912⟩,Z3880⟩,⟨⟨(R u79 Z785 79),(R Z6362 u88 88),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u42 Z2089 42),Z7104,(R u42 Z2089 42),(R u42 Z2089 42)⟩,Z3118,(R (R (R Z4810 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5147,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1203 u8 8),Z6618,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2384,(R Z7406 u88 88),Z2384,Z2384⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z506 u90 90),(R (R Z5857 u112 112) u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1500,Z6817,Z1500,Z1500⟩,⟨(R Z2671 u36 36),(R Z7558 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3661⟩,⟨⟨Z693,Z6132,Z693,Z693⟩,⟨(R u100 Z1799 100),(R Z6957 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2961,Z7746,Z2961,Z2961⟩,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z948,(R Z6404 u28 28),Z948,Z948⟩,⟨(R u42 Z2145 42),Z7123,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u127 Z3165 127),(R (R (R Z4855 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5262,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u28 28),Z6686,(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28)⟩,⟨(R u49 Z2510 49),Z7450,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3375⟩,⟨⟨(R u79 Z555 79),Z5988,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1518 26),Z6837,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2731 113),(R Z7633 u28 28),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3764⟩,⟨⟨Z719,Z6250,Z719,Z719⟩,⟨(R u104 (R u100 Z1863 100) 104),Z7000,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z3037 63),Z7788,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u82 Z998 82),(R Z6460 u28 28),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2217,Z7163,Z2217,Z2217⟩,Z3212,(R Z4905 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4964,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1080,Z6528,Z1080,Z1080⟩,⟨(R u42 Z2258 42),(R Z7338 u28 28),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u102 Z282 102),(R Z5367 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1426,(R Z6734 u88 88),Z1426,Z1426⟩,⟨(R u49 Z2549 49),(R (R Z7510 u28 28) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3546⟩,⟨⟨Z606,(R Z6046 u88 88),Z606,Z606⟩,⟨Z1606,Z6888,Z1606,Z1606⟩,⟨(R u63 Z2814 63),(R Z7677 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3859⟩,⟨⟨(R u79 Z752 79),Z6328,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z7083 u28 28) u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3100,(R (R (R (R Z4791 u8 8) u72 72) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5069 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1179 u88 88),Z6568,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,Z7385,Z2348,Z2348⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z447 65),Z5453,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,Z6791,Z1470,Z1470⟩,⟨(R u113 Z2632 113),(R Z7528 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩,⟨⟨(R u79 Z656 79),Z6100,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6936,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2927 49),Z7704,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6372 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2131 u106 106),(R Z7108 u28 28),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3122,(R (R (R Z4830 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5189 u112 112),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u26 Z1238 26),Z6654,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7423 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3319⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5870 u112 112) u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1504,(R Z6821 u28 28),Z1504,Z1504⟩,⟨(R u100 Z2683 100),(R Z7564 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3686⟩,⟨⟨Z704,Z6150,Z704,Z704⟩,⟨(R u100 Z1848 100),(R Z6972 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u42 (R u26 Z2981 26) 42),Z7757,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z952,Z6428,Z952,Z952⟩,⟨(R u42 Z2149 42),Z7127,(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3194,(R (R (R (R Z4879 u8 8) u72 72) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5308 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u28 28),Z6696,(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R u26 (R Z1314 u18 18) 26) u28 28)⟩,⟨(R u49 Z2521 49),Z7487,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3434⟩,⟨⟨Z565,Z5998,Z565,Z565⟩,⟨Z1530,Z6845,Z1530,Z1530⟩,⟨(R u113 Z2743 113),(R Z7639 u28 28),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3793⟩,⟨⟨Z723,Z6276,Z723,Z723⟩,⟨(R Z1896 u38 38),Z7035,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3051 127),Z7837,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4764 u8 8) u72 72) u112 112)⟩,⟨⟨(R u82 Z1010 82),(R Z6478 u28 28),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2225,Z7170,Z2225,Z2225⟩,Z3216,(R Z4921 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24248 ok24248)
