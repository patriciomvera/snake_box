import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s41286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980549853) (lf 1099000918718709842) (lf 57349)) (node (lf 221199) (lf 102265520603180) (lf 221199) (lf 221199)) (node (lf 68723839311925) (lf 1080976068271767592) (lf 68723839311925) (lf 68723839311925)) (node (lf 778331) (lf 81370236092436) (lf 778331) (lf 778331))) (node (node (lf 110510650499207) (lf 3195157) (lf 9002776801278559600660) (lf 110510650499207)) (node (lf 1035927981061849222) (lf 138553498820732) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489772093634) (lf 1008923975952810030) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 120952655151140) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715081) (lf 3293509) (lf 945859281344233508) (lf 10805715081)) (node (lf 8929043885775664726162) (lf 819738699360550936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434513) (lf 113263120072768) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084153425) (lf 860290894866645042) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 31337759285257) (lf 3408249) (lf 891810588123512882) (lf 31337759285257)) (node (lf 31339772813337) (lf 963880281889751068) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843401) (lf 1080987070233444438) (lf 1843401) (lf 1843401)) (node (lf 16712130743) (lf 909834883244310596) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597575) (lf 2105595) (lf 801715503818375176) (lf 1597575)) (node (lf 1237135) (lf 123158390014004) (lf 1237135) (lf 1237135)) (node (lf 138551150149788) (lf 819754091852234796) (lf 138551150149788) (lf 138551150149788)) (node (lf 942187) (lf 882786897200971796) (lf 942187) (lf 942187))) (node (node (lf 1171595) (lf 3490079) (lf 7231970434992514236436) (lf 1171595)) (node (lf 58827831894059) (lf 900822189719633936) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 1080973873812209716) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 882810541465698342) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013756563) (lf 3244369) (lf 1044956066809085988) (lf 12013756563)) (node (lf 64325524332597) (lf 8043699234030272217112) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430134419) (lf 138553498501184) (lf 14430134419) (lf 14430134419)) (node (lf 8255332403) (lf 1099000916571226162) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268876937) (lf 3408255) (lf 8560172056890246201400) (lf 10268876937)) (node (lf 66524816023577) (lf 100059182366760) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 107764958093380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710125199416) (lf 1098986069003329604) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 13221568645) (lf 8658067577) (lf 7231952413996934955016) (lf 13221568645)) (node (lf 10805780625) (lf 15033720896) (lf 10805780625) (lf 10805780625)) (node (lf 614467) (lf 1116994970222805036) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1044916484390510612) (lf 1990819) (lf 1990819))) (node (node (lf 85771571773572) (lf 3457325) (lf 9003001981259928535060) (lf 85771571773572)) (node (lf 1433647) (lf 702645107438092312) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 123157516648502) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980517099) (lf 1044940128051331110) (lf 16980517099) (lf 16980517099))) (node (node (lf 99516339626131) (lf 3490139) (lf 8560136018197622521894) (lf 99516339626131)) (node (lf 134702859493557) (lf 837755296490520604) (lf 134702859493557) (lf 134702859493557)) (node (lf 2007237) (lf 123159933681754) (lf 2007237) (lf 2007237)) (node (lf 66528306044981) (lf 990893079467360312) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12550627475) (lf 109964250251288) (lf 8560172059089269456956) (lf 12550627475)) (node (lf 67624059232299) (lf 98960341893160) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810525) (lf 1004396184519131144) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 111057050402890) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 8560280116893024223240) (lf 11208351879)) (node (lf 1368103) (lf 138551888470140) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1135019264605519916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 107764957872164) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745239183) (lf 3391803) (lf 891810587452260388) (lf 11745239183)) (node (lf 1966224) (lf 810731499300421656) (lf 1966224) (lf 1966224)) (node (lf 44535523139655) (lf 918836583665762362) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 1004411579963850794) (lf 7584211023) (lf 7584211023))) (node (node (lf 5838921751) (lf 3342697) (lf 7231970447087142141994) (lf 5838921751)) (node (lf 135802102669491) (lf 900818891990007836) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650887) (lf 1008926176989364300) (lf 16577650887) (lf 16577650887)) (node (lf 136905641205941) (lf 122608163618876) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 103914386186389) (lf 123156242333724) (lf 945863679390908484) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 13422297128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 105012487913480) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 120952655151184) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548869) (lf 9445872513900345000124) (lf 1098999268176199772) (lf 548869)) (node (lf 516111) (lf 15033983020) (lf 516111) (lf 516111)) (node (lf 33538661785629) (lf 123159664312360) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827035) (lf 1004393986301149204) (lf 1827035) (lf 1827035))) (node (node (lf 7379382255801213173892) (lf 3375385) (lf 7305712375291212873748) (lf 7379382255801213173892)) (node (lf 57727112241189) (lf 684626312492679184) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489704943750) (lf 900819993112264756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 127558314950692) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3422724115) (lf 3227975) (lf 909834881834975268) (lf 3422724115)) (node (lf 33538930286643) (lf 109961363849240) (lf 33538930286643) (lf 33538930286643)) (node (lf 12396716465226540220432) (lf 131954818023488) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13577380161132323209296) (lf 1004410480989077554) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10330428900450345598984) (lf 3539321) (lf 1044932977064804402) (lf 10330428900450345598984)) (node (lf 66524816023607) (lf 1117002669220626460) (lf 66524816023607) (lf 66524816023607)) (node (lf 1646745) (lf 1117015867520909402) (lf 1646745) (lf 1646745)) (node (lf 16577781943) (lf 107758515519556) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 2105535) (lf 990866690986508296) (lf 1335443)) (node (lf 1826959) (lf 123157517459510) (lf 1826959) (lf 1826959)) (node (lf 516151) (lf 123157382332460) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 1004411578487455764) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3260709) (lf 7748479269057321205780) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 927851484065415184) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291233317385855918146) (lf 1008919578308886580) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925227) (lf 1004411579695415334) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3227987) (lf 7305676356389798494246) (lf 1220629)) (node (lf 33538661720085) (lf 8043708241229526974488) (lf 33538661720085) (lf 33538661720085)) (node (lf 8929206034056095482002) (lf 981896882375311436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 882806688410271800) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416458905) (lf 734172510832263184) (lf 945857082321141816) (lf 12416458905)) (node (lf 101717107974297) (lf 112155286667304) (lf 101717107974297) (lf 101717107974297)) (node (lf 138003542139083) (lf 120959097626716) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 108858027147334) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1105927) (lf 8658034753) (lf 9002839845076273135624) (lf 1105927)) (node (lf 319523) (lf 138549404860480) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 136347495432236) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1099000914557960212) (lf 7852597349) (lf 7852597349))) (node (node (lf 112160656146564) (lf 3162419) (lf 828753594659684388) (lf 112160656146564)) (node (lf 11745452199) (lf 7600761203478323494936) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140427) (lf 123158725574710) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175112397) (lf 1099000915765919782) (lf 16175112397) (lf 16175112397))) (node (node (lf 99516339658901) (lf 3293533) (lf 8560181054193896308774) (lf 99516339658901)) (node (lf 1098981675520925874) (lf 1134992876326158364) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832672917) (lf 131956429357168) (lf 14832672917) (lf 14832672917)) (node (lf 13724918087124272316468) (lf 1044957721445335096) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14698373275) (lf 123155503407128) (lf 8117477222917199183932) (lf 14698373275)) (node (lf 103916399648939) (lf 963869282075574312) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718491165) (lf 1004403881100640264) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615675) (lf 990902975072010314) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 846758097832935444) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 123159128072270) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664488512300269574) (lf 136354475212844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927751) (lf 108858027065380) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222791) (lf 3350935) (lf 846777889042399268) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 1116976278525018136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197556239) (lf 963880283903017018) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194347) (lf 945860936517435434) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429659287) (lf 3441009) (lf 882798990822244394) (lf 14429659287)) (node (lf 100617327796375) (lf 9297969746852769595420) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1135030265090900044) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 990896933999181884) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684894365) (lf 1134996726765027356) (lf 9003056050843736145988) (lf 12684894365)) (node (lf 35738222026805) (lf 136347495432232) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101305037) (lf 945830694914506760) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672658288700) (lf 127558314950736) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1106053) (lf 1056863) (lf 1099005860212703327) (lf 1106053)) (node (lf 1319063) (lf 963865988708352046) (lf 1319063) (lf 1319063)) (node (lf 103916399665309) (lf 136354475212840) (lf 103916399665309) (lf 103916399665309)) (node (lf 843877) (lf 860285395295158292) (lf 843877) (lf 843877))) (node (node (lf 900803498022609028) (lf 3375389) (lf 6936804515414115024916) (lf 900803498022609028)) (node (lf 31338833158153) (lf 810727101253877776) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012103) (lf 900822192135553076) (lf 15638012103) (lf 15638012103)) (node (lf 13282196226605860044840) (lf 860280998456541222) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5570256915) (lf 3162443) (lf 108857020432420) (lf 5570256915)) (node (lf 33538661834789) (lf 918844285347528728) (lf 33538661834789) (lf 33538661834789)) (node (lf 63228026216531) (lf 123158993141824) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952553) (lf 122607492530226) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268893333) (lf 3391869) (lf 7231970454783723536440) (lf 10268893333)) (node (lf 35737953542185) (lf 8043708243428550230044) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711753881) (lf 105013293342740) (lf 16711753881) (lf 16711753881)) (node (lf 66528440393785) (lf 1004418178778546244) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1409359877) (lf 2056383) (lf 6936723444023752441864) (lf 1409359877)) (node (lf 2214830097) (lf 927843788759089210) (lf 2214830097) (lf 2214830097)) (node (lf 1564847) (lf 109963377033260) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 81370236452884) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3211559) (lf 882786896194338836) (lf 13624500363)) (node (lf 837765199679471754) (lf 1117002668415320080) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291233317385788735498) (lf 9298140896832749518900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056427) (lf 91265841102886) (lf 2056427) (lf 2056427))) (node (node (lf 83417800140907063963435012) (lf 3359063) (lf 9002812839971183280166) (lf 83417800140907063963435012)) (node (lf 93091568025198314593222676) (lf 1008923974476415000) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728661) (lf 963883583377424462) (lf 1728661) (lf 1728661)) (node (lf 16846315731) (lf 909832140437930040) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959660571) (lf 123156242235408) (lf 8560235107285029503032) (lf 3959660571)) (node (lf 101717040857240) (lf 136347495268392) (lf 101717040857240) (lf 101717040857240)) (node (lf 120410684874907) (lf 666607518017028104) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712114409) (lf 990900782491205702) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4764803079) (lf 17249050849) (lf 846751502105542664) (lf 4764803079)) (node (lf 1400995) (lf 117661167542358) (lf 1400995) (lf 1400995)) (node (lf 1459208065340948484) (lf 119860189937708) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7852564517) (lf 93464864047140) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301739535) (lf 3424565) (lf 990883183660941348) (lf 5301739535)) (node (lf 16040452263) (lf 819738698689347608) (lf 16040452263) (lf 16040452263)) (node (lf 13758980293) (lf 7896125297933001785398) (lf 13758980293) (lf 13758980293)) (node (lf 138554573144292) (lf 1004403883382341674) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 99516339626117) (lf 3195235) (lf 8560280133385698639910) (lf 99516339626117)) (node (lf 1098981675520925844) (lf 85766202294300) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1761367) (lf 1135039060915486832) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 882810542942093372) (lf 16712114419) (lf 16712114419))) (node (node (lf 51129505521685) (lf 89620666974236) (lf 1044938474622943292) (lf 51129505521685)) (node (lf 138001394393259) (lf 100059853537320) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492372788972978204) (lf 882780300131205128) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980599003) (lf 1044957722653294666) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13745036271621) (lf 3293449) (lf 1044916484390027284) (lf 13745036271621)) (node (lf 88859811120685952352403462) (lf 1117010368419266646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211393167559) (lf 6862999539014284247086) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 122609103093796) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898505) (lf 3473729) (lf 101160438923300) (lf 44531361898505)) (node (lf 133602945179827) (lf 6715425574329711493144) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532717199) (lf 7896125300132025040954) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 990885382885965866) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429642887) (lf 3539313) (lf 8560118010396182773810) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 9150422815860589019164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040023) (lf 8855419053356566134862) (lf 2040023) (lf 2040023)) (node (lf 8121147479) (lf 1044957721713770556) (lf 8121147479) (lf 8121147479))) (node (node (lf 121508719730837) (lf 13423108136) (lf 1098999263142838352) (lf 121508719730837)) (node (lf 33539064504365) (lf 117661166649384) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890863261) (lf 1004423672310235144) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980599029) (lf 990907379560972370) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1597573) (lf 974959) (lf 6789068426640514777096) (lf 1597573)) (node (lf 1269911) (lf 837768497676632116) (lf 1269911) (lf 1269911)) (node (lf 103916332548252) (lf 837765192095219756) (lf 103916332548252) (lf 103916332548252)) (node (lf 876647) (lf 846758098034458644) (lf 876647) (lf 876647))) (node (node (lf 2885902347) (lf 3359007) (lf 828743700665794580) (lf 2885902347)) (node (lf 1400875) (lf 109960826814480) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 123157382430772) (lf 13490495625) (lf 13490495625)) (node (lf 136905372803301) (lf 860288695038050342) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013707411) (lf 3342667) (lf 115454224498724) (lf 12013707411)) (node (lf 64324987412517) (lf 1080973871933161496) (lf 64324987412517) (lf 64324987412517)) (node (lf 12470512451469747699730) (lf 981902372551442496) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255348851) (lf 1004423675128807474) (lf 8255348851) (lf 8255348851))) (node (node (lf 88520954912905) (lf 3506557) (lf 7748479288848530505784) (lf 88520954912905)) (node (lf 66524279119913) (lf 1117015863360159772) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398278171) (lf 105014501302310) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445950943288) (lf 1044942878508122180) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4630683653) (lf 1958111) (lf 6936741458422261956616) (lf 4630683653)) (node (lf 4362346513) (lf 1135009371618508858) (lf 4362346513) (lf 4362346513)) (node (lf 11806492703664705601568) (lf 102258876825644) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 990896931314827284) (lf 1990891) (lf 1990891))) (node (node (lf 10537279621) (lf 3244331) (lf 990873288056635412) (lf 10537279621)) (node (lf 8633913991695749628042) (lf 1008919575892967440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 837769590544482358) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1004418176765280294) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182836931262867980292) (lf 3539287) (lf 8117396146029278461990) (lf 10182836931262867980292)) (node (lf 103915996995733) (lf 1117015863091724312) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443400341) (lf 123159665246294) (lf 16443400341) (lf 16443400341)) (node (lf 2007157) (lf 122607895183416) (lf 2007157) (lf 2007157))) (node (node (lf 10537361555) (lf 878300893584719896) (lf 7453367414664683094076) (lf 10537361555)) (node (lf 136351858475160) (lf 109962840096808) (lf 136351858475160) (lf 136351858475160)) (node (lf 8191345281055680184474) (lf 122604673597448) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 1044943972181205062) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9597689991) (lf 1157563659344281824) (lf 882780299124572168) (lf 9597689991)) (node (lf 88255274414894044227608610) (lf 131954818023459) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13758963909) (lf 138551887888428) (lf 13758963909) (lf 13758963909)) (node (lf 15638241477) (lf 105015708942372) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301723143) (lf 3522871) (lf 1044928579017981988) (lf 5301723143)) (node (lf 1966254) (lf 981868287690604568) (lf 1966254) (lf 1966254)) (node (lf 14832738501) (lf 1080987068085960758) (lf 14832738501) (lf 14832738501)) (node (lf 138554573095116) (lf 882798991828877354) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 6641530511650192507012) (lf 3178857) (lf 7231952432688632627242) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 1134992876326191132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 1008919579919499340) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028069) (lf 1004411581171810364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478164998020239958042) (lf 89620667170844) (lf 9003002003250161090620) (lf 10478164998020239958042)) (node (lf 138001260109979) (lf 102258876825640) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977997) (lf 1004411577682149384) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846250203) (lf 115461539381328) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9740061023700435124228) (lf 3440913) (lf 8560036929110215540756) (lf 9740061023700435124228)) (node (lf 127005875298439) (lf 131956429054064) (lf 127005875298439) (lf 127005875298439)) (node (lf 118210990497927) (lf 1135002771931004974) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 115461539381284) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023081257508872) (lf 3178821) (lf 882808885621522468) (lf 1225023081257508872)) (node (lf 102816619585683) (lf 7527082313574408159256) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071978770998018190) (lf 8043744288718243676218) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 1098971775352168490) (lf 16040714415) (lf 16040714415))) (node (node (lf 13745439023113) (lf 3309941) (lf 8560136024794692288562) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 1116978477548437532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255833) (lf 1135030265225117774) (lf 15101255833) (lf 15101255833)) (node (lf 7986667575) (lf 891820491177246788) (lf 7986667575) (lf 7986667575))) (node (node (lf 270359) (lf 136350381572136) (lf 270359) (lf 270359)) (node (lf 68723570860077) (lf 136352864600104) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353181) (lf 1098983321566609416) (lf 16980353181) (lf 16980353181)) (node (lf 17249050869) (lf 1044950569250971730) (lf 17249050869) (lf 17249050869)))))) (node (node (node (node (node (lf 90117) (lf 16980549821) (lf 1044956072647655516) (lf 90117)) (node (lf 778267) (lf 10939269164) (lf 778267) (lf 778267)) (node (lf 35738221912093) (lf 1117004865827602472) (lf 35738221912093) (lf 35738221912093)) (node (lf 778327) (lf 122605478903828) (lf 778327) (lf 778327))) (node (node (lf 84122371432581) (lf 3277077) (lf 6789203541226405904404) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 138553499082876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 1135030263077634094) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 122610311200804) (lf 1908841) (lf 1908841))) (node (node (lf 1187977) (lf 3342661) (lf 990895278289027108) (lf 1187977)) (node (lf 8929061900174174208146) (lf 900819991233216536) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843418129) (lf 117661166649408) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657395039200723048) (lf 1004406082942500914) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 31338296188937) (lf 3424633) (lf 9002902918560800620594) (lf 31338296188937)) (node (lf 66524279136309) (lf 981894680399265820) (lf 66524279136309) (lf 66524279136309)) (node (lf 2040033) (lf 1117015867252473942) (lf 2040033) (lf 2040033)) (node (lf 16577880279) (lf 1004413780731969604) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1204363) (lf 2105591) (lf 828737101985251336) (lf 1204363)) (node (lf 1564823) (lf 1135014320561684532) (lf 1564823) (lf 1564823)) (node (lf 1564735) (lf 837768490630152236) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 1004410478975811604) (lf 942147) (lf 942147))) (node (node (lf 1269899) (lf 3522847) (lf 7305757411287486660628) (lf 1269899)) (node (lf 58827026554891) (lf 109960826978320) (lf 58827026554891) (lf 58827026554891)) (node (lf 50033081294923) (lf 1117002670831239220) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020816129425608) (lf 882796792805621798) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161240211) (lf 3342673) (lf 1099005860212703268) (lf 14161240211)) (node (lf 31339638464533) (lf 1008918476918194200) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309248211) (lf 1135043453861691456) (lf 16309248211) (lf 16309248211)) (node (lf 7718199347) (lf 860290895269298232) (lf 7718199347) (lf 7718199347))) (node (node (lf 12416393365) (lf 3441023) (lf 891813886658396216) (lf 12416393365)) (node (lf 66524279021593) (lf 102258474057768) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357895706) (lf 122608834625599) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130805) (lf 1099000917779185732) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1220741) (lf 8658067569) (lf 828737103596027912) (lf 1220741)) (node (lf 15100813457) (lf 15033983040) (lf 15100813457) (lf 15100813457)) (node (lf 680003) (lf 1135009369000722476) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 1044957719029415956) (lf 1597603) (lf 1597603))) (node (node (lf 918820095555354756) (lf 3359023) (lf 9003056024455457079316) (lf 918820095555354756)) (node (lf 25841409253391) (lf 6641530511643681980440) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634058124478159274122) (lf 1116992771199598646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175161549) (lf 1044957720237375526) (lf 16175161549) (lf 16175161549))) (node (node (lf 10537312403) (lf 3539291) (lf 7453367402570055188518) (lf 10537312403)) (node (lf 134702591025301) (lf 85766202261532) (lf 134702591025301) (lf 134702591025301)) (node (lf 1613973) (lf 1080983770759037018) (lf 1613973) (lf 1613973)) (node (lf 13724936103172250681444) (lf 1004423675531460664) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14698111123) (lf 963859940656201752) (lf 891816085681651772) (lf 14698111123)) (node (lf 32439015923739) (lf 109963242799144) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605901) (lf 860285394489851912) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615731) (lf 122609103142986) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 747678904554389524) (lf 13355835527)) (node (lf 30239724216359) (lf 123158993854540) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 123159127375916) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 107758515421220) (lf 7986815079) (lf 7986815079))) (node (node (lf 13892722831) (lf 3473723) (lf 97861903990820) (lf 13892722831)) (node (lf 1466419) (lf 83567179038744) (lf 1466419) (lf 1466419)) (node (lf 61028331806795) (lf 123157785083962) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584210991) (lf 1004413778987139114) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893331) (lf 3285391) (lf 8117414162626811232298) (lf 10268893331)) (node (lf 101717107859607) (lf 7896017197248293535772) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 9150566957436944203852) (lf 14430036119) (lf 14430036119)) (node (lf 16712114357) (lf 945860937725395004) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684861595) (lf 123158389817372) (lf 990899676335702084) (lf 12684861595)) (node (lf 9224227824150619963546) (lf 112155286831144) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 74773166686216) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 122610311200848) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 90119) (lf 1056891) (lf 1098999263142862940) (lf 90119)) (node (lf 778255) (lf 138549404860460) (lf 778255) (lf 778255)) (node (lf 68723570810925) (lf 1135024762163740712) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827031) (lf 860280997248581652) (lf 1827031) (lf 1827031))) (node (node (lf 900799099506311300) (lf 3408153) (lf 801722102901522452) (lf 900799099506311300)) (node (lf 31338833174537) (lf 900803498021683216) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512069) (lf 9150404814656219037748) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487820840) (lf 134153237332004) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5570207763) (lf 3260743) (lf 107757508788260) (lf 5570207763)) (node (lf 31339638579237) (lf 918817891968090136) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513271052884099088) (lf 136352864600128) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1657395039200673872) (lf 1004411580500721714) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 1098976173398556722) (lf 10330428900450345582600)) (node (lf 31339772715033) (lf 1135017067730141212) (lf 31339772715033) (lf 31339772715033)) (node (lf 2039961) (lf 1135030266030424154) (lf 2039961) (lf 2039961)) (node (lf 16577650871) (lf 122608700489796) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597587) (lf 2056439) (lf 1044909887320260616) (lf 1597587)) (node (lf 8191210140627507527822) (lf 123158390030390) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516143) (lf 1135006070465789996) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 909832138022010900) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3309861) (lf 8117414150532183326740) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 981894679593959440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 9298086853637220974644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960523) (lf 909832139229970470) (lf 7449960523) (lf 7449960523))) (node (node (lf 29138736029715) (lf 3277139) (lf 7453250308979743342630) (lf 29138736029715)) (node (lf 64325524299813) (lf 1008919576429838360) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810643) (lf 123158994157644) (lf 1810643) (lf 1810643)) (node (lf 16443662515) (lf 1004410481391730744) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393353) (lf 878287698908119056) (lf 990893079265935416) (lf 12416393353)) (node (lf 136901614297269) (lf 113254932512808) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733373595) (lf 127558314950719) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130745) (lf 122608834707526) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1006706695) (lf 8657969217) (lf 7231970428395444469768) (lf 1006706695)) (node (lf 352291) (lf 138546787147840) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 138546787123244) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 105014500835364) (lf 7047258181) (lf 7047258181))) (node (node (lf 112160656195716) (lf 3195187) (lf 846767993437601828) (lf 112160656195716)) (node (lf 11745452175) (lf 1008892088638734360) (lf 11745452175) (lf 11745452175)) (node (lf 51132458688581) (lf 1080973873946427446) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980517069) (lf 860285396771553322) (lf 16980517069) (lf 16980517069))) (node (node (lf 10537345173) (lf 3318163) (lf 8560199068592405823526) (lf 10537345173)) (node (lf 9002857885867424759956) (lf 810733698323677212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482261) (lf 136354475868280) (lf 16443482261) (lf 16443482261)) (node (lf 13724936101522781798452) (lf 1098983324787834936) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 8043618171440365453450) (lf 123158389784600) (lf 8560199080687033729084) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 123157382332456) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846287716428) (lf 860290892048072712) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 8255135803) (lf 1004423676739420234) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 7305658333200028598407) (lf 3178761) (lf 882786895388770324) (lf 7305658333200028598407)) (node (lf 88859811120685952419553314) (lf 123159128334414) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027736546106338197510) (lf 138553498501164) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798663) (lf 122608834625572) (lf 7986798663) (lf 7986798663))) (node (node (lf 13892706439) (lf 3375425) (lf 882806686598234148) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 1134990677302935576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465358) (lf 123158725607482) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 945849386612178986) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 3457393) (lf 990885382684540970) (lf 12282159251)) (node (lf 135801968418983) (lf 837755296893321244) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 8043744299713359953998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 990895278490615868) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832378013) (lf 1135014318951071772) (lf 990900775847329862) (lf 14832378013)) (node (lf 35738222026797) (lf 138546787123240) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980386013) (lf 1004418174752014344) (lf 16980386013) (lf 16980386013)) (node (lf 14020102025499227422780) (lf 134153237332048) (lf 14020102025499227422780) (lf 14020102025499227422780))))) (node (node (node (node (lf 1138821) (lf 1007735) (lf 1099005867393450088) (lf 1138821)) (node (lf 1319055) (lf 123156980588590) (lf 1319055) (lf 1319055)) (node (lf 139100906021045) (lf 138553498501160) (lf 139100906021045) (lf 139100906021045)) (node (lf 876645) (lf 1004400583371014164) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3391773) (lf 7231952420594004721684) (lf 1138699)) (node (lf 57728185999397) (lf 109960826781712) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512009) (lf 1008908583192444980) (lf 13490512009) (lf 13490512009)) (node (lf 13282196226605860028456) (lf 1004396186532397094) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5570453523) (lf 3195211) (lf 1098987168514752548) (lf 5570453523)) (node (lf 33538661834773) (lf 963880281621315608) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033618214931) (lf 1117004865827602496) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974505) (lf 945860937054306354) (lf 1974505) (lf 1974505))) (node (node (lf 101715094462601) (lf 3416479) (lf 7305757431078695960632) (lf 101715094462601)) (node (lf 35737953542169) (lf 8043744272225569259548) (lf 35737953542169) (lf 35737953542169)) (node (lf 1117015867253129368) (lf 14965792804) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926621122665) (lf 990899682979577924) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 2483101701) (lf 2023663) (lf 747672310303211528) (lf 2483101701)) (node (lf 4362346525) (lf 981886984287633466) (lf 4362346525) (lf 4362346525)) (node (lf 11806208975238779568160) (lf 981884780365135916) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 122605479264276) (lf 1990887) (lf 1990887))) (node (node (lf 10537279627) (lf 3309863) (lf 9002893894868871446548) (lf 10537279627)) (node (lf 1053944579064422562) (lf 1135017066924834832) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410416455883) (lf 1080987067951743028) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925323) (lf 122606687223846) (lf 1925323) (lf 1925323))) (node (node (lf 10182728842672787832836) (lf 3408215) (lf 6936804525309719674918) (lf 10182728842672787832836)) (node (lf 103916265447603) (lf 1008926173499703320) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443482323) (lf 981897981886939214) (lf 16443482323) (lf 16443482323)) (node (lf 16846315699) (lf 1004413779926663224) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107144219) (lf 123158389719056) (lf 8560280143281303289912) (lf 6107144219)) (node (lf 136351858475188) (lf 138546786959400) (lf 136351858475188) (lf 136351858475188)) (node (lf 138003407855771) (lf 1004384089891045384) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905641238713) (lf 990900776048754758) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2617368583) (lf 17249018097) (lf 8117414143935113560072) (lf 2617368583)) (node (lf 1466531) (lf 119860190797914) (lf 1466531) (lf 1466531)) (node (lf 11953940561512599404548) (lf 15034023980) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 122606955348004) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154239499) (lf 3359031) (lf 1044926379994693668) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 83567179005976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738507) (lf 8043699250522946633782) (lf 14832738507) (lf 14832738507)) (node (lf 131957100675276) (lf 860290894329774122) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 10537312389) (lf 3228003) (lf 9003056034351061729318) (lf 10537312389)) (node (lf 1499191) (lf 109961632120860) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1135043458961997944) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641320629) (lf 882808887433527356) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 51131384569877) (lf 89620667007004) (lf 1098981670956695612) (lf 51131384569877)) (node (lf 138001394393243) (lf 109963377033256) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492372788972978204) (lf 1004410478170505224) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980598971) (lf 1098989372571549770) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 22541666230281) (lf 3326217) (lf 1098959680723779604) (lf 22541666230281)) (node (lf 100617059360903) (lf 1135024766928781398) (lf 100617059360903) (lf 100617059360903)) (node (lf 127007486189767) (lf 819750793988456494) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 12818448420) (lf 15638257863) (lf 15638257863))) (node (node (lf 1224996691971784712) (lf 3506497) (lf 990893079265738788) (lf 1224996691971784712)) (node (lf 102816485367955) (lf 6862999526919656341528) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071978770998051014) (lf 1008918479199895610) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 1004423674591936554) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429905047) (lf 3178869) (lf 9002839868166017318962) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 9297996768450533867548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761433) (lf 9298140911126400680014) (lf 1761433) (lf 1761433)) (node (lf 8121147447) (lf 1098983325056270396) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832607389) (lf 117658683621416) (lf 14832607389) (lf 14832607389)) (node (lf 33539064504349) (lf 119860189937704) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218653) (lf 1044940126038065160) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245757) (lf 990907373118521426) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1138823) (lf 974943) (lf 6936642379230459625480) (lf 1138823)) (node (lf 1269903) (lf 107214463828020) (lf 1269903) (lf 1269903)) (node (lf 138551150198964) (lf 95661806960684) (lf 138551150198964) (lf 138551150198964)) (node (lf 942183) (lf 860290892853379092) (lf 942183) (lf 942183))) (node (node (lf 5033385995) (lf 3408159) (lf 8117396136133673811988) (lf 5033385995)) (node (lf 32438747504683) (lf 123154966347792) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595131529) (lf 1116991671687970868) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 1004403883113906214) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161191059) (lf 3359055) (lf 120952453726244) (lf 14161191059)) (node (lf 64324987412501) (lf 1117002668952191000) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512453668770955282) (lf 123159664312384) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679251) (lf 1044940128856637490) (lf 7852679251) (lf 7852679251))) (node (node (lf 101715631349909) (lf 3539325) (lf 8560136028093227171896) (lf 101715631349909)) (node (lf 66524279119897) (lf 1135030261869674524) (lf 66524279119897) (lf 66524279119897)) (node (lf 67626206978123) (lf 122607895044152) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515448) (lf 1044942872669577284) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4630814725) (lf 1958079) (lf 765686708812726280) (lf 4630814725)) (node (lf 10805813401) (lf 13423370304) (lf 10805813401) (lf 10805813401)) (node (lf 11806492703664705568800) (lf 109963645501484) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 990873288258060308) (lf 1925315) (lf 1925315))) (node (node (lf 13758505093) (lf 3326251) (lf 1044916484390387732) (lf 13758505093)) (node (lf 33538124898341) (lf 1008923973939544080) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058124478226456770) (lf 9150422830154240180278) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250187) (lf 990896932522786854) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182836931263069331460) (lf 3359067) (lf 8560118003799113007142) (lf 10182836931263069331460)) (node (lf 134702859460787) (lf 1135030261601239064) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810629) (lf 1080981571735781462) (lf 1810629) (lf 1810629)) (node (lf 68727597867123) (lf 945860937456959544) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537361547) (lf 819744752580083736) (lf 882808886426894396) (lf 10537361547)) (node (lf 136351858458776) (lf 123156979630120) (lf 136351858458776) (lf 136351858458776)) (node (lf 9224371956933029675162) (lf 860278797419986952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018041) (lf 1044957722384859206) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 10134560903) (lf 3162371) (lf 8117477194329896861704) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 131954818441328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 963882476215304236) (lf 15369576645) (lf 15369576645)) (node (lf 2007269) (lf 122607894986788) (lf 2007269) (lf 2007269))) (node (node (lf 5301985295) (lf 3211577) (lf 828760191729549348) (lf 5301985295)) (node (lf 16107552912) (lf 123155503185944) (lf 16107552912) (lf 16107552912)) (node (lf 1679557) (lf 1117015865104990262) (lf 1679557) (lf 1679557)) (node (lf 1957999) (lf 1004410480452206634) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3211625) (lf 7453313361573549899818) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 6715425576528734748700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248573974) (lf 8043744298613848326220) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 909830485197799484) (lf 16980582645) (lf 16980582645))) (node (node (lf 10478164998020038606868) (lf 109964250284060) (lf 891820483728162884) (lf 10478164998020038606868)) (node (lf 138001260044443) (lf 109963645501480) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218715) (lf 909832137216704520) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 115455096930384) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740061028098481635332) (lf 3490065) (lf 9002758786880050085908) (lf 9740061028098481635332)) (node (lf 819750800901554310) (lf 131956429316208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127007083520135) (lf 123158725509166) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 115455096930340) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956873) (lf 3195205) (lf 891816085010481188) (lf 9731956873)) (node (lf 133603213631667) (lf 8043591147639215128600) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 1008923976758116410) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1099000916034355242) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 31337759301653) (lf 3342709) (lf 9002857882564526833714) (lf 31337759301653)) (node (lf 1515577) (lf 1134992876326354972) (lf 1515577) (lf 1515577)) (node (lf 16711868617) (lf 1008926177660452950) (lf 16711868617) (lf 16711868617)) (node (lf 16712130803) (lf 891820484734795844) (lf 16712130803) (lf 16712130803))) (node (node (lf 270351) (lf 138549404860456) (lf 270351) (lf 270351)) (node (lf 68723570860061) (lf 138551887888424) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053652125) (lf 1098953083654496264) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224719037) (lf 1044957723190165586) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 155653) (lf 139104664395965) (lf 1044956066809110620) (lf 155653)) (node (lf 188431) (lf 119857706909740) (lf 188431) (lf 188431)) (node (lf 68723839311917) (lf 1135019264605519912) (lf 68723839311917) (lf 68723839311917)) (node (lf 778319) (lf 860278798225293332) (lf 778319) (lf 778319))) (node (node (lf 110511187435657) (lf 3293461) (lf 6936777493816350752788) (lf 110511187435657)) (node (lf 31338833174565) (lf 1135043458626453624) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 6863008549512073887796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 127556167467044) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1319057) (lf 3162439) (lf 1044938474622779428) (lf 1319057)) (node (lf 8929061901273685835922) (lf 1008906382290108440) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1513271052884099148) (lf 119860189937728) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1657386792662138960) (lf 882810542271004722) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 9002920932959310135346) (lf 10330428900450345598996)) (node (lf 35737953558569) (lf 123158725361692) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843353) (lf 1135030265761988694) (lf 1843353) (lf 1843353)) (node (lf 16577880247) (lf 107757508788287) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335435) (lf 2105583) (lf 846751500763168776) (lf 1335435)) (node (lf 1826967) (lf 963870386754863158) (lf 1826967) (lf 1826967)) (node (lf 532543) (lf 98960341893164) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 891817739512496148) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1400971) (lf 3178789) (lf 7453331363877431509012) (lf 1400971)) (node (lf 90068884532267570048622626) (lf 123154966511632) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 58829979639883) (lf 1135017069340753972) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465800) (lf 1004410480183771174) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14161436819) (lf 3162451) (lf 6789167522324991524902) (lf 14161436819)) (node (lf 64325255864357) (lf 9150503878454858579992) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698569875) (lf 927853686846767180) (lf 14698569875) (lf 14698569875)) (node (lf 16577896691) (lf 1004406083345154104) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715631349897) (lf 3506559) (lf 8560181064089500958776) (lf 101715631349897)) (node (lf 94300641405253634983526424) (lf 4295327784) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825607806998102042) (lf 14965932095) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905775554745) (lf 909835982755938374) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1613957) (lf 8658067521) (lf 8117396129536604045320) (lf 1613957)) (node (lf 1008894837687255184) (lf 131952334995520) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1614019) (lf 13422297132) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1098983322371915796) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112159850840196) (lf 3408175) (lf 765703198936973348) (lf 112159850840196)) (node (lf 11142328850567594852366) (lf 702645109048705048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 1135007169977516086) (lf 1679437) (lf 1679437)) (node (lf 16980467917) (lf 1098983323579875366) (lf 16980467917) (lf 16980467917))) (node (node (lf 12147925139) (lf 3244381) (lf 882796791798988838) (lf 12147925139)) (node (lf 134702859460757) (lf 109961632088092) (lf 134702859460757) (lf 134702859460757)) (node (lf 2007189) (lf 1117012567778066522) (lf 2007189) (lf 2007189)) (node (lf 112434676557187077582389300) (lf 1044936275599548472) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12550627467) (lf 963877532842246168) (lf 8560181066288524214332) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 918833285130780712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 1004400582565707784) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615723) (lf 945866978798223434) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 801722100888141844) (lf 11208417415)) (node (lf 30239724199943) (lf 123158994116684) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834057990151) (lf 123159664312364) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 122608700391460) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3506491) (lf 1044932977064558628) (lf 11745222795)) (node (lf 32439284441139) (lf 109961363685400) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523106831) (lf 1116994970222854202) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449960527) (lf 93464864358442) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268893319) (lf 3375473) (lf 8560136020396645777450) (lf 10268893319)) (node (lf 135802102669479) (lf 8043591149838238384156) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650839) (lf 1080987069562355788) (lf 16577650839) (lf 16577650839)) (node (lf 16980549861) (lf 945859282216828988) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832345243) (lf 1080953531236483100) (lf 1044942872669454404) (lf 14832345243)) (node (lf 9224227823600260169882) (lf 117653516058664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766861) (lf 122604673957896) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020102025499227619420) (lf 127556167467088) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 155655) (lf 1056887) (lf 1099000919389798492) (lf 155655)) (node (lf 86441664369572614215221262) (lf 138551552344108) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570810909) (lf 123159932780584) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 765693306889125908) (lf 1827023) (lf 1827023))) (node (node (lf 900803497552822404) (lf 3424537) (lf 8560090972305744085012) (lf 900803497552822404)) (node (lf 57728185999399) (lf 1008889889078575120) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 9297978767246163886132) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040680) (lf 134148203995172) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3422740499) (lf 3293511) (lf 1044942872669356068) (lf 3422740499)) (node (lf 31339638579221) (lf 123155503382552) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513271052884082704) (lf 138551887888448) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16175194345) (lf 1004413779524010034) (lf 16175194345) (lf 16175194345))) (node (node (lf 84122774184073) (lf 3219847) (lf 9003001997752602951730) (lf 84122774184073)) (node (lf 66524279136297) (lf 8043699236229295472668) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711950537) (lf 1117024664016584816) (lf 16711950537) (lf 16711950537)) (node (lf 9150697582724241866934) (lf 945863686705791044) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 7158066364012550996100) (lf 2056431) (lf 1098953083654012936) (lf 7158066364012550996100)) (node (lf 1318945) (lf 1135014320695902262) (lf 1318945) (lf 1318945)) (node (lf 1564859) (lf 837769590141796396) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 909808494965243924) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3326245) (lf 8560136008302017871892) (lf 11476885643)) (node (lf 102816082649227) (lf 123158725263376) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291179273090748661770) (lf 1008923976355463220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 1004413778718703654) (lf 7181262891) (lf 7181262891))) (node (node (lf 29139004497941) (lf 3293523) (lf 8560054953404329705510) (lf 29139004497941)) (node (lf 64325524299797) (lf 9298086838244058185752) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728709) (lf 1080976074177642572) (lf 1728709) (lf 1728709)) (node (lf 16577880275) (lf 891817741928415288) (lf 16577880275) (lf 16577880275))) (node (node (lf 6789122479188201341064) (lf 89619861864464) (lf 1044936275599687736) (lf 6789122479188201341064)) (node (lf 136901614297241) (lf 117653515894824) (lf 136901614297241) (lf 136901614297241)) (node (lf 138003542139035) (lf 127556167467103) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249018101) (lf 945864786217418822) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1543577607) (lf 17249050873) (lf 7305757404690416893960) (lf 1543577607)) (node (lf 417827) (lf 112163609403468) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 112163608428588) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 122606686879780) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3227955) (lf 882796790993436708) (lf 1171471)) (node (lf 16040452267) (lf 83565836828696) (lf 16040452267) (lf 16040452267)) (node (lf 51132727140421) (lf 1117002670965456950) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980418765) (lf 1004400584847409194) (lf 16980418765) (lf 16980418765))) (node (node (lf 10268876933) (lf 3514795) (lf 1044926379995037734) (lf 10268876933)) (node (lf 1098979476296319124) (lf 819740897712635932) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16443285653) (lf 138553499123836) (lf 16443285653) (lf 16443285653)) (node (lf 13724936103172250566708) (lf 1098979471933562936) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1286173) (lf 1116999920173121560) (lf 945859281344397372) (lf 1286173)) (node (lf 138001394393267) (lf 1135006070465789992) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567303803656044572) (lf 1004406080123928584) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 16980599027) (lf 1044946177043005514) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1122313) (lf 3211529) (lf 891794094777729044) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 123159664943190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 1135043453861691436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 111063492804644) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892968591) (lf 3408193) (lf 891813885987192868) (lf 13892968591)) (node (lf 102816619602099) (lf 783709902341521432) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 1080973874214862906) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 1004418177033715754) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429642899) (lf 3482023) (lf 6936804531906789441586) (lf 14429642899)) (node (lf 135801968418967) (lf 900822190524940316) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843415) (lf 1008923978100293710) (lf 1843415) (lf 1843415)) (node (lf 9298276040563618513076) (lf 1004423675799896124) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12684861589) (lf 10939105320) (lf 990907372917112912) (lf 12684861589)) (node (lf 35738222026781) (lf 112163608428584) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304989) (lf 990896930509520904) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675216444) (lf 134148203995216) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204357) (lf 1007727) (lf 666607514057605128) (lf 1204357)) (node (lf 1564833) (lf 123158389964846) (lf 1564833) (lf 1564833)) (node (lf 139100906021021) (lf 1135043453861691432) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 860288693830090772) (lf 942181) (lf 942181))) (node (node (lf 2885804043) (lf 3490077) (lf 7305739396888977145876) (lf 2885804043)) (node (lf 57727112224777) (lf 123154966315024) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 9297996781644673400884) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 860285396503117862) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10134659219) (lf 3244363) (lf 111056043720740) (lf 10134659219)) (node (lf 64325524299827) (lf 981894680130830360) (lf 64325524299827) (lf 64325524299827)) (node (lf 12470512453668972421186) (lf 1135019264605519936) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105585) (lf 1004418177570586674) (lf 2105585) (lf 2105585))) (node (node (lf 10268893321) (lf 3441021) (lf 7453331383668640809016) (lf 10268893321)) (node (lf 66524816023605) (lf 1008923974744850460) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 12818571300) (lf 1794139) (lf 1794139)) (node (lf 70926621122617) (lf 990899676537126980) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 4630585349) (lf 2023647) (lf 8117315064743311228936) (lf 4630585349)) (node (lf 2214797329) (lf 123157785894970) (lf 2214797329) (lf 2214797329)) (node (lf 11806492703664705601592) (lf 123157516566572) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 945837291984273428) (lf 1892547) (lf 1892547))) (node (node (lf 13758505099) (lf 3326247) (lf 9002902902068126203924) (lf 13758505099)) (node (lf 1053937981793255562) (lf 1008918476381323280) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 113813212455051) (lf 1117015864970772532) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925291) (lf 945860936248999974) (lf 1925291) (lf 1925291))) (node (node (lf 10182836931263069331474) (lf 3424599) (lf 7231952430489609371686) (lf 10182836931263069331474)) (node (lf 101716973740181) (lf 9298140881439586730008) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832787605) (lf 123159128375374) (lf 14832787605) (lf 14832787605)) (node (lf 16309182643) (lf 105015709139000) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959644171) (lf 1134996725959720976) (lf 9003056044246666379320) (lf 3959644171)) (node (lf 1116994424628740248) (lf 810743593928343592) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 138003407790235) (lf 105012487553032) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114361) (lf 1004423676470984774) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4764852231) (lf 17249018081) (lf 8560136001704948105224) (lf 4764852231)) (node (lf 29140078370853) (lf 15034024099) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459221259480481796) (lf 131954818023468) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908965) (lf 105015306240036) (lf 1908965) (lf 1908965))) (node (node (lf 5301723147) (lf 3424567) (lf 1098969576328445988) (lf 5301723147)) (node (lf 16174669969) (lf 109961363652632) (lf 16174669969) (lf 16174669969)) (node (lf 14832738507) (lf 1008918478931460150) (lf 14832738507) (lf 14832738507)) (node (lf 138554573144268) (lf 1004406082405629994) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 12147990677) (lf 3309923) (lf 9002812842170206535722) (lf 12147990677)) (node (lf 31339772796967) (lf 123155771654172) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 7896134317226884448332) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549875) (lf 1004410481660166204) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478020867438799962132) (lf 819744752848519196) (lf 8560235109484052758588) (lf 10478020867438799962132)) (node (lf 102816351084699) (lf 123157516566568) (lf 102816351084699) (lf 102816351084699)) (node (lf 1567320846287601692) (lf 891817738707189768) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 16846315739) (lf 1098989367538212938) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 79790579942186610048679940) (lf 3457291) (lf 6789149498030877360148) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 123159933378650) (lf 127005875364007) (lf 127005875364007)) (node (lf 113812943986823) (lf 1008906383766503470) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 6375997476) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023081257508878) (lf 3522881) (lf 1044936275599491108) (lf 1225023081257508878)) (node (lf 133603213615283) (lf 810731500105793560) (lf 133603213615283) (lf 133603213615283)) (node (lf 999912930287337614) (lf 9298077849736501100602) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 1044940128319766570) (lf 16040911055) (lf 16040911055))) (node (node (lf 7896026202252887867526) (lf 3195253) (lf 846774591849726002) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 109961632284700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255881) (lf 1080987069696573518) (lf 15101255881) (lf 15101255881)) (node (lf 7986896983) (lf 1098981670956818492) (lf 7986896983) (lf 7986896983))) (node (node (lf 8117414157133615939732) (lf 117653516083240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860085) (lf 15034023976) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353229) (lf 1044909887320743944) (lf 16980353229) (lf 16980353229)) (node (lf 16980599005) (lf 1004423677276291154) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 1204359) (lf 909407) (lf 9002677715489687502856) (lf 1204359)) (node (lf 1564827) (lf 109964250480692) (lf 1564827) (lf 1564827)) (node (lf 1135011022429913244) (lf 109962840096812) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 843843) (lf 1004406080929234964) (lf 843843) (lf 843843))) (node (node (lf 5033517067) (lf 3440927) (lf 8560117993903508357140) (lf 5033517067)) (node (lf 25841543503883) (lf 1008905282241593360) (lf 25841543503883) (lf 25841543503883)) (node (lf 15638012041) (lf 1135006070465888308) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579048063176) (lf 860290894061338662) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013723795) (lf 3178833) (lf 127550328799268) (lf 12013723795)) (node (lf 33538930286629) (lf 1135017067461705752) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 131956428636224) (lf 14698602707) (lf 14698602707)) (node (lf 7852679219) (lf 1044957721042681906) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805780629) (lf 3359103) (lf 9002857885863061717048) (lf 10805780629)) (node (lf 35737953443865) (lf 95660598984744) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398212635) (lf 105015709261880) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872496543863466164280) (lf 1044957722250641476) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1122437) (lf 1827007) (lf 9002812823478508863496) (lf 1122437)) (node (lf 10805813393) (lf 113260637044800) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 918836583665713196) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1004423673115541524) (lf 1925283) (lf 1925283))) (node (node (lf 13758603409) (lf 3391789) (lf 1098959680724140052) (lf 13758603409)) (node (lf 164930771066922) (lf 1008926172962832400) (lf 164930771066922) (lf 164930771066922)) (node (lf 8043708269824413548682) (lf 109963377115190) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250155) (lf 990883183862710310) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321931657363) (lf 3391835) (lf 9002839861568947552294) (lf 86321931657363)) (node (lf 134702322573461) (lf 85764860084252) (lf 134702322573461) (lf 134702322573461)) (node (lf 2007261) (lf 1117010368754810966) (lf 2007261) (lf 2007261)) (node (lf 68727597867109) (lf 1004418177973239864) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550643867) (lf 878301993096364056) (lf 7748515319844572790844) (lf 12550643867)) (node (lf 1531963) (lf 819754091852234792) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1004393985495842824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712016057) (lf 1098987168514957382) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 990866690986868744) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 131954818023491) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495621) (lf 123158993141804) (lf 13490495621) (lf 13490495621)) (node (lf 1876165) (lf 105015977410596) (lf 1876165) (lf 1876165))) (node (node (lf 9731956875) (lf 3277113) (lf 846774590507466788) (lf 9731956875)) (node (lf 16107552912) (lf 1116976278524985368) (lf 16107552912) (lf 16107552912)) (node (lf 1810637) (lf 1135030263614505014) (lf 1810637) (lf 1810637)) (node (lf 7584211051) (lf 891817740988891178) (lf 7584211051) (lf 7584211051))) (node (node (lf 3691192343) (lf 3260777) (lf 828755795293700138) (lf 3691192343)) (node (lf 101717107957927) (lf 6862999529118679597084) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134471) (lf 1008923977966075980) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028021) (lf 1004413780195098684) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020239958036) (lf 927831143905607708) (lf 909834882237677636) (lf 10478164998020239958036)) (node (lf 7010609527555859234970) (lf 123157785034792) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890977949) (lf 909801897895477256) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 122609640030288) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9740061028098951421956) (lf 3522833) (lf 6789167512429386874900) (lf 9740061028098951421956)) (node (lf 1035927981531652258) (lf 136354475565176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023109831) (lf 7896125293534955274286) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 122609640030244) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187983) (lf 3227973) (lf 909830483788398628) (lf 1187983)) (node (lf 6863008549520194945170) (lf 1008905282778464280) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434573) (lf 1135030263882940474) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 860288695843356722) (lf 1974385) (lf 1974385))) (node (node (lf 18143619751945) (lf 3252619) (lf 882803388868755506) (lf 18143619751945)) (node (lf 35737953558581) (lf 918844285615964188) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430052505) (lf 9150566962934502342742) (lf 14430052505) (lf 14430052505)) (node (lf 16712130791) (lf 1004411581708681284) (lf 16712130791) (lf 16712130791))) (node (node (lf 778273) (lf 98966985670700) (lf 778273) (lf 778273)) (node (lf 35738221977645) (lf 927853678659469352) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811278492) (lf 1099000913752653832) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17249050845) (lf 1098993770618060882) (lf 17249050845) (lf 17249050845)))))) (node (node (node (node (node (lf 286725) (lf 16980353213) (lf 1044957723861254236) (lf 286725)) (node (lf 778263) (lf 15033720876) (lf 778263) (lf 778263)) (node (lf 68723839311901) (lf 123159127375912) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 747678908379611156) (lf 1843423) (lf 1843423))) (node (node (lf 684626317392527492) (lf 3326229) (lf 7231925398996240449556) (lf 684626317392527492)) (node (lf 22542605918217) (lf 5756068777307456864272) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 819754092523339828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 127550328922148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1204243) (lf 3211591) (lf 1098981670956531748) (lf 1204243)) (node (lf 1482805) (lf 9150404799263056248856) (lf 1482805) (lf 1482805)) (node (lf 1513254010252525584) (lf 15034024000) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1657395039200723024) (lf 882803389875388466) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10330428896601853558792) (lf 3506553) (lf 990889780731052082) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 1080973872201596956) (lf 35737953558553) (lf 35737953558553)) (node (lf 2040009) (lf 1080987070501879898) (lf 2040009) (lf 2040009)) (node (lf 16577781975) (lf 107764957970500) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597579) (lf 2105567) (lf 74772159692808) (lf 1597579)) (node (lf 1564815) (lf 981884785264377910) (lf 1564815) (lf 1564815)) (node (lf 516155) (lf 109963242799148) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 891794096455729172) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 3195173) (lf 846758099175309332) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 918844284810657808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829174300683) (lf 1008918478797242420) (lf 58829174300683) (lf 58829174300683)) (node (lf 1117024664621449416) (lf 891803992060379174) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7748434236364146507923) (lf 3195219) (lf 6936741474914936373286) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 9298077831044803428376) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 963882483865796684) (lf 16309182611) (lf 16309182611)) (node (lf 16846332147) (lf 882810542673657912) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805780617) (lf 3539327) (lf 909828285167910968) (lf 10805780617)) (node (lf 94300641436780481642561560) (lf 13422133288) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 121510733439179) (lf 115461539487826) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130793) (lf 1004413780866187334) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13221666949) (lf 8658034801) (lf 8560117987306438590472) (lf 13221666949)) (node (lf 303139) (lf 136352529055808) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 15032909868) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1098959680724262932) (lf 1876069) (lf 1876069))) (node (node (lf 112160656195722) (lf 3457327) (lf 801731996492808228) (lf 112160656195722)) (node (lf 11142328850567594819598) (lf 900805697581842456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388921925) (lf 963880283634581558) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980517093) (lf 1098969576328912934) (lf 16980517093) (lf 16980517093))) (node (node (lf 86321931657349) (lf 3277149) (lf 8560172046994641551398) (lf 86321931657349)) (node (lf 846777897163571348) (lf 123155771621404) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16443482309) (lf 1135026966287581274) (lf 16443482309) (lf 16443482309)) (node (lf 13724936103172250681396) (lf 1044940129259290680) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14698111115) (lf 123156242300952) (lf 909830484191166524) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 927840484519739432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 860288693024784392) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 1004418179181199434) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355901063) (lf 3326211) (lf 828743699055018004) (lf 13355901063)) (node (lf 56628540203047) (lf 1135019269370642508) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504854511682) (lf 131956428636204) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 108864469516324) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706443) (lf 3522875) (lf 1098976173398310948) (lf 13892706443)) (node (lf 92484965266054652776169490) (lf 123155503218712) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 43435743043599) (lf 1135009369000771642) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 122606955659306) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282175639) (lf 3408241) (lf 7453367404769078444074) (lf 12282175639)) (node (lf 135802102669463) (lf 1008905283046899740) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1117015866581385292) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 1004418178241675324) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805813397) (lf 1116999920441557020) (lf 1098986069003206724) (lf 10805813397)) (node (lf 1548349) (lf 15032909864) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 945860934235734024) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619388) (lf 127550328922192) (lf 14020102025499227619388) (lf 14020102025499227619388))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1056879) (lf 1099005865245966440) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 109962841055278) (lf 1319067) (lf 1319067)) (node (lf 68723570745373) (lf 131956428636200) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 1004396185324437524) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 900803498022609030) (lf 3490073) (lf 9002812830075578630164) (lf 900803498022609030)) (node (lf 57727112241161) (lf 702640711002193936) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 837768491032854580) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004648) (lf 134155384815652) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5570224147) (lf 3342663) (lf 1098986069003108388) (lf 5570224147)) (node (lf 64325255864371) (lf 1116976278525181976) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 963882476215304256) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 105015306485810) (lf 1974511) (lf 1974511))) (node (node (lf 101715094462613) (lf 3375485) (lf 9003056040948131495986) (lf 101715094462613)) (node (lf 66524279136281) (lf 1008918477186629660) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950489) (lf 1135039062526099568) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 945863680263340100) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 2056415) (lf 6789149491433807593480) (lf 1089541)) (node (lf 2214830105) (lf 102265520652346) (lf 2214830105) (lf 2214830105)) (node (lf 1564855) (lf 100059853537324) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 1004413777510744084) (lf 1876131) (lf 1876131))) (node (node (lf 13624369291) (lf 3162407) (lf 9002857866071852417044) (lf 13624369291)) (node (lf 129205167055019) (lf 1080973871396290576) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233316286277107722) (lf 1008926175378751540) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1958123) (lf 105014501179430) (lf 1958123) (lf 1958123))) (node (node (lf 29138736029701) (lf 3342675) (lf 6789203551122010554406) (lf 29138736029701)) (node (lf 64324987297813) (lf 8043744270026546003992) (lf 64324987297813) (lf 64324987297813)) (node (lf 2007251) (lf 1135019269706186828) (lf 2007251) (lf 2007251)) (node (lf 16577880243) (lf 1004411580903374904) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 109964250185744) (lf 1098979471933440056) (lf 1269787)) (node (lf 136901614280857) (lf 15032746024) (lf 136901614280857) (lf 136901614280857)) (node (lf 138003407855819) (lf 860268901815189512) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283577) (lf 1004418178912763974) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 2617319431) (lf 17249050865) (lf 7453331357280361742344) (lf 2617319431)) (node (lf 1368227) (lf 113263121031246) (lf 1368227) (lf 1368227)) (node (lf 1459221259950268482) (lf 113263120072748) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7852564549) (lf 105014769303588) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154255887) (lf 3309875) (lf 91264834125860) (lf 3154255887)) (node (lf 11745419407) (lf 810731499300388888) (lf 11745419407) (lf 11745419407)) (node (lf 13758980293) (lf 1135017069474971702) (lf 13758980293) (lf 13758980293)) (node (lf 1135039063198040268) (lf 860288695306485802) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 12147957909) (lf 3162467) (lf 1098969576328790054) (lf 12147957909)) (node (lf 1098981675319574676) (lf 837755296490553372) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1098999269451923604) (lf 1117024662405972080) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104933028083) (lf 1099000916973879352) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51129237069845) (lf 1135014318682636312) (lf 990895278289190972) (lf 51129237069845)) (node (lf 103916399583387) (lf 837769590141796392) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567320846287716380) (lf 882810539452432392) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599019) (lf 1044946171204460618) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13745036271623) (lf 3260681) (lf 81369229459476) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 123159665205334) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 6715425586424339398702) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 111057050353700) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3440961) (lf 909828284765110308) (lf 1187857)) (node (lf 100617462112403) (lf 8043564126041450856472) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 1135017069743407162) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 990896932791222314) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159239) (lf 3506545) (lf 828760193340211250) (lf 12282159239)) (node (lf 135801968320663) (lf 1008908581581832220) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761481) (lf 1008926177123582030) (lf 1761481) (lf 1761481)) (node (lf 2023543) (lf 1044940129527726140) (lf 2023543) (lf 2023543))) (node (node (lf 14832345237) (lf 102265520603176) (lf 1044956066809086032) (lf 14832345237)) (node (lf 68723839311931) (lf 113263120072744) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218701) (lf 990866691188293640) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020102025498824769596) (lf 134155384815696) (lf 14020102025498824769596) (lf 14020102025498824769596))))) (node (node (node (node (lf 1335429) (lf 1007711) (lf 6567707497755597504520) (lf 1335429)) (node (lf 1826977) (lf 819754099167117364) (lf 1826977) (lf 1826977)) (node (lf 139100905971869) (lf 819750793317302316) (lf 139100905971869) (lf 139100905971869)) (node (lf 827459) (lf 1004403881905946644) (lf 827459) (lf 827459))) (node (node (lf 5033287691) (lf 3522845) (lf 7453313349478921994260) (lf 5033287691)) (node (lf 57728185999369) (lf 1134986279256391696) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638012101) (lf 109963242897460) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 1004400584578973734) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403094675) (lf 3260747) (lf 990902974870536228) (lf 10403094675)) (node (lf 29140480991253) (lf 123158725328920) (lf 29140480991253) (lf 29140480991253)) (node (lf 12470404365078690807826) (lf 123159127375936) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1990771) (lf 990896933328093234) (lf 1990771) (lf 1990771))) (node (node (lf 12416393367) (lf 3473789) (lf 846777890384609336) (lf 12416393367)) (node (lf 31339638497305) (lf 1080987066341130268) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398278219) (lf 122606687084582) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 1004423676336767044) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483200005) (lf 2023615) (lf 8560036922513145774088) (lf 2483200005)) (node (lf 4362346521) (lf 123158390063162) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 1135007169977434156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 1004418175557320724) (lf 1892515) (lf 1892515))) (node (node (lf 13758603403) (lf 3162411) (lf 9002920916466635718676) (lf 13758603403)) (node (lf 1053944578863022218) (lf 8043708236831480463376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410282221707) (lf 1135030263480287284) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 945847187588923430) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182836929063844724740) (lf 3490135) (lf 828753596270444582) (lf 10182836929063844724740)) (node (lf 134702591025331) (lf 1080987066072694808) (lf 134702591025331) (lf 134702591025331)) (node (lf 14161584277) (lf 981902379933450326) (lf 14161584277) (lf 14161584277)) (node (lf 9224480056519836713138) (lf 101161445752888) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107389979) (lf 89620398538776) (lf 7305793462074738245692) (lf 6107389979)) (node (lf 1116994424628740248) (lf 95661806960680) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9224371956933029675210) (lf 74773166325768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018089) (lf 1044943978019749958) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 4765048839) (lf 17248952545) (lf 7453367386077380771848) (lf 4765048839)) (node (lf 88253503491431971867082756) (lf 15034024131) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940561512599404548) (lf 136352864600108) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443580645) (lf 122607492284452) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154239495) (lf 3506487) (lf 846770192460890148) (lf 3154239495)) (node (lf 1425552) (lf 918817891967893528) (lf 1425552) (lf 1425552)) (node (lf 1679563) (lf 8043744286519220420662) (lf 1679563) (lf 1679563)) (node (lf 138554170441932) (lf 882810541734133802) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 12147925125) (lf 3342691) (lf 6936804527508742930474) (lf 12147925125)) (node (lf 93696104730989123407855654) (lf 1116978477548273692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12617996332616565440534) (lf 8043708269816829296716) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662517) (lf 891817742196850748) (lf 16443662517) (lf 16443662517))) (node (node (lf 85837127663781805736280084) (lf 837759151358033948) (lf 8560280145480326545468) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 1116992771199516712) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305051) (lf 891787499385962504) (lf 15101305051) (lf 15101305051)) (node (lf 16846315707) (lf 1099000918181838922) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9739988966106397196292) (lf 3375377) (lf 6936723450620822208532) (lf 9739988966106397196292)) (node (lf 127005338427527) (lf 123159933640794) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023060679) (lf 1116988373153087534) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 14965932068) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389081661512728584) (lf 3547567) (lf 1098979471933243428) (lf 10035389081661512728584)) (node (lf 133602810945683) (lf 900818891721572376) (lf 133602810945683) (lf 133602810945683)) (node (lf 1071978770998050958) (lf 1008919578711539770) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 1044957720505810986) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 3277173) (lf 8117414167024857743410) (lf 1253401)) (node (lf 9076653869361651826838) (lf 123155771818012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950551) (lf 1117015866715603022) (lf 16711950551) (lf 16711950551)) (node (lf 7986798679) (lf 1099000917242314812) (lf 7986798679) (lf 7986798679))) (node (node (lf 270363) (lf 15033720872) (lf 270363) (lf 270363)) (node (lf 33539064438813) (lf 131954818023464) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832738461) (lf 1044957718224109576) (lf 14832738461) (lf 14832738461)) (node (lf 16980598973) (lf 1044950575089516626) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 1335431) (lf 115457138689183988937637950) (lf 747672307484622856) (lf 1335431)) (node (lf 1826971) (lf 123157383241780) (lf 1826971) (lf 1826971)) (node (lf 138551150198940) (lf 123156979630124) (lf 138551150198940) (lf 138551150198940)) (node (lf 843811) (lf 882810540257738772) (lf 843811) (lf 843811))) (node (node (lf 9814001136677396004875) (lf 3473695) (lf 9002839851673342902292) (lf 9814001136677396004875)) (node (lf 32438747488267) (lf 900819990696345616) (lf 32438747488267) (lf 32438747488267)) (node (lf 1044945627757707400) (lf 123158725558324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465828) (lf 1004406082137194534) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161207443) (lf 3211601) (lf 134148203872292) (lf 14161207443)) (node (lf 33538930286613) (lf 7896125281440327368728) (lf 33538930286613) (lf 33538930286613)) (node (lf 16309215443) (lf 136354475212864) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 1098983324385181746) (lf 7986896979) (lf 7986896979))) (node (node (lf 101715094446217) (lf 3383707) (lf 882806687403638840) (lf 101715094446217)) (node (lf 66524816023593) (lf 98959536521256) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626072694811) (lf 105015977697340) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710259417144) (lf 1098986074036666436) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 10000343173) (lf 9445859000902036996286) (lf 6936804508817045258248) (lf 10000343173)) (node (lf 15100813469) (lf 119857706909760) (lf 15100813469) (lf 15100813469)) (node (lf 581699) (lf 123157785034796) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1044940126843371540) (lf 1990851) (lf 1990851))) (node (node (lf 13758603397) (lf 3440941) (lf 9002956945263654748180) (lf 13758603397)) (node (lf 164930771066916) (lf 1080987065535823888) (lf 164930771066916) (lf 164930771066916)) (node (lf 8634004080183119200394) (lf 963870381587300406) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1004423674323501094) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876947) (lf 3440987) (lf 7231970444888118886438) (lf 10268876947)) (node (lf 103916265447573) (lf 810733698323644444) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810581) (lf 1135024767264325718) (lf 1810581) (lf 1810581)) (node (lf 68727597867061) (lf 990896933730746424) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698127515) (lf 107212584779800) (lf 8117450201319434911804) (lf 14698127515)) (node (lf 33539064487979) (lf 837768490630152232) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 860280996443275272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 1099000917913403462) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 1044909887320621064) (lf 13355786375)) (node (lf 88255274414894044026257412) (lf 136352865214584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369609413) (lf 1117004865827602476) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 122608163455012) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3359035) (lf 882803388063301668) (lf 9731956871)) (node (lf 16107552912) (lf 1134990677302902808) (lf 16107552912) (lf 16107552912)) (node (lf 1695823) (lf 109963645550650) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 891806191083634730) (lf 7584211047) (lf 7584211047))) (node (node (lf 5838675991) (lf 3309929) (lf 8560118005998136262698) (lf 5838675991)) (node (lf 101717107957911) (lf 810733699129049116) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650899) (lf 9150548943038434689100) (lf 16577650899) (lf 16577650899)) (node (lf 16712114405) (lf 103360469008444) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537361557) (lf 981874339434151964) (lf 8117477227315245695044) (lf 10537361557)) (node (lf 9224227824150620029098) (lf 1135009369000722472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 1004413776705437704) (lf 14832853197) (lf 14832853197)) (node (lf 9298289549712696230074) (lf 120959097602128) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 84122371432583) (lf 3178773) (lf 6936741465019331723284) (lf 84122371432583)) (node (lf 1035923583015338118) (lf 136354475827320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044231) (lf 1008918478394589230) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 120959097602084) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956873) (lf 3260741) (lf 103359462211620) (lf 9731956873)) (node (lf 8929061901273753084066) (lf 9150395792063801491480) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523155985) (lf 112163608428608) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913489) (lf 1004403883919212594) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31338296188949) (lf 3375481) (lf 9002893911361545863218) (lf 31338296188949)) (node (lf 31339772813353) (lf 927851484870721564) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711868569) (lf 9298140915524447191126) (lf 16711868569) (lf 16711868569)) (node (lf 16712130775) (lf 909834889686761540) (lf 16712130775) (lf 16712130775))) (node (node (lf 221207) (lf 107214463729708) (lf 221207) (lf 221207)) (node (lf 35738221977629) (lf 123158993141800) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 105013292859412) (lf 1826911) (lf 1826911)) (node (lf 17249050813) (lf 1098993765584724050) (lf 17249050813) (lf 17249050813)))))))
set_option maxRecDepth 524288 in
private def p41286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12fa260c4490981482e376920a8b7f18242df45bb8c1216ea2dcc6090b7116f630485bca3fb11248fe460f8c0e183a968c44725d1480e12892028c87190c968526b84a649aa924c42f24914c2e174929f027122364c2888c84ff19fc13f489b91360832984c03908a94c1e9568454a60b042c5b853038c661db2464c8c9131625cc3a4530191ae24de4a6893691ab261446a52ff80c208aa97ed2f70e914bee3a492f988aa4bde4808978a5eb04245b852f3859602a415a52f1910a25e2977c67d0cea1efa976c6c10d8e1912975c1c724554ba6034867f09114b9e12987d30f9a0c12971c0e901ca00b222ac43d08a94b0697192c115aa0e1c5e952c1873a4b02972c7d10bce2022971cb09197a0e2c5f052e184660fb40d881d6a5bf1954351489791ee225a96ec24103594b6e3e983dea5b319d435146e98dd61ba432252d7885e059c1b84983930a260a96ad2d525ae2b4c1c48ad0a5af0e841c78bd0a5ab0e8c1c6839f1601310633a869e97af017401f808696f30b241594b71887a00e409b92ad08a92c1e5eb8b0696af31045bc8b7107d62d5a962c84f24e24b243224c41a58a31241f68c40a5a7010c04852d18c6a008414043e1885a0f82661c20f043206b245dc8e911752f5e661839d070e2f5a661cbe90716330a967c217044a06b2583cb0715ba0e1458752cd803a021a965c05d05014b2633e8679107d0ba612682e8a58f08ec0d652c587ee100c67252c38fa60f82938c84f24e14b06581838516114afe33280510d1e01ec95ec95f10e3252c43852bb807e068404652b9849e19d413e43e3885a0f8a95bc42d0fa60f8a901c6bf01620ada64dc64b0d1d1bce37b86f30c89322e325845495ff480c57f8c9b190e0e846454c9b870e0e3c64d4affa4062bfc578838915e94ad6125809d055124064a58900a56748ec09b488592962212958c3a30e914abe32d88030ed94ab6481888791d2221a955c6310c661f7a954c6290c561f7a906c67f24194a9e32a867501954a96418882d105609d41bc822105a54a8e418882d04ee0b4a950c845086d4a7e94b887ea53b032c426883ea537111c306860b09111ea63d487b9107d4a6604e82a6a52f262c4645295a52a0a4414590cca52b44d414390ea88a70494294435988520d6203bc03508a601dc949c86d11f54a4601a8452a51f111c03180ed091109fe127806905a209fa946c35d24194a2e05384bca513182c0b6802d037208aa943c8eb1187267c46148939326224a065c7cf0f9a1912063c0c70026032a942c24f04fd4a0e05384bea41b093c90652818cae1d6c34f527f8cae1ecc34f527d8366168a27bc60d01da13da93dc0a7098149e632a86b30da549de02180f1005949d63e581b7078949ce21687db24e31ba441f526f8c1210b43ee883ea4db1d6c404526b8e6a049418052698636042409c52678c9a0972932c66d00ae11b2931c28704b6498603c925f914e21b64c6886ca4bb05dc03d525b91f2115292cc7d3107d495e14a825aa4ab217447c444f887a113a929c03d02060312928c1cd0271493e123832b0576097a22bc43d08ad493606081df03ce08aa925c1e902020302430c86112ee1d2a924c78b02e60dd2488c911131623e20ccc911131622920c6c199031a08aa923c64f0072115a922c7110e1a20fa921c7330fba0c0a920c10b027148fe328832f04bd48f609c923b9152220e4b18882a4730114230523782be1dc491ac1890f3e48ce447894d130d48c624e808ea45b234c4cf897ea4571f442dd4091814a0302047c0910022023a913c7a70f6e20fa432c44910c925d64ba819b02b125d6078822b031e0562432c6bf016212fa42fc64910da21c442f886512ea257c3a491158c361a3a594c7db07bd001e003800524592bbe05282c90569045e0ac802301e2041406040f1822e04541154071819a03bc068807101e2033c913803309b600c4017906f018a029c05180cb03de14dc0a58e77222a446c88c85b90b2e2ca427b8aeea453199c915868f115f48a445744f78df213da917c06700594806129833d240148b638e82e892cb059c1d481ac916b183427b486990d222d2486c94b12191c2640f8709133a267c4b249059316244242ec85d120948ae00380010cce09b2914c98b12b122de4c588b6a44f00d4019910aa44b241c489522382d208aa495c86112550026004800124431994235521f8d1e256e42f895a920f217c483521d922a25f449448b191622634465521b931a22c290cc1a302b1485e4c588ae9173233436cc97d117105b60b6817100591b5636c86290da948560b7816b0059484e30480e301be00b429285bb0b721aec25f521182ca058c016520f8fa206fc2dd520d80d20a02905c609096613da104c20904021f241e387eb2413237c4cf898e8873109421c5207866a04641805205a40a0e541be839117ad48169028cc306fe2fa2902c38307322f42901d203240a0e6c1c18b00a40b480c6618381161d480e1ca837d07262c1a900c1190e560c028fec1bb037e13028fdc6490f2e1d0a12dc24704b547e68fd91f923fa441c185917aa3f747ec1908309063a439a8ffc829104206f41f051fd861e0c9486e51f9a3f247ee8fd83150656436a8fdd0f7062245ca8fcd0e922da0c648ce51f787260e544e651f589fa34d28f9c06100ca08aa228c43d08a1) (ReplayFast.packedGroup 6 0x22d29dbc67b090d4ed64b58702a76702f436a53158486214498f44eb8dc2034498a84eaa76311d427c53afa0be409c1449032a75b1b2c0635349847e215c9a453ab91d2168a2f8c23f0be24e029d4c43903b24e9e44a88f2a74b4dc422a53a38e5e1e32944c0b925114e0e0d89382a74306e40dd802ca7070fec9c1539f82ba06229cec22b06d20b4a9cdc1bd256d4e660dc814303e94e5e422840526c1246e48d84eaa72b1e0c41f53938fae0f849c8c72f107d4e3e37382c4a71b09749c48c9aa7171a3c9c4c95b114d4d2e203934aa62b4c5407a538790660b4a9c2c1b127071f241e3538190ae183a9bfc6b50565488e3059222a6fb21149bdc4390fd64de64bb88eca6c308e49b05377828e04f40165375a41612cc07580e70b721494016495392a624d42ad531d90a24c729afc84b26bd17be42885ef264521e60c4888d10f14dce12e9371915a240a9b7c7cb0946168a9b6c43726d7223c0c45369a42a0dda9b3c7dd0b7d4d960b38374a6c7010c061536188724cbc07a535fa66625c4383535d8fd6225e44b899aa6b706dc3e583c6a6b302f4210535788e619129aac05d25094d4e0fb83c6a643215c99053518356023a9a7d32f08714d360af8188a697211421c53498bda183a9a3c1bf0b794d1633f8486a68706cc2e387c70b454d064748998a67f148c322533d896613da104c7c90fd608244c788c305894cee11f85f10c1d4ce612193378bd2183a99ac4b3196b07243ee85bc994732d4651470ba66623c44b587058e16203c382533384664cc265ac58119694cc64258438a65f21ec479531d8be64c72996c439057e4cae46088f0a653038c90553278cae1a8a992c0a7019125c647a8970a647090c307532184864c7e2f5860e9117224c445531d847e183a447c88f11e54c6e0f9860ea6334a8404553178f921faa98ac91b10ed4c4e37382c6a62319d4965530f8ce61a8a986c92b11fd4bce37e82e092af25dc4ab52d589ba031a962c7c70fd522ee45d88a0a54f02a405888b4a543016402d822aa533218c44f52918caa1a7a93ec20d12a921f607a870710fa25c2938c6ed09f149b601e80c124d3006c04352678c9e4bea931c6551881496e2c483baa49f02dc016524d824a1cd4181524b92ee1fba91fc24f25894886327925aa427037490941178086045a645c043249901de21e807696f300cc9314b07846203ca577c0351915269e3e79270934b093c5bc49a3a5aa2c1a4d0c24f254d267e21292a0933b10f494849938d5a4a624c8c60124f9263621f9220931700dc91f49858ca2493a4bec24724cd25b601e924a929b00e4934494b909a49b24a0c25115dd0b9e12682e684af091c12b443b884a10ea162c42b05890a9612582a48553092c15442ab84960aaa153c24b054d12c622084b088cf10fc233446d887e11b21adc42906b509be124826e84d70924135426d849209b2134c24904d109c61248270858f10ac16344ad888212b21abc42906ad0976123825c84b3091c12c425f848e097a175c24d05d510de2128436886b109421a4433884a10ca47bc03908a11466221851888d310fc234446b887e11aa237c43f08dd145622185148a2f110c28b45a38c02168a275c60509d5226647b889891eb23dc47a48e791ee239a46cc8f711b121f647b887c841b25341064895929a2252474c94d128121ee4a6887a911f2534447400f91d2003a456c8e9115921ce474887290c7252c431494992962522496c94b1259027e4b6809e92d725b44b548c792da231a460c96d118123464c288d0926b261449a49779326264249ec993127923864c988e0917b264c45e4951933e2542433c99f10cd24ee4cf893a9263267c498491b933e246a46fc99f11bd234e4cf88d292c7258c4bb494792c6251a46ec96311b925164be8944924325f4490491592fa245248fc98d123d236e4c688da9147262c451485b9316216a492c98b1249207e4d3881e92af268440f4955934a207a4a9c9a3103d25464ce881e8c4b254c312494f92a21892451c94f0c4922864ab8624913f2554312420d9142083244ec89f04192266451820c90eb227410648679132083204fc875013d003e433800e90c7218c007485b90b6003a1e2c42707890f1e21383c68b4b18042d245a18c0216822acc6030ab1155e30185568ab7180c2ad44ab888212aa257c441095d12a622084a88a37110c28d52eb84a24bca974c60925d54b6e21692daa457182491552cb849e4b2a961c42d25854a3633f928ca56b1ab495a52a381d24a8a945c4492515114e39a8452a4f7112493d5247887a491a921c253248549d62139274a50711249415265887e499291cc44524712ca62168b28a41f179c90742d388620b4a27dc60d09f50ac612882b0856b094415a42b384a20aca230c44508c116de30485b68987112426144bd889212f225dc4490975481e129920689eb183427a44f38c1a13ca27cc60d09f10dce217837286ef10bc1bb4379885e0de21f2c42d07c90f7e21683de87bb10b41ee4281849e0a0213ec24f04f90a0e1278282856f094415b42fd84a60bf2180c253060114a6225852884f7093c13d4487888e121a2b5c60b0ad50dc6217837086eb10bc1ba430584a60c1217fc25305fd0c0e12983028573094415c4489888e1222242c4470909120622384808907111c24144bf8892)) (q (ReplayFast.packedGroup 6 0xdc4558885027204dc6dd8e951d823b1274ac0d304662f24183947d0e961d24203884507423a7421b8e9911de0ccc46a8e9527fe0ba2760c0d70a7a3aea748c7170a3536ee72580d71d76194c3288ea10a8e3b1226ccd991c9600dc1238bc9060e097c4c586470ca619347628ea11d824acc26c94849b3310b4a388e9d18ef201c0f9841e81af392c01b8bc9060e10c406b8ec50ca2366412e82d705b21c4c0818c771d81366606b8ec528fa392c3288eb5006e2f2418388ab115222144b18e9081af3ad4725803717920c1c6398dbb01ae3a8495988ab110a04e409b81d303023662959cdbb1c9600dc5e4830725661934760947304ae0a4474c87b30e2651d624b86a4a8e7392c3268ec128e23a7440184db28931c4c36a52b39c962f2418392b281af31cc6dd8e4b006e2f24183865301ae22ac959c25f04ba51c41488d999d3a0d0474c4c73886251da06bce4b1d6a00dc5e48307110a04e40e98e9d1006035a525d2b304bd034e7258bc9060e51ec760864d149631cc01b8eb504be22ac44289011b323aeca398ec50272034c2e48457289151ce6cc8ebb1c9651ec760864d17920c1c5258c73006e097c45489631156221475a947d1d2304e43a587e101ad20160f9842d100a107a6ccce4b28f63b043268bc9060e292c639803704be22ac480853b08aa3a82691c1cd290133961fd8c3898e738145e48c73066a3a5419f94731d39331645489630e8931de14a8dba98e7292c725947b1d823a641498ba495db10bc2188c73071e2bb2525d47b1d822f242168829106e10c4a38946f1d3a3a445258e05067e0d1474c8ec50f7e1e5c672829b18ed292e218947714952edea3e874894973ad4725803728de3a44a388e9d28f63b043268bc9060e10c46dd829504ba229494b8a4b06820ccc7628e9528fa0bac14d8bb6949751ec7608e4b1b760a540948223042a3a640d6947481af073421681d3083e3a72069c88517920c1c72580371d6a04e409b822f048e36642168423085e10c43b187691a46292c6738cc518f24ffc0d8815d11ae083406b80d310c551f638e947d1d293ad608581091d6a522c74a548d82ee0ee2a45c42d085e522609287350609521e35986cea90b126ca41c04108c152063f0841ea8ff196424b9238a8fb10b421787170e360c140928eb4a8f710c495f547989b6118245cc003000a0aa445c82eaa8e751c42169473187151c672582bb28e151de08182d6a8eb06045695473877e51c6748946f885a10c49bf52b18e3a0424a3782e9119e4a5c4428973256204daa37c38b071a51b609b92f10e9151ae39582fea8d315247505467885e068ca32c7b507694c06980940ca8c710b420d5461826e48ec4be545f8f1e0ed2a2ec66528b701442365459806e515e09b923b04b951563328c9aa8a700eca014c89885e322457b8387192d50dea28825c98df258c3a44bc998de3a54a1b8bc8a8a31d24a27c963115131be725842d17920c5c1888e051d3a30860f68418979310bc2188bc918de10b46428c2105364dfc748544da8820ecaa24c5411d41510e38e8748a87f200c20d52bf8e260b6216fc0ef0dfa0b7a5e4c42f28920ec40bb837b1c96510c3c7943f03461ef40d5857f1c0a3b046dd80370c9a0a5495f8bc90ef20584a06944ba602156aa24d43f1d32511c2c59442a88f511c1c2838b15e9511e5678387178151162c583b0a88750fc2178ca307663a641c4838d17815106414842f106e50ec3df543fa86e3a54216842f1c960c2c18b831906223a647028ec51d3a50f61d883b302961d6c20e543b83460ec2a1cc7b5076550de216842f05fe4f7c3958e051d8a0cbc7255435885e10c402e827aa86710044cf5431884e1f244a8542f91a623aaa16cd49285734d42808aaca6e300ec227937104b54e463999390a85342648d7832f21e10bde17b81270e520d3212bc03704ad509e11881d8a84b215c99154238eaa1d9437954218ee2057c2ad541f80660a443288325283b01ec92f825ca837013c01a807b25261142917c22b023e48baa0cc1c90fba16ea06ec0dd01be00b2a0bc1bb03725056041807f00592c1e583932fa65e10eaa09c1b10f920f12a08c78906f1503e22c854ea81b1de40b0835aa817103c14d9384a813057c3b88558a6bb17249ae540791464882a02c739069d500e3298454a6bb0fec9ae5401a42a00b41778374a4ef02941289276a7ff0e3c0ae877306b54ff60b9856a82471dc43cd411f8246047c11553fb846e10044228393086d4fe642287c70b864dea9fbc42d037a08aa9d8c0eb0dda4ec29fac1bd07c54ee615a86f127714fce37c80ed09f14f560b093d4a6b70fac14d935aa7e30f1c21c93ef91c223b29f6c0a527d54f1e9e38456a7d71ad415a539b882a4e6a353c1bd25851a9635286270d4d4fa609f814d00594f9e01e80c0a7cb196c3b653e3809e09ba9f0c6bd056d4f7e08c82fc91b3236440f53dd8a52153a104c29b04114f6e28e882b0b754f6622584490b714f5e39592aea49f05940b180bf249d4f563bc8358a7a712dc0e385bca7a312cc9e7488b911607529e7c821104a4f362de93cb843622d244bc89703b14d760d887c926ba07629e4c04301814f1e34793c592b623ea9e1c23f27014dae9b5843aa72710b49c953c1807e4a8401653bfa542021a9dec88d277723bc21d53b98d7e) (q (ReplayFast.packedGroup 6 0x3dbe58f80d32882034c58f944d1ede0972a26c8a712b6034c7558b1f1ef21994a26868ea8c3189c31886d2a89b22ac43880d31d563de421787971e4e50d46e78033291a3892a23c0d3163e32245798d0f085e10c4a23803b08aa240c456825d052a09f4a1a86270c6237e43b486d6a88f2c7c0698f9f0cb61da46aa9441852a3aba6aac0d31d562c7c7bc86651aaa229c4ad868d0dfa1b526aac42f086209740198dcf0dae01746aa54399dae0aec7a84fd9a86a034a7b7c0331d5d3d5e216842f02320c12796d233030932265798d0f1cc232246af4ecb8dfa1a32762c6b32505357e79a8d5f1caa05dc0a78eca9abf10bc4d183b91cb132263c794351b6a3cd401a8e550ec6115474588ff0e3a31ba579cd0f15e639846af8ec50b162bcc6878e611abe3b143da8af31a1e3aaca1a8e59093e322276ed44717793b162178ec515fe0ed472c4ec59a1e39847628e5502ee4bd42a28dfe9abf3a147628e55085e3a2c6af8ca30f2e39641da817703463b2e97a8dfe9abf3b1472a8829085e20dc3df944107623b746ff4af39a1e3aac5798d5f1f6e3de421e803b286a3b2c6ea4d5f885e10c4a478d5f201e3cb47ab817704f650d41d980491be6507c7a34f57885e2bfc1da8f469e5b357c7628f1b105220dc3df842f289a0ec471f8edd82ee4bd26afc42f1abe511476e4ef58076518412e4edd885e0eca712c05100f5357e01d843f105220dc3df8ca3286a3b2c6fc87971b8d2bce6878eab29262bcc01b8d0f1d5610f47128fb71abe3b2e14a825d115624045774d5f9d56357a712c7391d9610bc71294991f620a4ca1a94391b8d389608480511fb232447a38b71085e05dca324c91806e0604148941c95e71ce468794951d96525c6488fd91c7e519c7a38af328de3bd2579caf3290a3dba648c7391d96343c7558e2528de3b74a338eab1e5a2bcca428f5695e710b421783bf191e32146488389070e328c2c88af2a92f525ca4cd4351be5525ea4a8fb1052650d46e394671b5d525675594939ef2523e7cc8eaf0cca10bc14a803300a2097445588a710e2256c03d868f02ee1e3c57f83b51e4d51ae31c876c9a1f10b41838ec51a1e3984782946b06223e7ca1f8f509a1f0c1c7628d0f1caa50f472c948f1d160c6ca268dfea92305dca2f548f9a1e0c1c7628e55287a3964a338dff06263974a42c80328c550f6183842d061e0c24745943f1cb9343e18394851d960c4418b830b287a523ca48946300763aac687549180763aac4018d0f9ede3d5c22a8d0f286a372aa47ce45289a3d2aa1ed435287a403c14a8df8a87b10b4217948f1ede38fca1e8f46a91f10b414a943f1b953b2e7628f1f1e363b2c14a94351b853b2e7658d5b8076356a765c42d28de3b2c15d943f1e0152161838ec50e720c6419783251dfa3844a26c42f289951ae73083191e094e269c4868aa8c3229c7efc95b28a93f6601d82951a1e115279ac42d085e10c479a827a9f6300ec7d6d3a504b93cd600e83050c6609f2798c051030201ea762c42d085e10c417f82fd0c6600741414ebb885a10bc7cf946b1e093abea1a8dce9c97256c3464d999d5610bc218827b04fa50d4024801b0c6237546ed84bf09be26326b1ceab085e10c432f8665050601746ea4d5fa86a37526add3a504b5355631882829a1f00cc33280510862240c47d887312b60b7e03c82df0d1933c6019831912f92c7e0698b1f086210bc313827c99a74e243464cd19d3a034a63ec01108c12c8635684ac963f034c755883b044e13e47258c7d163e36640698eab085e14b429d85891d76161c2c08cf119a23ec47d685971642358c669815f27fe1dc4a254cd19ac2034c7558227107613e46688d5899e310bc7574cd189c23f7c2cb8fd898fb034c217843119a12e362cb8b8c963f366458f85890ae6349a58fcd9901a63aac111842f106e10c4296856b163e31f4668cec508c131f6217822301a63aac41b852d0ad633440ae8d0f046e10b46788ebb1ab606dc2188c7d1076089c211858709f2357c6aa946127fd36660698d991e623cd4230547d9256242aa3dc64d271625f2a38c6510632097279ac589085e161c4d183b91e6951a692f825aa8c3235c95cc60501b60832801c109062e5182798c42f08623b16008827a9b3301146cc4ded9a6a13fc5564d9988c236646f68e4b9c963aee418821d0a5a14ec2dd4ded88c2150c217853b1bda13242c385891d5f268c1dc8f309d5710bc2188ea18cfe01a41414ded9c7239fc74e8ded021604247f8948b1e2d3a762178431257137b62179003286a37b42c38589052a3a641dc8f3e9d3300dc191818128c1392e2178431097612f4702c63100360a0a6ccc83b044e10bc21884f908e611d414140d78d6649ea069c0d71c0a034c2a18ea097931f843a54bb78112006c06140d39b323aec06984cd1d5d034e725803b0ca6035c70280d317920c1c22b890311fe22b44b1825d04be51c474e833f068a3a64762839f176d36667258bc9060e3664a3d8ea10ca600ec12f88ab1202115ca3d8ea128d23abc06b8e05098e3aac02181ef264951ee06b85491c0951a606b8e0528d213146cc8e4b17920c1ca39c6530076097c959c8ab1202115a760c66508cd3ad62d3927a9d2b15746ddc05f090d136604e86ad095d035e75a80d71d76136445292971152258c5e483071c96) (ReplayFast.packedGroup 6 0x357c15080d305be0a146d780d305be0a140778d5f00760a84191825d115622a4442887112c601d41e280d3007603bc142832304ba22ac4388075120222146ce84569b5b041c7fe4d9d898a0c8c01d8103291610b42178de71bf2042c3958139060a073438cc015004603221e2d48b085a10bc0818de702161c6c92081370e921d2c0bf838f07420f141fd8cb8878b1ce4a4582e3085a10bc1c783a1197206c42a785c103b2224446f83c528261c643a542df9abe0a8416f8de101de00ec6d78d9d1b5a3dcc1978fac9ee737cc07780d31c2a37e26d6c0d31c2a371a6cecdaf0076522c216842f1b5a367479d810b1ee63d2c39582ff060e0cec12e8f231156221409c81d30a7a3cfa6d6c03b291637cc7698dad1fee403c7b9c32f1ee60972769c42f03561ef41dc4daf81de034c0818daf1c2b013c9c64df3885a10bc395833705fd378606982870862040c16c87131be5357e15082df29160b8c0698da11f1a387c01b8d5f1ac63b4c70a8f7304ba0a1c6f04f738e36042c22180d30492108c45288ab1152249444289630a32146c92081370e921d2c3b8815f0f8e171c0d9822f10821e7c91b8987009e23a4106885b012e168a70ac0ef006e38540694ed381de0b8c6af803701a63aec7cf83371e4e3856142825d115621c403a8de18206373a03ac04f030201d26afc307065e3aea150c2df2916034c216842f24023d5c9ef87170c720c1c19a83391abe3e647c68f9f1e4e3d447578443050a3b5c15d8259114a22ac454887112c631cc6e780330542306e218871305b90a86069804f242e10b421780ef00ea306c1508387074230b41f787448543034c124842d085e30bc61c82670542228a60dc0d3086209a41c38c1a9abf10bc21693df066a0c1c218803b1bc225ec456825d28ee357a6f0c42f085a4f7c19c8335060e3d5c31c871705c638546f08eaf1ee61d2c7c38ed30fc614fc7774f878f1e10bc7c38f230342268a7c3c717060e1d2c3f0803b130a22ac4808457098a3de631586390dad3dce01d80d329260a147d64eaf885a10c41594de1a91610bc900803b085a4f7c1838f570c721c5c0698831043a3784142825d1156240422b8749098a14fc2dd900924f6132c7e94e15885e10b49ef8335060e00ec6af8fac9bc310bc21693df066a0c1c7ab871705c61d24a494d5f81a60a141438dc685bf034c216842f05120b7c01d8d5f27be0c1c6f04ddb8f2e1d226afc2df1bb600ec21e80d30cce0a242178d5f1b5e013c57788f9120623ec90b8873115a256c137807b12fa326c1c18177060e1e3c1da8e149abf00ec06986670512115447d895b1abe1a326edc2df1bb63aae01d80d3051237869d2897c9bb7522c216842f060e0cbc19482ff0e563dcc6eac41b100e153a16fc2e3085a10bc16f830727be3aec1978e1e85bf522c7c6844301a6199c1448249085a10bc21882df05fa4f7c17f81070046387c38b8639006e0ae44be8ed7114a2494451851b0d5a16547bf8dbf89ae035a16fc0d305120b7c4be8259006e387ca37833928710b7e16f8c731b9d357e37e843102060b7216fc8a712b622ac43880d30cce0a24218804f00660b7a668c66500a21a3403c850108d52bce0288fcc81a72bcc26d80d2963f01e495e868c81a7034ca1a8eaf1ef2034c58f8d5f1f6e193457984c51d56115c47c890519a237546df84d71bb6378404e86ad1a1f13842564cd1920622b40698eaf1abe3edc3268cd1052a343c4be4f7981a62c7c6af8fb70c9a334457984c51d563de476b94351b9e135c68782951efe3e1c4be809d0d5a1384a4d88a49d5f357c069803b00663abc26d8af29f9b13842354fb781a650d466880d31d563edc579883b044e20a410a84db09ba135c30784fb1f9a3f9424f84e11a69357e7ec8d5f15e6523ca4c549d8cca1a32a4dc9050959357e6af8af32933136c7305225a44a12b26afccd11d0a10c4069842f04fa09ec32f80490c962bcc262943508ae23ec4ad8db529323964a4d86fd0d121e3c1d983071abd526e21882d8a93323ec4ad890310e610bc14b8e0500f6326c1d08bd0a92f1e3c1dc5495821604daa49c42f1e96480477e4e9da5660972579c0d31d3a2bcaa47c03b006a36d2a46c1ed0191513665e838f1a153ff6085842d085e522c182872b1ff9511e084810b1caa522c73c5441864a09729c6c03508aa4a4c03c538b8a5616f27b7c78f25f53cd6430890a91771ab445d92b49c0b0a5c01a890311f621cc4ad807b071e326a6e5c6310dad2c7e216842f08620acc70282b095e72c7c5798d259a4a19343258e609a4b3e643298e8495e72c7c0698af3286a34926b1c43105ad34967558fb71f32089c217843104f609f400d863105b249c425f8fe5093e3f3427084c71a4935560858c8983a604e2579c0d3163e32245798d0f1b96034c58f8d630f1e10bc218943504fa197c6aa8f35052a1d8c6fc4f3580764e326aac43101a610bc13e8627286a2c7c7cf8dcf0eba0a546aa4d638f1e10bc218943504fa3cd432f8d631b9e3c1414a938b19e1358e01d8d632719372e0698b1f1912343ca238f6f1a1e32245798d631f61366648084549ac700ec21e8247085a10bc218829504f609f4a1a8f351ac6004400d86270c62370c15c871d1b7e372c452885d11461ab46cc4dcb885a10c415c8dbf130a372c36b84170191)))) (q (q (ReplayFast.packedGroup 6 0x34c36c8f9f0e3a32e414482871f32373c0818c1a8db310b41a0943e854b3c140698e1f1baa0d547938109062e00dc7a88de1113a184c30a946f1dae0aec1df825705d6098c46686d9054937867828e1f02120c5c01b88ab110a04dc0bb842f07620ee43b1834e9bab034c2188dd5050e51dc6e74dd5806e0c5c0848daf1f3e14bc29e8f8d1f261c8c17488cf110a24b409c826703a6165c7a882b91efd36be328871d04ba0ba494b88a4916336bc452825d0c2a184417488b104d536be90b92971b5d32e601b8651197209726dac86711d531ce6398df8997708cc9d44cb9885a22ac454888512c604e4691874a98e3384478f832f16b7194c7554aed86320c5c72242b990062622133c1130e46146a132c0d3049210b4218826704ca228442d86a901260ae24c4c65b09ae25ee35986d6913b034c218825d036b0a246f082d682f70fbc61240d791ea2622003c0751caa398400380d702f622746ff8e5d0626034c216842f086251bc72783bf18e206d4642489d80ea398400380d702f6396472a889d1cba0c54a338e8a913b10b406b8e5d00ea3954730800702f651bc72783bf085e3214069843104e331c40dac263177d05ee72a81b51bfe379c72c83431d16193c1838e5d02f60efc38e82eb119e233494b892d0db225cc3a587e10fc639fc0f78271256a39b46df85950b4e146c73c41b59caa085410e8129069e06d429e81f48c2f135475a454b846e10ea272c8490f36262447a843a8613212421d41b59cba51bc72783bf036a1da4138c42d04e22dcc2028b6a84e310b4201840f19cd06d62168b4f18721da40bfc4071885035e03a8e551cc2001c72c842d02fe035c6108dfe81af05fc08481b512f25214745871d0636035a0dac42d110a06d4a1f8e8a836b10b44a681cd083105fe2168307067e0d046ff8e8b021200e438e80d712f2221409c81cd02fe107a06bc64f007210b43a587e1083e07340f981391cfe220c47f80d708ad05fe745871d0c9e00e4084830707ce10f46ca80d308461f843a5946f12e625e44bd8e4f252e221448082e905d604e409b845702ba0f0c117805310ce22440ec80d7899a39ca029c249012a014c007409f885a10bc6428c8707da2d6a003ce5501a60d54418821d000e18543278e8b28de393ca1e809f02fe06d46ff85391cf2152c0898f731cfe16ec17480d7119e39b449685970a3506d60848039026e4a7c174417fa8de393c0698355085a10bc0bb83a115da32e414d8c2e813f51bc727842d013e0efc72e88030836107c1a281cd1bfe042401c930a813f10b42178c850ec632ea003ce55013e37fc003842d060e0c246108e5c800f37fc003817b822614c473c40079bfe39cc003817b0a8a3a2a0bdc0d306aa1c7417488cf252e24b4480897308ae05ec26684c70a3639fc7368e790b4e36fa003d48f0a8a3a2c7ab80d306aa1c74003929712e61d243cb8e85093a0684047417b8e96170c29f8e7e813f39540698355021200e418686171cf23d5c04f813710fe4a5c174871d0a5e3a2a04fc30d0072042406983551b2a05fc0bd81811b6a00f40da8eaf1ce6124c7338057013d06d66ca804900be399c739809f81a619b421e82490846115447c885d242e4a5c42d846b04e20b9c0da84e109ca0a7c04f889c9b5f09ac30d82e89b5b1da420f4617861a00e408480d306aa1c8c17488cf125a240428d84570b2a131473984c701ae39b203ac42d085e01d430b8e611b5e0c1c6ea8e8b067a1cac6f9833b1bfe0c1472c8dad002a008c75d80c11eaf034c07781031b6a013c145938c9d77196c6ff8039042a08740e681f50272200426e888311fe115c36b8e730d66131c7364eaf82ee06040448db49bab01d46ea8de7a8de393a6eac0751cc2185c6d78dd5085a10bc1828107291639e438d8f7300ea522c73c871b0c2e36bc1838e611baa3d5c6ff842d085e0c1400a8107004600e47578dbf0b2a146c49788871bcd3abe7368eaf11fe491c2638e729d5f00e44418de7827207340644dd5a91639e438d8307087a18e43158eaf1c9e379c7b98ebb0e9625cc492851b0b2a49ec73686ad1ba93aeea458e790e3618e47578e4f1d763dce26284dd09ae39fc736809d0d5a165c28d921d095d379ea458e790e360c1c00294471bfe0ce472e8de711fe258c3a587e10fc639fc26e8f789bcf18e43158e790e360c1c21e8457098a379c3a58ebb8fc23de26f3c97300863abc7278831043a37543568e6d014e035c2dd81ef0191375606982491146199c74287130da536bea45842d085e0bf49ef82ff002a008c3958daf085a37526d7ce8b1cf239846ff80390e2e085410e8e5d065a36bc7bc84dd1cfe07d43f181d316d136be41888290fc220243a584dd12f2032444281cd2481367690b826c9abf06045b8461780ea185c3278e608c2f01d4a45842d085e3984745872b060a0bfc19e81071cf237fc01c864b0c2a185c0698249085a10bc395830505fe0074183833b1cba3a14a378e4f1abe21fc49285190a3615442ca8dbf1cda027442d804f00ae36d47338673092a121a6afc13903a614f473f407585c6034c03a86530ca23aec7cf8307066e0cec19e946f1e4e3d4470f8ed7050a00dc6d682bb04ae22ac442813903a614f47c9407580ea358a5dbc015004603121e2c01b01890b7e01e8bb68543005401180c280eb) (q (ReplayFast.packedGroup 6 0x3e647e88ffb02163aec59a4dcb8c4e372a59acf49200e14ec7ce803909ba404c3038609166a491c0e689030bfa221c4038137065a3dc27a4cafb1fca3d247ce865d0b1248e27a4cfe50b823e647e88afb0c0e11342658ff1029e329c7a490129fcb17048098afb098a136c7ce864f1fe23a2401d845711fe258c7fb8f499fca3d227fbcafb029e052c7cc8fd10c0e18247fb8f1d1f0e3fec2cb8cae9fef1c743a587e10fc610847b84ff19f3a404c30586091c86153c01c92470896114c4818f1d110e042418d81369fd7017c24784829fcb0c947444f4983463d227ecc3bd29013f4e07782d69f6f14c47214fad854a240a7ccc6091b7d3e36304860d01621afc2614f638e560c0a79fc883164f23fc2284afb95f614fc721853d202614ac7fd810b0a763e7401c8b27098a491c481888715fa04da79dc01b01813c3e1c1826a9da7134c7e84b358a7e14ec295853d1c863e747fd90130072491c0858ed2964f182457d8607164e1f842fe81cd0a7e14ec295853d1c863e747fd90130072193c0858b2da60e04ca06cc0d501b2216a593cb270a7e2bea593c6090c1a3c3c7368fd11e762cd459684a3164d3cee7218afb1002201c8098f71065a404c57d853b0a563e747fd80390c9e042c38d8f3a9e1f137457dc60715f62cec7c68f3f200e181c3048afb16663c3c10b821f1ec63dc40fa840b06863c4a7c9d3790fcd3d8e80386070c122bec5998f0f1e7e0d04744865b1e2607b472183171e3a1cac3da876c9e7f401c303860915f62ccc79f8e4303da3d8a7c6c60715cd3d8e7b18f1320263dc41958e889ec73cfc72190070c0e182457d815516653cfe80990070c0e182457d8b33039a3c3c10b821f025207d479f830706663c7474481090e3a00dc328813110fe221494b897905d21d241a994969e7f404c7898afd865e3a2257dce8915f6390c79f86071ec6404c1978afc9ec7200c7b14f878c16182473f4f738c1618243068481090618c400d84c295f73d8c4018f3f1ee63a2480386092026010c6df81591fa2046c08c8ffb1e3a165c18c8afa9eff0f2420c4f7383da3d8e7b1882f104e15144044f69850e506a7b1cf71200e181c10b821f1c8607d40e98aca9e7f3c3c41788271e7e3d5e3b488089e7f0c1c3f0833310060cfc78e90131c863a24084871d0ca200dc79dc1371e2f4bc43a54f0f904e20d47a48f0f0f7e181c59c8b0d073e2b6a787d0070c0e18247878f131e2e1da4599cacb1666171c59d4f179e1e3c4c7a48217043e3c5c78dc15503e93c5e112883506760dd43038b0d160a0e243b18b389e27181c57e4f0f9e923a2419185451c853c067368fd09dfb036c9c74eef9cfe153a774c4931ccd3b4e95681329d77131c7f44eb5909610d2757c11b0a513aae4b1895c9d170d741d84e7f8896114a73cc587077539ce197825c9cdb1824306928a9ccf017c2414e5d810a0b8272ac7dd03920f8a727c8450f8e4dea71fc3e9063649d2390c7210f920baa71cc069268938ae20992c29c3f213c92c4e1b82121c7418d8137253e0baa708d3c50d19382e42a93229bff0ef415b4df980ae09b26f9c2c92509379e6f38319063640526f3d017065e40826e7c6b51b9d378633984849bab24b44674dcf87920ada6e1c7d10b6d36b635a86d699731ad43694c8d85924faa63cc7870c8931de319828098e31acc25f4c338c624a1260dc6bf098106a60d4819704552bce20a830295db1994028846a919b199457948b186ba0a0244ec66727c52016332868e85cf0d7418042a5910e04da138c78b27f9099601d825e836b4c3422b409f800e01d415281b505ce201404f8311062e386a04fc8050ca600ec04f8e1b113a042445288ab124a2214480813908ae14bc29e8f6311623da204fc8050ca600ec069842f113a22944558925110a240422b8265013e0d541388109027204dc0bb9465183509c6069842d086251bc70583bf04e1099601d8653113a22ac44288a5116e22b4402826528de382c15d83bf256a38ac418821d0a5e14f42dd8dbe84cb1da494b843d0862042409c81d30a7a14bc7f8872305d60ba41df83fb07da3bbc1328c78900b194c01d8e111e020ca444e88ab110a31c40e9853d1e2d027e2168215043a10bc04f42e7919a0b9a04fc09f190a321c0fa85f907de3232173c65300764e9444e41b5854a001c03a81b505ce0d344668c331152258c45588850ca600ec216842f15da106420d81cd0fc204e409d810902ee3c7c77e8aff0f1e1d32173c42d05ce0c1ca1f42e78ca600ec61988ab1202115c17388051c72132c15c8e2a85cf00ec61988ab110a51bc21682e718e207346d6841898e304e4085852f1e2530ce329803b11390b9e08486530076034c45288ab252e249444289010272115c60d8355050a0b9c1744c1b8a5e14f479d8f3f1163171413342e78e46042406988b105ce20c410e842f0a5e14f42dd8ff11dd2171414d8c32836b001c1528653007601d406986d9119a2bb45ad81b51e2e31c478d8ed31b860a1c12e88ab1202115c2668f0e836b1b640da8c1a98e710dc06b879a98372d6c80486530076034c7f584cd08ae240c456825d050e31ca0dac10903692d6e2168c7695db23342188b5b257e38fa0dac71d01a610c40da8cb8919b2bb4708832f1e3d0a96003807501a63c1470f8dd506aa3c9c1528109062e) (ReplayFast.packedGroup 6 0x2f5e08181a117ad24fe0cf810317ad18960298e030c9a18942a08e230076115448188ad1a1e24fc12e829305120a5470b8e091b6650d602e803d1fa3040c765c1ab010d343e0298fbb1c06193431285411c4600ec22a88fb12b61e3c34782930f6a385a49fc3070c1236fc71785411c46193401d845511f2249468784dd1c7a24fc26288ff128e240c456865b105e087c76592af0eda096c70e86c505260a24a2383111c2e38241f18e1306ba0bfa49fc7290e5624fa765c3070cb64abc3b68e1d0fc20c442048e130ba63e1c2cb8e369a1f19342a08e230076115447d895b120622b447c89050cb618246df8e2f1f76182c3068d0f0c421c5c7658e0f013a38cc26384ad09c238a49688e091fa2326c12d825d0f1e0aec18392af1c394d1632e804528f1343e3048dbf1c5e110432682471f7623e447d88a312b61ab47658e0e8c4b3924a1a86091b7e38bc22080531c0619341238fbb1c6650e4711865d008a136c2309467129e18944ad89151d96383c04e8e2f0a76122c9a28d0f1c513b2e3268fbb0d6a511c76586d2a8cf18246df8e2f0d521ab470780a5056a1b4ca32c2d5018950e6a1a86091b7e38bc220864d048e3eec01d84c708ae23e448188a3115a1aa43568e0f014a0adca23825d06320caca1c8e12a88f0a244a08e08a87f182430680a7098550f6304860d09a24a2aa1cc3c91c3950d630586090e361c7471b8e7f1c254ea638d8feea71f165c799538587264dee0c2888f086d4d1671e84c91c5d4c2e9e28c9aa5e33b849688e92a59b008c0ac4b79809e2de294fc2e10d96108293ac5890115496608c8158a4af044c175501789c22bf2809c667009e0a3c136500f8c9a495a804c64b08ad401e19f84209ffb1ad415b4ffb86aa3a927fbc6ad11453fc633386651fd739349688e6a9fd306ac2c94fd18512380a7ddc60b0c1a199c3328e0925a238a27dbc6090c1a3e762708d329ee7182c30686670cca3ab49688fa69ee322240c444658a26119442d4ee98c1618347744f1d8c960a543474f1789c239da780c60b0c1a199c3328ef79d4a4b447be459d88c6127a2cdc59d0b3649f275dc05d01193abe74b83191c99390e305860d1d924b447df4df78c1618247574dab82320c0a6c4c60b0c1a199c3328b919d7e4b447da4b2790063db257dc6b50da124fe71b8e130e3f165c13344af877e4ad219ec72b02320cf41814265833e2f5a04dc65304c9026600a92cc812f1acc26140539fd22e447ce80970a8a390c01c853d200e362422888f9124a24142978ffb0216014c7cc8fd10b2e138428d86210951014e49f860d0c163eec9688ec3049223fc4a388f9124a24144818afb164e057c5c88f9d012e151472180390a7a401c6c4852f1ff6042c21e8dab0bfe146c310871f0ab624e40298fd1095212bc06c809b113208bc2e640538c1a182c9688ec304922bec593815f17223e7404b85451c8600e42978ffb021610f46d585ff1f1a3dcc77b849300a637dc0be804f11320264007493f812e14f4803852f127e3fea593c6091d762e447ce80970a8a390c01c853d200e36242978ffb0216165c28b892b164d3b4e303860909ba20042fe4ebb9b7e3f426c4cb911f3a13142658f009723150404b4afd80ae19b423549438e363c5c920409792863e7404b84c51cda3aec7e849439fd2025c26286090c1a4a2c7e884c90a76401a04bc0971f3a14ec803852d1ff6136c7f486090c1a4a2c7e885970c1218346ab84e11f76122c69448e78c12183427085971721025e80980970072390c2988ffb0e36001432786090c1a14fc803844f11f2249428d85971fa2135c9454097a026193c22b88ff12c6239c38d8943012e2bf43a44991893e164a04bcafb2026239c4a181290a1e362422686070a9e025c39f812d132235a42fc8b8e9323181c2fa85f717351aae2698e6c812f1704303860b15f605dc3c7871b0c9e115c47c8925021614642c9877102be23fc4b18903110e24146d585ff0c1249043a581cd045e1f843e388410bfa025c3cf8181074237dc2498fe91f763b4c303860d09c2345a04bc1b3130e25fc474820d12a2264404b84e90d5612b24a1c8e71b123dc449fc5971f323f42473cd892026193c22b88ff12c623e494b890315f636ac30585ff0c123fec22584531e3a3edc390c71d110e193c21e831b129a04243a58749045e06cc39082eb05d2171c2d083fb02ba24fc4a188d511ce22649ff805327093626809864f08ae23fc4b18903110e23e494b843d15f636ac30586091b123fec22584531e3a093438e852b200e14c4721831b129a04243a4822f039e0ba47f2c6070c1617fc304860d1af635bc0b0940901b221d649a88749b13404c327845711f2249438d851b0216390c6c4853f200d3dc6803853f1c853626809864f08ae23e4492871b0a36042c72182671e3a23fc4b186070c1236243a587e31ee20ce46574d898c9e115c47f86070c123f9439f8feb0b0e36227f5c6070c1235027f2c9470b953d263c785929d13017c94d4b358c1618347f54afb966a2bec2a08f9c95f72cd47cc8fd10a8a14f472190070072132c57d84570ca63a2257dcb350a5e3fec7cc8fd10a7a401c2cb85451c8600e40858afb0b1623e44818925110e146c09b81330e2e0c1c0e992af1ee12cd67a490070a7e3d24803852b1c863d24803853b1f3a))) (q (ReplayFast.packedGroup 6 0x3aa46afc05d116133c63ad8420910321b4440489f806e04da431cf5925a23a7a17dcf0b25a23a5a135c6670cca09944318f8704d614dc17d80311142042c44f48a18c16183475c92d11f5d0bee17d885f8d06343a17dc68310be0bec312485f8cce19941328e430f2e09ac29b82970062060444f800d10be01ea135c6670cca0994308861b104e181c30588350d060bec7dd88a104d633c472187bf0f2e164c24c92fb1e0133c64318f870cca3ba47d782fb1f762284085866704ca184430d85411e0233c445288ab124a2214480851b0272115c2e2853d1b1133c645086111fe232ae149825c925b181c3068ca8917300f4046426b90c63e1c3328ee91f5e0bec7dd88a10216199c132861102ee04dc441888511fe25e445c8e430a8209aa45cc6110c36376a450c0371fe1218e333866504ca197c112883506ea0bec7dd88631d52228401892cb1bb12286333866504ca0bec7dd88631d52089441a83750cbe4b2c17d8fbb0cca199c13288631e16042429b889f8302199433386110c36357c09b8f01110a15044bc88699bb6390a431c6670c22197c305860d25a212047748e971b7a122c084818116e23c0229bc60b0c1a37649688dbc85f715147f886670cca0994308861b1c861e5c2a18f0100764bea154c62502320c1c1928265054e3aa41ae943a854f010c305860d25a2120474f81ed0b120562132c60b0c1a3cbc9688e9a822318246df8625008604440878d0f00a620bc112860b043e20d43068e430c92099435a80a5056e0f8419f81ed0192136c15392d11c9a0de474b8eaf1d4a1c7401d8f6f07650a9e4a08ea884cb014c72186490c4a182c30682a725a209947358fa71e163b8412384410e3a1ab445088ad0452040c6ec42a780a6390c3248e4d1d5a3aa474b8e93048e110438e86ad114222b41148ee91b790996324860b0c1a4b447358fa71e163b8412384410e3a1ab445088ad045209946ec4229852a33c2088c10f1a1e189402986090cbe187c30e86110cce19947f88e431b7e3dcc0888ea91d2e4a6c024801b00be12946de803319e222944558871120201e407782291d26027442d81131d7214dc135c4551e0108a6021882f043e1ad415b809103da0f82088c0530c16183496894770cca3c2c18c86091b7e3dcc30d8619105e087c1f28ee1013a04447ac83bf05760aa445c88b7114a2612088c33f1841043e02982290cce343c3328e430cc6198430d861d0cbe18644348625066a046430480431b7e3dcc13592190c9a091c19a8f87105e087c2ff83e327be0d746cb8eb91d523a4c74f929b013a0aec195804900be12946de82590066229445588a910c622dc4388963021e044495a82a700f601e41e080cf046a226440f87930e9109ae02180530cce1994721861d0cbe193435a8cab014a3aa415b929b0792012402f8e9f094a36f4195803304ba22ac438890100f203bc06284db15de3c02114c05310d21934312833502323e1c687882f104e18241149001008636fc7eb8ed51d920a247fb815903da07bc80688090b2e227c35a80a527da0adc16082fb240e0d4c13588b3242e24044ac868d0dfa1b4436a865d098a113c7d142fb85f60ec244fcf771f0e40042218247105e087c77d83e30d5a0aec18187171146227c452892d04b6001428d4ff7851218246df8fd71f0e4004221864d048e05dc0cf8dfd0066013c03d886b242e09b444e82c106a6481c9f687171fee3bea76ac6091b7e3f5c7c390010886010c029864d048e0cd408c882f043e09841ae8cab1c86481c9ef8efb07c618cc38b86ad03da4b2c45181591bfa21ac0bb829500663892114c6250452068c1ae8335076132c626e88070bf932ae1ae92070c722502114c625034608a2311c26d242e21aa252c289052a36f2114c8690c4a0cd41148f870c4a0464029864d1a1e4fb425281191f0e20bc413821f0c12010c6df815903de07b41f1880906061c5c31c862b0dae136c6558f670886188a655c60706560aec61446238c9a091c7ae8f550d5a00eca0344a5848e20bc41386091dda010c38d815903de07b477988091daa0cac3f18dbf094a3b8a114c8690c4a0cd408c8f871a1e20e44178229104e18241698f8d0c463ae4756804302b207bc0f68ebf10123a7c2cb832b0fc632c2311c2c110d21894687805305120cd408c8f87105e209c021815903de07b44048cab0c461c5c38d920706a6150c1358f91242e00ec9104cab8512193465592f9088252047b68f670b2e150c7aa803b2442485c492826d001a146aa40c32b0fc6150c7d88f96a5f33f2c3f18f5c995732ac7ae854306563e0c6c5c74b00764be2655c2470c0e1824252832b1eda3d9c2cb8d8a894b1104304860d0e9632c46558973094a228a434c625066a04647c38d0f00a620bc41386070c123a3c73e80431b7e39c47f888690d6a029415b83c91cbe068c0ac81ef1d0620242cb87e31b153fc6305860d1fe121a63048dbf1ce2394c356824b0c923e1c73e871b0886010c19a8119113e22844868869290248660f69218a90318246df8e7100860cd408c882f043e0f8c9ef830306a60d743198e4d290209bc1478db9033e040c043805f1cd6405c73b54818092015c94d8e6aa8f3029415a54778d6a2502a33c1ed200d399e305860d1ccd511e0818086a87321cc487541d809e5072687c5450c49) (q (ReplayFast.packedGroup 6 0xcac15381330c660aa20bec6a9287e1e4c7d341118c86390c38d844302f21a0c31280430c9a091c06a8537012a20bc413860b0c1218349688dbf1d5a044445186a90d5a3a4c05282b702fa22ac4808aef05f6152432e84db0dae032420a880882fb035429b80330c9a235c114832b02660f240be41118d06035429b80330c9a229446b832502220992321c17910bd0bee305860d1ded05e649c80d50a6e00cc14a864d0c161834525825d114a22ac4549297124a221448089631d32515c09c8d8904ca05e496882fb0266190c45089f51b4636bc2978e4293eb182c4fa8aef0a5a3df26d1d3010aad190e39182e90a3250343bc944a85f7183430592d101aa14dc7c3835d1142190c2218aef1efa150472182fb0e96146c2e3853b1f6924e608581091272228439a81329b133aa406a8537052a00cc326825d114e256c455890128ae05dc04a86070c1611543478ea50f1e122c2c94a4b860e0cbc1948323062e390c13281330e561ed4957817c90c70d741d9417d8c16183443140d59dd205f404a86831b12292c7ac8e6b0c9a035418383450682189413280371b45035601e8ee91d52017408180870116292c7ac817d01aa18cc2c892ae9b470a4c669825c94973ba4754805d02fa035431986310d0600f40818e6b010e19340bb8ea91a1e250401b893906523b8415d8a4a9b131bf46afc10305c124e63058609020e042c29488a09133200c36848758252343a434c1ed279105f606a86351c860bec774817c85f7182c304871b0e3a2284229813282fb39ac1238ea91c86192406a86330c620254341817d05f618946fb943f11423e9c22188a30f271ab44a08ee085f739ac7218649006e0cbc17d82650f2e0a4ca1b42fb9d5201747218e6b02fa4a5c19792f904f6192406a8631012a0b2477082fb12a63df2342c417018d0bee123843d11461ab4a1f8fa682fb3aa432488a511f205f401b832f04ba0a4c13289530f2505f64b988a51d52192406a86330d0618940be82a704ba00ec7be89531bb60992153c319064a04cc132835d240d05f634186251d520a4c49f826481ab3a2473580d502660a9c1328e891d521a0c342817d064a0bec312468581aa04cc1538265052619341238f871142110c7448095104e20d434188691dc221d47be943d1f4e1ab434286250a9a390c3df87970e36328c4518339114a3d6415d825890eb035409982a704ca0a4c326803b04ba22ac480803b0c9a3a24304860d08ae1314945887490d3035409982a704ca0a4c3268e891d520174127868310d2189401f8119014a00b42228f7d00760974455890108ae3e3443acfa7098e3eaa434ce8901aa04cc15382650526193401b825d11562404342879388aa3df2342c0d502663e1c45082a704ca3a2434285410e36390a342c4450526193401b825d1152258c45282471f0e22842218ea9049e025445186a90cba1914395886881ab3a24754805d044a20d417180d506ea0a0230fd297049a228c17586a91bfd035674480d48c3b00f4135c1030115035601e8ea900ba3f4204ac6830cbe199c33280d5012a14dc744826b0c4a3fc430e813306320bea30ec6830cbe199c33280950a6e3a241358625054e09949b982fb8a8a390a153ce891d5d09ae3338665012a14dc06a865f1d523fc40bec317064604cc6af8264812b035418386650cce197c3419407012a390c0be86251fe2068c0218319065604cc08c815903da0a9c7ac417d8cca199c04a826b1c8504ce305860d05f5025633286670f263c0401a8da30cc6184430d861d0c3e182c2ff860d0a8a3eec29e852f08aa362445088f90216249428c851b0b2e16647b98f8d026605f40bc855b12722264025885b012a4bc2099d43b0cce199429788a10a7a362430d94070a8a3eec08587931e0200d4308845511f2249428d85990a32240c43988870f6a368c33186070bfe04cc43a8685167150ee33386650a5e228429e8d890c36501c2a28fbb02161e4c78080350c22115447c89250a36166428c890310e6221c3da8da30cc6181c2ff81770b1204cc43a86851a9521d603e807b0462013402588750ab5501e33286670d0609949b98e431a1e1994333826501aa0c8c7f8537381aa0c947f847938d063dbc332866704d61504721426b81aa0cbc7f840d58cca199c32f868304d603547808ff71d52254c29b87931edf150c3124953835612640208eba8f2719943338f6f1c8603547808da30cc61984308861b0bfe00c47f888d7114a22ac4548925110a258c3c9852d11411e4e0858519026e146c3a4874b02be1e4c3e389529fef182c306848b09013dbe06a85411e01235e14a825c81ab3fdc01c86650cce09ac1bd8da30cc6184430d861d0c3e197c30585ff0c1a3dbc721845511f2240c492888726e64b4494d8ee9009214dc46b8e971f0e0cdc450810b0a3614645b8813910b606cc0af855b02fa24b406a8874a6e73fdc01c861104d619943338f6f1c86115447c929706f6198c30d865f1d524be4965853711ae3c2c39583370602007414048d78072115447c8925252e04245b882e902f20d6c46b852f126e22842ad8518a5f30d4c1ae8f0b02120ba27b7cff700723dbc7f84da38c1618346d192d11b2d3dbe308861b1edd3fde33286670c22186c34186251fe2151401d8e431edf4bec22a868526e53b56a27825c9d5f) (ReplayFast.packedGroup 6 0x6c04454ad87c64fd40e280c8a957017c24254a98e3a04241754e119c22115aa53cbeb081e2d0aa52c1091ded528e5d98b3d080e2e924bfc97f0f35488621e9220a427086c9094f17908a3c5a583c239160d22ee22088baa5630c9c9584ddb8c92376a6d7c3191b5d400e01b90029d330a5c74c4c918646324298dc23f26354c063379300a433048490c48d78c9a235aa50c10327cd3a2601b8e889133196c44c53098c964c2270fc42d1c3d4ae621592b8a6df06dc9b7549f8ca6524a4e2c78b1389526e2019332a01f00cc807489d851e2272a09c3fb28254d2e119934a95df10f457749938496264a4c5c247131552660719270a41f18249074ec382663b0aa49c03b08ad523ea47949314720fb44f4549387de101c4eb548f945e29241fd89d8a917106c21081bd07c95216325899ca90301142689324a8af017c24992ba9957192c01d8caaa897195c3d8849d25b150fe3378671107d37ce33a8df2a877196491c54078bc6501a1acc77306b150de2ee93c2a80f14749fec1bf0b754eae191832720594dce419882d0e6e1ba2980c6af0caa191297fc06304554bee11e80df04554be61d5827ca5e3199c136508ba1160c5c197918aa11742f418c908aa113422418c831721694226844832f23054ab6956918f065e4232956c319062e430a91ec0d305120a147a34165a5920a040b292fea433087c10e8ff1a7220c0a7f5c60d01c608aa7f2c23703093f4612784470cfe032a4e2c52f27f9270e4e189c50c892a1e1198239046e2a1a7ddc6031b053ede37886449ee7176425993d11e93183c10782130b7a20b445a4f31814a0ada78bc5c30f8e4b149fc899903ee4eaa78ac389070e2ce24a1c037065e250a780cfd71f1a3bea77bc71d05d13bd6197831b1cad3b8622b899d007636e2769c10b02123c52757c109062e2dc26c4c60b0c121ca429445478d06151c68747938e561db2321c037247a09722a3c7930a82399401b852f1f22042c3268547026603543048dbf1f0636246e986431d22515a6c4cf8b0a5e3e44231868300da127c29e8fb70b2e3e5a42fc1ed25a5151e3c9885f0a8e15047578e651e560a543da8dd30356292a2a3c7931d5e14bc06a8217043e04a46c48e651cfa50f42a38e711cee3a0c0fa899111cd362609487930a5e04cc06a8217043e0a546c48ed31ba63734a1e85471bbe37946f881f503a6239a769c541286a3caa757c2930a823992756d2ad02713a4e0858723061a2dc41c582e89b2f196c35a88989263048c498897e8f27192c297879310be00e422a8903115a365c73e82931d130c8c12e4d978f26217c01c864b08aa240c45681330a5e3cf43da8d891cfa235c183831710c63c526c4cf3d286a37aa3c9c6831a1e00e406a864b08aa23e4492890502161e4c6c4853d1d0536263048dbf1ce2165c265851b0c423c5c25447939b12365c01c864b08aa240c443810b089a04cc3c98e8916e23a460bb84528f270a4c14a813301aa118c34187931b913a2618b83290526196c099803d00ba3a247928eff08a6040c401872b011616443b64e89852a04cc06a84630d061e4a6cbc0390c96115447d895b11fe251c48188ad110e23e44928133012a1824347868d0f1e1bf46df865b1b2e37fc49c872b0eda1f844008e8906460ca44318f249d1339c474189910b2e132c2e94dff8cb64abc4018da38c721b426cbc6091b7e042c09c825d039a39c47698e831322165c74892ae9b131a0c687830701aa192c226813308c61a0c0858b7102ee3624229849e9b13181c30587630b25114e01e84529aaf228c354943e94970d041dd49919d06074c72f49399272395c1948f0292730c5c1898e5e8f2750d42a2862502161ed46dc879302ee227c183831710c637123c9d4350f6a181c305899088a70174a2342a785920ac2099c6830266189472685311d72193412380d5087e025449c8ec90e360a9c2a18ea50f26115447c853f124a228c75f86a9287e3ab4087871f1d2d0a9e49c8ec90d0604cc3128e4d054e193422980d492731a0c0998d0e88a73a6c14987971dea150c75242a780860c1c2a28ec906320cac1928e971d3e3a6c08c92188267114c75287930c96115447f89631206221c0998eb9054e3afc29e8ec91272292c1978e4c94971c6c303860924821d2c0e687e10bf924e615384dd1d7d0a9e2298ea502663ae415389391cda3ab249cc6070c12165c2658d60854f03542298ea50f26192c22a88f9124a24140998eb91272131426b8ead0b2e146c31082a70951114e0998eb90a8214ec75f812901aa3acc229943d1d59114e304860d09c2165c2648d33281e355a099c1330a5a3a92099c0d5087e192c3c9845511fe258c481888711f24a5c30586090896114c74b824d0a1e24e46cb85ff0a5614bc75f8ec906361c7409949f582ee3d2249cc60b0c12042c0848eb91cfe3a5a450c023002a03023c9c03b1c99190e19783230c863e8c76489531e9d190e18b8323060e15047528f2b1e120d743da82a983560eda153c4e11d65074627e8c0682fb00c479841799f1a20bc10f86090c1a0f8c35983030046130a099c94d25f62dc417481cf03a21c847f240d581aa0446305860d1fd5035634181790c4a035429888a081ab1a0c0bc862501aa14dc019864d048e025422186431c861c6c0888ea902fa228c45288d70452))))) (q (q (q (ReplayFast.packedGroup 6 0x44b2aded5bd051e0a5486755bda23a0a1c8a655bb809e4982ab9c64d24c300cc930825c80fb267401a807c99c700e493347458e361d1261dcc3b16ed2db65b68b75188a0fdc66f4acb959655ca61dcce307ee311a5b6cb6d08060fb461d4b6d96a60fac5b655b988260f8aa90d5210b2556de00b8025019156d611b8b169e2b47d46a44cdb9e2a336c1d08b04ab6708dc1198ac6ab63212c21d55af8ca64dc21abc77306ad56b60848dae8e0f212c383523f882e20b4412923e99b333641c38b36ab3f05541a84933926622f415e54b1a9621c0a4ddc3a1071226ea5b7d59f16de0fac5aa55ab90961c0aad4c8251066569e3ae87beab4b212c38195a392e24cc2ad0c29b22ad567e20183ed187d567605a80bb2429551e0e5822aa5874b6caa392c2a393472426684c9237147268e484c7237d2b2e11b82331595566eacd83ef080e2dbaacdccfd07da2e6a9b7c5210b254d062e193408b431f1c0d985c70b41336e78a8cdaa68321141f7936f26824c5aaaac05704dd48ce0af9233024549f6301877124f94e0eaaa9382ab3317ac40453478bba4d1aac3c8492b0d565e27f8d74a8671cfc4208239072a50ccacac0d70245564e19490bc951f08dc1178a8eab231abc367558f823254faac6c1e9048953ae3b9838929d511be02b846eab1700f40445469a8d201eaac4c017004a030a92bc71d24ad561e4208d20ab0b0b9466a5583909210daac0cb7719c60fec690557fa3160c4488f557da1fe45d418c91d2aaf70fbc5b655798cee12229c5d38b0b7d236630188d8aaef1cac180557581c613d268ec8491a3953ae42494eaa9db037c03551f7909253b2663cd091a9e0e8458c4a478cee120250dc0df02de01aa4dfc15f02ba331a4dcc9bf23ee328c1d089b8937f286c523839b137d55ce586822f16ed4dee0af937aaae3192ca5c556f9092212c6a7556d9a3a345c27e8d1098871004621554b84660ffcaa593a7a74e0752ab5c0a3014208aaab4c06309091ae635c82b4aacf127c2be8488aacb077c064556385da38ac10c8374aac3143ca0c555f8022006c06455098ed25422aaed0a5099242aaaadc5ed284917ce2f99424aab3170c9625557a81655569049316aaa724dc4795551905a209426e8808a96b104417a94b4aa4f178ca9354e182ba1dcca70554f8b82153aaa6c4db093d552e11983ff086d550e31986390df5075e09683ff045e10dc47788f3111a22540eb55138726328a91fc7692a250fa61f48b4b07da308a5a7c83b105a20e441986e9247e0944129954287d30ffc1f48b4eaa930dd41b9816f2509551e0e282b4aa87550c1bc55458ade1214138554384320f92aa0c523096616da796c12d1e5954fe0218158aa7b1abc368553b837a104417683e0aa73093c1298372aa6f1ae4a3c41d783ae0612a9ac66f0d3954ce35786d2aa6300cc930900e9f6f1bd47db552f85ea0f82a96c019004e032261bc387186d54ae1c9937a8f431e844775529881a2d42a93c52327f94dee11b937aaa4b1ce4091537b825a0ffc9bd54bb84a6112c39a86449413281c5048644a7ab0794064480d871252ea3d0c77902c220b4419893511aa15649ea850f05c61cda3cec7a1101a1e72a91c0a90569492e4208405046e492ca9150e182be43824abc9572589548e20283a1133d1676036859caa2f260c4bb873f2a2d5486296856aaa3f101c5aa48d98f922362a8ec5e7268d3cb6796879aaa370bb4924551982e60de2a8ac1610ab153be11a8a94a55b137436a5089a55a4224a8a9122a117422c88f906f0636438aa1cc05128ba50e403c41dd83ba53baa8bc7e710261e6aa8ac31b065e439246cc4290ef22364a0655138bf22022a88c2ed1c55543e1768e2b2a1b08641bc550b82ba0d624c0c977130142269569070a0db4224836488b845e222c0c25509882e2022a83c99f26f24b1295ec051257a5272a82c0f102e90aae45b82aaa497492c4765233a4660622a81c51d0b2511be336846eaa0300cc807805124c153fe0c492330f3553f60b983769b3b367445254fb803a02226fcc66d1bf1538e09094e29bcf08cc203899e927b24f447648978366225c96241ff8f7a1a920eecde7203a0c5c81e41db87920d320c5c1db03ee07720c3c18b03f2061a0ebc1ff03ad4f169e2844ea6db164c295856aa2272124870c23726d941b6889906d06364382a6ac0a329a953e656a812d168953de0e483e4a9eb01a494254f386821ed41dd407da52601f2a69c06529a553c602794b8915f199c80988af0d1953be6f3902ca85f212411b942ea9db08dca75c43729d3035c3cf54e78e7e048aa72c0670ac6121aa71c3cb0605538644688d513060d640c2831b0f35188e336862300f1537e420873f0f355376009801b0119536e3b9815d24f93cee0088f3aa9b30e4c5d254d780225342a6ac1e30181530602194c0a9a70d8c14054d18146078c06454cf848a08aaa57c013295d5336028938ca85f4ffca178436a9970f3c15b54c982320c02a63c1f3018d53160788158a98717e406352bda57a01e2a60c1ed02b2008c06054bf823e14a2a5ec14f06a152ee3b9879ea97300d4a5c4de1892a017c6f054b980f252de949899ca96b06f41f054b389aa4a0aa58c98312d1310e39f839523390fd61fa840107d2310a1facc3907ea312a4bfc0a50189234e469897ea95f) (q (ReplayFast.packedGroup 6 0x194c1438e14ac27150c7d056118e460ba29f0c4cf24f13816333804f11f2381490b93e2a54f1bb495393ea9bdb37b469550df885e1e0441f4c1b8162306a34cc06921bd1a5634c86950c891dfe3bf87bea3e7005c01280c4a10f47cc14147318e620cbc18c9086a1bf19fc242506b87a24f82398d06b0636437a396c7310e5a20fab07c783107e1cc42b5560da93e23f428252098cea0a021e3d209078d23f649088fcac171c9c392883eab2b08e4424959508750766118840f03b155063ea9540ac131f4c1f25607847258162028438ac0701cc2c48b30ac0305040a892e2a627036c98955ff8caa1a72afec77d0ef61912afdc6b51e6157e642992ed0ef61d3c3df40f7847203daaf8c7710f3d4ec61d786a4a573088427c40f7a65e03da447c2dd01da1be4af884f68b3f223cad8442b8dce10ac30088ef11e623ac49a92b912a2167c2ac456786b6038c37688b52932183411e80bd0ace18343768a251b7e213c9a295f88acf20dc33d86b323fa49ec1158567241d289642789a7107e1f4493d48bf885e0ee44d1923d1cb10d6e36086ed0d96038c45a835b241e49ea1add499088e11cc363835b01961b04322884f0dda1b2c07188b50c1a1cb441f95fb24f50d6e42786ed047a1c4c16a949929ea1b2c07188b50d8247f42398471276218342f980250982483c2f387d12bf608ac41f89f709260b543b7815b0c8200a428787a106f60d9c0ba878d075e252c1f3835b117e287c5038a1184aa0afa1adc93511aa15645128a1104c60d6aafdd20f109e14b4afcd20f013e14e40f692e48acf159c0338486abef101c65d55f58902291c9bbc67b107d051ea1f869c827b051c09e843125c608ac0dd9376abe7093c16955f1a4060b4a9c3d38706f1308e6118bfa80c7018c24155ef847210e2af6d32f01e957ae0b381ac826348ec09842f78c7e190417b802cabd318ec31686d081af035c21a559b994a309c622840118b13296acd8c97080a3292acdc3fd081634329a7c6e10e0d03e69a780f8ab03052c0fa54338c4e18c43684c2397862fc45fc8a9328662f820bdcc2302f630aaa74c05f01154fc6a74843a9b1f1ac436842c58eb61efa0fdc6990d2a032a09dc3eb0536212c371813b058a07ec10093f08277231446188e111d60f1c0fb9330826b151c02940058276001409a41ff8e2607fa3d4c6550c621ac43d4869e96830fbc5a04b05873a0e145824bd996862fac1fd8bd89b0f566cac04b979b0e363c2e38b96928719444a155b98fa656e2547c235151d34764238d1caa170e3ca8548d78066235aa93c7d52a4d52d63eb94b4aa3b1f44a8e54fd8f1653f2a7ac67f29e91a9e20a86a68b3718042cd522f888e48ba232c43f08c94e76218939ca6eb4f649ba55e78ed20d42ae6c6f90dda0b6265ed5cd2bce0e341cf8cbcabcf33341c28d0aab7b1c34ade55e58d0e3522aefc7690699344e2b585929807201c40083509617300c58595df1a252c2e1cf83a31615578e8d69137051243c2af0c62b2a6545368a6828522394346146829321a144f689e828921ed44e689c91b3051243caaefc39d1649577600a801d0119576e01e932589aa4c92aecc5710771575e0c4888f086557563298e9d80763a72ae9c5870771574629f834e83a3303c0e88bfe8ecf040c3b3533f814e135c0644b7f873e2ce25becb7f170e13f45be5035a06a4cfc14a828722a15716ae295b0ab9f33041c58b0cab9b2f845fc838917a5572e5f08bf907422b52ae4c2ed25b5571e29d880898771934028926096df2dbc61d55c592e256aaae1cbe7168e100c5d7555197c22e9c2018b448e0f4cc44b887069643027459052e9a5d231c281ad03520520a2483055478cba54ca99fd121051e43428a0d21125b9434e04d865300764e9280fd01f077140de085864f16e140be327912298072b5c60183a117c51d9e3878766a0570d4480fc35d069d1e863d0902f2056407c1469022a05f40bc1498285206d40be81790468f431e8414b828b0522434a3d0c7a121920a3c87a47a1852a0a1c89d46798cf24a123b3c7670f4204148a0866f0b0e1a7a8a0d53322821be416c514189b61e8407e84dd09ae02d405e86af0ed2127c33b84472aa2104c8a0855d2af2007c99f9546a05f0a2481755c185124bc28a0c413093e20b42db91412a8f20ec41c801d00ce551aaddc2872b751d9e08280fd0f420b6416686f92b82105c3b355c18d9a197432a849f2abe45062b79578a1971c6c3a55031a196415481282892061432e8a09105051e432a8a0c287052a4502488c911095956fe1f58ceaab7b19bcad4c6550d41569614a92608ecf20b44128767101218bc316862b107620e49cd80b9016607bc0f2834f0456047490a8304a63f2fb45fb84fd17dd3c5678a8d2aa06740cc98f53af99fe0e745885033a75e40cc81353af85160a44867531fa26e43c41439042a47f0ee41999518a25b1bc493d9574a1b356f49d75033850a40ca3d0d0d909b61c3c36687692aa20b6437b86a109ba2094082931f247e44b4ad4858b075615c41bd833f1596153c2258a551a0e35246648d390de61e84ad8512d8e1e0f9c36d8bf51a0e352c6a4912d170943664128105263e48fc38786db21b21be46958c531a0e35245c291f508064d7a896c2330d0e569286cc70f05b1431686c828f052a431286cd0d9050e) (ReplayFast.packedGroup 6 0x121c07781050b1256ec1158ea306c605d26f4c0432bb536de183832b065e0c647a98e211e0e25160f681a32b1d24a66d085ff11ae08a4183832b065e3c1c7a98e2102320c0c1e5804303da25d2436c49310d914567ca86290c0a18043018db71f1e1c6c28a89271252247c48a89450a0a172c37e87e10daa135c6998df31f0136de6db84d71b7e147408a4db79f0218a430286011a663b6404e8d95095603bc489891f0a0d34ce302860128f23cc427b8cb51ade16046994d958c0a180404e84ab1226247cb0c4d6b814e259e02180c48c43135c080c0a70189000e08d89670202000c2668e810c8e00ec7238ff30a6238ec1978455120622b4b0b825d11ae3d041448def286a3af22e6c03b1f663b0442e9220800718a432386050c02113c47c88fb10ba485c482891f1d8214142e684a1095612a4001800b012602743108d6b1b2a3b7c15a8941058257047534d958c8e391c3148d951dd60ad44a082c12b823ada6cac6290a6215744c58cb5056e383419795d50d0e499a4c5c6010c06262a6b5c6050c8e113c47c885d1d8218a430086031cd23804728855d056e0ad465a84f71ad517362e68db71cd117363238de91b2a380426b85cc9c0339ec309930d089d1736300803b293e3be472388ff01de3fcc4a385cd039a031a6fdc32f11ad37a67378db79df258847ba4d958c02180c2ae811510f212cc4c5cd370b0235ea43cc6050c0634c42c08d6c822b180c69385811ab9040643c89670236191c4c58e470c2600bc01a8039124e24ac48388ff1d82113c26284c70c5e18b431485ff1b2a36dc7008e691cde017c0f780a7296600b408a8100931721e42958e7a92df23f4282487992ce046c6fd84c7098a191c01d8e470c5237a436a86fd1c6a031c0e681ef13160cbc01d860503fa081c1058455120623ec44388ad123e25bcb0b88d70a1621e40794e358dfa191c01d860501de142c48f88fb08a937a66fd84c7098a201ca6186471d0e191c01d8e470c52185c7b28103065638d46f44e8780763d6c081832b1bba38d69d288d69bf73be47ba80ef0dfa137436a80c71b7718042f3931d1ac1259e08d8dfb0caa259a4c5ce2d0c2e38d24b7c32f0009259e323881d0c0a180410181fd102237d47d09005099a26746dd88f9120623fc47d80ef120a22b44a3891f0b9617342828e870e061f8c0e6896f12ce031c44a88bd09ae07547e7898b0956027415e4fa18c8e00d4723852b1ff13d3630285a71f9e131c4ce88fb123e141c28280ef0dfa137406385e70da937ee6fd811a9d1b0b0416d4dfb8c8e3a1c01d8e471bf63be47ba806d103a07f410588110e0625bc43d80f29bf713346fd4e878caa3a1a6fdc4c71bf5391e22a930d0c2537ee3148655200a3f3c30b8ff89b77181428388fd91fa113a436c6271b7615cca55805f1b4218bc316886d2b16038c059823d251121b63138dbb0aba3e3ca5594e51b4217fc43686030e36180428a8929122a18a430284c509ae3e0427b94791be712a4490c6ad1db121b6081803d01860b7c0d3956a820300f493d84ef014e16ac11581010185184e38d86010c06145228bc05d1be5119e38d86010c06249428a411b88ce046c72386010c06184c7d08039099a131c8058fd50d66185c7ff810b0a2e24ac47f84550ca63a32309c467098a51fc309865d08ce131491c4613a022046c723852d1ffe184ca2e46598cba1264a414613a8fa584a233c4672c4a37ea233c9211e9a58747d0811b1c8e18143009325202258b428286fd1d1a0a44b15890f1232119c43688a71d12184c25493e11fa9119e32c817d1f7a1234233562d92423d34b1682911d1958b64918873123a2414992901112423d3408d8e47030200c4b0e8fa10c0a18040be807b1f7a002c24684ab287613447ea562b90e60a440be8fbd2c5312349a256278142029c45a532592423d3414b961d1f42136c9a292658b022ffa490d61d1f4224848089265123a2174a2e9344a4cb58747d086050c02180c28285070dfa03bc32e84db268a583436a86d30b021f3c6b094071ab93b1e2459344924358747d086051d8e242449087bd0a0a1bf4a3a4ec7ac4a37ecb0e8fa10c0a180c992961d1f42196430187bd25b21a8c763867324ca3ef2233c4670d4219cc7de4ec18c0a180c7605625ac3a3e84b11c49926895876b0e949f1d195876302961cac431bf4b0fc0ef05c1587647d961b923e141c0779619a5e61412b0bc2931d11119e302860308ce197c3505615a61a584e30086030216145a992c48d2649583626d80c6a8bb180c24c848b1bf651747de53259f7a174602884688237584c30286031d1a194c9928dfb02363ef4028846910ba23e42e8899cabb707b499f4ef98c0a576a08dc11b0ba3131c77c8fd482373a349928dfb0ba23b1c0348447049e1814300949f11f224144928043023600b404980a709563f5208dc6010c06041c08d85171ffd3be6266900b00863be2992d325007e3a34302949f11f223ec42e891f0a0e03bc0d080870c0a180c024805f08d23ef2aedd49f11fa141a992c4cd098e402c7ea81ef2bb53dd6302960c9df307bc99245d1809e0a1c3298e1501de174477c93708ba33be4aea83070ba13be626284cd2c2a031a2e8c653006a180422b890311fe21cc4a3807b02ee53047ba84090576102c77c85d125a658560f7900a9c2b))) (q (ReplayFast.packedGroup 6 0x112429f85e30bc212a4489835b1b2217fc92285610b9a5264ac4435b8a16046c1ad864f1171244e08d835b0a7e00bc285864f1c8222e601c8e468953000c367435b8ade178c2b88573121616ac2d485a70d66112401780031ff2244c1ad869d2a6a19cc254435b8892244c6d385ff06b603bc45c491394aa173245cc6ed117212a21adcda70e220d6a485c6b30bbe4a0a285c5df0c0a15b42b78d350bc21acc00186cf00061124359802f0b5615b429d8f9b0ade29542e68da10bc615c42b985ff0dda142c25480ef1173158c27794ce8b9b19c43c186448a1716a42b6853b1b4200bc7cd856f0ae215cc359844900061bb41ad8823261e12a695c936c86b71bb42ff943f107e1e0c2b08645293226c2023c2c929e900be01784c5008e142c26b84dd000612a47ca8f810c0a18046998ed90962245c4898947123e0d6a254c4d71f02131430286010d521ad42548ed91226247c28380ef1b29142e26b84dd098a046c32480030c0a180422788f9120623fc47d885d124a22b44a3891f1d82184c28286fd0b9a3f247d28fc50b961f8436894330a1622e46ee8dfb1cdd1736302811b0c92113c47d891f0a0a1bf447f894711f224140018601095212c43548d330da23bc43f085ca86b714142e586fd0fc21b42023c4db005f011c01742298d621acc2db41998d661912023c003023608a41ad8047008214ec2968e3b1bde3a047f981991bf50d6e230848b0a7614b47d9890b1fe508a608d80030c0a180430185c1008a118424584990b02150c296856f1ada35ec9f9941919f60d6c309892f124e22b44838ec10452389c6fd8e6886b7180c64093ed1dd60a6c6324229a472122c6eb402f8452046c001835b099a131c0178fc90c9217342958fc48b9b391c01d8e6e805f19242ff84490d6636fc94186d30dae1bb4427891d002e00bc0218e47013e289449186170e5a3a04322867b0b99248e2f08ff291fb1c3c41f435b8006046c302835b11fa141c28280ef0dfa1b4c35980c70c024c74a8e8d6091fb192447e491da67e029c9418567018922e62498e948a171acc7e285311c590d6e08d86490c0a1b5437e896e845308a46d086830006046c2ff858111721b4c36b884f0a162474376835b23e6248c2248dbf014e483c929872d26ae127a491d51d12ea13ca48ec6050c024a0ca8e8d6e8a171bf430280c701de142c48e8923120a22b416a93ed1db212c47c0933f007a010c6e88e631bf63882258c6050c02027435684b09173368430286010bfe1aa431886b10d5e1acc35a8f811db202742588913120e247c7608f7b1172031caaf80ef0a16141c37e84c90daa3e5407e87fd116a20fc2b08488917325d47c0951d117125d630286010c0635ec2388d6e9173181436a86fd0a0a142c26480ef1f2a531c7a993f5117211c46318d7907f233da45cc60319f631941fc8d848d171b4c36b86ed109e1f4441f878318f108a66d0811b0c9217fc731868b1ba200cc45c88d70452243c183832b065e3c1c7948f531c42094c08c804303da5344a96897501ba031a45cce63052a00cc08d86490c06229445588a710ba21c44ad8ec11ef606647c7855d1a4e38e47518667009e1a3428180788d17398c001811b11723e3c2988e2118b6229442e8ec11ef6017c74a867f1d460a24436868b1e51316e32496171e5206ac490c103011d22e608d88b91c42515c7bd890b9d82242c495861291731c6c3248605021600dc1978613125e249c4928887115a247c4b9813704ba1d240bb8687011e03bc285468b864e1e5c32488a9114e258c4ad85150d161d32436c1ab11711a2e32f86310c921f8439d86cf0dfa1a2a28ac3271bb5000e32e80028957247c489446780be123c046400b89de55a2001c11b0006145400584aa8333119c452400b9cc619547cd84c50c0a002c7a9880703e6531c36a80ef0dfa142c49188ad02063744210830711ad002e73184c50656002c6e881030c0a1804063925303de024c05380a51c423e0476c80370d5a26140cc84b08017398c32a8f9b0c52191c3028601052a235c45288a7120a24944ad886d1f02002c281868d0c32199c2588ea3013a250476c400b8caa3e6c73188d7114a241414a86290c8e181430095bb24c23a8c0058941124212c2255c5150006046c31486471cc612ac7a9832b09ba36dc62d8dbb0576031c76c80ef020625046e895bb1d4536de73186551f3618a432384dd18b60aec36a8ed90dfa02949f6894124a60b047518dd1051222ba62dc60318b631342ba8c5c925311c4a4c44ab900e18142558f8109a61b5437e8505123a2494436c62910d912ae40386290c0a180449484a909561ab404984dd1db20ad4a6382d50da924a6302961b1225243e149944090db185c3098f8e8a2b000c28a86551f35173e0e680ef018d14560018f950236191c28a84c509923e040538e630b9e3dec760890f10ba21cc4ac92531ba200cc028829500f2140ca4e45cf9cc6191c4368dd100660a542e78f290f2e0c94a3d897d0c3651422e7c62b1cc60a54314928309de36fc3008929114a22ac4928885129236dc7008f530fc6184c2e78f8f039a16c46f94e019cc636dc314928309de36fc6d086470bfe37a471096131f1e16c42ae8df3039a07a43218005023e08ac084817700ce05d41af8f069be715746d086470c4e17fcaaf80c70e32) (q (ReplayFast.packedGroup 6 0x27841bc89bb0b9212a2259c40d1b0e180c5ca89991b0910362ec8f73022a214442b80030bae1b3c9e7435b822a000c39c872b06b6103442a88510ada208c40d860103fa20443018d7f1a3235f42598c730c06180468c837b12ea0e249b28cd68967180430183e7080e0fbc5c991ff19f112a63f493792b0510361ad8601022a208c41280030e52180c6bd811b08e217321adc0030e5204544128821040612cc4c5941927fa18ac00187550d36000c3aa87570c060d6c6c28d5d172a32b42e4840d083a3daa1adc0030ea21d543ab8739103607f410388110ae61504113841d1b0e3d4c2668f6a844f2e3c5918ca71ace0e6c796420389e6169c45a411b86b613e208ac98b022a046c3008d410ade080a08dc203044e147408d422784060454254821b09e24f6c11344a9896612e410180030faa12a439387d10b7a1f9631786d68b7b066400144a9840617fc28e85bb04320874254883f0ac213e2101c115000618043018d7b14de29b410185bd1b0a1d543e887651f6e4f3425c8645144a180c08a80030b7a36143008d7b04061cf63e8821b0a5e16ea2dec203022a180c5368a6f0c0235ec00187e51b0222e439e95410966196c7db93cb0b791cf608a86030fca36043f08d5d0a062aec071873d022a180c3f287e10c0235ec00186cf8972196c36748b98c02180c6bd86f5117212cc6ae85031a722aec2398468917318043018d7b12d6000a3f2c7e1040604543018a6d14de18046bd80030cb61f945ca9527037e16f445c86310006196c36b4a2589f211cc69c45bd8d16191425c85bc917302fc9ba47e58406045430187e51172266669186030c0235ec0018f6b0b923574259896b8a5e046a45cc603000604543008d7b0fc21bb40e6896b0cb6080c5368a6f196a4cd425c8dcb0c89080e08a86030c0235ec2f085e31b0a2e5410187e5881e3192101c003022a180c3008d7b0bc2178c3f28b951b0a170439c8817040620443f48999112a509c55d80e3117125ae3018b951b0a18046bd85ff0eae1c94b058cad24de103420e8d9e8fcb045430186011af6177c6ae85e11b0a000c2e08739102e20446c085030fca2aec4cb80e312d61cf46048a251f761d7ca434a25903a20443438702822b04544c5c53d000504562b6898b1ee60454307820f047e289400181fd1022180c2c0852f2456506469f935d19d128963018581170125d630086031a320e84597496f8e4e1ca49fe492383921f741f04913933623d421c48b98dda22d432d880109a625ea113c227044217fc41f88b9088e11f4238800314aa196c34548b98ad616bc2794879952a140c607473d916a1cf437695908fab1bd423e84f88333112432d81988e7b196c001469b90ae521a2dfc1c30059169e10d84ef0b7d142e35984c086b708842b5411b8b6e16e441693ca805f07249b340038faa0d6c30286030236142c0018d6d1af214742f08dc280071f5401786030006169c48940038ae615c4001835b0faa15bc285811b2a061cf445a84f30436111c2dc869b0bc22a0239ec50b0faa540c08d835b005e000c2ff8825105a20ec37685b7028e14ec2ef85e1117235a2285c7d50a15046e3ea8601023615bc6a087d5023615bc3028d3500060d6c3ea811b0ade1cf4279844714aa1a6a39ec00306b6046c3f0882d0dda14742db85df2b21046e3ea835b005e000c08d86050c02180c5378d7b1ada29b448985871b061cf443c882d1f6e148c49185bf043613d243cc6030faa244c53686051ada18046bd8a6f06b600bc001811b116a13cc10d848b08e6248c43c85230b7a1ac432249138c0634e43eac5810fa922e67e784c71f3521e6017811b0922124c4918f9b1e9a37d23eac56d0faa175c45c47d58ada18043018d3706b61f549e78f488fab15b430286031a611a6e27988b50aba11f410d85bf0d171f543ec86448abf1bb445a435b90f215b443c869b06b600bc2af900512263e6c266868a922721e434d80030ade48e22afc8790d36157c345c56f1a55157e43c869b06b6000c08d85ff0d161334a3f8da10d6636fc2af8f8f0c2624944b9854f1cc6242c6f48f52921719443f1832b21951a2e43c869b06b6112400185ff1b52242c24b84610026005c3598c710d161302485c35b02363e54327890b1d0200ec723490b86b621e434d80031fe61acc6df8da90bfe157e2af85af248a1b4a43cc60310f234e43018879005e169e2c485871662360c3018d1b103607f440885a690f300bc40d81fd1022180c2c08d030b06161469e85a716251a6e2ec84b30c061a6c3028d6d0b021814301869b0bb212cc698469b8ade17642b684b30c0a34d22ecc98b0ada142a2d3c3a127e1142e4c5856f0b9911a607184f886b71804301835b08d2142c2f48d7a8a17181430185d9096635b2234c35b005e046c301890b1226169c491846910f225bca4c869b0bae162455d8d8318122cc4b0183a30a1525be485811b005e244c2d3927908d3248c30286031f723fe44b784991f36193c7238613000211a24b7cff912463ee430286031bea01443098469a8fa11a2491c48b092612446fa8f9b1ff200d448ec64f1c8d244e1ad898a92170d6c301890b0bae34e2485c35b117318043018d368b9b18046a0450b903607f41038811246912a641984ed0ad50d6e1ad86b309a649ea1adc56d1216000c35985df0b52) (ReplayFast.packedGroup 6 0x44c6d74861aa0a08aa3f2c63d0fc9206e40d8c6107de30f240dc40507d633d240bc73122fe0c5c85947d58ca619348d0475f8c9640ba394c4a31e2d1b6631886290d3d1a6e31b862f0d3d108e12895f287871e041ba434585de0dc2161c28920050436161810d0db210b403a809f28de3c1476b83bf18423d42161c6d91052085421784310d363d4404f946f0ebe3b5c14d8b5b0c1e31d2086c3070db239846d080d3084610bc21880751e0a1ca460b8c2f013e51bc0948ed7077e0f0c1618f51067e0d140f68f271f3e2d3414286510e3a08cc12c81d5114a224494b8867021a0ba2394c0751e0a034c1aa8f270e5217347a847298e521b6604f86d901a610b4218875f1832098c5d1475f81a610b434d8f5100ea07b4782841906aa0cfc79346d980ea027c782842f085a30b434d8f511cc2034c36c833f1e4e0a145e746d9885e10b4616869b1ea23984642830b06323c9c36c8f9e8d37398415d869a8e530efc34dd46f1dad173619f809e8b7f199c34645bd885a10bc19a82fc854f1ec4993412b846e08e4546409b889e4bdc6ed40779d063f8c2de8053025601dc7cb85bf1f6a2cd46f880d50c9a026c303860d054e2de4280850309b635622dfc0771f2e50f47e5812b0c0e18347f184e118c51236305860d091a0d6a2dec0771f2e16ee24b9344854f01dc7cb943d1f9604ac04a868d12b2258442e88ad04b6403c0008df1166a3ed44c684e11fc5026e09585be80ef01dc38980770dfa16ec6f886530256014c2df809519a6403a03bc0770b7a3f8a03bc5bb1be20a9c329812b133a4dc448185bf050e0a444568ebf1e86026c33a830724fe4034197832b063238f47b68f19008607b4170811901de05640bb80768b7b182430684c5098e4a2c7e545bb8ca600ec09586090c1a16ec2df825b1156240422b84c525163f8c2638fca8b7718242dd8dbf1f9516ee7f1860d1bc216f47da42a78c1618340278051172104ae09593ed058217347e587291be216ec7cb865300760a9c1648ebf1fc60a1c02784c70d9e267447c8903242e21cc809826d04d201ec029865f07021c4c93f8f42825717347e587291be216ec7cb8653007610f4123860b0c1a3bcc15d809d0d5a3db47f184c70dee267427088f912063ed443992d11d7e1a6c02786cf297201ec42d830701de05dc09594c11c7917361538f8d1de617344c447298e523ba47da47298b763e5c01d82a70e52014c09a80570faa3bcc2e689890ebd1f561538729026a015c02985bb1f2e00ec7c6875f9f963f8c26384e1201249544c647298b763e5c3048fe31b7e3f2c2dec4c709c2527c47c885d120a2bf475f867500ba4a1459082c91de516ee2a082a7a01a0a9c77982bb1eda16ec183832f06320c9471e8f19128a3d0a2ddcef30c1236fc7e586ad013a3f8c806860b0c1a16f475f92d11f6a13842dd803d0206017404586f709323e5a37bc4c71222527a2ddcfe30c1236fc7e584e10ca237c42dd8f97098e244477045bb80a218246df8fcb088219449a284db0b760a5424b80528b7700cc123825d24c22294077885b018e16ec0f68e3c8b7b3bcc3048dbf1f961ab42208fe3201a16f432882470d361b3c7cb9345093237c4019825d114a228c32f875e8d9f131caea469b85120a1c0298df10c3f1c4c6af42a7a01a1bdc19785bb0d363e347e584410b7a194405287290d9e3c643ea92970c3e0bac32f875f077a0a9c75f47d5814a0cbc01b865110fe229412e88170faa250475f48178ca20cbc01b88a504ba21fc36780a5044a20d431886290faa3afc164935504fa37c41ba829500a61ef424b92d88fab00dc2dd82871be24944a5046cf814a0cbc01b8f8d1f9611042de8651048e3e1c1e48ff5056e0ac4354863105923afc3af88a310fe2294920825d039a0a1c367475f8c16183404a866d00a63ed424684808e53029437b81291f2e1ca478c8f870a9d1ca637b900d0b7616f419780370ca23ff41de82eb1b32233a37bd00d0ca21a6c71e86b50dee014c32a87130e521b4a3a8c6511daa432a394c4c50d6a02940f6894109b652849e48ebf1f2e37c40778703809e0a1ca5c46f79c7a029402181ed019213140528ffd09b60f247cb8f190632575414a86cfa94237c234dd00d0ca220bc413821f1eda202419580a527da1ad464682b705823afc1f085d900a60254144869b021e3d0c3cb922928f51a6e19585bd0ca216ec01b825d0c8622a420788608bb3195438986d08b9b0aec59345bb821604242dd45bf80a60a4c14a82891e8637c409a8133201a16fc19790d312a63e5a2dfc93f1c7916f638e871b0b773c647c38ff48b4f21141ca899f11de545c47644f18e36146a259cd9d04b512a6a7a80ed0d3111f63f388150e0508fe0df823f0bba07d2206c75f0ea21912103c4310dee20fa001c20700061814301856d0b0234c21adc6730901089e0e385be840f000c3028d350006080e30286030ade35b208dc8030dad045648987e68007176408a8003023614f49e8411b800604543d6840d0bb20d6c41288211046206c0fe82071022180c2548d5d14c6299439c852f0ae6501c101811b044e12e423e876b0c8912a600181150f5a10342ec835b104a20844118739102e07f4408852f0a7a080ca0c85bb27fa112425c82190436196c3fc8d87096615cc3ea8645049e094c53e8a411502)))) (q (q (ReplayFast.packedGroup 6 0x295a00cc0190b0a009a00cc019139600640eb402190a24c8a00cc0191ad6008453b8d6b0b02294a044c15f1b310086010888d11de389c51d88490a95008600c808902be0d64301841d147600843b4863f0c5a18ec2228635089610941d08fe50252153c2e085eb13c626cc0d980cf1136224c6f89426883b0064044876902be1dc4316863b088a112c7138a3b109208dc7f281290a9e17ac2fa8d8314d61074215c2d50da5107650a842b0875035e3248f351319022606b808886b3035c00c8359263a28821acc5f9088a112c3b48d3c81af035c4e581d78b02270206bc15f07361dc400c8a3b109208dc9bd80d727760e6c4468983030a0cb43cd40d7846e21241cd8445089610dc9c288ef0252260c3cd87390a9e17e42f589e28057048c9168358804308bc11a89aa803300ac50680210056288c54280d7139e0e6c516863f0c5a1db4222844b1476212400c823707fa27ac9c281290a9e17b454140d78b3200ae010802b011328842c08a1c805700840448a3b108a26e420e862d0c7e1db406b89cd27f623bc4468019088e29fa00cc02b088a006422581cd03ae0564aa74447888a112c4f3854f0ada04a4538815f1fc9035e42284fb088e035ca6f44478c7e18b431d8635088e112c3b88773138609c44de44fb846e169a224c3970746328a044c0210112107651d8401080a27fa044ca3b004218fc316876d0b0a00ac224844b011200bc5c98303083a28848fc84fb0bbe383453244fb888a112c0d1854e811318fc31680210eda111422580890b82349c0a5854e811329fc5108a7701120e5439f8ddd1302537a010c0210b0a13ea2ccc58914c113ee01080278b12295a010c0270042278c27d8b9314ed13ee6d08021139629fc01389e31c4e18040448155150621046bf8dd7088a112c2fb854f0e7213ec05e89b3019e08d452b856f14de1e6c4c38937041a1664a0444fb8c7e18b431d86351412492c51d4089888e112c3b887731af9008627d80272bd2160401089af0b02556c4ed40218b0227040778d5b004200640448a4f060e111422489db1be617742f88a53149a128c2e191df20b601cc6179116804f009c54184fb89f6383453344fb8bd238b452195e8804f383401389cb14fe29946b689b309f628546c18a6b01b61b9c4aa44fb9ada26cc42084470892112c27d8a3b14d6101c515860511d623b44bb82d514f638046f38a77005e177c2db8a3727b220aca1882190ad61dc45374de78b8e4b126b6cd7f088a111c0678955103228ec20383a123ee444c341806d093e295a515c3a11bcd2556420822f1afe375c22384490896255453b85df27b216dc0d7821910561f042b5927d14dd2556420822f1afe375c223844b0c021f1c0d9820d29b6255451587711ad9033e06880cf1be9009e0e680270032032406085e91c5b5094af44a2d888e112c0af815d1459389e1d08a3a9c43101c4dd4e0d8c76131431686d69c031b843718df594d613ec50a49e78bda279a6f9c5ed13b537c62018a089bdf211421a4ddd8f8e21143f44dd7884a28ea6e8d3ef282536ee26e80c89b6f087c41f41b58076194c26581b50e3d2326327871d1192233a6d7c78106e536a690b8a729b4f06f41ee4da18c5a18ec36b4d9f90021b5a6cec4df16412896176837306e220ac5124d99846e21249b54d95864a30ba6c8c65304b5361ea5b807a9b0b165c26c4a738cda5552516ca2d04e229ca6c1c447089255d26b5c5e11ad5356e22384491a61349e6ad8a829727178c6934b9197262e426c0c365050135fe223844b02ba057c6beca2b1adb09c45374d6b8892112c6e14d5b93c6171c53b4d3d82aa153a69bc2ed0691290e2f88027003203022eec5dd1a4d28ee5218581147513ee37c8447089203b427d4d33843208440fa4d318dda13ca693c1bf27b1052611d814903e90f0e17683c29a47429485585972151076e0ed835098872e945d98bb118862e7a68dc23b27ed34668d7911f063a474a681c65b0da50c4e189832b17210c4e1899073062a4192189c313065a439a67dc7fd0fea20fa67cc4d3116933de1fd938299eb0bb41dd48178fee372a1f7c3ef262d0b1642682c48b5f16bc2a747318e62205a5e8c39307022f42674c6af0d6220fa66bc39b1781334e3298d5a995b18a4a354c85837e1f7a640c74f0eb2191263cc95b0b7d31d60f6953e98e7135c7624c6189fe345a62dc4ff180d30f6327864b236930ce32586671c2130be3298fb0985b04247564c2181c6157a60cc38d190d305e983800495332e9c54c807315c92f3e3c5951897474c2ca424817902e443a238c47108d12e563ed83e48d7f1aec2d484c0816302c435f82b497270c64195832f21092e465c88317065245ea5c8d0af0622423a5c0d5610ab103e611c840301f1225e2e3889696b70e1c9cf4b4d852a540259bc6330c561a8a59ac2e522d92cc63059394965f4e441824b2b87764922593c71b021651b20e1c1c30a4a16e2592c2cf25092be62b48488951b0f2c1824a7d847a07d24a0c2c918662502536cb37164613f45954a2584320f824ddc8450366171c65d42f18f0a0ddc1bc82f107752666145828f0f3d262e3eb952e92eb50cc948496b90864c5a4a9c04f127f192c9c6491389ae35aa488c9112a262c92488c39507422be20c3c187046e4ef2467c1132c2122e632682589123) (q (ReplayFast.packedGroup 6 0x26b60018f369353000c772499b800639d24c7c0031f8125ae0018fda91cb000c7f648e380063ea2470c01905820cc497147218c021c82463c38329c12316896846891770e849bd480d874247da3f7c2952a611fb631995448fd70e8488947e9849622ea3b6c295187517ce1c3942e8bcb2124406442b90560de20ecc7b30ed904ee198813b138e17cc0ec829b140d07664e385f304a61a9c51a413b86620b0416b82530d4e033c20b85f30ace287c06783e7066228d45208a6907223bf446288c311c223ac215843310164d4a067c3310bca1fac4d887e9053604ec0ec80cf263a27da3f5c9c71362094c12880cf25b607642f98a348bcb1fa40ec80cf263a094c12892db0bca28d23f4c1d9019e4c7450345e587d629022d1c0e311690fbe3ad83ba83b3033c4d8818b8d9656da09dc25121ae093c89382890e264592067c33105820b5c06785c102765094211413b8bca1fa41988a41146a0a6c21189b50276033c4cd87e50bca27a43f48331108a10ac47588c311be3bf49948a312816277209dc7e506620b0405e82d6819f179409d80cf0c5e18f436887e50be228d209dc9e90fd20cc4128829b22c613743f240cf8bca27a44da87e9066204ec4ec89d705361f2442283ef019e4df209dc13b0bca27a44da87e90662062c517829b0362502c47288e311be2254463898f03b225ac4d68a450b461fba0c5c7e9066226d49a588eb11da237ca05897711e622543f589e9136a1fb439c85e5139a062c50c47eb8276177c3f245a381c6482c3f2413b8fd226d44f485e50fd60cc44ec89df13ae1f1c14d935b036e04ec47288e311be279447488c711d6168c77e89a9094230844ee47eb8bca27a44da87e906621fac51f8a33108a555a3f5c5e513d226d43f483310f8e06cc3f58a2f0536502c47288e311be225447488c7131e07642d1896b135a12845228c210fdf3bf451e47eb93d21fbc4da45e593d226d41298251088e0f742f281bd13f61fac51389bb13a9266e4fe89e08fd727ec4da884504a609441ee820f07be20843e081bd088e27a44ff937d0fd608cc4cd89d111ea0e146f749ff908a1704307842b11da25dc4f087eb13fb171c53a49fb84a609441ee81bd2b6e083c1ef882109ba183c52049e9936a1fa41298251080a103c4ff8da713b126d63f4825304a229244da83eb080628e46d389e8936b27ec4fe89b50c7a093c08185d9206127f619882c11fa526a642295ef269626a24f3c37d1669062e129818b0fda04a4a0249db80063d7a4e9c8572671245648a8b20938f0cc416082d68fd31fa419882c113a6273c16b48d184765602215c253049e10e421a823706f627dc21589c68fd3281c50588d1039a523c19882c104a6280c500884526961f2447988eb11da225446f8977282626c416b94250b824b843f4812906361ce41a789fc93630cc416082d891a3282c129825107ba06f44e988d1080e280a468c25304a20f740de8447140628144dd89d28fdf08cc72745e584a6093c12883df07ba20aca86442b870a4b5c5144331866210ac4fb43318fde0cc416a88d10e26179400f8017049e3b2c86c48d18fde0cc416a842b11a226c20a4c417029123463f783310856276c5348a07148213fc53188d10fde0cc412786ef04a20b4c066842b148208e4479887b13ce271c03980f293d7582420c49e78856162452a48d18db61b2c54046db908a581a2f2c5e5049e578c127914c8bcb093c34195e3051a0a4c86740f781a203da198c33113c5108e317863d0da10cc6170862f0c7a1b444f384470fde0384211882d104a10ac3b385e5017a1064404873914821fbc0708423106610ac129824f14f20cc41bd8391070a0dcc50b43318fde27ac07084230db610ac12789711d6a1a0c477903111a228345038a1f04aa0cc2506c42b13c2287c52a812d141925c6ad589711d69279e05e89e6941b39744e349e78fde27ac4f387ef01c2108c2158a79140e29d44f089bb26662a044768767117a284450f49e7948210ae3f7842b13ce03842118825267127ae1f389eb141a280c4ec83f7145d283650689d307da2802506c3eb0806275a504c253049e094410c821b270d27fe5018a4907f228ba4f3c7ef0856279c17049eb84a609441ee83df043620b421149e7849e0944377885705a6084c99b442b8fde47cc31e862f0855278e317863d0da5276e07686f90845273e05e87e48fdf1fbc50949cd84a64764881831922ed272e2b084869387210c3f349c184a6053c1a644478392111a3f7c581141d1fb63f7880b0fd926f600c81fb248926e63ad85f9082e05541d5894b25ce0d3a4d9c2f907c926be00c80b9274126ae32995ba9303157471c49558072193c958494f87c20f7435e947891b70b2416c48c98f461eb441f489b83de029c9b148939a9a2e142e38d408f8b10540fa47c38cce1934144868e8c7f00e4596463b8efa1a0231ac0410115111e12982510fba0f9200cc0190b0e111a2cfc2370b3e3f92316c64f08a917b614090d8888f111c00c45dd8e261efa2ccc84d2b4d152e18788c889f7236c453444b905a2022223c58314ad11163c08376886f00d46c3441d8f8a1f0c4a743c78ee60e243cd4359905620220fbc1b30b8a075e2018cba819f07dc1e34027846e56c200cc01914fe160452f4019804e00642b6858114a1009e00c8a6f0ade) (ReplayFast.packedGroup 6 0x1c64304860b107214a42a793450b0e092c30380531ace3594497c68717fd20e631c862b0da5123e31280530b82153c9a284991bca123c7e144418daa18242e0860b042e087c32d88030da607d431886390e32557c294929b0b82085c10f81f50c121834945824b088220e47148f591f5e074c5c64839925e138441c492f8496181c3068d58907338cc2e08217043e07d412586070c1235845c785970977074c7b34441843e170410b81f50496181c7178f5d03a62e3a125c4bb1cda110412584972876092a25dc4c9099620e426584c91f16125c125ce6d049613242658f8b1cda092c25d84c92c46379225dc5411ede014c736824b099214b4247cfef1fba165c08584f1125e22b46fd8e768497092c220cf83099a3f0a125d34508821aa431c86b51dc6092c25d848f1f4e040c59644bb88821ad4771824b0d52014c04a8ddf091615042a1852d1f4e3f5c3128fc7087e192438d88a3114a37ec73844418882197436944418e26014c04a84410c1a182452b84bb0dfa3f0c2668f83187603bc0818ddf1ce20a54019864d172530ee30686090976011432e8a451dc61b5c9a2960d1ce230ec24c8dde9877014c3268095052a1a344b088ad201e0aec7ae880303da3f5c6fd862497271a344af887100f22d3e027805101a9110622084cb099220e69a28f8a8883132c264844114ae1bf43898f8b0cba01145228ee70d5a2d3c73b80450cba2914773824b0dae014c04a860b0c121934346895912c2228c45688391bca403c15d8f6110063fbc38e871b1e2239fc7ee48398e2e20f441c882f104e182c41a8609091e040c4e38bb7088e14a43408fdd14be4ea25a7c0531cee0a5424c8de494af2d3c26484cb1f164d1435a8ee7013a092c02284410c6218e4354860b0c121c4c029809517262edc062852900363f7494d8fab0a82150c24c8fef0c4a295c6f24b9380a6025437e80ef05aa040c6f28e77052a1934019868d12be21c403c8049009e4a147614b4f8d6a1acc31886390d523f0c2668f83268a1c4c5a78ff71f4d2d3e0298ee304962cb407781031bbe39c42a085430eda3f5c1978624966b304c39f8c10965b10fc0298095008a182c3048bb7018a14a40498fc70a82150c24c8fd70c4a377c52bc6490e3600c40858a56964f00441e24af98c9219347474a8d9f0e3c222d7c5a90b5d176e2ed9322940748f45014a85aaf62dd23bcc7792a2923f638a88fc95071b0c364844695031b143668a3a8ec300f49df47538ec21d4c2234a7f8072132c2284a7b823231d253cc32703022c9a53bc6531b1529d6182830106663952538cca70b8632ba537cb670b8e32ba535c32f210529a60af938494cf1bf474649ed8d1e524403d491b802e27b243bc6550da1203e03392fe885754ec1768a0b08551f160de87c48947034411c9361094603d4407891b10ed29960de841514f9298636582e094bf098496486750269295e028929894a7441c18d90dc94a303ac0164a4f816602e43224a4d908a1014a834a49a9ea13dc34c4a45814a4fb4a328cb88acf029c02284d1018a520432e86b30dae159c36940018002003409b451b8216146a521c6370cea19cc035802c8d27028cab24691906620943df4259863a0962308c6930c221a4233bc67726ed006600c8c80881b0064206468b80321a2a113c019044d290600c9288947f00649d041fb803207ea51ec0192bf128ee00c95fc94730064b00413d803204f251bc01926d11a5600c8694946b00648a04a3380325672518c0191f6d28be00c9372945b00649804a2b8032508a514c0192829289e00c941681bb006406e4a2380325002510c01927d1287e00c92768de700643794a1d8032493a50cc0192781285e00c92ec8dd3006437449a18032268250ac0192539032e00c80ca9417006490a464580324842317c019242505b600c816c805b00640164447803219120c5c4d3251504ee129824f075636ba012d09d0512419a00fc253049e0ea496b4017938e0cc416080cf003e0b6409d8025002e03240c58341067e282c32080290d96107c50a84470ae614a20c5c3310582033c16c82d70276062c210401f94160cc4160862f05b61c4c00b801f049e49d43d0462f820618ba507c5730f1918be505862f049e18dc3d087130d42164434f4a0b941e282a503c3310582094c127863704a2281a507c33105824afa505c3310582283c16c82d70276282c00c83310582033c16c864104a618bc12783b1077610642108781169e0de41128e1e94170cc416080cf05ae0b6409d8025002e032450586cb083d282e0678a0f067e53cc50586410052111c2948a1586620b0416b82d90276009400b80c91b76136c2a74a13846e575a507c01f049e005ca2387a0941b161c4d14a0b849e007c00b8a0b0f4215bc0464a0b849e094c5e795d8940f0dc4aa4821910560f92502cbcf0771280e0698e85051a3962500c70f0e2a273e10e8db6827704ec4e749ffaab6164a4fec4051bdd27ee0718cf886270f9c189490f8516381245dc64d121d1fb642488ba8a3f147c3f649b3838226ca4f4c03b1b210f0e1d583c293cb19ec57c49e182422a323afc6530ebd277e3269616868b05ac1a249dd89ba531a4ecc4132b91275e052906a8b7b04642de49d5800638c24e8c0031f1127360018de29377000c7f349b580063f824d8c0031d61))) (q (ReplayFast.packedGroup 6 0xa7e5c78491021e14bc2a281b708b2170410b821f060e0cdc1a081f51976091c6448e231d4a3e447aa8f091efa374c7c580371da6110c0e9872300ae239c14381391f0621fc7c69217252e216c76d8df9053e0baa644c1b7098a527c01d8c2f1206221c66a8cfd1da6322267ece9f050e373266ace09050e36ca65dc1b708b213142e08e031cca39f44c8810b14af00e479f813883b3181c3048892821f043c52b8225106a32ec1bc833503b132ee3de81a307712e3e24e81ab18fd295e41a8225171e17042a78f8706f2043c3de8a5703fd2e4e304860b171a39fc5c98e3698ff181c30587bd0b252e3e08781b708b207fa1adc60b0c1a12441ad47e98e361c745c78e7c833f182c3048f0d1cfe3f1a087cc7f021e00dc09480531d860a2457c81b7098a1704112883509b6153c7c38379171a3a7412e8fa31e1222a4161871d12c605dca4b8748821f014c7618c7f05122be40db84c50c4a1fa40878f7703da136c66a8fa302ee067ca0d8dfc821f014c57c8ec318fe0a243f4862519fa0c64312810f19763c0a67ec1b709b6014c7618289098a3a747aa8cbb83da068c66a47e980a602540db84c509b6135c65d832b1d3a3e0c08783e7105e087c78483e10e3a57ec76d82bb077e1fa265dc1b7098a3e8c74e8311021e3c8263fc05315f23a3c62e8e6518fe189465d81ed1cbe1f8c3128cf3036e1314227810f11fe395c4b183150e9532ee0298ec318ba31fc312824915f202541bd8cbb1cbe24bc66ac33f0086089441a925906f20ec265dce8f19761704417882707ce202466a4cf38e2e1c6c6fb8e7c99ab010c732843d1d1e335473e81a319e6395c19a925899e71c6c72f882f0c0e087c171831507c2432c67e8973077e228c72986a91e61335672f882f0c0e087c7c38df71cae0f8431c8cfd1e620efc7294cbb8fc21f8c8038e5e98ff39947478af9036e13142e081290a9e1f2c7c388f9120623fc72b8b8d252e221c4b181090e3a2534175874b039a3f644c84c5d836e11649a24b8f9f0e395a542c0230a5129a60db84c51b9a506c7aa4a638b0e295e2c483b892a32a145c5490fa88a0eca3e5c64b0072115a36dcdc5290a3c222eed24700723eb22d2c71312e913a674d82911c99138e13084a5051e36e2247cf0d1e221384785444180a604d4213c90f29090b9632792fd2925092e21280d10db608e46da420d846e29a20ecc1a30f7a0eea0dbc24b0b820894303821f106a18242208c5d1ac2076465382e50a1e3e1c52b83e7036e38ac65d87691a7a33cc5c78d11041a0dec53183751ace33542c583871645083611986070c1235843e58427104e20d42478d670bba181c3048d610c1a35643058d5d0bfe0ebc591815f041a10ca247c2330c0e18246b087cb084e18346ac860b1aba17fc3b888492b0623cc47588e911be25442d2935b09c613a463f93611a4d06de303824b03b2329c52b83e705ca3e1c28786091ac2123c6b484111a2233cc0db8d5b1646181c2c48d2a94c70894303883506f60e245314d5b884a181c3048d610f8e18346ac860b1aba08942ff883502be08dc106899f06f60e1c531c37519a9083647788f3126a23a4106855709ce169252bc5c1042e087c52b8f1b091d295e41788271ead0b96303824b03b2329c2e0882f104e295c7ab8a570c0e092c0ec8ca70c1235843058d5d044a20d41f38d3d082e2e3c68882e50252053c19f833916460dd40af888b070e3352172c607049607646538a571a22170422083e70ed218246b0860d251635f42a786c70c0e0b9491c85871092359a52bc6070496076465386091ac217041128217043e20d4306848f1ad205540fa8d1107ce4a2c4228d7d05ca0cec3b183411ace0dd466a8389271e3cf2172c6070c1635742a7947f00a64d142c485871646359c1d090e1052a2ffa0ecc24b0882356c32d8d7f1b06295c0ec86390eaa1b5a0ecc3070c0e298c0ec82e519a9295e417821f0d4e36b41f241d98cb620f44178225104e20d41ba837904c2297c09a8a1703b10b963038c5d19e60b9452b8e569b0735fc6ad86070496298c62e8441107a20bc1128827043e20d42478b8f0eaa200c50b84091e060f8452f8cf306f256126bfc6090c1639fc306928b0c0e092c6b08c5d14ae35f673885971cf935b62a78d6b8b124d126adc24b0c0e1824306928b17fe181c304824b1ac2317412a8e710b2e39f47c38531171934f60d981b7171e1054679492f925e380a693c2d5156933e670b87bd0c4932ee41788272a11320602780d4878b00f41e2808a9877006c045492f8346396a220c24b0882181c6b2858b1ace30ec49780529877162c596c5890d49110659684410252092c303860918ba35846b28b23036608bc688949b08064e9a596c6d5088215142e08441165a20bc41381ed10112cb61258607171d295e12a8bfe891f092c30386091ad235842e38b8e8883182412585c1105e209c30586d50882202452b8417165a2e3473f848e972740041978e7c971b24447248e030632384a596c607194d244677a8f21062e3a3a247c6d5105e209c2e084411012295c20b841507ce1824306928b0496181c2a79345092e161c2c48625091e359c536956d1a3a08dc488958311de23ac4c188df0c0e182c3048d5d1ac233cc6538e3f0245295e41c84410b82182c30487190a52153ca3f84410b82) (q (ReplayFast.packedGroup 6 0x7642a78f8706ea20f421f86090c1a3cac7118fa31e120c9c12681090f660a946e980510302386c09b83bd10fe216c04980971f060274afd8eda854b04240878f2b064e20f49888ea50cda015c1aa8ef71196486c13782851cc907660ec82a50f67388c01b8e64854b00e401d8e0284af095c01c80351b65095e71180311ba507660ec8e6503b2388c2978f910216043c79587b1107a10fc303860b048e0c8c152859302ee4b3c44f944b10fe220c75292171152015c1428df904ae216c160829d01264fac76d42a5864612746e9829103021eca0ecc7b10a5e043c0db84c503b2239c152865329263a7447c8903252e221c43a849d110223dc085889f127237244a2c287094e3a6a49cc65305221124749833b1b8923de79e82911bd521d63d886570a5e043c11286070c1620d42c992d9166e05dc1bb88750f3b227c0838ed306760c02152c7b10a5e06dc26286070c1639f4701810b054a164c0bb879c854b043c72d81b7098a12742288db91206060415248e783b21ec432b810f060e23dc72d8e03061a239c72b48f7860e1ec432b810f11ee0c8c18b88e71dfd23de18387b10cae043c70b830b1c26239e401879283b3043c0ec821f843e239c70b831d1c39239e19183291e49087e72d8e03063e397a0ecc5c1042e087c0fa852f03b2239c7018cbb13222d82473c7b10a5e043c0db84c50ca6524c74e8903110e239c70b8881050a512c70448e7821e12ec22488f683b3170410b821f03ea043c3d8852f036e1314303860b0c121da41a381d90b262ccc24e8cbb293e30bc48188871102239c47bcf3d1aaa3c92473c9a303020e8c1768b571b99220670b82911b6507662e08217043e07d42c481d890eb385c1428e088977227c002810b097521b673e94951c0520f61ad8e6b06b63df40878f2f036e1314329803b08ae240c456883d1d123a7471483250a8a3efa41ec10f06b63cbc2e082250c1620d4304828505223aa46ec849d28964c4402e837525763bba3d9c89f110205f23cecfad11ed1aa630381d902962c5a321c643072e0e44584464395aa0e4c5f045d59cfe3eba2a3c62b1b45144e31c85d889871b2c0db429f8cea1a820bcc35d076d043e087829f02f2161c0db84590c161834968849f094f19d4161c71325210a7ea1a810e82f3043c0bc805d10d905e60db84db021e0a7c02981790b820b0c32584a71bfa130c09482eb0a9e3e1c6e244c3821e05e414f80530586129c6fe81b7098a192c22788ff12c6181c3058625034614c46dc85931bd61e3c38d890b0e8637343f09466894f06dc262829f00a6192c22788fb12b623fc4b18095021e05e4303860b094e18940d185930f1e3c747478cf30e861f843f194671cbd129e02981b7098a192c2278903115a1704094854f1f0e129c7908dfb1cad129e029810f04c203540db84c50c96113c47c885d15da00d4028843f012a182c304860d049a042442d809305d6129c45187170a52007426180971fad130e04e89411df5129e04986090c1a1aa425384c31fad0bae0db84c5089e23fc4b18903110e0c6c38e894d0e9607343f081d885870a7c029810f04c203540bc8fa31ba60144732805305860c1c18c832f06563c2431289451ea90b0e14a8033012a181c305897d28f622ac3c7887124ba164a14fc10f0f7a19d496f417984c220f4417882714be0a9c09a410f8c0e182c0878179053e1ed47f4429f853e36e47268179021e06dc26286070c1615043da85931cca05dc161805309c6506a14fc10f053e014c3d9817905871c4c352429f821e150414f810f0a8e0a240bc81b7098a181c30587b50b2605dc0d582c305d630bca0d8307065237149eb8a6885d7181c0bc860b021e1ed42c981770a5e0a7c326854705123e442ea810b066e1caca2c8329255e3d5214fc6831a1e043a0bcc10f0f6a144c14f8ec300a6182c30488750c4a05e414484e30f3a24e473f8ee905d505e614f88750c4a144c3218053036e116408784c50b82182c304865b11ce39944c8864b089e23fc4a3879d127239fc39587930fc205e46be85d28f3b06dc22c8cbb1f0e1e72473c10f053e144c32188750cb6170410b821f03ea189402988e70c9a06dc262860b0c12113c61788ff12720ca44a38e7f0e561e4c7b387e102f23d742cb85ca91cf06dc22c8f5503a60ca459f4875853e21d40874643853e3b0c02981b708b2043c1838343066e18943ce82890a5e190a3cec1b7098a17047328e571322192c22780391859190e0db8459098a32ec769864d1d3a190c0e98f548bab39941618f088a27043c1a08225106a4abc39583790b120ed214fc10f0b120a7c3d98a4a85d706dc22c84c50c1218347268e031cca39f47358e77049200e421e810b00ae114447c885d10b6405c04980971ce10a7e14f8491021e14bc2a285c1042e087c0fa82eb1c0639f47358e77132232ec49c88e70e5605e473842eb853e16245c78491021e15143d986830e720dec0db84c505d6527c47c885d0a261e74ad78ac308121752561ce1d1d3e3d847ac8939202e1cac0bc8f5c8bab06dc26295af293e23fc4a3840b0ba91e7666a832919f9144e0db84c5293e240c443803b0b82085c10f81f50c1618246518c2f0f3a335467e898703a624dc5618b6516c604e4289940885d7170410b821f03ea06dc22c86071c463d5419481d316cd) (ReplayFast.packedGroup 6 0x150c2a28053012a06dc262829705160e343cb8325174639921c6c09702fa18942a1854500a606dc2628fa31d1e2bbc01a8f6912060c3e72182a590e63892145c09700a60a5c65187971f4630bc747424d812e043c41388350a8a1efa0bec097021e209c41a812905160a940be824d0a5e1efa0bec12905160a947c3809700a6043c0db845902fa3cac77f864b02122dc418b8e5a82fb06dc22c812905160a947c3803100da025c02984c502fa21bc439888312061b6c084830d026d05f614b803100f605f4640424d82520932152c217044a01b408781ad012e06dc26281d91e7a11042a08f908517085c112806d021e04a40d6809700a602540db84c50a1e076409a828f051609343c78763174615047898f2b06463992145c09700a604a410b822500da043c0d6850f03b204d414781b7098a1164145941b1e550a2e04b80530252085c112806d021e06b428781d9021606dc22c84c51d321104732424d842e0894036810f035a181c305859283b3025c08781b70b82209c303860b106a1efca078592812f317408786070c1607642a28531049a3cac7c88fa30e360a2c24e81a1007e164c3c7838d1cca1944192874912e64a5c1879259012e1f8c152409783b20a2c0d0803f071a043c12685311f223cac2a28fa31cca0c9438d86070c1612742c9878f0ca21d244b99297061e49640e68979129206dc26286090c1a174c2cb8f8329ba025a1c6c60703b20a2c0d0860b093a164c3c78545049a3e8c2988f910e3620f408781b70b8220bc41386090c1a0c1c73286510e9225cc94b830f067220247aa87e309ae3e2c7c1859709c235ca187cf2b044a20d41ba8f0926223fec467428b83b215141268fa30a623e4438d810f1e56181c3048dd305160c3c18381551cca00cc3288291071a09743f087e311522ccc7aa896306721d24784838f11210c3e0ec8545049a3e8c0878f2b061e0c94732430f849a374c0ec85451f4614c47c8810f1e560c3c732838d80660a443a8430f849a07642a28fa30c0e18243f18a6f054b07b47aa428b849a374c0ec85451f4614c47c8810f1e56181c304814b029e39940198325052229bc3a8424d83b209340bb85890b161a9426186a8849b0e3418782a5049a144c2c3810f1b720a2c25384e88a270e3418782a5049a07642a281b7098a181c30585930f1e3a3c3f48db90c9e00d44ce926711fe0e5c4b186a90fc21d0a1c6c5dd03b10c3e0ec838d093a068401f8ebb054a0764126838d05ca1fa432786070342182c24e85930f1e043c112883506ee18ac3a48743060e0c3c3f08e570232144c180462b8c9e06dc26289791202113a1c6c2a503b21514747862b054a09340ec8531107a06dc262864f1cfa1fa46dc8035133a499c47c890311fe4a5c43989631c4a0e348658177119e1f8c72b8e5f0f670ce453d462b854a18ac6dc824d061e0c843278307054a076441e81b7098a00d44ce890310e638940bb8e5714f6397a315c2a503b20b962a28e8e854b09340ec8545107a06dc26286530076524c481887305ca3a74183832506160c747908f7705d20a946fe42e9834229ea172c24d03b21514142829105d20c9417285dd834210fe081923085cb151417481b7098a14c46f58dbd0e3619d4172878f05850ba66fe8ec9093a017495d424d83b215140878f4f049a0c1c1748dc90342396c175c31906563bfc53d8f2485d3043c72d81b7098a07642a2810f1e9e193c4ce88ff12c6240c4398035049a043c0ec85311e7a15147a7890b1e4a0c6477f8307107a0ba42c58a7a85d32514152ce2502ee29ea126c1d90a8a043c7a7864f0a623cf438d81b7098a09346e48035133a499c47f878f12c6432c3f085a4849b15140878f4f0a623cf438d81b7098a181c305849d0342164c3c782e51cb5076641e810f0b8207642a78f87054a093424e85dd12220ba47a78eff0c9e0baa174c5dd0072089408788351f0e0dd4988849d036e131421f8f211d920d5417484570ca63a3a174c1090c16182447c8903252e221c17481370e2e05dcaee8528887f089408788351f0e0dd4988849d087e06dc262860b0c12193c92388ff12c61ecc74b805710ea041c29486330e2e18ac3a4878f0d4521d60db84c50f663a5c12492471206221c47c803910b604e404981cd29411ece92388f9252e04243d945dd844a043c41a8f8706ea4c4424e81b7098a385c7248e131c12193c18783550bba524c70145dd8e3a182c30488f911fe4a5c4b18ef70e92041c3c78b370a5109361528225021e17040ec854f1f0e20f40db84c50c16085c30481ad04ae093470b8e491b66384c327871d061e115c93388f9120623fc94b887312c61d2c3f0838d1dee041c2898528871b0e3c1c68e24849b3e1c287810f036e131430386090c1a09346cd8f4f1dfe193c923831b25ea23e448188ff252e258c26b8f390e423ccc2708d6e849b3e1c1268327061a3c82126cf87036e1314303860b0c12093408381090a52371479087170302193c9238c1711fe07344b18bc9166509360db84c50bba21d494b87b31bfa01441264875836e131443f88f9026e491c0c08dfc8bbb06dc2628dc51e4206042ee424da52e10fc0db84c50c121834126885b0126025c43a87b38e3a1ecca5248759bfa3f5c0c08fad14fd1ece32792470bba23fc1c78c6e854b089408788350b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19445c7825705460b9422a88f9242e026c67c8b8d060e16240bc8e0919aa19b49f183530765096e0bb824d10c6382204bc00f00ee14ec0f88097020e0a2c7248b8d026e0c1c029930911f2240c47d887312b60ba46fe81ab04b60a247458ec284b7041c14580530546392498488f911f6256c90b885d012a00dc5c9810b048e110c5c68cd319361e3c12d82651d86405c02b8df91e020a7442d42e990ba0a8c32981071c9200dc14a8cd104c90a8e09b83070c16183415182e925a20d6c7748ec300a60b9404a82eb05162bbc12688f911f605dc90b895b113a3c741a9945e85d7003c29d80768547041c5c98443001e01dc74787e91cd60444701835b1dd2042c0298db915f20a3c5a78031054623e4577853b1cc90a8e124885b0126025412492171146216c97882a305824fac72942e9820e38a41978fbe85cb041c6fe832f1b650a2e0838fa3065e388a132c2651c650936019824d280509960838fef065e39da12dc137060e218a126d29300f5087e92f807a83e3041c0f88e8f1eee0ca40878e4883e3003c03b81f11cbe0cbc29f8e1c80f700cc027828700f507c6195832d03b3043c70141378136041c7a781371e4a0cac72d41b7821e385a0bec023056d04de04d81071e9e003c03b8e5b065e385c0f88133801e01dc30386091961026e0078077020e14fc04d410f801e14fc03b4107801e14f403b409b81363a3c1938e0281370c8c1928e48812f003c03b84dd100e5122007c1070a8a041c04b8053036e131457c85430a6205f4007810f1cca39f4747871b0135043e007817d020e14c42a1809700a62be404a81b7098a0a4c74e8fa31f221e5c38d81370d1d003e0be81070a86025c0298af9001e05dc08781b7098a396c7958e9d05120a5409984531b9105f6083800f02ee043c183817d1cb60bac7a7417d801e041c2a1809700a62be404a81b7098a0e5c1cd868f12be24042278e65064a3e8a09bc09700a62be40db84c512be25744808963089e376c7d14107801e05dc09b81d91f0e143c04b8835021e209c3df810700a606dc2628b93069a2be42248ca30f2e3a3c2968e9d1f4504de00780970c4a041c0c08053012a04d41468541026e0e041c7817d1dd2087c732803728f5087e04b8053036e131432587cb1d3a23ec7ef8e6a82fb025c02981b7098a374c6dc864b1d3904de2a08107012e014c09a828d001e18940c081371cca374c3268e891dd222946d48f7c826f04dc083809700a604d4146800f0c4a06040db84c50c961f2c74e88f91b72485c7748a731cd504de2a08107012e014c09a828d0c4a003c04a81b7098a0c8c1cd8e6526161f2a083c137036e131404b862500a6043c62e8f2b0f9623ec4ad81070c9605f472d8e9d060e087c18b93d71dfd05f604b8053021e04dc09a82891cb504de0db84c5012e1894029810f18ba3cac3e588ff12c6240c443864b001e05dc303860903b23d3c7c38eff129a0c6c38e81cd0e960d345374107812e043c41388350f1e1efc2c381351cb6043c62e8f2b012e014c04a8f1d05123724a2a82e4801f04dc2a0810f020e093404b8053026e04d4144826520063bfc094864d0c12182c73f8f3d0216516410f8835044a09841bb872b060e0bfc1e48ed1088600dc0be8dc9048e06dc2628f2b29263ba447c89031e5e485c45680571bf2096c14e800e84cb041c0878835044a025c09b813504c20ddc029824d0c9a091c04a81b7098a18942a6853924023cac79e8eff087a524c0da872311f2355c7994107812e04dc687810f106a089404b8137026a09841bb8053049a0a243268e89064651644558107110a362476984bb0e561e7209bc09700a6093432681b7098a170462e81370526099409483232006153c74e8a8c84cb04dc126817d012e18941328307064a0c741858dfd1e420ba47bb4265812e014c12681370526317441a810f104e1efc32681b7098a181c74e8fa30f2e328c0a78b38826f317404b8053049a19340be810f036e13147958dc91e9e00eca498903115a04dc31282651dfe51c41448bd7026509960db84c5012e014c326810f1e56524c47f89631e9e182c3048e7f1e7a068448587b31e4904de0db84c5012e014c126864d021e317479594931206221c01d85c1025204dc2a78f871dfd09361268c5d1cc909360be824d007236e4145830d012e014c32581b7098a0992145c0971a1d0996132844e849b025c126830d026a1514145430d821e396c04b8053104e181c41a87bf1d1e1e5c6a54137821e042409b830d06363d3a172ce671e5d0a9618d92f4849b025c029864b036e131422b817d1b720994094824d0517043c72d817d1b72025c029864b036e131422b88fb12b6240c44388f9242e0254146868f0f2e3ba47478e6b0a5e29cc1c1886c84cb043c72d88fb12b6025c029864b012a1894126828d0d1e1e5c172424d812e014c099858908a505f60db824d08b205f47328035051505f604b8265036e093422c817d0c4a00cc14582a5009e507c2a28fa2854b0bec09a8051283e3e8a145c09700a6099414b8095036e13142208aef1746506c4818797061d09960db824d08b2025c029810f098a3cac1328e5a849b025c0be8625049a014c08781b7098a181c30585930a860a2c795892f04cb2bbc01a82951ed2240c15282648517025c0be86250c0e09343058593029e) (q (ReplayFast.packedGroup 6 0x203a271c0010ec1130e00086768977000447e44ad800226f2252c0011191123e00094c4891b0004674444f8002346a221c00119f5110600088608853000491341a9800206a21c6c001165d081e000820686b70004b07430f80023fc20a3c001028d04f6000813c861b0004ab542fb80021cb2175c0012c150ba600095f485cb000484342a580024c62151c0010f510a2e00090de831b00040c6416580020592115c00125f50766000943e836f000470f419f80024e420c5c001245d062600093f682f3000450f411f8002047a09cc001143104de000939c826b00049c9413380024a8208bc0011915044600089a6821f0004964410980022852083c00124e503c600080f081ab000408b409b800220fa04bc00104550256000872d297d01de27b93b880ab0004407848480a719243a48eab0d1d003e30c84ac8003003c7cc810f026e194c0008055022218343128e2f1bc2131c714949309c223e442e8905202e2c8470485171c1d003e0ec8001801e01dc35580530c1a04440008de100aa181c0838fd71f7e138424e8d3480a7015409b809500a6131c7cc80d5033d025609b864f0002044404b86070c161c6c982849d13ea338a029c1370c9e00e422a88f9120a217430681110002378402a800f00ee182404d80d51e16062c0cf8095202e014c28b8e9681ab04dc327803908aa23fc4b18903110e23e494b80010d0604e4088806d012e181c30586090e3a095c08489551dee2534671874b085208bc4208721246e35ea04dc90510ba183408880011bc2015400780770c1618241718e7f1f5e062c0cf8095202e014c28b8eb8812b01543058609033e2c8424784e10ba9014e04d8eec8003003c03b86ab0312000402a81370072014c099900911f22174088817900aa04dc01c80530266402447d891f0272025c06a813509c23a3c3f48ce30d0e1412000c055026e00e402981332012240c44388f910ba025409c8111012e0a2406a8ec309c211ac74880008313014c09c8e710512014c09c82931e663b0ca1a8110826704dc029813900aa044426381891d8604cc2298293035606da0c4c2890267015409b84c7001e04cc03b4179a02e3ba47354139854a05e409c8055001e01dc30386090c1a062c73884e1180d05e6774811082730a947354055826e05e4088849d00a6192c7748fab1b4a01b404b800f00ee17fc29f8e3300720a2c29e852b08aa3fbc7ee88f9120623fc38d810b10ba249444389630a3213c409c8515219615540d9822f0312222449d886726860154273898c82f304dc2268111001e01dc303860b0546164c0d0853d0a5605dc0bc42a5854a04da151c1070f1e003c03b853f0a5638cc09b80971fde338c38d8fdc844b14443ba8558836f3e64799413785d604dc083800f00ee13740878111007a040ca6380c506a2006c7654137836e3e2c0888ee9026e3df20dbc097125904de007807709c21aac7c14111836e014c1518225026e04441728285094e36f2172c2a305d6374c11282a5812e30ba0dbc1b70546041c6fe82250222025c04a8797052651ea0dbc2a3044a003c03b803b036d04de3c782a3001e01dc29e853b0a5604dc6fe871b1bd50a8e0838111044a0a4404b800f00ee14fc29d8c2f1c463e8c0c08111044a0a4404b8c2f001e01dc328941f04b600345a7805128b2014c17d848d0a9238a214ec71b14ed08960078077044a14fc70142259b72044404b800f00ee06040838e8f0a7614ac73290371cf906de29d8dd2822306dc0888de4836f044400780770a7606dc04b822500a63e2c1328e76844b39dc00780770a763e2c329810f012e0894719828b00e630ba145c097001e01dc9828fdd0a663e1c7f782571e21089604b86532b761ef42538eb282233e6400780770a76025c0888ddf1f0639c4329822500a602545a7829511ae575493088a70a06392a088c00f00ee14ec1128053012a0a746dc8e65006a0a2c263864b08ae23e447d885d242e24144ad82a30a02138434684e302210a8e6dc8aed164204447299013014a0b049f5429d812a025c326829d098e00ec22b95d511f20a5427184a510ba241429b84e108d62c8402489411b810a763268095012e003c03b86070c1a374c14e829511ae229c4ad868d0a02140c26e8d58844b06dc007807709ba089214ec0971ba639945a795a48517192c04a84c7290a2d3c47c94b910ba0a542718fcd0221089632a87bd0e261b643694217914e256ca4e41379b72374c01d813683e300cca3d41b7842e08940db8129035a0a2c00780770a7a07c2145cdc91cb60bac795828b05d63cac04b8c2f0b0e2512145c09700a6099614a8c2e84b700cc143941c843f087c46b42578c9e0a920f8cf4f012e003c03b86070c1614ac29f85931e7a385c29d878f0e36338c7954179812e38cc7f78fdd206e3e2a09bc0971ba6499c6fe409b9f0e3b3204bc00f00ee14fc08381f107ce04dc5c982a3012e3a3c701809b0f1e1ef40298af91cee02540858d930fd20bac732930911f223fc47d892512c6256c28d85190e861a242a988430f8e003c2ff86ff12ad026e09b8307013605dc1dd41338d5639c204dc0971c06041c5c9810b1d1e07c41758e650c9e18fc0e68132812f041c5c6813701360c1c04b832f0c4a33e45c782eb05ca0a2c0bc825b18fd05e60838097026e0cbc31282eb0516) (ReplayFast.packedGroup 6 0x378e0198de29bd7282c32283b88e930a3c3a4479386761e4a679c33919e5379e2ff841e8d134f143444de59a4e107a6f1c295257929e60188a789bc344a4270912a8e07194c38144ab89c214242558b209bbf02cc20f4a198d520f941b68a189bbb02d43228a33077137661d1839d1a15374e3568dd29baf108420f83331a4d374e04e84e1244a405a6e0ca0b0a552dee00b89f096e737045b98b6b07f22dea6e6c6bd01352dfe5bf8b0c9b9356d49be8d4c98fb0f5c4b9476180021d8404b4add959e2b4c1ca8adc983309f413d862718f9139e2738ca3073e30626e2c54306a134563d08a03021e09f2670c27300592dce1f5840516e5206e40d8ce107f234526e0c403081e0fdc6734dbd9b7a34341fc8cde9b7b10141f58cee962b341c2028d4c87132c5458d8b0307122c222a6c40f0a9936ee175819f069d36e61fe840908162dea6dbc6c10d8e032c64d4db58fee1ac436b46ff8fee25ca172c26101a61bfca6b82e4999b07cc4038d5c962b51341c383a119992b1e0ae8a1290df2c745848ac71c422c52336c86f0cda0c9485e4db3833e1a526d6cb3706e92ac65518ab10be62a7a6d4c0ad2995369619f94c09b4708dca754b57966e0de2111c5730f1a08561758b56835b085411181ac9abb10846ae841e9b4302b415b4d9f8caa355a6cdc6550da536660ec927e9b2708bc44b4d9186f20bc44158a1719e5362e96c94108f932f743e48c129aff35fc2104d89908e1e7a6c2c0bb016a28d26c1d06d0e6253340ee4d818caa57fca1987ff0fee051a349c0430d2535fe176841e8c17182c04d412786660cfc0934d7d8ca652e26bdc7d1083d2e36216809b020f041c5c64d73828a00b238fd1a922de469c8d791ab24ae375438f4d6f906e10b4111856b0a625224297834c9ad30be417784189ac7467c3cb91e68f07213c3c1809a9ac31c8ca574d5d86660f92017c4dd005d290605e80b30fca29026adc8030cb6355e24686d085671af41594d55a912153a69ec11d0c31349e3ee94f69a3712343ef4af983d22be2689c03d29aa138a656c65b195a1b42687c30d019133f636686c5166d2e4605a80bd005a107c0e08b9099f70bac9f24a5f8036297a67cc5610b251e0e26184870f06285a1e8d2491c710ace1e882b299e70f9420f44b5896a22d2678c4172759205e5a78817090933a6000848699c7045c13d4cd590560f341bc42e5821e0b924d9cc8b136532ee360884f19631b1c3fb8c9b966e026a645c82b079a0dd23a9c3ab0ea61efa644c41f0ece1062640d0f721b60c6c8334c7f81722222295c37706f20ccc1dd402f883e17f4295802e98df1e041d5859898bb21341454c2d87524d9260bc10f05012f5e04d810f166e0a025e4c36501352ef612283b906c6025a5c9d0f121da1384877486da1ea43ac436906695574d045554b9185e60f925c7c6b1171b1f5c2234b7196621e1c22349579982255c68f4b658cba36b25b1c6ef05820cc421886c7105d2d5e17d854e94ff0adc3188a7e969f130c2424b378f121e142234b2f8ac24b4258fc56f0f192be65db80c502ea0c32561c6bb01352a3642a860e94ff18e43c64a7b812e2cc40ba4a778f4a1ebc04d4a6f8f1a026a534c6b5088d297e011817494a7047c2a74a1f8aca164a50cc09b07ca067c3c64a15833e481a4fac3cf083126f61e780ad1ff9269e160833108621ffc36286cd05f6111a4c8c56502e925e63fb87ff013525ce3d587bb013525762b0878c92af0e3c586456980ce15a24aac48d0da21d9c465494d80ea0e324a4c6d70f9a111a4a2d36f1a2524ee51d87be927306440ce8096925f46448ca84c7232d24b68ad9159098e4572488c48d08861b5a485c563093d23f63c68442856302944a782b091ef028c06048e78cfa3602465c82f0da1232613080d3033e0dac24684469123028c9ea45678ace31ca41ad1c9106a46ea444c281147e282c04b48878ae238e2441c21b042607d2440c82b10421efa3cec8810f3a2dd2440c40508062e2a43fc1eb03ca025a43ac5650cfa0dbc0ba85910f1921be336906e90db00e40d24861a03e0eea42dd4a7080610145a447b98caa1ee43888c40907f196c6cf483da33a0cbc8484835a39220d2312c62523a520d68e784cb238d20be51d8108904f00f4ac593e70c8a113a407c7f905d51fa602284db01891ea686b910321fa43748808511243a1c7a3cec40f1a191d862b18482834b192c7084193834a064c186474ba9a64a140c4955e8e93013c3338b1e8e5b550c5164723832a069c04b4327864e441a390c30d01891bfe08782828013192c26384e10012115a36dca3f012d1aae08c802c8d53041407e80968d1f086c11081268d171d8c67846778d1616da336c323064e447a31fc651006e39ca315c71b28a1189619790a68c33067c180460d87f20fac64e449b8206126a303c5b3139d0a966b182a489371c4c24d8607011d182e34580948c13493465a8e7e896f12dc2dc46078b161a922ffc1c5038200b22b4c569276d175605784c08aa708acaaf454d880632722a4c42f02ce025a29ccb9114a641a229bc51d0bbe506228dc8e105a5045e0328061012d020602d808100b2045a28bd41102d614a228ac6531d5d144e0ef80968a23132c6c2450581da49c2278c0ad012d13a632a89a11b1d139e9028bbd19460e245e040018002))) (q (ReplayFast.packedGroup 6 0x214c389934505ca1efc01784ba85cb28ec00b8bf4805f17341d8401f85ca1b2436186cb005e0ba405e8421140e007c59b4a078842107c4fbc2ed18590ba6017858905ca1b2436186cb005e040c26b80bd016a02ec26e8c21083e509421689f7140e086c1e98a0103820b54387871512162dc401682e900d619f413e4a078d9602f420f842d0d5127de322890b802e27da172c02f140e0b941208103141e078c4854a0f805e281c0b3842f0d51281e017858905ca372c5038821105a20c46da89d705aa196c13e8a0f03c629ea507c0fd05ca1f9401782410d52488c527858502061c4c9a280fd05ca00bc1208bf50f42519c3d08dd7012a17f42a74a0785ca3de46e5802f140e283c5004a07a68a0b945038a85a8de292e679809e940f0b947bc8dcb005e1aa40b4878d0975242e210869312c90b9601785891c6200bc2c482e48f07150c96e42e5a68a00bc2c48713109e0b549f687f7005e09041728807284a040c48583b30826105c19f87672abe56dc04f8783293231cc5fa90d9199234d46758c7b04c60a6c6f0490b8e26040c40394250fee213c16a8d1517e91f1e24f84c32acd0ace60685c5168d00be15989d30566136c081802f0566242c365842f0e260eec50386370f1228cc295867f093e12ec1f387c10f8e10443ee8b909433224c9be4a07805e0acc48583bb06820cfc19986cb140e094412780290c822f3c05e84dd1bae4f72503c02f05661b2436186cb085e2cdc22380bd083e1f5c25d490b8d921b0c365842f12162cdc5198dad09760f343e3490b940e1f1e05e841e85670acc2c08103005e0acc16a9425100e1c4c1f38d250f8e22fa436d2850022534408b47c787ce509440385c105aa556c2eb93ed10da202c3e08ccd035e242c50c87c71a0a57dc5c1490b99fe34bc69495b31c9d21b6437890b143221b46858b751a0a21046c94a199a1a354c6a38b8b109207da485ccff1a5e21b6ad9937c856700bc485802f085e292c32e8db502060acc25d878905aa21b41b2928506d60dbc00894d10a82150c1158e2e90db197436b86b318422d943f2842f1b6a12ec3c58789143212246bf836110d928665b287e50cba36d450d845d29a210bc25d878b0f121c5438780fd020a28646ef8e1e949700bc08187130566127c525890b9962005c4854a4b85aa53d43f28dcb1ef235fc1dd8a4b067e0ccc5e78c8b10da12240718c210d6637246eb85fd09822a142a7486d885e00440b7886c9aff372c3f282d529ea53f46458d7f0912038c6108d911b9308f405980b91c3d3646210841f05da349c6df4d7f885e00440b794d106e208ac6bf4c8ba54e4fac00d8488921727dc65842b3805e10bc081871307ce2fd416a80171962372c45f83bb0666242c1b28363250a12ec00887c1056653441158dd71723341c4498dc892172f3c2c948bf9b9610bc3d092850022006c03294d127d608ac210841f1916380a436d4d104563642017c02f13a600bc26d83b90e2a0b5401786cb098a268c08187130dfa03bc45f849f241a1e8426b80bd01764fb46108421083e0c1c216886d07a612ec26185610f1a122432080491216408c875957121e9242e3ea8e9d17224102436c10501fa1e8424f80ef0d52000448584410912197c716886d226a46847069040917f0ee43898103005e1c5416a86cb17ea22fc3d08d1504f6019405e8a7b0d51037e2e48b46805f037c6e581030e260f9c1dc82d504fa1e8401794250b02349656a8bed17c22fec11b93f90bae2fca017c71302060ee406f8dcb05aa09f43d087150e1e268c0778bf5005e349406994631b8e39647a3804f060e55ca692c65d1b6a026c6e58f79163d00be4d183b90e26040c37e80ef005e034c6e38f471a4a37dc086402f8206037c1dc87131b960b5413e87a117ea127c38a870f1ef215bc3c684bb1b6a0acc32d802f01fa041469e854f012a49bca448e1a9a7b1a4c0008440805f07cc01780a70d7d29ee1e9841e81bf201ca1287f7109e040c38983b905aa34544fb810307721c4c40189a30dfa03bc06f80d31b8e39647a38f4b006619443a440df8e26040c3fb8807284a0ee416a870f109e34545fa86c70d82268c37e84bb01be122c22e94d101fa1fdc5b88543077204143fb8d15100603bc04b8a5f0192105c69e8bcb03ba42248368de321ee19246fa40df909e1b0436387f70e26040c403942507721c3c25d8b7105aa34545fa849f0986285c10a869314f6037c071848894f7213c3fb84c3142e1c3c082800101e229ea718cb7b19611a263258688961f1124711839107322c3a711ce231945119e02084669c5f0d342104e2dabaa21b2715d3390b251e1e3c386809c3f10bc658802d1416387c04b4e29a26a43ac14491a09c4f0a3414990cc9c4b0a148a94e2387460e7c57a4e1f947e070420f4e1d8cba520a658c42f0e2a1c3c3608cb09c370d34693841a8fd7057c3f54e17885a025a273d20509cd384e5608adf15a6388456c4cf383da33cc2104e11a9fa0ddc51b8067014e30842444e0fa26637dc8c84e0d8c9a56ea704c2630be5381620f84211c070bb41f24cf586ee33d41bc4e018a7650926fec03b0cce0a240d24dfb880a4cb26f1c64d1bc537de01a8748972303bc0f194d108422e44183804924c137d695e80310a86419a6f9c79d037a36f26f8c1e30796107a6f7c541093d) (q (ReplayFast.packedGroup 6 0x33c25d848d0dae17342388043066a1a2c5e785b3ac4e1222238c007085e12ec38a848d0dae196c7bc801f069e0d7c17686a90b661f7a172c01f0b0e0eec03a8f791b96001c21780cf06ce0d843548693069e087e0cc853d0b0220d45ff407585aa040c389849f29ea001c00f9031043e496c38982d529ea040c86c801f206203f408293ed1ef2372c003842f0e2a1c3c06784710976123436b865b0b9a01d41bc8bcf069e12240219627141501d607e8105085e033c176807505c911c68188f791b9610bc067882b06ce0d8435483df0d262dcc40d834f03ca066481a84cd099244248a1828720ad087e07e810505aa53d46e5842f0e2a1c3c06787ab12e615ec24686d70b9a122461096271b7e1a2c937807581722dca003c471268a087c36386c108e2040c38982d5003e033c9f6875d105e1e845e98be117722fb43d4864714761664216800700ea283c5e18bdb063a279a3d4cbe1197a2fe44248a4b125d1d7600f82d527da1d7410f84710e2a098413d827d241a034c00d801d00ca154caaf8633021e5264638869303ca06fc98e87f125ce15cc5fa834f0a52327c12a83130f521cc2417c01f02060b549f6875d043e11c4077882f17722fb450b8be107662fe4183884914962f6c14d83eb135640e2525d39b1caa2d140fb8bf2942f163c5fa482f803e1c4c08182d527da1d7410f84712062285c9cd85851a0e100c5c2475d8eba087c360847102061c5438982d5003e033c9f681052582283c3238a4b0f42345413d8ce30fe21fd400e8693284a4b9caef882e94974b045e98be117722b545fc8237109210ec47788d52a160b8c961892f925e2f6a3aec471268a007c1dc821f07621d7438a82d51496098497c827b01a6043c00e80650aa64b9c527c693069d292e00f82d5043e1c3c36080cf0d8e0ee451d81b726fe0ec4183837b08e203bc50b8bdb17a62f845dc8ad505360fac56389aba1ae45844d59126942f087c23881030e26007c8188b6d263a56fc683421f942e1c4c08182d51b9609f410f87a108e229062c28bf4942f11c49a2871302060b546e5827d043e1e84238801f0dfa03bc5fd8be1258210148c8903f21d2466c3298e0e843f11c49a28a1702ee0dec16a8dcb04fa11c40818713003e033c07e8a4107660c1c525903117f22fec5f08841086a23b445e82bf185e4704825821f227d292e120879d1b7a293c0c44a41942e0b546e5827d08e2040c389801f0b1e0ebc6528a19a0622fd250bc01f1b960ee416a827d08e2040c389858317ea2c548184a118d621b5c05980b9148205b42e694ec941b2fec2028be088e3162400f847128de298c5068a0f9e463b3c15d8e588e5f1a4c49c44718b1211c22bac3d902420c12238d5d308e215d42458541003e0b5408180cf0c8e268c39787150e1e1c4c07795c710561f4c3fa8681284a09ec00e92e70a860d1c8fc89fb19260fac64c49fba32640fc874876d233527c61f5840316b91cbe06786c70e2a1c3c0658a1705d6571a323c6c70d821c543898a3b12761fc425d457588e2574c08187150e1e1c4c16a801f019e127ca7a87a10aea268c323867b08ee130c22187f10fa2041407e80951a7a153a323c6c70d821c5438780cf0c8e032c50b809b0e5e0bac59892c323f2322c5df8bc1176a24be1f595a08aeb1b1c36087150e2628f449d87f1098511c638a8dcb1ef211c432e86d7091a161c58f44718e26040cae982d51b9609f43d0870f003e127c2c389a3020a03f44f8857508e211e45208c7310b624bc5ff49f181fa04147bc8dcb0e2a1e3469e848d09761b5c32d85cd091227c461045cd80ce154caaf81890b9927c62d78dbe905f47e464f47e58fba4e2a345c42f141600b404b812106f1191e36386c10e2a1c3c067882f0196285c1dc809b0e5e1c941a445b38b6616b42a745a98b0617f2172c71506be0d841768097091a12ec11387de805f16a43ef401f805e162c00f402f8e260b940818a0f005e093c3d089f0805f0b9401786c90d86007c4298713127602f43454557a08a46cc14a90f285cb007c2c1801f005e214c16a8a0f0f6a1eac387837b0d9615c405e8421083e401c56583ab085a49bc4b987c10fca341c05e82d50d960f9c219864711de24d42ab889305c9155e05e86cb07ce3084a4c84cf08c6153c2878a19137e155c69f47e5817a2b2c1bd83e70b8227ec68382e588664df44758c131af2337464188c305c9191e599937d167500be00f86470b1e09040178dcb0e260b5408187e50b224d14503886d16c91f9600f802f0fca191c1d794630842078c52786a8940f08744188a848c8f007c3238a018b0e4d12323c713003e214c16a93ed020600bc3238a0f14021efc44087811a2a2e0a500c65b0f4636d425d8a011495191e00f85830206283c0178dcb28ce027c00f87ab097636d448586a929ca5264639871302b6191c08282d510da0dec9f683e70dfa03bc5fa90d9162e341c50382370866431447688bd14220afcadd8295228e452c8a484c709552e0e2c18bf496cb1e845fa4a7b95b62f9c1c38bd494271d4c66a841a941f161c00f4a07962e284c683490b87a6107c2e6c1bf25510b961319312805f007c429871310061b04363802f0e1e0b9449d859103461bfc174d345013d0b964039425121500be00f85870fee007c3878c5d100e509436386c11006) (ReplayFast.packedGroup 6 0x40c16a87a1140609f433e86271b6a12ea22fc5932a42117c6b78823105620cc3618b708dff1734345874b0b0a1bfa3a5c2d5000e31145d38c1d18ae30c47048ae48e5f1e84501827b29ae338a37fc4710d17160416a8103093e53d417480070b31183651f8de68b9b160c2c384708b331e845d74367947a1df42cc42e985d20d9c0038807284a314a087c0d3021d0ba62c48367000e246c1748cb107610ba61b380071236173419f83670c1a161c174460d8e1e1bfa2e6ccb1077112ae003891b19610d9e1b38585095516a60f186a887ef130c674436786ce274c255436787ee0d9c2559425000e175c2becc59188a2d4c7108c5087ef0fdc1dd83b906ce27fc3c5923f05aa08f42178dcb10d90fde1fb836726890fde429870f0f560fdc20f926f0b525094255c36708e3001c62943f78f56372c387871310a6001c48d82d5047a0fdc217828b091a21b4509822102de11c21fbc23d1b961c3c429810306ce0dec003891b05aa0ec413e841101fa281c0f1931b12e61aa450894e52932307c63186e709550d9e1fb84590b120fdc32e8db50e2a1c3c2c383b9085e026c1b3845d29a21aa22a6c4cf12f512ae6358c47183e2ebc6328c35187e211413188d887ef001c48d82d50e261c3c38a83f728c6108420d823d037a040c24f94f5000212ac1dd83b3032e3fac66a87c6895708f42c887ab12e60ec41e68379044211c21fbc7150e1e1c4c003891b067e040c24f854d07ee11ec5418a0709ba08521fbc713093e0b54a7a870f0e2a161c255800712360fdc33d810501fa4fb450380bd016a02ec6eb84bb083e00b46f5809507a6049a2a6c2d50e26040c24f94f51b96161c25583f70022019ca688a070aa512ae2be8561247d0fde389849f0e1e001c48d82d5191612246108105140e589c6df8dd7037e02e46f58fea85e33764584839f1635007e3248748800f007c37e80ef05aa1c4c00384c50d960bc426b80bd09ba4fb408194250f3a2864a7a83f70a9a12ac14a8bf48957435c87f90fb095643f22a6d1c522ca474425591ca87ef4134828904f095640e2046c08d0bfe1c8a178c0070d921b0c365871305aa007c06784db017a02ec081849f29ea0bc442d8b730f4216242c383b91bba2cdc67a42f185aa001c26d87130206127ca7a80fd020a02ec05a86c90d86131400f80cf01de16242c383f7166e28cc34582f108f62a0a1fbc9a30772464481f90e90e0644ca13cc2270b7108268819053052a475a03ac54d1b722d7c2028b68800f1c54387871305aa007c06780ef0206001c21780750cba04149a285810b9a1b046db8587166e06dc25d84430fe2082413c94f50a861624394902b0e320fdc18783bb0e5d173603a93450b02011416a93ed0cba001c21781030e2a1c3c00f80cf1b961b5c358848d295a17345b980b314161aa434989af0e960d9446483470a8247e43068c928e97122ca7645cd803e01d432e8dcb0dae1ac43898103000e10bc9a28715091a0b54387828b0b02033c07785cd06ca53d4464836f0f06150c2a0902b0e5f47e44fd8e23179517363898103000e10bc03a93450e2a197436b848d0a7604142c08045003e40c42e68a1b0a8615043948d0f06da0d9c8fc834f17951ca606789af03e91736763807487ef0fdc1fe83f108122daa1fbcc9313e20b961fb8b5e8413122c3404075800e10bc08187150e1e1c4c16a801f019e01d436086c71b6e2cdc0db84bb08864dfc3e894251b7e08245fa8d2b106a2db405980b914161aa44d7827921b20b9481a420980ea001c21786c1003e033c3638b3709761f446df80fd020a1c3c221942505aa06dc38a8db702061c4c24f94f508f608245b78471816602e434542e5899a132488482bb22cd082641a903117fd01d6003842f02061c4c16a801f1b9601d417293ed020a11c42e687a129fa2fec5f08bb917da2114397949918e62fbc41a86e70e5217045f982091caa2f6a397cce9090e1204aaf8c21037e36fa2e6c2d529ea4a14a4c80650aa6557c63981e5284a20d469542e580ea001c081871305aa007c1bd93ed05ca11c48188bfb17c22ee45f68845086a23b445e8977057a0a6c5ed8e552ab22fca238cdf3194a36f4176894e85cb03f40828f791b9610bc38a82d506ca534c942874b097612343548c852abd087e17683dc80eb001c217810300ea041407e821f0e5e57aa10fc01f019e1c4c0038dcb020601d42c3849f05aa53d43d094fd191603f4082842f043e216c05980b914161aa40c481e5037e206ca128dbf18220b945f383a1080a2b7a172c92d057643ac87884cd21e5087e00f80cf0e261c540038dcb020601d42c3849f05aa53d4a7e8c8b0e1e087c23880b301720b944158a3688e33de49f282d51b9653d400394fd19161c4c08187a1085e1c54387801f2abe1c642448c211b7e395418791f919462ed45e28bbf167e2f34420829b0b924e0a172c42f019e02cc05c93f514160dc490c86a8843f007c0678713000e372c7bc810300ea127c16a94f50f4210bc10f835106921a4c02186a906da384210fc0cf043d01d62c4858700ea0dec0818713093e118c003842f003e0eec238876f0f160d9c1b082e50d52216c34981e5069e509460887392b0e1e6c4c389370b9a2b4ca108be48b9b1014609447181fa041416a81030e26127ca7a8dcb000e10bc38a870f003e)))) (q (q (ReplayFast.packedGroup 6 0xee408180991252271c38782d7007a114c9f388e105a610acafd4b4189fa32a229cc0070da90b6600382d886270c4c29c43298652441259ed2ab09852cee3fc87f11451225e60d84f69083210444b4b338d861f7c25d4b3189ee4b4258fc79d18a52c6e0f481e3012d2c5631393028ebb04743ae4b0f93e21b52375c89b0dd61a02568c7d303b10df6568837d15a52c2641b88290f7d2c0618b832f22612bde2f0885895d3427487a831722e12b961cb8bd095c7196c24687f10da12b866128ae1073a2e7a56ed5770e560486090811d1c2e0bfa563c6b709810e461cb839115c50dfe1cb839106fe2c02561c84d0f7d1ade35b8ac2881b1034348481ba9b22b323d4c3150656438a321c7a90c86206c64b4ab5961e2b74542ca850742544a542ccd717d12a0e62e83b090cb0a2c60b47af885e1e0424647a58f5e1e92058c865016129362b88528949720549be4a3d942e366a2c8c591188928de4268808945310bc64d4a238ece110a50dc2a31b35285e31886290d41284e9d78bec90cb4fcc43246e78d7a41ac37382b694232ad46ac85011ac9283e65a841e8e6f1044122467789f220cc41687371461148e2918676940f101c66f4a03946213e2178c2f12b9527fe4158cf493e3196c3fc848d0da527ae13a844693cf2cdc3cd49e599fa27863b38978865327841948311211927868bc831721591e963d2848d0819274e17683de90eb019443a4081803602020f8c29503e1092e302824a935f100c9b044a389fe128a4d5c4fd269d26662e18a4c827b08ec09e43e993320fa20b8cdb902e126661fe89f08e5b1b045b144b78e1a1cb21e3c849078d0bd63eb82f4858f1ccc16341c7838e12da2edc8510bb5226e4cc8a8289ab135444d45758e6615d24cfc06713c9266600389c6930f1b1c3608007138e111a087c261021d25ee00382d68d5f08dc9c242a38d5e0a8a457c28f115d255ea9c8a22929f13dca7a492f8dd21a02496c3290656427a494c01324d1236672a8e7e8cdb19b4a1448c7869a27841a848bf802630ea40dc39d15ed099e1338dd5119d1f1e40d87c690db36b41278370906b362c351482f90a6094c3868db290372dfc1ce83a31a3d1f1e5f38c1107422b6a3d4c6431785147e28f85928f3754e451b478b99b6255a3aec121012d0bd617a83de8e972d145fd840717c11d0642987be87db1d045ec840707da2f7a3a0cb4916822d0a397c8451f26267a2fecd55069d16b62d685fc8dcf0f5c1a7468b87da33ba2e6cae718d20e8462345a7a0ba060485c447196e2026a06dcc2b01b630920bdc3f502f505c60b895291895100620085a688bf1734623443b808652321ccc34d08260c1216ac39904c63122163c3cd05fd09c605980b9005905fe32a86d68247164c2988270811306fc34540078112001c0bf812326422eca091c00701122e9409184072ab62cf20bfc089000e2eba044c0890b0a001c0bf8c5284c70e441cf8ca282ff1624044415187da05fa06dc407169502260038089188a036c99080070112048c2c8955b01b7001c62980898b02001c623858702a2001c22f82d518d2307c5738089109208dc494843b18c623ac37380db11860b1c130826329fa30d20a8c00702a2311400381510b02311a0a8c1510ada11c22e6d51f18d511c6238856f02a317341dd83b90246001c48d872f0e820544aad859082a31604397414182820544016474190ae509421787671b6e1e24221472f8b9a0dec044c2d5000e31a460f8ae718ca022442482370ee210ec47788eb126a260c46194211332118c989949918c51bfe4278db6811331a4573808918c91a2e10e89cf037a346a2c8cc59080e2d4a0b8c40107fe2d62091c00702462e9c003875d02471c4c0818171024609ee13d82e985d24414148905485d30a4c14b902484f7466c8748295207d05c638982e902e20dec16a80070b220984a7a949904f516460818123206110ce424843485d31c4c081817102460ba48188589093e0ee41dd85430a8240aa174c2d50246040ca7a903084f7315c6228c1d189e21249899287086905c600381710b1e1644629420d838228a20b8c71306f6048c081858720620b54003826129ea52646278ae5188a1d2c60e412f8976123432d87f10dad048e13d8123000e16145d74123800e05c413d8b9f174a0ba437e80ef159a08dc1c9843311de23ac461812f041a2ec442488c702461a2a106c27b0e5d04be00382d50dfe2e72091c849072608dc21988ef130624d41068123284257c4870812f0e824af2397c0070b062eba13dc71302e209ec365935884f7040c003817105d2246c16a827b19620b541748171020622fc13dc7a104f609f4397801b003a18c4319820f047a0ad4180878393d610823a5c23726264a1c21946ff84c253d4989949917551a2e5d694fd17410236216808c89574a5482041718e26001c3458ba702e21a2c00389d318a505c60b882e9020612ac16a88be8d17001c3ae868b08b2040c174868b0f4205c421785410a8611741a694d106d21aa22cccb370d01117e22f8c49073a2ba222fc39f07462b8a0b8c5cd05d2001c48d86ff02061d2c3c18171029e36120b8c10313a6001c48d82d50b32164ca7a827b02e2117a3c1c74b08b21bfa3a5c2e90dfe040c16a80070e9630643d08e01175d1d2e003874b0ebb16045d7474b85d2) (q (ReplayFast.packedGroup 6 0x13f65a48ab909fa2afa43cc87917fd1bee37d809a81cf039c5284c21a89e185260fc06109f10e561ca8dab0f51305627c80e70a15112e412844a871b1d741c64c0b9dde0d3a1acc82306b13016974928a97d740c41958b0a8f531ea4abe46a18caa1a8237dc10f0df52f4e42394b11b112f36906827f145112ce33384b29763076494840cb819620225d6d3df240e1cce39993f487b3025c1ec881a974b282c1bc4b9b8ebe194432691e886570c44195903d052a463a2c6c58d0aee120a5c8d1cb22f247040da910496ef554ca104b65852a4142345c68b1a192d665388cb6967b2f5456d8c0f17ce05742cf4b33837e16e2585d02d22460a3c86a4b09a05a0c5481048d9869e153c46c85fc8f531ea4abf4837905620cc41b84708bab1acc2ea412182420c0257cd3f3241a2eca54ec3a9085527de26184468c4b27dc6534395872a18924fbca9d19650e565ac911f065a41ba09ec2730279098e131839493a70bb44fb882b07bd1f6e3ed89d2827b059c09e92c68d771aec94146bd83ce1c821ebc291052e44820bec6bd07ae05f41c64aeb85b21c823f2c1c90fc9117e575845e8e9b2cf400d801d0e992bae5758d21081e2dda575c40508062e6a097c12f0e261e842c2858917e905a60b4835a872b2e945d88395173d29e601c8035203513c6322806a8673107c19c8d26815302a42784a398322289618693c88e970464187412f825e160c3a54a0f8f2e192453c474b8e9628e41784a0d8ac22e823a5c74b098a28923ceca0d174d1d2e38987a1025e001c37e874b018e4c749e189dd180a30522c8c79d0b211d2e09784dd09ae1b2c2f887130f421bf451c8be10e962d145fd8e21182a283c5f94a978b022fb251cc581025d289609780072692031a4aec007018d25362b884828c8f191c3ad8b08825f1c4c3d0812f0f13161c5fa477b8f7e1dec3be889a8803031c062801b15f10d2e5758c3718950456422811485ef0f5c5e941c38ae208549ee4135a8de3734798412f825e1c4c5b2412f83860bdc26281350e26127c16c8ab5025e0b5a17bc1350e26127c0e18b0b0e2a1c3c00389c70d861b2416b89a30f1228a44eb82d283871c4c09a849f0e1e0b5c4d18a250f1257ec1694135826a001c0e184c5018e078cac68713093e1c5438789c705b20b5c00087a1025e0bdc3fb86c10d8e10542618f3108e22eb4244412f800e031c0f68bb70e2a1c3c67884111b9657ec1698789251e0e342b0812f0699070e09a8713093e1e84610800703860bde6088adb17ce304c5e594ef0801070e5ff82d705b2001cac689dd0e2a1c3c4e384d709ee0d2c0f681e3082202fc05b80011ffa00b4169822105ee226c33d81c316650d2e1f38acb1e76107c2b7848909861f044eb83cd05a60394434834d0e722a5c3978be6826b1c4c09a8b90855f203c3f884c3130d04d600384c5176e031c24f87150e1e271c37e82d905ae0b043d0894d0d8e0d2c09a8bad17b246b48cf91372086192c4574135abf60abc35381bd026a0c021a5c6c70d82001c4e3895d05a64e6c10d821314720d2c0fa495d8d8e001c4e395fb055e06dca5a867b12b9253637e82c1179a1e84262894d182633ec6168c42979b466c8c8864b181525366e5849f129a0b4c2b7928e929b001c35a897f0dae010c32d8350869707bc40087f5069628a44a64b918e261c5438786fd05b21e8460f8c21172233ec6218c2d17d60ff45e64c218d962ffa5c8c6fd0e26307c3d08b91180b2ea45f1840518092e4638987a105b2308438a870f000e271c36186c9017e02dc4f38155175e127c1a38dbb172215bcafd83d71741308600386fd018e1b2c6104b918dfa307c3d08c311b760aec44d90eb21ea197c5c881a4944b268c5128ab4987f1a045c64c3b8286077c000802c9863457c8ac9125172230ca60ad19b207e464489980351865302e8cd903f115e44ca54bcc0b17d63054aca8a96985b102c2028bc098431e845d7885b183f43a48cd91911bfa44ca157c2af14522cdc1eb837297b32f645ff4c1d8a7e14f41a84c19a1d257548c8439987320d425f4d1a120820a5487542a1854254fa5f2c7550eca111a5efd049065e40625a1cb431a210dfe034879a86fb0dfc1be8edc8b5b16b404b4bd998b62a522d9d20d04ea05cc2d98a0a89f70c0c18943a7874e13ec12e4bd38d7a1f7a5e8c0d1272d2f3e37680072c4e4f2216ac27305ad098e13182d518492f160ec8446977f32e4a9982d2976b131436a4bb38df22eb607682d28f1353f4110928f0f120dda5d5c2d305ad2e8604d84c30f192e7616b82e101c20b4a5c8c035007240623a6c1cb00011d1e1ea81ca8c2b1d3430a8746929f253c9684b8b82ae35ca5c1d1ad20860a548784af596361082578c32b232d035607e80d495cb1b646cd46b9935635da1becae506f90e7616686b8870b1acc570437f86fe0e7457a838515e10e761ce838b190d2b8651885a28d4319cc3504a17942e21da41ec83d21d1206e3ae830287232b841c8881a96ff1c4c1704a9d8a062a725b8ca3109e50b6621882d785b20b5a5b7d20309ed10ae215892096d306f47fe4b639a161a1c6844b3d967a121a5afcb17025a2e125aec6ef000e271c361889b166e09d4340442b885639e25acc32b2b25189631290fe969700f4229851a9693140cacb4b4398c22a92215cd5f0b0e) (ReplayFast.packedGroup 6 0x53c041807f043a086c120800705ae0b04198820d0c1a32243b489e5118d0fce61c83f316a1326e00386a4948f38e41698bb3148d2c265c18bf4879f153c60585b1161101ae070851b148e1d9c035860c838b10641e781c1038a0f2c670938698633c545d54ae39056208457143f187e20b924fbc273282230c24e0c9f72271231e1a68351118e0e343ff854684a7094412980cf13821e0a645c2d9012d31ae1988c5985820b5a628c44f18a207d410e81b910360ea41824c518666078c2a482fe989b0b6458d4c31890253b25a0cca7168232ca60cc2d91a1d186630c8ca68e8f341caa58b84815b02b43a347d9a832480c15b87d90b6d2eae8458c9e81971b54a3080ca85eb0bd42234b83abca352a598c31307c20b92552c6d5107232e46354a9d8cba32e24fbd121050a4542106c1c504192626104910322ee42ac80191d68e4354f4a1986dc8d7b313462885c318b118665b385c5195d16b611989aa8b3b223449a934d0b3a5082095c12b0b5a08d4552460b8b8e3032303cb8d0e950a860f682a08b7349bc1b089228b5b04ac586459989ee0b5a0f5c0c703d61c822adc6c70d8216642a94517a37a165c8dc45159862186223dc0c700861af223ac2d91aad0d0e16c82af891a27da154d11d2312145485d41578b0e0b8438781570cb6271c16c87150e260d0c67d86c1055e2cec154849e8687055c3b48343153a298a1a1c1570e2a0b641a0833706860bac389873906f6271c2b7849f0b1214f4297858108c611d444d867f14c62e0ca088219131216e423d8e131822561c2ad8c0888f7117c818447585b20bac32d8dcb0dae29a40cc8229129e0b5c44b893082af16240ab83ba85df0b64238415782ae2a740d583b882af1624389849f0e1e0b640ab86cb0d8e1b0442789c707720b5c59b8a290aa632ec0db84430fa22edcafd8c1882af055c125c1ab0855055e2c487130776055c0aa81570b5a0ee424f89c70ade153c12586c30d922cdc17784d7016e02fc4a78dc085df02fc05b834f05de11eca5d424b8ade055c1dc849f1b96092c2088b272bf612240d8842f06c653d49478b1a8497372c1a7902b164e0bb424495fb03632ecc16b41578b5a0ee424f89c70ade055c19f841f0a9e031c36186c9166e06c4295822102de135c65a855f0a2e12220d8c49f29ea135c37c41578b0209141dc842f093e271c0d883350a62055c0a280c70d861b2459b8a2f08ea29441bc822102de05e45d541b18b0215bc2d683b90a9e181c36186c90c160d3c17694bb1662117c8188baf152a2f9c6048b4715b6304c6038bdd02be06c4125460b938e0ee430386c90d862cdc2d6854f0b0209142b7842f093e53d433f86ef251e1c5430546078b5a153c2c082450ade0ee4217849f1b960d3c605836106be0b5c38a870f251e181c04b45ad93ba13741dc842f0b5a14fc1a7836105da178c38a870f09764aa448845ad877210bcae8836106be372c24f856f0b02091416b84bb251e16b2506c6b1141a1232643c2fb17412b163628be4950f2a1c5624b318d2e2cc2103c0191476081a642c2790fbd037e06f8c12970714f45318d33282103ce11c932f01e52c1680d90ad052a41a2542cb052b9d1d4e5c1875320be0a4c8134753852e0a4488e43d787ae418414990288d1f0b4c347851a8dff0c846d591f88aa710bc37f413b82761d4a224c553164d0fd62248a8482a7054c1fa4c83908a5812355c2530d5529a61288a6894b7271c0038a5a8447208c1114c7f847a31fa4aac00712a922261278888904f271c4134729847a1ca23a9c7810ea5232612988c886cf033c1b346dd8a8e363c42c8a6e896b1b7436f88a288eb11d425a4c3b996a1f449e98ffc88eb11d461d4c1988ee19fc28d804318152dae13d8c1887e310241f483f116d5319600992cc984b0e7404d415387fa0fc42058ce68287054c0a1802c92872284a9f492d8d6a4baa08cc11929921ccc17e417d82fa026a44bc897176520f6428959885cb0fa464782e518490cb642581f6864f42648d790f1128646a2190c32d063f319418f832720d10c7e190831f20e50cb641e892d21ee0cb48334837904620da578caf11a320c8419290fe98f745ac1df918698d756e41824af19a322bc48784c69971e0f8a632c323063a0c948574c619ac6479214ed0e9053a466262dc75d05f9315e3438bd2862b0c548184a318472393a498d28f25a20b4a061c883018522d607384fc81d713dca7a80ea81cf039c51888b48ab71dc40af89310ab5313e01895ac98930b9c31988b097370054a7d475f97361d7c88786492219311e8df95d52205310e1b083cd013530ee07384f8986f1dcc0ae94fe986310b417e44b5805a039c25a49ff8cf64e8a2f3c5e71b7d0f7e17689ff07bd30b60f38c3a97d71fc43fc8d98828f1fc43fc814689e313c40164b3188e6127a584c5fd196a302a558cd2b1a92140c5564a8b84e60eca508cab11515281e54395828df32cc424f46798df228a228bc6331cfe145a279c03500724052075c4f509e603ac33c49518aba4b4227ec4fd142111ee23d802c8d1708641e583788c8302ac63844078c8214a21ecc35f06c20f644e7809687f725443458a07077a0fec4a8432b9a1235442038b86862b2fac19583151612431c14790e4972316043524b499722475255fcc7b262634d2528c56f25a1))) (q (ReplayFast.packedGroup 6 0xb3c78f8b9f057645ec229810329aa1c8a10bc64d052a085c807444f8c9a0a54028844e81ab03544a1493fa1ce24fc46b49bfa1ce3c7c0f689cf060e09948bf89bf2c19273e0f680d5298127060148a38937f439c0f68f1f01aa0c1c13289898a8645fa4b2c3bb156a45ca29cc9dd09ba201c29c4193832624a249fd23b0009066e0578d60831f36940f6819b031e2892113c471044d23f61dd95110771238600392d9011e04ba465c833107627c422548778ca20c94662825c87f70fec4498c4690c744e486889c0829f053c69385d4906320a44188808871b0db41c64241843606f412043d987b2048232bc84f0cae1fc4360870d101e2f121d6c18907591df63be872c8ed71dac5aa4787846e1dc41d084e48ed716045a9474d8d66340a3a3cc0f108e3042390c1ef01a90a8e15188ca8e33161c57246fba0d6309236ec2a310ed1abe6e8934a8c8b344411b8b228c6300a4183832123f202f492c43879a0e00a458b83871991182e0218029017a05622f6ca7b167916d65a38c1318121474305444f806651a215ac2510c8a0adc15a88e1089d16b62238ad11e610c6e18d94a885073a8460f82828117005400e808a8aeb15743c345578b0616141dc454b877231f418244e795522a845518ab315562a9a13ec36504f910be2b18592883326042a740d580520352204c543093d0cb66538c29196632645b3832d195d0e161c286d2880f00a45af43ff8bc2153a1fed0f9227e56ec82543f78a76127a0c5c1cb03150fce5c48d0b1a8a38846a943f19a122e1c6a18e211aa105d6033817487d3008c1798ffc87b7212c35743d780a224fa1e7c54f0aba1822018c3e907e20fcc172401f8062007a1d6c81b06f10e760148ae686ab25cc67c42f7833e0bdc04d434799ca312a194c9bf1626058458142f5864a5752155ca8b05ad0aa641c946111f9094e409879884833684169408381062f0a113c4c3090d05c65a081708447013c81f421d9a8a1a1c6a1420d86aa152a07dc0af01f6273a0e2cb4517121a1c5c341ad96de2be20c8cb4517de2fdc5f095510b5a2fb20b8d1ef20ba47ac3b6911a82cf2e642018d1e82cb093c034802c82c7033c634414f8f060f720a6c34923f22f2a09fc0af097d037613080d3091a037207fc3d70aad03ee2da84c081bb1ffc3fb897905a21bea06dc2d11791021641b856a8053036c16c80ff005202143918b7b144d036e2c48029016602e40a580db16f628d206dc0fd1ad600a40a5809f0b1616142b98007032e06a458d887f037e036c1d487211815036e014814b01fa35ac04f8197163621fc39481a9037e065c07e858b0b1200a405e8241029615cc1d982d704e653b444b89f7090218cc6284029820600a2035d1d116ca43fa014c58b000e2cb46358029048201ac0b3842f061a28842c4858505ae09cc5fa81a30f4101ae0148167085e1aa416b8a09005209044b281670b0a1624af583ad0ae610bc1868d6b02ee001c35482d701f604fc03588631c724fcc06e80bb01b62fd206ec007005a070464f8b6d16120ca2035c0fb00520b5c0b3842f0d5203f412085850b1215cc186800700d603749f98bf51e2a436206ec487148e18c4a0883d5056d01ae0148167048257ac2b989650b12161416b813f01f610bc35480fd061a05dc05d802d044e1d749c380dd00ea01aa09fc42f0d5203f400381c5084210644fa80bb07a60f2c0e48a47270e23141b282d1139e1fec61840fb80520b5c0b3842f0d5203f412089650b0a16242b9801104e6557c0e294ed148e037403a8a1881bb059cafd8cfd07aa0de2014c1030051023659482f480eb05c403a407f80fe2d4c1ff8c44805300a40678007011a053c06e8d8519861c641a383510ed62a9206ec197048235ac046814f013e0c3400385892762162c2c28573005203f416b86a901ba4fcc39082d7013e0d3c1e7857501f62c7c42c8bf52062043c168819f14dd03ee2fa822317e90376523839d01ba14f429787570ed21f6442c874d07b62e8206ec34f079e1b9c3ae89ff07aa026c57b81ca811b00a4067808d029a04fc06e81911ad6090400382d91832025c262858b0b121a940d184e701f6325c6138b6108062daa07dc1af0252162c2c28589055102362c585850b1200a40678007121e3614352821d05ad020e5d38409168901fe1fe840916e901ae4498c9f131214f418940298052053c09485850b12162c0c884e7083210b400386a9035e0aa464f40298ae635ac0b1809f01064cfc07d808500fe01ac01480fb010609040ca8723041a343a014c4210832201c401808d0a9e32d4014840682c701ac0b2858b0b0a4b740b18cc3035a15cc003872104a6361436a883907310596003806b035a162c2c48d810b0a330c12085731ad603bc210880710061ffc3fb854f0ebe05941fb926b0f42360c64f421d843a3c545fa93f3241a1e8210ec75317e901ae0d1806a8357027435682aa80d706ac6b5806b013e065c354406b8482001c6b5821b043a26f42c485850b163604487834105ae2be45fa822309ba294c0354223a8c2557c78a85ec80d70b04198858b0b0a16244de80a3043a08642b98d6b000e137405d854f005a01ac13b82d1134e1b7411188591216026a154c7471a3a352a06dcf1517060aa48f2407580ea036a390c65b0ed21c82463c2d90e4518361429146841b) (q (ReplayFast.packedGroup 6 0x33d4afd8b9c812b36fc2d180cf0206001ca3080cb0cba127c2b78489012a004400d955f185a153a0adc5f5020616b43ff80cf017a1164428884d1052209441088230caa1a0c15487e1000e02d405d84d70b4612442b792630d3e2e7461d8ffd0cf2056c10c83e11cfe503c0948deb00521f1c56584c5000e03bc3cd86310bda12ac819829d02ce2e4c68b8c630c6e35d20b3d473293e059c47d891f0a0e14343708bd32b8a1dcc660429d853a467233cc0fd0d52070452146378806167c56445ad8bea19e432a86c50c6e161c16c86b9105a1f342d6800717391ae60038bb08d4f00a43c542fb85b20bea31bc637000e161c94846799342098406980070b0e2ec21b0c029000e29b4ab683a106c117d60038718865b2944a7a867924190aa600385f90bd6201c15485f50bc214fc601832106590e16003838485530aa42c3826101a600a42598a23077512ce014836507710aa62fa8103000e0aa425986b51b360fda259c0070966201c06786a7145a2e72353c2a902060fda350cb9d0ece0eea1b0d56d1ace1ae46c642a985520d8429f8491100e0aa42f581030c2b1e842eec32117950d864038c1c8553201c2fa800709d61d9c2ee8a230ade161c29f82a906c20d3a2eec00728de2e72275c0291cf1135604a940e8967151c2fa883887b3067c1ec438d812e0f8c1c6809a89372efc16b44958bfe4ada233c5811821113e656831e876b0a446be438394be02a213ec82b1046043c13e42dd90460d8428a42db861a02941af8bac85473434682884116e9097660a928a84b7093440486d6849b1ac44a441f1860e09920d5c7e30c2900160e98004831b19440198325052209720b0c65b1b1e54f453b8cac805707c40bb818d211e439c126918f035644c4144866702c240f432689bf22f600ac37e868d115e258416088ad201e0aec151402b849a463c0b0903d21ce06ac898864d005622bc160825a805709348c78161207a07c40bb818d211e439c8c581ab22620a2401989bf22f6010c027802b0c9a244c12d82c109ee4bc425988b3242e0aec43888a522aa01e446b95fb25a625fc280840b0d4e47fc99d8d7884b700ac16d41f1a1ce09348c781ab22620a243338161207a00ac32681f0831b439c126918f035644c4144866702c240f4015864d031a07c603d886b10e6485c4b0901314ce1a320c6c1ab2262058481e90e7049a463c3268667051207c4346895f12022bbc8bf9345049a463c87381ab2262462c0b0903d031a1934333828903e21a344af890115de45fc022804f192245cc0bb812906260c1c4ac921727c60d4c1da802b10ba3c7c245857b2306100480b84cf230907c60b0903d21ce06ac898918b049a463c1448033009e193401586fd05ba0b0497888b3242e2434438890112b22bbc668917f1d8e460a0c6c04f0c9a3244333828911ae096c0f888a5114e485c4ad93e30d1a542c3b9870111a5058687381610076588c8bf4161807a439c8c5824d231e06ac8988289005619341258621230a588c8bf86cf098e4acc0c6402b820609348c7918b089e460c0d5913100ae03bc33390e70512193481e803300f256ec3a4943910d621cc380921712c24f8c4028161070600aa227c44f08ce45fa227c0ef035644c4126918f21ce19348c58f1f020640f422795bb0e060c1c26687212319119e014854308ce113e873908f006e03bc0d59131049a463c3338289207a013c03c886b242e3164136424d889e03bc12684951311113e227849b2305125687381ab2262125470a903c889f09344c4918b035644c4873824d089e527c47c885d15fa405c26f8c732309126e0d59131092a40f402790e7050e093478f84d522fe194c22795d5086e0c1c0bb89cf23f2055c24d44d58a86093224ac5dd0499113e8c584cd098e463426a9184849b113c24a903d049a58a48bf4495889e125424dc7130d4109360d59131009e439c143908f0ca609346488c2f02ee45cc18387bd12c9113e3899183089e45fc24d908f21ce13ac8b9834d0646125c5e144eb8f7a51d224dc1ab2262439c143849b2079113e873908f006e06ac898865308aa240c456844f22e613ac143824b207913ae01b865308aa23e490b8c591bf1113e1428e88831b00f418390e71e3e45cc8fc89df29aa423ca60886901420632151d3ed22a9017602e861c846b1c4c32a82a3058506ae0d5918f0cea0b5c1688f1f058610a438984e883570b5c164915521ce1c8c81e8295035608d48b9844f211e0d340c08323159e24fc66181cd0f05113e78f89bf03da06760ce89c0846b439c8bd834923f20aec5cf41ab8e4640f416b82c922aa0b4416782c121ce3c7c11a82bb22f614e48c6844f230619fc03494d311ce2c6c4bc84211bae107c1838dbf077a235c8c281ab1149113e8c590e7207a0a54341846327e631cc8c284c909c22fbcaa68bfc846b439c391903d052a00cc32682d705924554160900f114a22ac45388b710ba21c44ad89931286460c10b8b4d089e2bb4668823509d5250e8738723207a0a5416b82c922aa0b0480788a5116e264c8c28ba70cfe534c78f85671b7e135c8bf81571752462c35484cd0b564632391d0e705ae0b3c78f824b22e600f439191f90646250c847472385ae092c01e82cf1e3e1c8c1a4834d1287114c08194d503191c8e16b82c922aa439c8b98293007a) (ReplayFast.packedGroup 6 0x57542138ba31b0e0c1ca48909e838f013c147866700f209b4160864d099a43049f68539210242bc15d89e90fde229c2818c7880f3013c14a864d006622cc90b88711202256403c899d0a0616fa0cec36306d2427c185802a830f13142639279216d05666a685c91709052eac582df00b2016c43f4139821e0a0a088c75b0385043692488c929f9003e482885d00a21384007846a80c738e45d98063148d024e2a1853f0a620b640218129021a22849e480c7033a05640e382e10d961b0c36481110272160c2b6858110ae52bc307822d0422024c0a587b310da0fcc43783290712061a0a5c30705e22384874919104f630ba049c53f02720b8442b860f042208b408693c905b206742c08f3b179e15b42418111018e150c05386c90d96010c4508159060e14c40e380930252063c19a814a830f0614151888d11de281a0a5c37b0b0215b42c18557106a15f41f9886f05fe0a8c424932d030e091c14a82650066235c5f78bf317e246f48db8465114904e6088810d018e150c29f93c905c21b2c02188a105b206740ac83070a62071c262809111ee04e4a57814b031e0cd41ee889307f61c4c104414b8d9614fc3898143912603fc5fa4139821a150c1708bcf1e7615bc0ab81390e260dca09cc10d0539044608680c70a860b8436486cb179e010c45082d9033a056479d854507ce16442b78157069249b41b9812f0e1a1a5c38888c9050104362a182e105b2079c0ef89c7021a02dc0a181170a7e07b49cc8139025e055c0888043185a052c0aa85310d861b2404285930f7a07ea042c16d010907ee2a186c90a8a04bc0ab89c70f56327c08c86330e1e214c4e38607062a2fd208cc6c9125e226a088c2d903ce077c4e3810d016e050c08b853f03da4e6409c85830ada160498e93c302ea0554acd90311845043629f810d263a4f0c36a410d808603141c280a70a7e271c59382d908f608844bf815503ce07b40ef8545021a4e6c22596270ec237b40888839072a327a088c53f0a8a112c1ac939b0442052c0aa86c7109e0444404874b04b61ea408c812303f61d041b1868082334e6c29f854508960554427874b029614c42208571076e2bfc1729196821b0e1402180c5014e14fc4e38531164e09e416c847b044225fc0aa81ed0a8a3de436a855f1bda0b6c0868119072a2d646498c7b239d0b6e1c282d908f6088402180c5014e1b542af8ded1b9653940a5815503ce07b42a281230f02214c3d7817f0e820b6c3d48c9e870b2c9c0f382d90296077c23d82210ade010c06280a70a86055c170855f0e26138c1b9c409025e19fc244432daa3638e41b942ffa3ae47448e291cb23aa165c7ce42e5a2ba1c7c1df916e853b0b640ce926c84474b441b941dd82de0dc20c5c1ef25a905ee17082d70dde0b4a0a3c65b0cae051a0bac6552866037434e415b8e861c5c516415390762094419870d1b3d053e0a9814f193a30ac1f58c94829f1f840bd83f9080a323a09bcc130b862ffa086c1bd02320f7206ec7b70f4e367a069ce271c51032e065902321ea43ac4a990c881971f54669904116f244d2056c2232265027e8f7905d223609948f14095813e1164003809510721974369863d070a1174a6885870ade001c41c946101fa126c3ff800704c20374069878d06de1aa204fc095000e02b4065876708260cfcafd809f14c627841b28b9c819713ac056c56f02b6161c15480ad012a104c01481030fee1ffc2c0842d082a032c08780d50a9e0b5ca3b849f05a21be490689a712f20dac0a740cb8ebe040c01480ef0f4215bc55a8bcb01aa153c08682d71efe18245d98c72815b056c04a8103015a15bc24f95fb0195043639881dd271a013c8648b0120e9032e16c8105000e0b5c5ce8bb32af232240f18000815b15bc0ad8103093e0984069824f000e025405688392bf6161c3ff87f7055201a4968894f1bd236fc276854f12f22e842d8852506d609c41a68782815b02543ff87f702b6040c36286cd093e02b4127832c815b056c081849f08c615bc26b80bb016a1b343628587012a1ffc2c087f707ce0aa401487a10196279c05680ef01a604343538f4712a6371a056c4c30159032e198891b13de27cc4fc89b7053624cca1040ad820a03f405e80bb016a111c4f385230196503c293818a812b056c1548103019e0d6422580fd020a20c40b380ad101212343e987d11b7e025422c86cd016a02ec05e856f093e3f444f380cb09a902b641080ac819703f408280f10206102401481750d520c340e585311b8502b60828167055220c42c080fd02b6112c0678103000e032c5ce80a5026e010c07881790a620534204860b185a4cfc6e18001015a0d220a6c0fd020a05e40818007153a127c3498000826f0d4430a40cb82ce040c16b858102b6001ca3b80cb241a2be424f84092a9a11741a88321107252b417f8b410ea60532065d47702ce040c2b7810505ae0aa441880fd02b6161c2258359019e00a400380cb04e620e414e8ab507c21ca409b821906ea343c40d845d039236fc37c413786420d4c95b813705ca43a4848827b22da4674627903e87c3040c2048693008616cc354429d86920d44349813682cf0aa4418815b0b0e112c1ac80cf0052001c1dc83bb019651840b394d310c21a4c3544167973a543cafd40cb85ae040c014800708b2135c519856f0df2))))) (q (q (q (ReplayFast.packedGroup 6 0x57c49a8c0d17ba204c5c0426fa55a0b5c36a95fb04de4cf46398cb484df0b5c57d865d255a09b404b80270a8e0384218801904de153c2da85510a52041408f426f804e025c16b86d52bf60ab435a85d905921e84166843104a2117c05d90311b52275c35489731bd509b613692ad012e00a416b802715961ad42ec82c9053257ec15685310fb22e5c22f826f175e2f9c15e932b266109be3d09467206109b616b86b50bb24ab41649035004e04a436a84c515f619740708431012e00a4afd810501aa05e41838baf10b6311c80383c903ba17b20c4c351069e0fa4176854a804f1b542f486d50d6a176416b82c9012e00a414c8e0b2bf6040c26b8cb50b0216442be83f110de0bc415e88c111e2009c5f08d0d16ea34142e3903482db10a4931414d906e28ec2c94097a7da4ecc2fc816d01c200a49d9946f263a08f400c86b5029a1fdc6d4809702e602542c982cd18b905b69d980e1005251bc11e86b504da05346d48415012e3ff41c18565059a25e20a6c0e100524ecca37931d047a006435a8251017a57ec05280b91b361f4c532818902da28dc0a6859284db17e49d9401982061ad4128826d0bb251bc3f887f903b20064161426d84da196c57d875b0ff21fc465c946f00521ad4128880f013611c4534867b2a9a38aa136c2cd05ad09ae16c8a1a84d30c74aea4235880e327a116c65d0a99085e26587ca83f7352c4248d06838f18348864187830e4474325910a830f193432991e482eb17dc441413d8cb61b4203dc03d02061882020c0dd0b4900260048d5f027a42cc85e9073203a010484f8291030e01ec0ba949f2baa23e4183832106162414015813d2166002429c90c1033a135c85b81c70792420428890bf0ade18220e3c13d216657ec92690810a2242fa0cec6d510722edc57980c682eb04f48598009098a131c26686d5216e43042f380c680f7002403d84c5051d01ee839909f052204f485995d5064204f4859949f120621cc47c8905242e0a44aea89c7001239140ce90c30caa360414f907b009e01ec1c081750f4e09a413689790582135c25b9537216e137c5909080833b04f4859949f11f6256c481887311f2241442e8653007600240e3828f19a251dc26b90b5210242dc6ce8698830f42f480e818701de085a0c3c0ef20e6010484f901d027a42cc85e8009033a430c24890b500a2061c1da419d805240748398041213e0a4409e90b3217a391434181c7093e53d4906827f0cfe011c03482cf020a067405a80bb045a1d740b2419d8052427c09e90b320e6067456b95d507262f8a0cec0090daa093c09e90b31c8a131c26690b72182029c6df880718061afc3fe8c7f0b5642bc1c68b308083407409e90b3217a0024722819d2186071c14a81fb01de00a410b849f29ea4834946827f06ca08b436a8041088656bc26690c0845b131426b95d50df20c1c2bd8b2a842f0024141826e83f70024170419d801204f485986531c8a08d483d8a1b009e0a1c262961f297104f632e8045001242f49a284db2a661b5404a8581018a589c27e40419c8a01a4023827f11ce420415d8979215d0026004901d00821c4c861829520e5010638990c30012407485e86fd20e600cc0e3864d28ee4204020813d0d1a25644b0885d115a403c46b82bb215e067485a849f1bc62bb426d84ff24c9067618387132186002480e9073038e1c3c00389c71c8a19fc034920d164a154c0ce8af4827b1c4c8618009203a41cc0e387150e1e001c32f8665216a53d4906813d09b61b2426b8157021a1be2020d073217a4d145d390b3057642bc29c90c1099a06945f6866509ae292485a40098012017c85a822d03f500260048217216a01040fd42178012085c135822d216509ae37e90730c3e430c6fe826b20f5085e003821703f642d414ec03d29d1085e2628007164e001c31a41fba0e642cc30f90c30c9a1bf410b81fb2939085e30f90c320e6001c149909f00124d4209ec2df000e1bf459380c7053a04f4a6390c103d2407416d86ef052a1c5430790bd17b21334b1387e9216504f680e82c9210242bc15d813d21860a5410b90b5241a40ac5cf831306ba0c8209ec2c1066208d4904909f06a204f41c842dba0e60b6c003829d203a071c16fc71321850b6e003829d203a0b24840907305b642bc15d8ba905220a5484f823521850b6e83982cf0592001c14e901d018e1bbc72294c703d22c6c38987152186183c85e829517b2589c57c87e9033a5754859429d80120f1211ac2d705a219d416083311c8a08d2147c26d0da90a0e9a290b309ae42dc2629073293e1c0c47c907b28ee292484090b5013a003a137d345216642f48398a3d0daa430c1368103203a0a545fa8bed0bb6131c6df90b684db2ac498e80c684d701a4004861c80830104135422da68a0026004849921650026081861f218641cc326844d02ae427c1498493216a0024979949c8013124c85a90bd0206187c861895912be21744808009216e00f431041fb92be2404a2941c7a0f642f40e390b3045a131402281fb0dfa19749a285670daa20e436980950b0218f412dcbb7116907ee83d90bd045a071c8598033051e199c326804f0e9216fc27f895910ba11ac0fd422da0f642f40e390b3008a197426d8567148a42dc8408dd303f73b1c85a41c780660a3c333864d009e01e41378353038e) (q (ReplayFast.packedGroup 6 0x8aa0ecc2d903b1067e16c819e823f0b6408f413385b204ca084c2d9021103c616c80f081370b6404d426d85b22f5a12dcfd1051d050616c81df0282079c00041eb864a00220a8cb7302a106d611b8b5a82a31dac0a88346834b2d8c5f0419385b210a2083c82b020d060e78a80071bd9059e1d0958282c30b6411d86da828f0b640b0413589b60bfa080c019018d039e8ba91cd237643fc0da91c680f31344080404b836e04d2024c07900921314025901b1c3a428403d841280f3012c80d8499009241a48508407007601e4848404985b2012c80d9069028e42b401e807b0206429c02484dd03d62244929822102c642440738d6082c70b640c940e784420a4c24990a7214a428c27a84e117f90126025901b00f64294081803d028e42b4834864d01ce136c850803b08ae23e490b890502c6012483f8b2109c253a485140498096406c0819069028e42b4afd80a528ee4fb449690770582209c144804925e1058e0a380e709b642b4025901b20d21934850803b08ae23ec4ad8903115a23e4482921700f600f42039091052632ac183831f0616196c842872b02c651dc9f68a6920ee0b0432f8f0f0f85058e85280cf20fe136459085951a4613849268e7f214611e423b85ff02c5039e025901b0206494c06380a303ea08ec494404b828e42b4067806d009619742b38045268a136c85380e72aba059c84882970306136c9a280450ace197406788392a8e16042c3825b268a160426d85670052168c1b0416780964d1426d81a50daa15040b382e0834b01b40a38b050096429c022934509b6060e003870f018a589c2c08bd881cf0b641fb81eb0706031c5db85f91ef21b546e580e70e2a09344cf82ae80f3429c2628147215a133426390ab214a1acc41f8617001242a43cb871b063e499a025d0a1028e42b48539069009641dc03c8c592025012e0368147160a42b4850864b28ee012c203818317da069426b94b9149201448514183974e41fc83490a7098a133426390ab214a1acc6398dbf107e39545ed829b185e2ee4189928d27e5012e0368147160a41a4853909100961334855853d1b2a0022025c06d212251dc83f8147160a41a48538035215a192c70c80cf133a575447c890311f6069418f830b10ba2414439895b297201f429e908519a20134025839b030642ac39590a31746184433f86630cc21c040cc90a50b36136209ec26d0279051e85387131abe1c4c2dd90a1070241a480d842d21220a440a395d520ee0c7c3d8926287031314220414785b241a4329844d2036013c067949f2baa10dc47c8307242e1c4c216909106420e043d88a73089e428c2488146834b41a480d8295034a41dc213845d2121069680d9069293e240c45688d7052a03bc47d895b11f224143298a7928ee41fc23281a5293a197c851843105b251dc83f8307019e031c5db847109be2c8485286b31b7e118c2768e550e2a0c3c1898199107e25ba238c06914a21212232d07f01de1bf423190a5164214048534463860e188426b8dbf002a20e43a68e5509f5117680d9485120622b453c897d060e23ec4ad887311f2485c325804f0cce22741a989ec885b07fc203d0a102ae0064081907f203610b4851840708ba41a4852949f013a23e400790a688bb0b6420381570206406c21690a300a2001c07790a120d2194c38194b920ee2c143dc84e90dba286c5f584d3101111062639279214910b620382d902ae001c08190a1088210b450d90ac888341a485081570206406c00c907f01de1c0ca4f907711f22414218c4dd09ae42ac8528511164242a426f8950885b001c325901b133a240c456868301de41a458288d700fa52e45f18c01009a0f6a203c1572142101c209d0a5098e429a203c007098a1b543a6816687f71d8cacf407f80fe309c64b840316c1094e12987e687470e8c62b43f98736539a1b0c64506c10fb611d83b082e705cc5478a8687d3192c9e343e18cb61ba425243dfa93e115c32590f4804b009483a43d5a41a0b5c0bd8af92ad106b60d682d6877f4fcc16b43b584660c220c9d2530206064a1caca9309fe2fba0f5c8910d5207aa1c6c01917390e2678a931d16f9087610e8bf2870b161c67542539016094a1c1c00705521b521bcc33b1ec50dce2de8a148673033c24a42a990020aa20c7c2d9031d0c5616c847a81030b64040417985b205e216ec83305b901860308b2485ff25fc00cc00700310b9602180c105bf079c16c851281ab0b6406a42db93a60f7a156c24f0b650a3e1278bcc85070ce4210426f8d922d72136c65b167508c612185d7151906262f08dbe82e708bc11882331511025e00c82e0804f00a41d84019804e4c5404b8bf5004e006404a4097abf6040c01382d705920b34218801900521f4c04b817310a217bc5d887a107720eec47e82ed0826293a0b9c2d7055a009c3e9810305920b34218801900521ad4128809702e61aa46d483d503121e841dc83bb06f233f452741898caa366c34f80bb0cf105ce081802705ae0b2400c8029012a1a942c987a102e60ee204bc42912e61e82013c103255a025c01482d7004e151c36a86b50bb20b24166843100320a64136826f206a303c0c4828318122f9c565884b18262d1c7278cf7181a14dc5ee418987ce01d40c483ec850700a45658be710964cc46098b4715b623bc7278cf726fa) (ReplayFast.packedGroup 6 0x47c2a7423f84160ec42c781a30626327a105c093069d066e101870f0e26214c00389c7018e2c9c5db825f02ae066c24282d7059e082c31386331b9619fc6da8a03263a37b43d489b9193d082e389825f000e2c9c0cd82d7059e055c06382030502534c1d58315095a313418993c3193d066e389825f02c6001c0ab8bb704061c3c42982dd03360eac16b82df04160d3c021897f0a35082e00380c70a72275c9e183d5054d066e38982dd04be058c0038157018e080c387885305ae0b7c396820b0a72519c4eb93c31766066a105c9c7049a055c5db80c7041657ec11f80430a35082e491820a847f053c9549031047e2fd216fc82b000e2edc06386271b9636d41fb81b72bf6146c169804311050b76389825f0e1e101a153c2d727e637b4132d0d917e9097e0038b270e1e214c13242038e1e1c4c429800704062c9c12f8265910212140e3812e84bf001c1018bb7164e1c3c429819f0e26055c0b1825f1892145418182dd05160f342dc81b705ae082e44b959b0415097e3878853033e001c1d582d7060a097c3be81b684bf067c1d583050666055c6e588b10f560b5c0be926f1766082c3ce90d90b06060a105d03117de2a4c5f98bed09462f82101c70f10a6067c3898007138e137426b86cb0d861dec364889b14760d6c10183ab05ae05f4951820b017e02dc01682f3024a3212105c3350756067c4508a750385080e003870f10a61c4c3bd81570d86271c364935114760d6c0cf889b0d96080c79d88a1253e3124921868105ee0b5c03a8bb3206216345fa4203800e271c36186c914760d6c38988530e1e1dec0ab819f11361b2c26b84dd017e02dc044820306ba0b5c34084f7041613f40f383ce8417157423f8279005a0be4955420386e60b1c1f681f4833737b45d5410187b20c4a001c19b020212440018673054d066e16f8203000626ec12f89d503360cba101c203135a26ec001899b04be27544ef88a5124a584c197419bac2a2bba080c8e300060cbc13289d10202584c1c44101924e241c0808ec10416000c0cd89bb28961514703419b8336097c6d84101924e241c0cd89cd0202249c483820b000626c4a2589ba8713097c4ea432f8a5e25aa16fc0030a822742132c5410005097e2a2800282030404984405b80b6016416f420b8c0a180c2374203849627320c7c64f0c5a499c47d861b243d040692a8ec08007239408080030406063c04a820b1b7e085c30189d10bb6266c01d891d1a7214744b5420b8202000c101818f042e263c10589d0842f02549a2420b820226a42588917128e24ac48c88ad11ca000c10187e10c2625ac10589b50a7214d44ed89d5007226144cd420b8c02132c2e542038daa131426b84db1352263c4e884b1120a23e4a4f899a831f0b84001c0070e1e000c9a287e90b02589c10140039336274438989bb020226a400388e50076000c0fe898f0962246448288ad11f2261445d89db135a27740c789b5042e27520fec0071b7e135ca1b80c680071c3c08089a9000e1814300860300062ae454d8abb157a0aec4ed89dd0a3a589c434854e800704044d482d70e2626ec001820b102207f49b0850305760a4c5d741fd8c0a2f9c68b829509ee01ec4e6410191ca000c1058811003202943f4810103fa1bf44e8871328ee193c4dd89b10cce266c01d828904be2a542818be683fb239400c810103fa02943f486b513a24bac03b807b1226135c4e689d51b36266c4dd832f04c907f6001881d0c0a07f41058811157221f46ba4101a7da0064001881d0c0a18040fe820b1022141c08084d709ee0e2455b887d1ae1141e9f686fd003202943f482c113a21c4ca3b864f137626c4333899b00760a2412f89ad049622bc4e6410182024c7436a4389abf61f7400c8cb5268e4b520cdc6050c061742055c0ab033503fe13d8753017a08f400381cd022e01a40de81bf03ca231407f83891b7a1af2243c48709de0a3a12fc797271222ea098c0370262097a281c2392bd9138e53f84e289fb0004241435f86be0d8218cc117084d0c5e57f802b99020c64004831700550c6618c8a6a81a7034c71441c7820613ea069c0d3038d13ee92980a101460b66463892882db0b640b643e185b20f8206ec2d901b9044616c811089d70b646b0404185b201020a5c2d90295066e16c819a81530b64054422785b2089a1d6c2d9075913a616c865689c70b6437d43d985b20f621aac2d906a90bde16c82f681b70b6406d44d585b2316a269c2d91885134616c8a0c89870b6464344bb85b232ea200c2d9080105f616c817c896f0b645d8416985b205a20e1c2d9038512b616c887e89570b645d044a585b2206a24dc2d9158d125616c875c891f0b64571448d85b21ada242c2d910c911ee16c8d5a88f30b64587447785b220ba238c2d912f1119616c89e088c70b643d2445d85b236ea227c2d90b51085616c821488930b6467d444385b22ef2220c2d91a2510de16c881688630b6449c442d85b23602214c2d9169d109e16c8c1688270b6453b440785b225ca08bc2d9022d0fde16c891087370b64224438385b222221c0c2d912a90d8616c86a880ab0b6402a400185b200021adc2d909750d1e16c84ac863f0b64247430f85b21232186c2d9088506a616c81a885ff0b641ad42eb85b20c3a157c2d906190a5e16c82ea851f0b64911422b85b2))) (q (ReplayFast.packedGroup 6 0x9480c93ed28ee0b048099074802f419c012901900121bf42268091002e424415d809720f90026012844d001241f4a3b812f012d002622690670076024415d9091004a14e480c909b002e133484e83df052a23e447f88fb2baa251c4ad891f060e18443c781f1001207ac015873f212e003c6398dbf09be165428485cf0ba50246833844d004a406404895af28e60a54143909d20ea19d416180170f620c82048d067098a131c266909721361acc29c883f0642434a012c0910c3e0092048d47720fa419c03d84532132425c048809d0d5a425427086f72c46424a02fc7f901350096012805f2131024624980290539017e84e809120fa588c8499067007605b4a4f95af11f20aec4829091020600f431090971642137c27090950926017c0998699090641d42bc942b18650246b11909320ce094400c86b5213205b40ce90912baa0c1c19083110cb6420c01e80a528ee57ec04889e720ea06f416c957702b62e6a1b6c01916fd06764de836d093a06721b6d47720ea419cb119093213205b449689bd2baa006401d909d02b630cc37e8d97005613ac6e7419d925a231c490415ba0ce42640b6949f11f221742499095202e056a0b6c4c702b701ec84b41218916425200bc7132126005c26286d524f2201c84b84cb2135005e38984610012424c329803508ae23fc4b18121002e0a1c02090750fc21fdc931816d0f1e056a090d093006a194c22b88f9094241f438984612baa0c1c0158539001e1b541b98839033a11c4a7180fd020a0d841b68120801f135c84c9097013a003c1e7909489431c4c230909328ee41d4143865519721314afd95d508ff0f24015446fa126419c0f887ad0f46066c23d41f188de07c46ff446f90061c3c38a81f1089111863d884a700da04bc36c889887df1c5405841eb83d60c84015830707de118483e43ef87de11f4237909488fb23342708915121111be29c84a11d8e0f3a230c3c92bf50fbe264853921350f861318f7083d70f840f58bde87c3408c9d5901487b319fc034838286fb010c078816486cf135c489869306c1088e92484890cf6088a1a3ca8514f50b7e1bd82df058e001c4e3836707b20d1c3c0837c87b30dec16f82c7000e271c3234367882e1c4c1b342c785be161c16384170c850b1e16f837b07b20b1c51e43d98eb62b0c2fc835885bf0dec4d182df156a17ec20b80bf01fe0b5405b895685bf0f842fc83d9138e268c16b82e101fe213c377809b0aa609d416f40ff81fe0d620f2c1e5017202cc505836087db113c0b5827087b3268c1bd82b507b20f8620b8ab487b317e41ac83d505ab004400d82d50f350f5611e9399019e09c21c8c84f0fa24b9407f809a84a7210c1c8898304a61e644cb881927690e464218969132a11f21c4d13d23690a26897828922e10dfe14690d486e72094419830f1b350cd600d837e848b3134450824519160abc1e98d7b03950cce1998a04865f561c3cf4303800e271c20d8107291504cea57803d2b1653544b6813283d70c8c0f542f98c9e115a17bc0a527cd0bce3ac874f0de63172177c029066e0fba065c7a101950b962b084aa85b308ec975854915b90ad63f887f901fe026c40180cf14560b5a07fc54505b220cc014865b056a0b1c65c87f10ff21d6c07f82dd973a036c16b40ff90060b6408188010e52196c15a82c7197220cc3f887f90eb64c7425b82d7173a09cc9068def01fe2fd216cc2b505c10b1e05e8a60856b200c06787f90fe21c944c3810f0cb61b042a08769166e1b2c003875b09f60ecc09742a7876209d45ce42778fe21fe427484b68263042c098400380061c22131c00310cd097e001881e847f1fec3f9809a815308ec05482b4835b045c140417f8722162c13140db81b60ee209fc11b0d66001c0bf84bf027e190416c417f8236124c1df411b800e08b4359817f093e055c0978f790236031c6df8c7303d22edc48981e309de322c43a85af06b502c638781ad077e06b40588007138e1acc3fb84bb097e190400d842702f5082e230812e835b1b1c00389c70d6611c451d87f705de12ec403920d0986301427781ad183605ea0d6c8070fee1b1c00389c70d6611c451d82ef0976130c60294190359046e32d811a84032084427948a82b316440038159112635345568d071a5621149b080cd01a2482c69a41c39a9a2ab45c28d0718a621144d7820103ad066e00389c702821c4c0cd874f0fe20f820cdc14110a61e8c187819b0416070c3b188530cb6001c4e387a3061e1b5c4bd889b0cbe0f84262878f0dfa162c2c185450b0e023c097827506fa2fd4acd8c9f17d209ec34482c715d1082e0a087a30e4e0d6a101c4051a0d070e3da81408337196c26d875b0dad05065008853000e1c3c0cd84dd0282226c04982148283070c00389c703361b0c3648a3b06b61c3c42987130ef6055c36584d704061a0416b84f702823cec4a641418d0218cc05f80b701122e9410581410dce1a3c2ba806284170ec41f6857f09f9070e429871303361dec10180070d86271c42986c914760d6c36584dd0e1e0b5c16781c311362e3ca69823f04be082c2c580d50429097e00380b705ca085211fcc4d083d070e16b9477000e271c36186c914760d6c0ab92a504ee08fc365946705ae0b3ca3b800709ba1c3c42989c704be22846eb81c284bf02fc05b81e9005a) (q (ReplayFast.packedGroup 6 0x124c6af805705ae141438a870f0206092c0368929013202a401e851a81531ad415b858703b6119c55a80a9178e2a445e080d1109203dc5838bcb09fe2cfc99d8a96815311fc190403980ba1624229805d020616242c085870926357c02b849d09321d7c12581c70152034c36186c90072115447c87c7252e026449482d70e1e271c5a580a901821c5438782b7032e0ef40ed8b3706361454085408b8842036420f405d85ae357c003870f011e069c02e808a82170a2486d408b917e022c01e93e7054a2da428d40d9879a0d32060c38906220a4c1bf40a9801202a4149828d20c502a6838828520f1016621695bd142e1e9c238405780ae1614490858100af357c02b800709f5015e00389c70e26085c32d85410e7201b436586c300b2023c38a870f09260a5c08c889b14762cdc41b8b150a7a14bc2a283071136197c00389c702321dbc0ab86cb098a1bf4095820b001202a406988630182015c344958709ca06c202bc03908a223e442e843d234a44ec7a291b100ae11b423582490216155406c8a57039e0f82060cb0d09ca2ce2054c4672b0e13940d88b0c80b3162430e8007117e022c0ca8217002201643618007018202a40bd43738c7615fc241421788a6162402e420b85ae09bc4d141b1a46630dc65f40ab8d8e02ac63881b10d661b1c05584c10fa231c47fe8217025e14ec1b740ab800e004c055820a842f072446380ed2a46085c1f1436f800e02c21b4c0bd17090ce601483b8864f0a5c0cc40b18fa21bb49e680b10972213c04d89c717ca19ec39e84f88163213c0588808862f07d4b13896686233894891430194961c1a17ec2cd056e1f3c04d42f7982216045fc42d9801e153a165cb230b022c4215cc18308d22ac2126c70f0e260d6c340824c82c72c9c0b188e721b10ac62598478814b008c052851a84031da40aa8417069d016e01e82f710be016c100408da8662bec04642a982b6008214ed14514e6476a143c3d11b5d081e3ac820684f32134540809a84a32d248eb411b90a61dea005c4d704a21c540588dcb000e031c03d811b04f2002ca728c4c84f30efc63942518ace135c03d927904a2127c26b825110721b546f482b918e614e427784ed08e202545db80c703d21f146268875111d094626b86d528c231cc1df8c7309ae002ca7284ed189a11c4aaf89ca842f1acc36b83ef0da50106389804084131e8c3d6847482232ac46988dec8107213408840499786020ca7c80488403033c96980a503be079c355802d05620b2c07841f38c5618fa090c6730241063e3cb818e83e34c745fa405f8fe2017a0f5c6750e26125cad4419d8412311a0cbc7150e1e1c4c6468c3f056d062688290d721f643f423e902482e31c3c2a9416d893e1be4750415b82da056c40388010bd614fc60e8321193d05b600385f925a9056e15482e0826f225c1648af8826b135c93c412189225392061c307005631d48fc403b807613ca050c19303b21a8a03cc3bf030501960598a0b1899013609b8c0c808b1eec42c400f8a7601140b6897f009a003c2a180a102f5003e9a2804d001e15042a185890b0e2182026c00f02e201140909345009a02cc16b82c10662282c531404d808a05c4090822112fe003c9a281970ade10041b1817a801f19642a08079008a25fc0ad93450a8201340b881ed001e19b40f98121039a51fc29685890b0215bc0ce840103d62d6453882df064d01362a0800f28fe2bc46e28659268a16040c4400f801e013424c83c4809b1504026854306420d44022853b0142003c4bf8171268a030c2c0845b0c4a01945db817b06d61c54387830f05d61b5c593833880cb01144bf8bb705fa1ccc180400f809a3b1c003934502b623142a085430b02003a026d47f1d8e013403281f102064d140ad8581026907c60228171024208844bf817a80cb0134170804502e20484032824f009a150411081e903da3b1c014827107da4d140ad84950b02161c462834d062e2d0209ac7a110f223140e8404d8a5a15040228171024208840f981ed1d8e001c9e1897f009a031427a81830b1215bc22d8a5f03d6001c4e38221026a05ec1b48a2f040236d404d41eb84420d341b4817a833b42e48d591ed20ba47bc50791f082e3031c0b6c54100f1030e022853b1d8e51fc9a284090142033c22d852d0b02056c18986770186186406380ef000e05c2061c0790a763b1ca3f93450812030c0ad852d019e116c02280a10cee16049458313008a25fc6d38c93185206240b68b4307d609ea0c4c7531795030e9a2858724b5028607e80a10185040618381010641056e29d815a82db2f64698887882b73b1c0b6852d27fa2ccc416815b0d7505b602295b72abe5204296827882b711a4026413584420dbc0bd4121889e07a4575409d95060eea04bc341255d02462a9872d077101f642d94a280f3001c10b86d4809b011403c402f879a107a012c4db0daa085c3424017879a00ba004c0092131003e19083511681002600490930b7600248498567212e011409a907d004a40649a2909d001e11f4090400f8012424c2b39097099214ec84d400980121bf400784c5098e133436a90970312426a007c009002e42748338091004a406414a864b089a527caea88f9060e485c04b907d0576424429c809d01de52e403e846f009a0f6c015800f17c502769798008812f) (ReplayFast.packedGroup 6 0x2fc1ec408989ae157a02ac2d70e2a1c3c02a86c70d82096c12080c10476000421b84290fea234202ac23b1ef2372c069848100aa158404440d3847613dc35991fd0002121a060c0ed035102b6097889b0cea046a04ecc0f0b022fda04ac23716ee0c22046c6290c721acc5b8406d8096055a033c753053e40ca025c08d00ce037c081801908b215bc24f84d7017a02ec05a80950096107c036816502da05ac4d9406d81be040c03387a1011a02f402583e70b02161c0148acb08b215bc0608c088097023406f8587012a02f426b8459020615bc033802901de01b4025816d0f42268c03e80ac809701b400380950846023405a80bb09ba037c0818459093e019c519809d10660ddc1ba80d302ca1aac025409d811a001c04a81032866135c06f8459093e15bc00c85a312620b5a036c08d0b02037c2c38007012a21642118547016a02f426b84dd0206116424f856f00ce006432d848f0a5e4f94368953d15c211d42db806d25a2267c3ed834501fd025606f8103011a116424f8587000e025424787f9100602743aa80cf106633f417240ada32240fc0568c3d271903e60a8821f00e90236046800701f2037c081849f0cb61b54a30883913c611e43a682b515c21584aaf848881f31504046c007012a1b52033c067012a023207ac029000e2184350408d800e1b5405e80070daa040c03380bb01be116424f875f0ade161c2c084230032135c05a894f05ae00a400380ef01c20b4c1dd83b91bd62b2c41983070a560b6c0a8903107fa1d1c5f38baf185e4cb2033c0671006033c3f887f90f6a02340878ac5000e0ac2046c7b500ce200c40087f10ff200640148007011a232c16e408d8f6a200c06782ef0cb600a43628769076e28cc5ab40678cb6037c081800701ea033c07c83370da250cc36a8547011a1acc05e8ae11bde15bc29e852f016a1224114801d00ce03fe0e5836081f3001c0a340f5800e0d040a340df81be025406f87f90fe20764003928081bf1954003943302a6363c0c99290818719cc96f409d8ff21d943aa88030fe2033c1a140999a9e0e84684409198ce160462a401f874205742f283c7036a4ffc00f8fe4809b2084412819280970494a07403f8072127a015c4c501be013416b803f0052036411e80e10122105420b804b0132027426a80c3016603d421d802a81eb0b041988a2b047d030e04e82d701c208f401480c30036008c0dd89911915030e419882b1046027400380c3084e0e32061c417003a105416b80e1047a027426a802901b203d43ad80c281eb105c20a82d701c208f426a802901b2001c98e80f50d4a2c2450f8ae903c208aa07ac8331056208c20a80e1047a15bc27182d303c60c6204ec417082a0b5c070823d013a1e1425280f504e6077207ac2d705820cc41f6409d85ae0b0419882d507d9026620b841505ae038411e8029000e0b0419884c507620eec3c0884d01660bf41f682d702de09cc5ce95e10759024606f804d05ae00fc11e8029000e13142e083d511964e64048809904e60e3204cc3b113720ee2048c5c1007e037c1ea801b009a03fc01480d9000e0b5c2628099263a0b5409b800f03a212f48cf84cb234d00fe06f804d0b8203d401f404b81be013498e8bca807f0b5c17086ef098a02645db804b082e0a8401f87f7013900fe0f4803f0dde213c98e84c5001e0854041812f059e31342388875143d012e0498bb705ae0b8437780ff036e213c02580f905d64c74699888302f602441d882b50bb9024637782c106620dd413a809081f30b5c17086ef109e03fc04d87cd036e08040aa95e7060a220c1ae817a81eb037c026858903e10266a8e800b05ae483c04c82e10dde0e4204cc1bf0a6229f2026c0f90f1203e45fa809901f2170406f84c5009a162456d8be7108a03d40e78be681830bdc5f38adb0f8e03042ce88ee839f10145d740f981f20b849a480de8133026460940f585ee030447788ed126a25dc07a94190f921f9c39c8b351796055416c40f9800e2ed206fc07101be160407c85c9168903e603880df013316045fd407183b601c42e082b3039e00a456d822f000e303c2628be7175e570c99989ab11de23cc4768c07126a235444a88bd057a0a6404c81af039207545ee8129025a0a6c5e58bbb0ed21d9c5d9826101f20bdc07a82d881f31f444268571051630241a3940d17a902660038c0f266623bc49a802915b61f4491580f505ee252c04c8bf481eb143c28e9409181101c642885c1264617040ed85c50b020b845f0858515aa2fcc54984c500e20dbc1ca40718ada08cc3f0858305ee0e844248bf10ee21fb45d395510a060ed43c380f9265a01c4479875101e9076e5a385811689073e26280c6838f4d2c49e93428363124c09741a7801e127a07ac93710f6156410281f901e906865fa8c9f04aa314a0cbc09302aa07b40f781df017a0f541cd816f004d065616a895682cf0b3c08b83828257465c81f919522ae466c23e91928097213c02541199aa634346678da31639042e4268206820f208408340fb891a03ea052c013014903de401879281b3001c16340d380220cd2060c23702cd02a603382ac8133200c04a408791c21a92040c83306a901b631c84d080bb0bb4196403f8206110201cc05d020600e40d0803f0102021a02bcab513460bb41b8403980ba162410b803900ba)))) (q (q (ReplayFast.packedGroup 6 0x20401c8083012e00ac5ff4097860e417488d91ef11ae1934453895b012e3b1c04f4097a3de52748f54083808a2fd2040c19b00360eea02fc70f0a7e066c02f853b00d9017e008801b011e004c02a82650a721c5402f8365061e006c00889c70776218416b845d0cb627aa02fc3b90037162400d40558e261ef413580450d49004e009806d001e004c022c45900d9004e00984d70b32009c12580550e1e1c5400986c90d9607fc2628c531a9a01141308a4928ee017c16b808104e60eac28f826e81030dec6a68d0713fa23bc46a83b9199250342b88d3880bf29246298c9f0342102c0c482d708360ec426982750605011600980270d9635345fa824b0e1e1c540ff80451a96017c64f81a108921cfc585405f808a004c01386cb1a9a314c125805503fe2fd4683840520620ccc2c940458336009e00882e08027060c0088ab1001e004c00d80210e2a1bb416b85991766225c9f992030fba020493740218e2a372c7bc86ed0022271c07594d300c21acc0cc84f90dae01a471c94f511ce15c41dd80db01f6110c645815510c216bc39b92a8803700449a880548027004455881830dda213c36386c1138e4d4402a814d07ee11c4058801b0026142c2af821b04260c5c4ae401b9562060c3769627018900460088007008a006c18692ac8037001c00c80450052208c415840705b900460258029008a001c00c8b9d00220ee400d869906c6009c06785a30d6604f41b388608037017c00380290096009c00c8045173a020c04b801107720b5c139801b018200840a8405f800e00640258045173a00a400883b90856009c0418097060e03041ae836500be21840038019008a2e74014801107720d8c16b80e10486322c1398097004e033c0518b8a80bf012c00386a5019e006402f8479027a14bc26286b30a8208a40ce825101ce0fc41f9821d03121a1caea85168183048c2c989c510c1006e1ae80cf0032001c1ee89d90bfe02ec36a4011808a101c003804500322e7404b83ab0106033414080110036032402580270106025c41580cf104203341c086cd0b22001c00c804b008a2e7404b83ab1056009c0678821019a0e040148083018215c432e88d90252534c2c1837b06520d840d78b8511162c5a066c007003201140608027012e0eac2b882d7019e518495184db11b202d45c540c1891e104a04bc0070032011416b8027019e00a41dd82a708c6025c013804b000e00640228b9d00520ec41ae83130776160c64f40978052020c06a403180621f4c03a4083817a08f402582d701c2001c00c8045173a5184a698c8b037e06e436a82b5004e4d140cb84ad010603d2022c027019e00a40038045017a1b54465876703ca0ec2022c097004e012cade82d705a200a421580452062341c5c2840318a50116ae688250089025e41688251066009c00393390daa11e441e4045800e012c0c8933917e9009e0138019000e011405e80b3047a02e40f1946105ae059c5ce40458a72012c9a280270032001c04b94330a8e375c210841f06820cfc0828029000e0b5c07e8b9d29a6153c1b0811f0a520f4c2b68571008a036a04bc0270052006400387ff0fee0304aaf8096804f001c06680bd01721b544f180fd00ca105c01340cd8a72012c9a28007104a20cc23d8c89019a07040e482d705a21a2c01383390ece0cfc2a38a4d0a9d0336644882d003200a46ae83e50ece0d7c1d840c185ae0b04198827905b9025e5ce848505b901e63f8810a80ab01e436580550052031a03cc0c1012e086c02a80291b7e01e490580c68183025c10d855f018201e63898585012e07245fa805502a2107c0d18585012e40c434c934500f103062c580550b0a025c0d78c53112607ec0608d0680f31c3c38a821b041e01e41d787b50842040464f40798052086c38784f906f61c4c03c8d070306314c2c8871505ae06bc0fd8d4b086a23bc4c180c10b82224c10a81c90ae609bc20f95fb1a72243ca9288d88183075c5c240978e2601540148a410b22161416b81a9125a0b3c8188d071bae224c6a08aad1462353203cc15903850156389823b0b0a015404b80c1019a372c03c82d704ca0b3c2a481ac819b161401482d70e1e1c4c9f98183019a0524186816317e90336389870f05ae1b043638029138e03342ad824d14760eca066c2cf0351030604b80550b0a068c01481b9037a06fc2ea81110182213c15a870f019a48645d540cd882e0ea41a7845d0609030601480970b0a06fc2ea81bd0436157c6958c5309ce341c6de8d4d04724fe46a0409780aa16140d18029138e1b2c04b821b037606e40de80bf147e13c4060841b193e03343da82aa819b0c4c38a870f033e0b9a060d345037e1b0c1d481bd0d9617dc0f185fd0eae226c3ef867d06b5025e014823b138e025c50e8c8a812f1c3c38a82d7034624b41678097033e0bec05f868e812f015416b82cf0182068c0ba83e701d2033401486cb27e61c4c387858506f609bc44d86eb06e61dbc04b85f71ada143c0fd8bf51a0e352c6298d39086623bc4768935130622f43bc832f057e2a7c14a80f281831c4c38787150d921b0c01489c7106e05a437540558476068c01489c700aa1b2c36186c905ae1c5438780c10002089c0698221125a12a40ba80e500c6157405f802d0d1e049c1e6841a81a708ec147808909f9030610d81bb0482) (q (ReplayFast.packedGroup 6 0x50b452a8b1703060dec683838707261e045198c9f06ea0f0c17186af0709016e2c181831a92004408d404d80221954033403d806a115201bd5a30e0900ce46d87a08003515c04982d701c20b0419881e703be010c0788001191600b413881790242158c05b80a702f6018c00786f88027000c008903303d61d4a002c43311de260c1e340038072004400191690d6a006400289a5025e0b82002c011233e00140019169006600dc452921705ae0b041648012806f00148f2910b0022467c149800322d200640c38e8911ae42c402d90588067000c8b4910b063a0c2c8dd83c922f90016001836d22d1000e00191bb000a1c4c01b82c3000646ec0028713006e00e401940378ce219bc238943280674164008919f2216001402291e7031a22a44b180330f1e00dc06083250ca2195438980dd0f6e1e9c3f0830f10ee1d1438e91e1297645f201bc005008a479c32a8003237600448cf910b006e1f843ff87f703b200f43c7858b0f021ebca9c8447087e1c5c82c8033052221da01ec003237600dc3ff80050fee07641614037800a1c4c4ba804d01010016008919f22164794149803d0f1e017c8f3832500f642c44ef88a911ba00dc0028011233e4794885807b2162277c4548963052600f43c7818700be479c19281f323c249aca21917c800b00448cf910b23ca0a4c01e878f030e017c8f3832500f642c40f991e1069a049439a806b07320012035c011233e4794885807b2162277c45488dd00be479c192803d0f1e0a4c01bc353074a00e403540058022467c88591e5052600f43c7818700be479c192807b216207cc8f0834d0e6a049400191bb291200143bf852900161f92002c0032376017c008807b069a467c88591e5052600f43c7818723ce0c9485881f323c25224208858b10a62154a198acb01464b2c008919f23ca442c03d90b113be229c4ad8293007a1e3c0c3805f23ce0c9445280370006091c03583a719b200144e484b50e0d028e008803d00be1a4414c8b9c80f714c48f0801100be01ec8cf910b23ca479c19288bb1152258c38d8dda80f7442c01990590206024a02fc545216200448cf91e52216277c453895b000646ec401865b007a1e3c14982090dfa184201ec011233e442c8f2829305ee00448cf910b000646ec01e865b01ee45f418591e50a5e478408985452162277c45288ab252e2214467838f113d00f6008919f221647941498c6105ed001688591e50526061c88a40038022467c88582bb063a00148f3803d0fc2000c8f28c610526308445c4003807a0014008919f22160c7400187130fc2479c008919f2216357c82c8c210319000e88582bb000a479c3288011233e1954389878f188245141428259114a22dc7c28091000604d48ee4003a56a264c1e086e3000500f68858005057600f438986d5286613748f1929100220f9c8cf910b063a479c3f18c2b07f652f40a88d37069500f600291e70022467c885831d05760f9c630803d098a1b54003814118da328c3f183510316478a01ed10b0022467c18e91e505260aec45c88a912c6001463091e7007a13740d591e2807b1b540a08c5e800b00448cf803d000a15140354005a2160aec008919f063a01148f28293117214f48f188ab110a017c885831d000900f68858011233e0c7402291e505260aec45c88a5120a22dc1f38103007a01ec8ee84af256a45f41de833d2162031405191e3110634cc05884c509b2165c29791e081630ad41f380cf0daa2c9c0cd93c302c21732051d10b0576040c008919f063a01148f282931172229445b807b23ba12bc8be92b5077a0cf485880c5039a061c26e80b1014503163b592d503a6478a060d10b05220a141499059228a4c448f240b1a162442c4ef88a712b6229490b8293064604c40bb806b0206114c0a5914509261f0c1c7829c814714cc8f040038f221e543cb8002813f127c5494097800e4eca041c4db001d02063d785d880db34242808aa280d741640c090b080bf15148584055852209a2022c7b10e26010434d8276804f02549a68051108a1094af894210f0e1dc4324949d0cca1cec4ac895b10ba228c20e898d0dca097a010c1c70b42165c7274013a3ca451480990588023004400982e080372e9c5f68be115262fec5f7839517a1004e009934900360044063401b802617a400993810426004400d817b0422161436486c3138e160c2ab8b3719ea57ea00dc01305ae1c3c42b85850be21b243658011138e020c2c1855704ea226c0838297083e024c4304013804e0154009805f003600e486c401b80d60f9c022801328ee0084365801b00aa004416b806d153237cc6de8ca50336135c4c583b9149209ba036c24b204e40ec15d8c5280d7004c38a801b0e1e020c02f824b00aa01ac16b82cf003600440cd824506c60ee2022c04500430084007806c8043004c38a801b0e1e017c02a824b21b2020c01080810336164a041c09b080e036c13e40218026017c02a824b21b2006c00889c71d8e483433f869902e20082040c01300be015412590d9003602041b195d88103004c41582d700be015412590d90e1e006c38a856b05fe02042b880130d62017c02a824b21b2006c00889c707760ee4a8185310a5e09d40b8902b0e6e1f7a040c2cf0022271c64585710a6214bc1dc886104ea05c44858db480bf017c37e80550026) (ReplayFast.packedGroup 6 0x16c00b400d805e000c000865300b600dc00580ef0a8a365400e938c800300dc2988039007600dc000800d223a00bc0c38003204e00d402d800b223200f42a288ff223e258c0c7871b23f61f8400d403b801a447401780030072409c02d80ef07ae4442006c2d7008a447c02d8037005e000c0058007058200ec86780410922048435285310f1e1edc3d384452232003410682cd02fa438a020c039204e013c0178003006a03bc311911080770b24006c02f000600e4022911f0c9e409c01a805b006e03bc29f85312236446401582f911f22494a5c8045223e1c6c00680510a3244442a8849100c500de020800b007200a401b80d90076017c030804d02b601c42d340618052284a02fc58700ba002a01dc0370082002c2f782d705820cc4014800700960064362815b0d9a053401d83f50ed211941a8403b85ae0b04198884d00f224ec02c803e806f00e4017800300760104005805f000e012c02686d5098a02f403e8be1046e0e8401b87070dbe0fa202ec04b0029010601c80410ea600a402e806115be00a45608acd00be2b4c56d884b0bde176c16581f715b1018601c80410ea600a402e8ac1159a00bc001800b00be210c2078ad30466526c9af83011bf623b440a85c912ee0bd44e1405d8052002c16f80968083002c01480410d06016c02f8029159a2b0456984030e15010616f80408017012c01c800b009a2e9a005c01922ba00e482180ef21e2013415d802f232e000c00585390ca646ac01594f1297244dc0288a492345015e00382a90da9011e0718029008e01dc901805713462ad42b4805c802f00bc0258011002e040c01492c12085005e081800300ca005c0258ba6802f0184034830700ce41440148007098a012c00c86d513b2005a034c00700d21314008804b0daa410c2328781002901a61838067abaa409a032c1030052012c32180618022410a02fc011000e027402dc039009b012c003804d0ea5014e05c8064807f00441ac844b019e213408487bf0cea2e72017c04b2689003e00782e08047045c4a0401d809e453a002c005198d005e5b682df1b79004e178837b0af200a400286a500262f8403687a11a0238e49f9401585e200a400282e08027004c6a5839f17e9004e2c282f0801f00e43898005007e005c0d34005802e001c4e38011001e131436486cb0d861c4c041819b09ae00e4097800510ae4cec2c28f3b0b220bc4387947704da04ac0178de5002500160038093000e003c365801709ae34c4011819b1a961c4c0418d0717ea0e7c21988ef11aa00e4008871517d213740978261002a1bbc004821504de332400285f304ae0d5a00ac02303f6341c55695ef11d6230c55f4013803a0052007c95d2692005c009818300a6372c37684f9001e0184008806680a7004c00b81830dda001c088825d138e023400886c7109e1f44029809b01560532029c01727e6001c4e3808d0dda1b1c3e88a290271004e0098017077d006e183842115e1004e01c801b002600fc00740138036113400380530026016c549401b8e2600443a98017093e001c04f801b0d96016e5f780d117f61e745f0884526c1006e5f780d1000e271c008801b17c2191c17b884926c207c4aa8402380b6353200bc039002e0044041812f14a21a6200bc03900461bb400380110e2a020433f8e39241a539408686c9062a38e433f80110e2a483408686c92492067c2b0835b000e271c524832700be08b4359807b008e106400b902b064201ac0344081802204bc00784cf0b3101ee00886550e22028406186b108ee0a1c9068083025d008e38a8011091604bc02f803f1ef211cc3768007138e1664030920d008e008c193807b060e0c8437f91f9000239541b585d5093610c4632407b807e017c0118011091604bc023920d092201a413d806b06920bb4815800102a101ae00886b304f6053c72a927a80d348340038913205607f45e5405f800e271c00886c7109e1b04763805f0dda00e409780691fa209b202fcec70022017c033c039025d017e3638b2f1fa20d6a02dc20318a5008e01f813e803b20844168297113600440978261000e05cc39c87c1007e1b2c16b82752582066c1f982a3142256543978d4d0ada34fa00ac8210d96001c00880152676024c0454015905a2084415803f0d861b2c3648011002a107c04587d724de00740438007011e14fc0a1401d800e271c34a811a802b02dc0088015007e001c4e38133017e07a40f1812f022e00b200ac011007e001c5cd812f00460054416882110561b0c36586c9138e0074210841b0be22e34977867f0b261484042401d802200fc0038b9b025e007401180151056255c63b8011105600fc0038b9b025e1b2c44d80ad0cfe0514045834d0be204744a2403f88b21c4c01f801103621164389803f0e2a1c3c36480110cfe01a4906806111920224111404984f60122029c6cb001d00862c180530042060c52a8d4d00222a0416240538b06060c0cd8369285900862c1858b00421ed43b18545193e2c5c0968009072e2fd2010c5710b06162c02d805f162e08bc42181cd0fc2060c3c78d07163e4d2c4778d39111a057c9a681852a5604a40108d350dc2341c3f081cd163e08bc4218c5312e20a546fd40219a6a1b849a588f311d223bc49a8971004235042ef854f0a1e156440987770eea014c08a405f8dfa))) (q (ReplayFast.packedGroup 5 0x1584006827b16da1644ab1807e801b00a4001842f06ea35a44c08029000610bc1b0820f015e0f2c1be8df103960de41ff4005807200245f480052b9a11a2002c0290006164c2a88007000a00e400091f5162e352c3439047234a43d4a4f88f910ba516c33586690745002600180070a8615040048235004a0032001c0390b060074014800701de160435280030e72015c2f780bb017a02d4013830728ee15b499c8e391046065400a80050b2227ec19d841f1a4e0fcc0098253034a0714710821c80272fec34381188007015c2c180070b021a9407e8039003a093c1218001005203bc2f780bd016a009c1839477003e04a4001856d26722e2c41182d7022e0b5400981af065200142c889fb050621bc445859f16e9009e05e80bb0bde160407e8583048600a418f80070d4a00e4014842100ea012200fc0bb0bde00741278243069a0d4424a802d1be2045a00ec01f003a001c01580272b9a0b5c2348b9d014a225c1188581008d00ae01480bb016a160c99c89a310461e6a013c0070002160498f401f810600e400f856d0b020074003809d0b060bdc4239315005203bc0658ad517e21dc404b807d168a2f843f5822f0fda203404a876d2659007e2c185811935007601c80070f42160c5c8401b8de21bd420640059a92007c6a885eb003e35444289323155e160c6a7801b170e342400f8585000a0ed44778983126a22344758b19046600746a181b32ade10942b68d3b02be1e1c3f68095269a0894af8826300de034406b401f9a12006c5c3801d1c42350a00dc01b155e02f40138d2c8037160c6a78d090b0a2c64002931d1aa2296452e801f0035009e6848585163208dc00e8d43263a35442c180051332024200fc237061223bc4c18935111a23d49a68073004d0076b0f8aaf1a1200746a893151a91007655780291632296c11b801d047a02f40df85e3005632840aa81f5017231543178c831a92014c47785831996223446a8983003e353a015c029163221149fd88ef130635242b685831a760fe46a7401d9a922e1c71087e107e208dc422832b087223ac46f88ef1306235449a888d11ea296452e856d0bae34ec2c18d4f01321fac01387ed281201cc287801f2832099ca098cec803715b469d40178b0e221a006cc53170a00342018d06801b00e413d8bf48017000401c81a703050006008804b0001000ea7a80e104fe0414021837d01520aba000c00d00b6002c01480011c720bc42bb8bf48003005c01780030002194c02d8037001603bc00d94b92baa01441859181003a01548e1401d80521eca00dc00100b600dc0178003001600ac29f85451b2a47c2006c00d002f) (q (ReplayFast.packedGroup 3 0xc002801500120e741c58c348013004c0018015000a00e40bf8c6f0012117c17440098026005400282d702fe31bc0048275083e00341e182ed043238145ca882102750056002805d000a000c00a80090072001400b82e9049e001c00d8c6f083e0f0c51986d48037002401c8005002e0ba4127878108420b5c56187f305e5005e004824f000a000c00980150f02005c03a803115860bcc16b401787ce31bc5b983c30432084401180f8802b00a41a3401380ba001601c87a1005e093c02580050002005c010801b08d1003601c800700650016002800980721e82002c04b0072000c0148593001200149068a490952) (ReplayFast.packedGroup 2 0x780110002001c0258a1702b60114003804b0032016450b8655007e1a92000c04b00062fd401c87a1000a000c00080e301c253d40044001800a08f401c80bd017202cc1ec81a70001002605e800a8003000c0008007017a002cae682b8800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41286 : (runProg 6 (evenMask 217) (s41286,get4 s41286 0) p41286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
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
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h36 h48 h70 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s41286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u118 Z3220 118),Z6672,(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z4266 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1513,(R Z5282 u84 84),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z174,Z3413,Z7081,Z174⟩,⟨(R Z967 u84 84),(R Z4718 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1812,(R Z5495 u48 48),Z1812,Z1812⟩,⟨Z2645,(R Z6219 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u70 Z390 70),Z3639,(R Z7242 u82 82),(R u70 Z390 70)⟩,⟨Z1285,(R Z4980 u96 96),Z1285,Z1285⟩,⟨Z2040,(R (R Z5709 u36 36) u96 96),Z2040,Z2040⟩,⟨Z2876,Z6406,Z2876,Z2876⟩⟩,⟨⟨Z579,Z3859,(R Z7598 u104 104),Z579⟩,⟨Z1397,(R Z5151 u36 36),Z1397,Z1397⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5857 u48 48),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3051 127),Z6539,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3248 127),(R Z6751 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R Z4408 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5327 u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2518 49),Z6131,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3465,Z7118,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1038,(R Z4839 u36 36),Z1038,Z1038⟩,⟨Z1871,(R Z5548 u36 36),Z1871,Z1871⟩,⟨(R Z2696 u84 84),Z6254,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z449 65),Z3691,(R Z7287 u82 82),(R u65 Z449 65)⟩,⟨Z1301,Z5024,Z1301,Z1301⟩,⟨(R u106 Z2113 106),(R (R Z5749 u48 48) u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2930 49),Z6448,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u108 Z606 108),Z3882,Z7649,(R u108 Z606 108)⟩,⟨Z1413,(R (R Z5195 u84 84) u86 86),Z1413,Z1413⟩,⟨Z2318,Z5915,Z2318,Z2318⟩,⟨(R Z3097 u44 44),Z6567,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3265 63),Z6819,(R u65 Z65 65)⟩,⟨(R u79 Z789 79),(R (R Z4538 u48 48) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5361 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z6159,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3531,Z7169,(R (R u70 Z294 70) u86 86)⟩,⟨Z1129,(R Z4904 u84 84),Z1129,Z1129⟩,⟨Z1922,(R (R Z5604 u48 48) u96 96),Z1922,Z1922⟩,⟨(R u118 Z2781 118),Z6282,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z491,Z3739,Z7350,Z491⟩,⟨Z1327,(R Z5061 u84 84),Z1327,Z1327⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5779 u36 36) u48 48),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z2980,Z6479,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z656 79),(R Z4084 u36 36),Z7694,(R u79 Z656 79)⟩,⟨Z1456,(R (R Z5224 u84 84) u96 96),Z1456,Z1456⟩,⟨Z2348,Z5972,Z2348,Z2348⟩,⟨Z3124,(R Z6603 u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,Z6878,(R u65 Z126 65)⟩,⟨Z917,(R Z4588 u36 36),Z917,Z917⟩,⟨Z1761,(R Z5389 u86 86),Z1761,Z1761⟩,⟨(R u49 Z2595 49),(R Z6194 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3591,(R Z7218 u82 82),(R u79 Z334 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4938 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z1978,(R Z5654 u96 96),Z1978,Z1978⟩,⟨(R u63 Z2814 63),Z6316,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3800,Z7434,(R u15 Z531 15)⟩,⟨Z1371,(R Z5105 u36 36),Z1371,Z1371⟩,⟨(R u108 Z2223 108),(R Z5807 u48 48),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3006,(R Z6508 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z703,(R Z4174 u48 48),(R Z7748 u104 104),Z703⟩,⟨Z1496,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1496,Z1496⟩,⟨(R u106 Z2380 106),(R Z6002 u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3177,(R Z6639 u104 104),Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3226,Z6698,(R u1 Z7 1)⟩,⟨(R u15 Z738 15),(R (R Z4300 u48 48) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1517,(R (R Z5299 u48 48) u84 84),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6108,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z189,Z3432,Z7098,Z189⟩,⟨Z974,(R Z4740 u96 96),Z974,Z974⟩,⟨Z1817,(R Z5511 u36 36),Z1817,Z1817⟩,⟨(R Z2668 u36 36),(R Z6224 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z414 1),Z3645,(R Z7249 u82 82),(R u1 Z414 1)⟩,⟨Z1289,(R (R Z5002 u36 36) u96 96),Z1289,Z1289⟩,⟨(R Z2053 u36 36),(R (R Z5714 u36 36) u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2884 u24 24),Z6412,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z590 u44 44),Z3864,(R Z7615 u104 104),(R Z590 u44 44)⟩,⟨Z1401,(R Z5155 u36 36),Z1401,Z1401⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5864 u48 48),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6543 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3252 127),(R Z6760 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z755 79),(R Z4454 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5336 u48 48) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z6136,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3493,Z7122,(R u65 Z232 65)⟩,⟨Z1048,(R Z4860 u36 36),Z1048,Z1048⟩,⟨Z1892,(R Z5562 u48 48),Z1892,Z1892⟩,⟨Z2700,Z6260,Z2700,Z2700⟩⟩,⟨⟨Z459,Z3701,Z7298,Z459⟩,⟨Z1305,Z5031,Z1305,Z1305⟩,⟨Z2135,(R Z5756 u36 36),Z2135,Z2135⟩,⟨(R u113 Z2946 113),Z6455,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 Z610 108),Z3978,(R Z7667 u104 104),(R u108 Z610 108)⟩,⟨Z1423,(R (R Z5199 u84 84) u86 86),Z1423,Z1423⟩,⟨Z2329,Z5939,Z2329,Z2329⟩,⟨Z3106,(R Z6575 u104 104),Z3106,Z3106⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3271 63),Z6828,Z88⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4550 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5371 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z6168,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3553,(R Z7176 u82 82),(R (R u70 Z298 70) u86 86)⟩,⟨(R u88 Z1156 88),Z4913,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1926,(R (R Z5613 u36 36) u48 48),Z1926,Z1926⟩,⟨(R u118 Z2791 118),Z6292,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z497,Z3747,Z7367,Z497⟩,⟨(R Z1336 u82 82),(R Z5072 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2180 106),(R (R Z5783 u36 36) u48 48),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2989 u42 42),Z6484,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4107 u48 48),Z7708,(R u79 Z660 79)⟩,⟨Z1478,(R Z5229 u84 84),Z1478,Z1478⟩,⟨Z2368,Z5984,Z2368,Z2368⟩,⟨(R u63 Z3128 63),Z6615,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R Z7042 u82 82),(R u65 Z130 65)⟩,⟨Z938,(R Z4634 u48 48),Z938,Z938⟩,⟨(R Z1787 u36 36),(R (R Z5413 u48 48) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2606 49),(R Z6199 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3613,(R Z7227 u82 82),(R u79 Z343 79)⟩,⟨Z1259,(R Z4950 u86 86),Z1259,Z1259⟩,⟨Z1993,(R Z5666 u36 36),Z1993,Z1993⟩,⟨(R u127 Z2834 127),Z6326,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z545 79),Z3828,(R Z7446 u104 104),(R u79 Z545 79)⟩,⟨Z1381,Z5114,Z1381,Z1381⟩,⟨Z2235,(R Z5813 u48 48),Z2235,Z2235⟩,⟨(R u106 Z3010 106),Z6518,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u70 Z711 70),Z4186,Z7767,(R u70 Z711 70)⟩,⟨Z1501,(R (R Z5266 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u106 Z2385 106),Z6007,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3200,(R Z6644 u104 104),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3235 63),Z6707,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4346,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1532,(R (R Z5308 u48 48) u84 84),Z1532,Z1532⟩,⟨(R u49 Z2509 49),Z6118,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3451,Z7107,(R Z193 u84 84)⟩,⟨Z984,(R Z4770 u84 84),Z984,Z984⟩,⟨(R u108 Z1852 108),(R Z5522 u36 36),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2672 u36 36),Z6234,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z424 1),Z3661,(R (R Z7258 u82 82) u104 104),(R u1 Z424 1)⟩,⟨Z1293,(R Z5012 u36 36),Z1293,Z1293⟩,⟨Z2095,(R (R Z5721 u48 48) u96 96),Z2095,Z2095⟩,⟨(R u118 Z2896 118),(R Z6424 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u108 Z595 108),Z3874,Z7633,(R u108 Z595 108)⟩,⟨Z1405,Z5167,Z1405,Z1405⟩,⟨(R u108 Z2288 108),Z5883,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3075,Z6548,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3256 127),Z6768,(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4482,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5342 u36 36) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6143 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3500,(R Z7130 u104 104),(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R Z4866 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1897,Z5580,Z1897,Z1897⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6267 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z480,Z3716,Z7331,Z480⟩,⟨Z1314,(R Z5043 u48 48),Z1314,Z1314⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5762 u36 36),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2955 113),Z6462,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4034 u48 48),Z7675,(R u15 Z621 15)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5206 u84 84) u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2339,Z5959,Z2339,Z2339⟩,⟨(R u108 Z3111 108),Z6586,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3293 127),(R Z6832 u104 104),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4568 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5377 u36 36) u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2550 49),(R Z6175 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3566,(R Z7184 u82 82),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),(R Z4924 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u70 Z1957 70),Z5619,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6304,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨Z502,Z3767,Z7392,Z502⟩,⟨(R Z1340 u82 82),(R (R Z5077 u86 86) u96 96),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2189,(R Z5787 u36 36),Z2189,Z2189⟩,⟨(R u106 Z2994 106),Z6494,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z684,(R Z4122 u84 84),(R Z7715 u104 104),Z684⟩,⟨Z1482,(R (R Z5236 u84 84) u96 96),Z1482,Z1482⟩,⟨(R Z2372 u48 48),Z5991,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3153 127),Z6620,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z152,Z3357,(R Z7050 u82 82),Z152⟩,⟨Z943,Z4688,Z943,Z943⟩,⟨Z1796,Z5419,Z1796,Z1796⟩,⟨(R u113 Z2622 113),(R Z6204 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z360,Z3617,(R (R Z7231 u82 82) u104 104),Z360⟩,⟨Z1265,Z4966,Z1265,Z1265⟩,⟨Z2019,Z5674,Z2019,Z2019⟩,⟨(R u127 Z2846 127),Z6335,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3832,Z7575,(R u79 Z556 79)⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5829,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3024 63),Z6524,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z716,(R (R Z4214 u36 36) u84 84),(R Z7829 u104 104),Z716⟩,⟨Z1505,(R (R Z5271 u36 36) u84 84),Z1505,Z1505⟩,⟨Z2389,Z6016,Z2389,Z2389⟩,⟨(R u118 Z3208 118),Z6658,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3241 63),Z6736,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4374,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5315 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2514 49),Z6125,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3460,(R Z7111 u104 104),(R u1 Z211 1)⟩,⟨Z1023,(R (R Z4789 u36 36) u86 86),Z1023,Z1023⟩,⟨(R u108 Z1859 108),(R (R Z5538 u48 48) u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2684,Z6246,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z440 65),Z3670,(R (R Z7272 u82 82) u104 104),(R u65 Z440 65)⟩,⟨Z1297,(R Z5018 u36 36),Z1297,Z1297⟩,⟨(R Z2107 u42 42),(R Z5738 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2917 49),Z6436,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z602,Z3878,Z7637,Z602⟩,⟨Z1409,(R Z5188 u48 48),Z1409,Z1409⟩,⟨Z2302,Z5891,Z2302,Z2302⟩,⟨Z3093,Z6558,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3260 127),Z6782,(R u1 Z44 1)⟩,⟨(R u15 Z766 15),Z4510,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1630 u24 24),(R (R Z5352 u86 86) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),Z6154,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3521,(R Z7154 u104 104),(R u70 Z284 70)⟩,⟨Z1075,(R Z4879 u48 48),Z1075,Z1075⟩,⟨Z1911,(R Z5587 u96 96),Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6272,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3724,Z7339,(R Z484 u42 42)⟩,⟨Z1320,(R Z5052 u48 48),Z1320,Z1320⟩,⟨(R u106 Z2172 106),(R (R Z5775 u36 36) u48 48),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2965,(R Z6468 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z645 79),Z4068,Z7689,(R u79 Z645 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5212 u36 36) u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2343,(R Z5964 u82 82),Z2343,Z2343⟩,⟨Z3115,Z6591,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3316 u96 96),(R Z6841 u104 104),(R u65 Z115 65)⟩,⟨Z886,(R Z4577 u36 36),Z886,Z886⟩,⟨(R u106 Z1749 106),(R (R Z5381 u36 36) u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2570 113),(R Z6186 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3579,(R Z7199 u82 82),(R u15 Z318 15)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4932 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u118 Z1967 118),(R Z5647 u48 48),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2805 u86 86) 118),Z6311,(R u118 (R Z2805 u86 86) 118),(R u118 (R Z2805 u86 86) 118)⟩⟩,⟨⟨Z506,Z3793,Z7424,Z506⟩,⟨Z1364,(R Z5087 u86 86),Z1364,Z1364⟩,⟨(R Z2212 u44 44),(R Z5792 u48 48),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3002,Z6500,Z3002,Z3002⟩⟩,⟨⟨(R Z695 u6 6),(R Z4146 u96 96),Z7729,(R Z695 u6 6)⟩,⟨Z1492,(R (R Z5247 u84 84) u96 96),Z1492,Z1492⟩,⟨Z2376,Z5996,Z2376,Z2376⟩,⟨(R u127 Z3164 127),(R Z6630 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3394,Z7065,(R Z164 u36 36)⟩,⟨Z963,(R Z4710 u48 48),Z963,Z963⟩,⟨Z1800,(R Z5463 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2633 113),(R Z6210 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3632,(R Z7238 u82 82),(R (R Z379 u6 6) u24 24)⟩,⟨Z1273,Z4970,Z1273,Z1273⟩,⟨(R Z2028 u104 104),Z5693,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),Z6347,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z567,Z3848,Z7585,Z567⟩,⟨Z1393,(R Z5146 u96 96),Z1393,Z1393⟩,⟨(R u108 Z2275 108),(R Z5834 u48 48),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3037 63),Z6534,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4246 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1509,(R (R Z5275 u36 36) u84 84),Z1509,Z1509⟩,⟨(R u106 Z2393 106),Z6026,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u118 Z3214 118),Z6663,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u118 Z3221 118),Z6690,(R u1 Z4 1)⟩,⟨(R u15 Z734 15),(R (R Z4270 u86 86) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1514,(R Z5283 u84 84),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z178,Z3417,Z7095,Z178⟩,⟨Z969,(R Z4720 u48 48),Z969,Z969⟩,⟨Z1813,(R Z5505 u48 48),Z1813,Z1813⟩,⟨Z2647,(R Z6220 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3641,(R Z7244 u82 82),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1286,(R Z4981 u36 36),Z1286,Z1286⟩,⟨Z2046,(R (R Z5711 u36 36) u96 96),Z2046,Z2046⟩,⟨(R (R Z2881 u24 24) u54 54),Z6408,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z582,Z3860,Z7604,Z582⟩,⟨Z1398,(R Z5152 u36 36),Z1398,Z1398⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5858 u48 48),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3056 127),Z6540,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3249 127),(R Z6752 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z752 79),Z4420,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1553,(R Z5328 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2521 49),Z6132,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3467,Z7119,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1039,(R (R Z4849 u36 36) u96 96),Z1039,Z1039⟩,⟨Z1873,(R Z5549 u36 36),Z1873,Z1873⟩,⟨(R Z2697 u84 84),Z6255,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z450 65),Z3696,(R Z7291 u82 82),(R u65 Z450 65)⟩,⟨Z1302,(R Z5025 u48 48),Z1302,Z1302⟩,⟨(R u106 Z2115 106),(R Z5752 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2932 49),Z6450,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u108 Z607 108),Z3883,(R Z7653 u104 104),(R u108 Z607 108)⟩,⟨Z1414,(R (R Z5196 u84 84) u86 86),Z1414,Z1414⟩,⟨Z2319,Z5918,Z2319,Z2319⟩,⟨(R u108 Z3100 108),Z6568,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z3266 63),(R Z6822 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u79 Z793 79),(R (R Z4540 u48 48) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5362 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),Z6160,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u70 Z295 70),Z3536,Z7171,(R u70 Z295 70)⟩,⟨Z1141,Z4907,Z1141,Z1141⟩,⟨Z1923,(R Z5606 u96 96),Z1923,Z1923⟩,⟨(R u118 Z2782 118),Z6284,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u106 Z492 106),Z3741,Z7354,(R u106 Z492 106)⟩,⟨Z1330,(R (R Z5062 u84 84) u96 96),Z1330,Z1330⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5780 u36 36),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z2986 u42 42),Z6480,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z657 79),Z4098,(R Z7698 u104 104),(R u79 Z657 79)⟩,⟨Z1464,(R (R Z5225 u36 36) u84 84),Z1464,Z1464⟩,⟨Z2356,Z5978,Z2356,Z2356⟩,⟨(R u63 Z3125 63),(R Z6604 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R Z7037 u82 82),(R u65 Z127 65)⟩,⟨Z922,(R Z4606 u48 48),Z922,Z922⟩,⟨Z1765,(R (R Z5393 u48 48) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2596 49),(R Z6195 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3594,(R (R Z7220 u82 82) u104 104),(R u79 Z335 79)⟩,⟨Z1235,(R (R Z4941 u86 86) u96 96),Z1235,Z1235⟩,⟨Z1980,(R (R Z5659 u48 48) u96 96),Z1980,Z1980⟩,⟨(R u63 Z2815 63),Z6320,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z539 79),Z3823,Z7440,(R u79 Z539 79)⟩,⟨Z1375,Z5109,Z1375,Z1375⟩,⟨(R u108 Z2224 108),Z5809,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u106 Z3007 106),Z6510,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4176 u48 48),(R Z7750 u104 104),(R u70 Z705 70)⟩,⟨Z1497,(R (R Z5259 u84 84) u96 96),Z1497,Z1497⟩,⟨(R u106 Z2381 106),(R Z6003 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3196,(R Z6640 u104 104),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3232 63),Z6699,(R u1 Z8 1)⟩,⟨(R u15 Z739 15),(R Z4310 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1518,(R Z5302 u84 84),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6110,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3433,(R Z7100 u104 104),(R Z190 u84 84)⟩,⟨Z978,(R Z4741 u36 36),Z978,Z978⟩,⟨(R u108 Z1846 108),Z5519,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2669,(R Z6230 u82 82),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z415 1),Z3647,(R (R Z7250 u82 82) u104 104),(R u1 Z415 1)⟩,⟨Z1290,(R Z5003 u96 96),Z1290,Z1290⟩,⟨(R (R Z2055 u36 36) u48 48),(R (R Z5715 u36 36) u96 96),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R (R Z2885 u24 24) u54 54),Z6416,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R Z591 u44 44),Z3866,(R Z7617 u104 104),(R Z591 u44 44)⟩,⟨Z1402,(R Z5156 u36 36),Z1402,Z1402⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5865 u48 48),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3063 127),(R Z6544 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3253 127),(R Z6761 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z757 79),(R Z4456 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6138,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3495,Z7124,(R u65 Z233 65)⟩,⟨Z1049,(R Z4863 u36 36),Z1049,Z1049⟩,⟨Z1893,Z5565,Z1893,Z1893⟩,⟨(R u49 Z2712 49),Z6262,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z462,Z3703,Z7299,Z462⟩,⟨Z1306,(R Z5032 u48 48),Z1306,Z1306⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5757 u36 36) u48 48),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2947 113),Z6456,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z611 108),Z3980,(R Z7669 u104 104),(R u108 Z611 108)⟩,⟨Z1424,(R (R Z5200 u84 84) u86 86),Z1424,Z1424⟩,⟨Z2330,Z5942,Z2330,Z2330⟩,⟨(R u108 Z3107 108),(R Z6576 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3273 63),Z6829,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4551 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5372 u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6170 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3555,(R Z7177 u82 82),(R (R u70 Z299 70) u86 86)⟩,⟨(R u88 Z1158 88),(R Z4917 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1929,(R Z5614 u36 36),Z1929,Z1929⟩,⟨(R u118 Z2793 118),Z6298,(R u118 Z2793 118),(R u118 Z2793 118)⟩⟩,⟨⟨(R u106 Z498 106),Z3756,Z7374,(R u106 Z498 106)⟩,⟨Z1337,(R Z5074 u86 86),Z1337,Z1337⟩,⟨(R u106 Z2181 106),(R (R Z5784 u36 36) u48 48),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2990 u42 42),Z6490,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z669,(R Z4108 u48 48),Z7709,Z669⟩,⟨Z1479,(R (R Z5231 u48 48) u84 84),Z1479,Z1479⟩,⟨(R (R Z2369 u42 42) u48 48),Z5986,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u63 Z3140 63),Z6616,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z139,Z3351,(R Z7043 u82 82),Z139⟩,⟨Z939,(R Z4636 u48 48),Z939,Z939⟩,⟨(R Z1788 u36 36),(R (R Z5414 u48 48) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2608 49),(R Z6200 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3614,(R Z7228 u82 82),(R u79 Z344 79)⟩,⟨Z1260,(R Z4951 u86 86),Z1260,Z1260⟩,⟨Z2001,(R (R Z5668 u36 36) u48 48),Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6327,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3829,(R Z7470 u104 104),(R u79 Z550 79)⟩,⟨Z1382,(R Z5127 u96 96),Z1382,Z1382⟩,⟨Z2241,Z5823,Z2241,Z2241⟩,⟨(R u106 Z3011 106),Z6519,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u70 Z712 70),Z4188,(R Z7778 u104 104),(R u70 Z712 70)⟩,⟨Z1502,(R (R Z5267 u84 84) u96 96),Z1502,Z1502⟩,⟨(R u106 Z2386 106),Z6008,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3201 u54 54),(R Z6650 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3237 63),Z6708,(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R Z4354 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1533,(R (R Z5309 u48 48) u84 84),Z1533,Z1533⟩,⟨(R u49 Z2510 49),Z6120,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z194,Z3452,Z7108,Z194⟩,⟨Z985,(R (R Z4774 u36 36) u84 84),Z985,Z985⟩,⟨(R u108 Z1853 108),(R Z5528 u48 48),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2673 u36 36),Z6236,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z426 1),Z3663,(R Z7264 u82 82),(R u1 Z426 1)⟩,⟨Z1294,(R Z5015 u36 36),Z1294,Z1294⟩,⟨Z2096,(R Z5723 u96 96),Z2096,Z2096⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6426,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨Z599,Z3875,Z7634,Z599⟩,⟨Z1406,Z5178,Z1406,Z1406⟩,⟨(R u108 Z2293 108),(R Z5886 u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3082,Z6554,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3257 127),(R Z6772 u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4494,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1627 u24 24),(R Z5347 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6144 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3505,Z7136,(R u70 Z275 70)⟩,⟨(R Z1071 u86 86),(R Z4867 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1899,(R Z5581 u48 48),Z1899,Z1899⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6268 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z481 u42 42),Z3718,Z7332,(R Z481 u42 42)⟩,⟨Z1315,(R Z5047 u48 48),Z1315,Z1315⟩,⟨(R u106 Z2168 106),(R Z5763 u36 36),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2956 113),Z6464,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4036 u48 48),Z7682,(R u15 Z622 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5207 u84 84) u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2340,Z5960,Z2340,Z2340⟩,⟨Z3112,Z6587,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3295 127),Z6835,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4572 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1735 u36 36),(R (R (R Z5378 u36 36) u48 48) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2551 49),(R Z6176 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3572,(R Z7185 u82 82),(R u15 Z314 15)⟩,⟨Z1181,(R (R Z4926 u84 84) u96 96),Z1181,Z1181⟩,⟨(R u118 Z1958 118),Z5620,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6306,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u106 Z503 106),Z3769,Z7396,(R u106 Z503 106)⟩,⟨Z1341,(R (R Z5078 u36 36) u86 86),Z1341,Z1341⟩,⟨Z2203,(R Z5788 u36 36),Z2203,Z2203⟩,⟨Z2995,Z6495,Z2995,Z2995⟩⟩,⟨⟨Z690,(R Z4126 u86 86),(R Z7717 u104 104),Z690⟩,⟨Z1483,(R (R Z5237 u36 36) u84 84),Z1483,Z1483⟩,⟨(R Z2373 u42 42),Z5992,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3154 127),Z6626,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z158,Z3359,(R Z7052 u82 82),Z158⟩,⟨Z960,Z4692,Z960,Z960⟩,⟨Z1797,(R Z5432 u96 96),Z1797,Z1797⟩,⟨(R u113 Z2623 113),(R (R Z6206 u82 82) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3618,(R Z7234 u82 82),(R (R Z374 u6 6) u24 24)⟩,⟨Z1267,Z4967,Z1267,Z1267⟩,⟨(R Z2024 u104 104),(R Z5676 u48 48),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),Z6336,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3842,Z7577,(R u79 Z557 79)⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5831,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3025 63),Z6530,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4230 u84 84),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1506,(R (R Z5272 u36 36) u84 84),Z1506,Z1506⟩,⟨Z2390,Z6018,Z2390,Z2390⟩,⟨Z3210,Z6659,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3242 63),Z6737,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R Z4380 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5316 u86 86) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2515 49),Z6126,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3462,Z7114,(R u1 Z212 1)⟩,⟨Z1025,(R (R Z4795 u48 48) u86 86),Z1025,Z1025⟩,⟨Z1860,(R Z5540 u96 96),Z1860,Z1860⟩,⟨Z2690,Z6248,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z441 65),Z3680,(R (R Z7274 u82 82) u104 104),(R u65 Z441 65)⟩,⟨Z1298,(R Z5019 u36 36),Z1298,Z1298⟩,⟨(R Z2108 u42 42),(R (R Z5739 u48 48) u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2920 49),Z6438,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z603,Z3879,Z7640,Z603⟩,⟨Z1410,(R Z5189 u48 48),Z1410,Z1410⟩,⟨Z2303,Z5906,Z2303,Z2303⟩,⟨(R Z3094 u44 44),Z6559,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3261 127),(R Z6786 u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z785 79),(R (R Z4516 u36 36) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1631 u24 24),(R (R Z5353 u36 36) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2535 113),Z6155,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u70 Z286 70),Z3525,(R Z7155 u104 104),(R u70 Z286 70)⟩,⟨Z1081,(R Z4890 u48 48),Z1081,Z1081⟩,⟨Z1918,Z5596,Z1918,Z1918⟩,⟨(R u113 Z2743 113),Z6278,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3733,Z7340,(R Z485 u42 42)⟩,⟨Z1321,(R Z5053 u48 48),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5776 u36 36),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2966,Z6470,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z646 79),Z4070,(R Z7690 u104 104),(R u79 Z646 79)⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5218 u48 48) u84 84),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2344,Z5966,Z2344,Z2344⟩,⟨(R u108 Z3116 108),Z6592,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3317,Z6859,(R u65 Z116 65)⟩,⟨Z887,(R Z4578 u36 36),Z887,Z887⟩,⟨(R u106 Z1752 106),(R Z5384 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6188 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3582,(R Z7215 u82 82),(R u15 Z320 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4933 u48 48) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u118 (R u70 Z1969 70) 118),(R Z5648 u48 48),(R u118 (R u70 Z1969 70) 118),(R u118 (R u70 Z1969 70) 118)⟩,⟨Z2806,Z6312,Z2806,Z2806⟩⟩,⟨⟨Z512,Z3794,Z7426,Z512⟩,⟨Z1366,Z5102,Z1366,Z1366⟩,⟨(R Z2214 u44 44),Z5802,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3003 106),Z6503,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4152 u36 36),(R Z7734 u104 104),(R Z696 u6 6)⟩,⟨Z1493,(R (R Z5248 u36 36) u84 84),Z1493,Z1493⟩,⟨Z2377,Z5998,Z2377,Z2377⟩,⟨(R u127 Z3165 127),(R Z6631 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3397,Z7067,(R Z165 u36 36)⟩,⟨(R Z964 u84 84),(R Z4712 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1801,(R (R Z5469 u36 36) u48 48),Z1801,Z1801⟩,⟨(R u113 Z2634 113),(R Z6211 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3633,(R Z7239 u82 82),(R u70 Z380 70)⟩,⟨Z1274,Z4974,Z1274,Z1274⟩,⟨Z2029,(R Z5694 u48 48),Z2029,Z2029⟩,⟨Z2855,Z6348,Z2855,Z2855⟩⟩,⟨⟨Z568,Z3849,Z7587,Z568⟩,⟨Z1394,(R Z5147 u96 96),Z1394,Z1394⟩,⟨(R u108 Z2276 108),(R Z5853 u48 48),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3045 127),Z6535,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4250 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1510,(R (R Z5276 u36 36) u84 84),Z1510,Z1510⟩,⟨Z2394,Z6027,Z2394,Z2394⟩,⟨Z3216,Z6664,Z3216,Z3216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3222,Z6691,(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R Z4294 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1515,(R Z5284 u84 84),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6106,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z185,Z3418,Z7096,Z185⟩,⟨Z972,Z4732,Z972,Z972⟩,⟨Z1814,Z5509,Z1814,Z1814⟩,⟨Z2656,(R Z6222 u82 82),Z2656,Z2656⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3642,(R Z7245 u82 82),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1287,(R Z4987 u48 48),Z1287,Z1287⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z5712 u36 36) u96 96),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6410,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R Z588 u44 44),Z3861,Z7611,(R Z588 u44 44)⟩,⟨Z1399,(R (R Z5153 u36 36) u48 48),Z1399,Z1399⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5859 u48 48),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6541 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3250 127),(R Z6753 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z753 79),Z4446,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5329 u86 86) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6134,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3488,Z7120,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1045,(R (R Z4855 u48 48) u96 96),Z1045,Z1045⟩,⟨Z1885,(R Z5550 u36 36),Z1885,Z1885⟩,⟨(R Z2698 u84 84),Z6256,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z452 65),Z3697,Z7295,(R u65 Z452 65)⟩,⟨Z1303,Z5027,Z1303,Z1303⟩,⟨(R u106 Z2116 106),(R Z5753 u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2940 113),Z6452,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z608,Z3885,Z7657,Z608⟩,⟨Z1418,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1418,Z1418⟩,⟨Z2321,(R Z5926 u104 104),Z2321,Z2321⟩,⟨Z3101,Z6571,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u63 Z3268 63),Z6825,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z810 u96 96),(R Z4542 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z6166,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3538,(R Z7173 u82 82),(R (R u70 Z296 70) u86 86)⟩,⟨(R Z1153 u24 24),(R Z4910 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1924,(R Z5607 u96 96),Z1924,Z1924⟩,⟨(R u118 Z2787 118),Z6290,(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨(R u106 Z495 106),Z3745,(R Z7355 u104 104),(R u106 Z495 106)⟩,⟨Z1333,(R (R Z5063 u36 36) u84 84),Z1333,Z1333⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5781 u36 36),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2987,Z6481,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z658 79),Z4100,Z7702,(R u79 Z658 79)⟩,⟨Z1470,(R Z5226 u84 84),Z1470,Z1470⟩,⟨Z2357,Z5980,Z2357,Z2357⟩,⟨(R u63 Z3126 63),Z6607,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,(R Z7040 u82 82),(R u65 Z128 65)⟩,⟨Z934,(R Z4608 u48 48),Z934,Z934⟩,⟨Z1783,(R (R Z5404 u48 48) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2597 49),(R Z6196 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3595,(R Z7224 u82 82),(R u79 Z340 79)⟩,⟨Z1236,(R (R Z4942 u36 36) u86 86),Z1236,Z1236⟩,⟨Z1984,(R Z5661 u96 96),Z1984,Z1984⟩,⟨(R u63 Z2820 63),(R Z6323 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z543 79),Z3826,Z7441,(R u79 Z543 79)⟩,⟨Z1376,Z5110,Z1376,Z1376⟩,⟨(R u108 Z2225 108),(R Z5811 u48 48),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z3008 106),Z6511,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u70 Z706 70),Z4178,(R Z7751 u104 104),(R u70 Z706 70)⟩,⟨Z1499,(R (R Z5262 u84 84) u96 96),Z1499,Z1499⟩,⟨Z2382,(R Z6004 u104 104),Z2382,Z2382⟩,⟨(R Z3198 u54 54),(R Z6642 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3233 63),Z6700,(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R Z4312 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1519,(R (R Z5303 u48 48) u84 84),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6111,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3434,Z7104,(R Z191 u84 84)⟩,⟨Z979,(R Z4747 u48 48),Z979,Z979⟩,⟨Z1847,Z5520,Z1847,Z1847⟩,⟨(R Z2670 u36 36),(R Z6231 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z420 1),Z3649,(R Z7254 u82 82),(R u1 Z420 1)⟩,⟨Z1291,(R (R Z5008 u48 48) u96 96),Z1291,Z1291⟩,⟨(R (R Z2056 u36 36) u48 48),(R (R Z5716 u36 36) u96 96),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u118 Z2886 118),Z6420,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z593,Z3868,Z7629,Z593⟩,⟨Z1403,Z5160,Z1403,Z1403⟩,⟨(R u108 Z2285 108),(R Z5869 u48 48),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3068,Z6546,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3254 127),(R Z6763 u82 82),(R u65 Z34 65)⟩,⟨Z758,Z4468,Z758,Z758⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5340 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6139,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3496,Z7125,(R u65 Z237 65)⟩,⟨Z1063,(R (R Z4864 u36 36) u48 48),Z1063,Z1063⟩,⟨Z1894,(R Z5573 u48 48),Z1894,Z1894⟩,⟨(R u49 Z2719 49),Z6264,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z471,Z3704,Z7304,Z471⟩,⟨Z1307,Z5035,Z1307,Z1307⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5758 u36 36),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2952 113),Z6458,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z612,(R Z4006 u96 96),(R Z7670 u104 104),Z612⟩,⟨Z1430,(R (R Z5202 u84 84) u86 86),Z1430,Z1430⟩,⟨Z2331,Z5943,Z2331,Z2331⟩,⟨(R u108 Z3109 108),Z6578,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3291 127),Z6830,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4556 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R (R Z5373 u36 36) u86 86),Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R Z6172 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z300,Z3557,(R Z7178 u82 82),Z300⟩,⟨(R u88 Z1159 88),(R (R Z4921 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1935,(R Z5615 u36 36),Z1935,Z1935⟩,⟨(R u118 Z2796 118),Z6300,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R u106 Z500 106),Z3763,(R Z7380 u104 104),(R u106 Z500 106)⟩,⟨(R Z1338 u82 82),(R Z5075 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2182 106),(R (R Z5785 u36 36) u48 48),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2991 u42 42),Z6491,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z671,Z4116,(R Z7712 u104 104),Z671⟩,⟨Z1480,(R Z5234 u84 84),Z1480,Z1480⟩,⟨(R (R Z2370 u42 42) u48 48),Z5988,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u127 Z3151 127),Z6618,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z141,Z3352,(R Z7044 u82 82),Z141⟩,⟨Z940,(R Z4678 u48 48),Z940,Z940⟩,⟨(R Z1789 u36 36),(R Z5417 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6202 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3615,(R Z7229 u82 82),(R u79 Z346 79)⟩,⟨Z1262,(R Z4955 u96 96),Z1262,Z1262⟩,⟨Z2015,(R Z5669 u36 36),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z6328,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3830,Z7567,(R u79 Z551 79)⟩,⟨Z1383,(R Z5128 u36 36),Z1383,Z1383⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5824 u48 48),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3013,Z6520,Z3013,Z3013⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4190 u84 84) u86 86),(R Z7819 u104 104),(R u70 Z714 70)⟩,⟨Z1503,(R (R Z5268 u36 36) u84 84),Z1503,Z1503⟩,⟨(R u106 Z2387 106),Z6014,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3202 u54 54),(R Z6651 u104 104),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3238 63),(R Z6731 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R Z4356 u48 48),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1536,(R Z5312 u84 84),Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6122,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3456,Z7109,(R u1 Z206 1)⟩,⟨Z986,(R (R Z4780 u48 48) u84 84),Z986,Z986⟩,⟨Z1854,Z5531,Z1854,Z1854⟩,⟨Z2678,Z6242,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z434 65),Z3665,(R (R Z7265 u82 82) u104 104),(R u65 Z434 65)⟩,⟨Z1295,(R Z5016 u36 36),Z1295,Z1295⟩,⟨(R Z2104 u42 42),(R Z5724 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6428,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u108 Z600 108),Z3876,Z7635,(R u108 Z600 108)⟩,⟨Z1407,(R Z5179 u48 48),Z1407,Z1407⟩,⟨Z2295,(R Z5887 u82 82),Z2295,Z2295⟩,⟨Z3084,Z6555,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3258 127),Z6775,(R u1 Z39 1)⟩,⟨(R u15 Z763 15),(R Z4498 u48 48),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1628 u24 24),(R (R Z5348 u48 48) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2532 113),Z6147,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3506,Z7144,(R u70 Z277 70)⟩,⟨(R Z1072 u86 86),(R Z4872 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1901,(R Z5582 u48 48),Z1901,Z1901⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6270,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z482 u42 42),Z3719,Z7333,(R Z482 u42 42)⟩,⟨Z1317,Z5050,Z1317,Z1317⟩,⟨(R u106 Z2169 106),(R (R Z5764 u36 36) u48 48),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2958 113),(R Z6466 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z632 15),Z4046,Z7686,(R u15 Z632 15)⟩,⟨(R Z1443 u96 96),(R Z5208 u84 84),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2341,(R Z5962 u82 82),Z2341,Z2341⟩,⟨(R u108 Z3113 108),Z6588,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 Z3296 127),Z6836,(R u1 Z101 1)⟩,⟨Z875,(R (R Z4574 u36 36) u48 48),Z875,Z875⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5379 u36 36) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6182 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3575,(R Z7187 u82 82),(R u15 Z315 15)⟩,⟨(R u88 Z1218 88),(R (R Z4927 u36 36) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u70 Z1959 70),(R Z5621 u48 48),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u118 (R Z2803 u86 86) 118),Z6308,(R u118 (R Z2803 u86 86) 118),(R u118 (R Z2803 u86 86) 118)⟩⟩,⟨⟨(R u106 Z504 106),Z3773,Z7422,(R u106 Z504 106)⟩,⟨Z1343,(R (R Z5084 u48 48) u86 86),Z1343,Z1343⟩,⟨Z2204,Z5790,Z2204,Z2204⟩,⟨(R u106 Z2997 106),Z6496,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z692 u6 6),Z4138,Z7720,(R Z692 u6 6)⟩,⟨Z1490,(R (R Z5243 u48 48) u84 84),Z1490,Z1490⟩,⟨(R (R Z2374 u42 42) u48 48),Z5994,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u127 Z3162 127),Z6627,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z162,Z3366,Z7056,Z162⟩,⟨Z961,(R Z4694 u48 48),Z961,Z961⟩,⟨Z1798,(R Z5439 u48 48),Z1798,Z1798⟩,⟨(R u113 Z2624 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3619,(R Z7235 u82 82),(R (R Z377 u6 6) u24 24)⟩,⟨Z1268,(R Z4968 u96 96),Z1268,Z1268⟩,⟨(R Z2025 u104 104),Z5679,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),Z6338,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z562,Z3843,(R Z7581 u104 104),Z562⟩,⟨Z1390,(R (R Z5138 u36 36) u96 96),Z1390,Z1390⟩,⟨(R u108 Z2273 108),(R Z5832 u48 48),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3030 63),Z6531,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z720,(R Z4231 u84 84),Z720,Z720⟩,⟨Z1507,(R (R (R Z5273 u36 36) u48 48) u84 84),Z1507,Z1507⟩,⟨(R u106 Z2391 106),Z6019,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u118 Z3211 118),Z6660,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3244 63),Z6747,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),(R Z4384 u36 36),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1549 u96 96),(R (R Z5317 u36 36) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2516 49),Z6128,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3463,Z7115,(R u1 Z213 1)⟩,⟨Z1026,(R Z4822 u48 48),Z1026,Z1026⟩,⟨(R u108 Z1864 108),(R Z5541 u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2694,Z6250,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z446 65),Z3689,(R (R Z7275 u82 82) u104 104),(R u65 Z446 65)⟩,⟨Z1299,(R Z5020 u36 36),Z1299,Z1299⟩,⟨(R u106 Z2110 106),(R (R Z5747 u48 48) u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2921 49),Z6440,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u108 Z604 108),Z3880,Z7642,(R u108 Z604 108)⟩,⟨Z1411,(R (R Z5193 u84 84) u86 86),Z1411,Z1411⟩,⟨Z2304,Z5907,Z2304,Z2304⟩,⟨(R Z3095 u44 44),Z6560,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u127 Z3262 127),Z6817,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u79 Z786 79),(R Z4522 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5354 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z6156,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u70 Z288 70),Z3528,(R Z7157 u104 104),(R u70 Z288 70)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u54 54),(R Z4894 u48 48),(R (R (R Z1100 u6 6) u24 24) u54 54),(R (R (R Z1100 u6 6) u24 24) u54 54)⟩,⟨Z1919,(R (R Z5598 u36 36) u96 96),Z1919,Z1919⟩,⟨(R u113 Z2744 113),Z6279,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z486,Z3735,Z7342,Z486⟩,⟨Z1324,(R (R Z5057 u84 84) u86 86),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5777 u36 36),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2976,Z6472,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z647 79),Z4072,Z7691,(R u79 Z647 79)⟩,⟨Z1447,(R Z5222 u84 84),Z1447,Z1447⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨(R u108 Z3117 108),Z6599,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3318,(R Z6865 u104 104),(R u65 Z117 65)⟩,⟨Z888,(R Z4579 u36 36),Z888,Z888⟩,⟨(R u106 Z1753 106),(R (R Z5386 u48 48) u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6190 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3585,(R Z7216 u82 82),(R u79 Z328 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4935 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u118 (R u70 Z1970 70) 118),(R Z5649 u48 48),(R u118 (R u70 Z1970 70) 118),(R u118 (R u70 Z1970 70) 118)⟩,⟨(R u63 Z2808 63),Z6314,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z518 15),Z3797,(R Z7427 u104 104),(R u15 Z518 15)⟩,⟨Z1369,Z5103,Z1369,Z1369⟩,⟨(R u108 Z2217 108),(R Z5803 u48 48),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3004,Z6504,Z3004,Z3004⟩⟩,⟨⟨(R Z697 u6 6),Z4158,(R Z7741 u104 104),(R Z697 u6 6)⟩,⟨Z1494,(R (R Z5254 u48 48) u84 84),Z1494,Z1494⟩,⟨Z2378,Z5999,Z2378,Z2378⟩,⟨(R u127 Z3166 127),(R Z6632 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3399,Z7070,(R Z167 u36 36)⟩,⟨(R Z965 u84 84),(R Z4714 u48 48),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1808,Z5475,Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6212 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3635,(R Z7240 u82 82),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1282,(R Z4975 u48 48),Z1282,Z1282⟩,⟨Z2033,(R Z5704 u48 48),Z2033,Z2033⟩,⟨Z2859,Z6402,Z2859,Z2859⟩⟩,⟨⟨Z576,Z3854,(R Z7590 u104 104),Z576⟩,⟨Z1395,(R Z5148 u36 36),Z1395,Z1395⟩,⟨(R u108 Z2277 108),Z5855,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3049 127),Z6536,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4258 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1511,(R Z5277 u84 84),Z1511,Z1511⟩,⟨Z2398,Z6028,Z2398,Z2398⟩,⟨(R u118 Z3217 118),Z6670,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u118 Z3223 118),Z6692,(R u1 Z6 1)⟩,⟨(R u15 Z737 15),(R (R Z4298 u48 48) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1516,(R (R Z5288 u48 48) u84 84),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6107,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3420,Z7097,(R Z188 u84 84)⟩,⟨Z973,Z4733,Z973,Z973⟩,⟨Z1815,(R Z5510 u96 96),Z1815,Z1815⟩,⟨Z2665,(R Z6223 u82 82),Z2665,Z2665⟩⟩,⟨⟨Z406,Z3644,(R Z7247 u82 82),Z406⟩,⟨Z1288,Z4989,Z1288,Z1288⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R (R Z5713 u36 36) u48 48) u96 96),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6411,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R Z589 u44 44),Z3863,(R Z7614 u104 104),(R Z589 u44 44)⟩,⟨Z1400,(R Z5154 u36 36),Z1400,Z1400⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5863 u48 48),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6542 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3251 127),(R (R Z6757 u82 82) u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z754 79),Z4450,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5330 u36 36) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z6135,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3489,(R Z7121 u104 104),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1046,(R Z4859 u36 36),Z1046,Z1046⟩,⟨Z1887,(R Z5555 u48 48),Z1887,Z1887⟩,⟨(R Z2699 u84 84),Z6259,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z455,Z3699,Z7296,Z455⟩,⟨Z1304,Z5028,Z1304,Z1304⟩,⟨(R u106 Z2119 106),(R Z5755 u36 36),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2943 113),Z6454,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u108 Z609 108),Z3886,(R Z7660 u104 104),(R u108 Z609 108)⟩,⟨Z1420,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1420,Z1420⟩,⟨Z2326,Z5931,Z2326,Z2326⟩,⟨(R u108 Z3105 108),Z6572,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3269 63),Z6826,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4548 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5369 u48 48) u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6167,Z2541,Z2541⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3540,(R Z7175 u82 82),(R (R u70 Z297 70) u86 86)⟩,⟨(R Z1154 u24 24),(R Z4911 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1925,(R Z5611 u36 36),Z1925,Z1925⟩,⟨(R u118 Z2790 118),Z6291,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z496,Z3746,Z7359,Z496⟩,⟨(R Z1335 u82 82),(R (R Z5069 u48 48) u84 84),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 Z2179 106),(R Z5782 u36 36),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2988 u42 42),Z6482,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4106 u48 48),(R Z7705 u104 104),(R u79 Z659 79)⟩,⟨Z1471,(R Z5227 u84 84),Z1471,Z1471⟩,⟨Z2358,Z5982,Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z6608,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3327,(R Z7041 u82 82),(R u65 Z129 65)⟩,⟨Z935,Z4620,Z935,Z935⟩,⟨(R Z1786 u36 36),(R (R Z5412 u48 48) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6198 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3596,(R Z7226 u82 82),(R u79 Z341 79)⟩,⟨Z1256,(R (R Z4948 u48 48) u86 86),Z1256,Z1256⟩,⟨Z1990,(R Z5662 u96 96),Z1990,Z1990⟩,⟨(R u63 Z2826 63),(R Z6324 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z544 79),Z3827,Z7445,(R u79 Z544 79)⟩,⟨Z1377,(R Z5111 u48 48),Z1377,Z1377⟩,⟨Z2230,(R Z5812 u48 48),Z2230,Z2230⟩,⟨Z3009,Z6512,Z3009,Z3009⟩⟩,⟨⟨(R u70 Z708 70),Z4184,(R Z7753 u104 104),(R u70 Z708 70)⟩,⟨Z1500,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1500,Z1500⟩,⟨Z2384,Z6006,Z2384,Z2384⟩,⟨(R Z3199 u54 54),(R Z6643 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3234 63),Z6706,(R u1 Z18 1)⟩,⟨(R u79 Z742 79),(R Z4330 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1520,(R (R Z5307 u48 48) u84 84),Z1520,Z1520⟩,⟨(R Z2504 u104 104),Z6112,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R Z192 u84 84),Z3437,Z7106,(R Z192 u84 84)⟩,⟨Z980,(R Z4757 u96 96),Z980,Z980⟩,⟨Z1848,(R Z5521 u96 96),Z1848,Z1848⟩,⟨(R Z2671 u36 36),(R Z6232 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z421 1),Z3651,(R Z7256 u82 82),(R u1 Z421 1)⟩,⟨Z1292,(R Z5010 u96 96),Z1292,Z1292⟩,⟨Z2083,(R Z5719 u96 96),Z2083,Z2083⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6422 u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z594,Z3873,Z7631,Z594⟩,⟨Z1404,(R Z5161 u48 48),Z1404,Z1404⟩,⟨(R u108 Z2287 108),(R Z5870 u48 48),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3071,Z6547,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3255 127),Z6767,Z35⟩,⟨(R u15 Z759 15),(R Z4470 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5341 u86 86) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z6140,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3498,Z7127,(R u65 Z238 65)⟩,⟨Z1064,(R Z4865 u36 36),Z1064,Z1064⟩,⟨Z1896,(R Z5577 u48 48),Z1896,Z1896⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6266 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z473,Z3706,Z7320,Z473⟩,⟨Z1308,Z5042,Z1308,Z1308⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5760 u36 36),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2953 113),Z6460,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z618,(R Z4012 u36 36),(R Z7672 u104 104),Z618⟩,⟨Z1436,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1436,Z1436⟩,⟨Z2338,Z5958,Z2338,Z2338⟩,⟨Z3110,Z6580,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3292 127),Z6831,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4560 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5374 u36 36) u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2549 49),(R Z6174 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3560,(R (R Z7181 u82 82) u104 104),(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),(R Z4923 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u118 Z1956 118),(R Z5616 u36 36),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2800 118),Z6302,(R u118 Z2800 118),(R u118 Z2800 118)⟩⟩,⟨⟨(R u106 Z501 106),Z3765,(R Z7382 u104 104),(R u106 Z501 106)⟩,⟨(R Z1339 u82 82),(R Z5076 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 Z2187 106),(R Z5786 u36 36),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2992,Z6492,Z2992,Z2992⟩⟩,⟨⟨Z678,Z4120,(R Z7714 u104 104),Z678⟩,⟨Z1481,(R Z5235 u84 84),Z1481,Z1481⟩,⟨(R (R Z2371 u42 42) u48 48),Z5990,(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨(R u127 Z3152 127),Z6619,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z146,Z3355,(R (R Z7046 u82 82) u104 104),Z146⟩,⟨Z941,(R Z4680 u48 48),Z941,Z941⟩,⟨Z1791,Z5418,Z1791,Z1791⟩,⟨(R u113 Z2621 113),(R Z6203 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z353,Z3616,(R Z7230 u82 82),Z353⟩,⟨Z1264,Z4961,Z1264,Z1264⟩,⟨Z2016,(R Z5671 u36 36),Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z6334,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3831,(R Z7571 u104 104),(R u79 Z555 79)⟩,⟨Z1387,(R Z5134 u48 48),Z1387,Z1387⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5828 u48 48),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3018,Z6522,Z3018,Z3018⟩⟩,⟨⟨(R u70 Z715 70),(R Z4206 u84 84),(R Z7827 u104 104),(R u70 Z715 70)⟩,⟨Z1504,(R (R Z5269 u36 36) u84 84),Z1504,Z1504⟩,⟨Z2388,Z6015,Z2388,Z2388⟩,⟨(R Z3203 u54 54),(R Z6652 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3239 63),Z6735,(R u65 Z22 65)⟩,⟨(R u79 Z746 79),Z4370,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1545,(R Z5314 u86 86),Z1545,Z1545⟩,⟨(R u49 Z2512 49),Z6124,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3458,Z7110,(R u1 Z207 1)⟩,⟨Z990,(R Z4783 u84 84),Z990,Z990⟩,⟨(R u108 Z1858 108),(R (R Z5532 u36 36) u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2679,Z6244,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z437 65),Z3666,(R Z7268 u82 82),(R u65 Z437 65)⟩,⟨Z1296,(R (R Z5017 u36 36) u48 48),Z1296,Z1296⟩,⟨(R Z2105 u42 42),(R (R Z5728 u48 48) u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2912,Z6434,Z2912,Z2912⟩⟩,⟨⟨(R u108 Z601 108),Z3877,(R Z7636 u104 104),(R u108 Z601 108)⟩,⟨Z1408,(R Z5187 u48 48),Z1408,Z1408⟩,⟨Z2300,Z5890,Z2300,Z2300⟩,⟨Z3086,Z6556,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3259 127),Z6776,(R u1 Z43 1)⟩,⟨(R u15 Z764 15),(R Z4500 u48 48),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1629,(R Z5351 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2533 113),Z6148,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u70 Z282 70),Z3517,Z7151,(R u70 Z282 70)⟩,⟨(R Z1074 u86 86),Z4878,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1906,(R Z5583 u48 48),Z1906,Z1906⟩,⟨(R u113 Z2738 113),Z6271,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3722,(R Z7336 u104 104),(R Z483 u42 42)⟩,⟨Z1318,(R Z5051 u48 48),Z1318,Z1318⟩,⟨(R u106 Z2171 106),(R Z5774 u36 36),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2961,(R Z6467 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z634 15),(R Z4054 u84 84),Z7688,(R u15 Z634 15)⟩,⟨(R Z1444 u84 84),(R (R Z5211 u84 84) u96 96),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2342,(R Z5963 u82 82),Z2342,Z2342⟩,⟨(R u108 Z3114 108),Z6590,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3298 127),Z6840,(R u1 Z104 1)⟩,⟨Z885,(R (R Z4576 u36 36) u48 48),Z885,Z885⟩,⟨(R Z1737 u42 42),(R (R Z5380 u36 36) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2569 113),(R Z6184 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3578,(R Z7191 u82 82),(R u15 Z317 15)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4928 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u118 (R u70 Z1960 70) 118),Z5638,(R u118 (R u70 Z1960 70) 118),(R u118 (R u70 Z1960 70) 118)⟩,⟨(R u118 (R Z2804 u86 86) 118),Z6310,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩⟩,⟨⟨(R u106 Z505 106),Z3774,Z7423,(R u106 Z505 106)⟩,⟨Z1363,(R Z5086 u86 86),Z1363,Z1363⟩,⟨(R Z2211 u44 44),Z5791,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u106 Z3001 106),Z6498,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z694,Z4142,Z7727,Z694⟩,⟨Z1491,(R Z5245 u84 84),Z1491,Z1491⟩,⟨(R u106 Z2375 106),Z5995,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3163 127),Z6628,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3392,Z7057,(R Z163 u36 36)⟩,⟨Z962,(R Z4696 u48 48),Z962,Z962⟩,⟨Z1799,(R Z5462 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2632 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3620,(R Z7237 u82 82),(R Z378 u24 24)⟩,⟨Z1271,(R Z4969 u36 36),Z1271,Z1271⟩,⟨(R Z2027 u104 104),(R Z5683 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),Z6340,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z565,Z3847,Z7584,Z565⟩,⟨Z1392,(R (R Z5144 u48 48) u96 96),Z1392,Z1392⟩,⟨(R u108 Z2274 108),(R Z5833 u48 48),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3035 63),Z6532,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4238 u48 48) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1508,(R (R Z5274 u36 36) u84 84),Z1508,Z1508⟩,⟨(R u106 Z2392 106),Z6020,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u118 Z3212 118),Z6662,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3247 63),(R Z6748 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z750 79),(R Z4406 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5323 u48 48) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2517 49),Z6130,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R Z218 u6 6),Z3464,Z7117,(R Z218 u6 6)⟩,⟨Z1037,(R Z4828 u36 36),Z1037,Z1037⟩,⟨(R Z1867 u104 104),(R (R Z5547 u36 36) u48 48),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2695 u84 84),Z6252,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3690,(R (R Z7277 u82 82) u104 104),(R u65 Z447 65)⟩,⟨Z1300,Z5023,Z1300,Z1300⟩,⟨(R u106 Z2112 106),(R (R Z5748 u48 48) u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2926 49),Z6446,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z605,Z3881,(R Z7645 u104 104),Z605⟩,⟨Z1412,(R (R Z5194 u84 84) u86 86),Z1412,Z1412⟩,⟨Z2314,Z5911,Z2314,Z2314⟩,⟨(R Z3096 u44 44),Z6566,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3263 127),Z6818,(R u65 Z63 65)⟩,⟨(R u79 Z788 79),(R Z4534 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5359 u48 48) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6158,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u70 Z291 70),Z3530,Z7162,(R u70 Z291 70)⟩,⟨(R (R (R Z1102 u6 6) u24 24) u54 54),(R Z4898 u48 48),(R (R (R Z1102 u6 6) u24 24) u54 54),(R (R (R Z1102 u6 6) u24 24) u54 54)⟩,⟨Z1920,(R Z5602 u96 96),Z1920,Z1920⟩,⟨(R u113 Z2745 113),Z6280,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3737,Z7343,(R u106 Z489 106)⟩,⟨Z1326,(R Z5059 u84 84),Z1326,Z1326⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5778 u36 36),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2978,Z6478,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z648 79),(R Z4080 u96 96),Z7693,(R u79 Z648 79)⟩,⟨Z1452,(R Z5223 u84 84),Z1452,Z1452⟩,⟨Z2347,Z5970,Z2347,Z2347⟩,⟨Z3119,Z6600,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,(R Z6866 u104 104),(R u65 Z118 65)⟩,⟨Z889,(R Z4584 u36 36),Z889,Z889⟩,⟨(R u106 Z1755 106),(R Z5388 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2594,(R Z6192 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u79 Z331 79),Z3589,(R Z7217 u82 82),(R u79 Z331 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4936 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z1977,(R (R Z5653 u36 36) u96 96),Z1977,Z1977⟩,⟨(R u63 Z2811 63),Z6315,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z519 15),Z3799,Z7431,(R u15 Z519 15)⟩,⟨Z1370,(R Z5104 u96 96),Z1370,Z1370⟩,⟨(R u108 Z2218 108),Z5805,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u106 Z3005 106),(R Z6507 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u70 Z702 70),Z4170,Z7744,(R u70 Z702 70)⟩,⟨Z1495,(R Z5257 u84 84),Z1495,Z1495⟩,⟨(R u106 Z2379 106),Z6000,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3175,(R Z6638 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z172,Z3412,Z7071,Z172⟩,⟨(R Z966 u84 84),(R Z4716 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1811,(R Z5477 u48 48),Z1811,Z1811⟩,⟨(R u113 Z2636 113),(R Z6218 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3637,(R (R Z7241 u82 82) u104 104),(R u88 Z385 88)⟩,⟨Z1283,Z4977,Z1283,Z1283⟩,⟨Z2034,(R (R Z5708 u36 36) u96 96),Z2034,Z2034⟩,⟨Z2865,Z6404,Z2865,Z2865⟩⟩,⟨⟨Z577,Z3858,Z7596,Z577⟩,⟨Z1396,(R Z5149 u36 36),Z1396,Z1396⟩,⟨(R u108 Z2278 108),Z5856,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3050 127),Z6538,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4260 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1512,(R (R Z5281 u48 48) u84 84),Z1512,Z1512⟩,⟨Z2401,(R Z6102 u82 82),Z2401,Z2401⟩,⟨(R u118 Z3218 118),Z6671,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41286 ok41286)
