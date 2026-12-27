import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s32223 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 107763548586026) (lf 57349)) (node (lf 2214797329) (lf 819754091852234768) (lf 2214797329) (lf 2214797329)) (node (lf 1679437) (lf 9298077847537477845046) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 9127264264) (lf 16443662547) (lf 16443662547))) (node (node (lf 13490004103) (lf 107214597963792) (lf 8707908141265799938108) (lf 13490004103)) (node (lf 92487031319406406334308386) (lf 927825091356901400) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16376283284) (lf 9298276018015710412876) (lf 16376283284) (lf 16376283284)) (node (lf 8389615707) (lf 882782497342423052) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 100066497314862) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 7600869292068403839004) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 9932890132) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 1044916484390191124) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959644171) (lf 1008918477656555596) (lf 3959644171) (lf 3959644171)) (node (lf 11953832472922519257092) (lf 1116994970222805038) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712016103) (lf 14966898758) (lf 16712016103) (lf 16712016103)) (node (lf 3326251) (lf 1098986069003108388) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3342691) (lf 11945836594) (lf 1597575)) (node (lf 3557072901) (lf 1135007169977434128) (lf 3557072901) (lf 3557072901)) (node (lf 13758980237) (lf 8265069188806141919290) (lf 13758980237) (lf 13758980237)) (node (lf 13724936103172250566708) (lf 129751499767816) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13624500363) (lf 136347495194640) (lf 1062957271447470148) (lf 13624500363)) (node (lf 33538930286643) (lf 9297978751853001097240) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951382) (lf 1135024762163953750) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084829) (lf 107761535320076) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537345173) (lf 136350381572142) (lf 10537345173) (lf 10537345173)) (node (lf 138001394393259) (lf 8043681221830785957916) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 122609640030244) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 882796790993436708) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569869) (lf 1135026965952036954) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 1135024762163740718) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 1099000918718709842) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 127550328897572) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 9003056040948131495986) (lf 4630683653)) (node (lf 3959808043) (lf 1135019264605519888) (lf 3959808043) (lf 3959808043)) (node (lf 16040714439) (lf 918844282663174216) (lf 16040714439) (lf 16040714439)) (node (lf 9298276040563618513076) (lf 909804095509135372) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112160656171140) (lf 918823944382414872) (lf 14093615186) (lf 112160656171140)) (node (lf 33538661720085) (lf 9298077831044803428376) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555817037) (lf 882780300131205128) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224653501) (lf 1062926485121892364) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282175639) (lf 107214464221236) (lf 12282175639) (lf 12282175639)) (node (lf 8389107765) (lf 963856089681149980) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 14966669354) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 1044928579017981988) (lf 3277077) (lf 3277077))) (node (node (lf 846764701413228692) (lf 837753097467133968) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1477237857281671176) (lf 8043618184630142189620) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 139104127590605) (lf 76974940848136) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195205) (lf 801731999311478822) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 16375513144) (lf 11208351879)) (node (lf 7315365901) (lf 1135043453861691408) (lf 7315365901) (lf 7315365901)) (node (lf 12470404365078690807826) (lf 1135017065582559304) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440393833) (lf 7305676342096147333132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971784712) (lf 837759151358033948) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772796951) (lf 9298275989428408090648) (lf 31339772796951) (lf 31339772796951)) (node (lf 778327) (lf 1004413776973873164) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 1098959680723779604) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428896601853558792) (lf 981891933633462330) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516143) (lf 927840484519739438) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 882808887433527356) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 127550328602660) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614215221262) (lf 927827290380009488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233316286277107722) (lf 9298086853637220974644) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131407344877774) (lf 7231871349203642138632) (lf 131407344877774) (lf 131407344877774)) (node (lf 3293515) (lf 97867943788586) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548869) (lf 3277149) (lf 108863060230186) (lf 548869)) (node (lf 1319069) (lf 927840484519739408) (lf 1319069) (lf 1319069)) (node (lf 59929625469003) (lf 8265123229802647207990) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315731) (lf 8707709954294892953608) (lf 16846315731) (lf 16846315731))) (node (node (lf 900803497552822404) (lf 109964249595920) (lf 8707755023276515573828) (lf 900803497552822404)) (node (lf 100617462112403) (lf 1116976278525034520) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761367) (lf 981897975981359182) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 76971988418572) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004497941) (lf 109962102112302) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405189058262908980) (lf 9150395794262824747036) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 942147) (lf 1062972117538930708) (lf 942147) (lf 942147)) (node (lf 2105597) (lf 107762072190996) (lf 2105597) (lf 2105597))) (node (node (lf 12550643867) (lf 113260637323342) (lf 12550643867) (lf 12550643867)) (node (lf 13758963909) (lf 109958679560238) (lf 13758963909) (lf 13758963909)) (node (lf 15638241481) (lf 14966931530) (lf 15638241481) (lf 15638241481)) (node (lf 3359023) (lf 1098987168514752548) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3178861) (lf 1098976173398360114) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1116994970222805008) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906480325) (lf 981886980865081402) (lf 15906480325) (lf 15906480325)) (node (lf 16980549875) (lf 6272559594774731063308) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140957189) (lf 138549404860432) (lf 111063962566726) (lf 1140957189)) (node (lf 33538661834789) (lf 837753101091291160) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398278219) (lf 1117012562409291866) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 9002893890470824935436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537312389) (lf 138551552344110) (lf 10537312389) (lf 10537312389)) (node (lf 1126003273486450858) (lf 9298059818845317169180) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8929278100447367282850) (lf 6376095780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 11140382756) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 1117015865977405536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 1135026961187029038) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 15570108511) (lf 16846250155) (lf 16846250155)) (node (lf 3277113) (lf 1099005860212703268) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 1098981670956531768) (lf 13221568645)) (node (lf 128654337392778) (lf 1135020364117164048) (lf 128654337392778) (lf 128654337392778)) (node (lf 13893214409) (lf 8265069196502723313736) (lf 13893214409) (lf 13893214409)) (node (lf 7986667575) (lf 1044912086343516172) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 83570400190488) (lf 15838576732) (lf 3154255887)) (node (lf 93091568025198314593222676) (lf 9150512885654113337368) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133398229021) (lf 9127583752) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606975676) (lf 747678904554389524) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282159239) (lf 878304194132918326) (lf 12282159239) (lf 12282159239)) (node (lf 12685107381) (lf 9150566931048665137180) (lf 12685107381) (lf 12685107381)) (node (lf 15906676933) (lf 1004410480989077554) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 846774590507466788) (lf 3408153) (lf 3408153))) (node (node (lf 270363) (lf 963853888912556048) (lf 270363) (lf 270363)) (node (lf 15638012103) (lf 9297996781644673400884) (lf 15638012103) (lf 15638012103)) (node (lf 138554371817676) (lf 6272559592575707807752) (lf 138554371817676) (lf 138554371817676)) (node (lf 3342661) (lf 7305757421183091310630) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 7453367414664683094076) (lf 13356032135)) (node (lf 1351139265865924620) (lf 7379400274593406222360) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 16309215443) (lf 8265069198701746569292) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943288) (lf 8560054939110678544396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570207763) (lf 918823944650850332) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 900805692213280796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 76972190040076) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 93468420816916) (lf 2105567) (lf 2105567))) (node (node (lf 88520954912905) (lf 1116994973108994106) (lf 88520954912905) (lf 88520954912905)) (node (lf 17181409440) (lf 98963563118638) (lf 17181409440) (lf 17181409440)) (node (lf 16577781959) (lf 1004418178241675324) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 909830483788398628) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 1116978477548142608) (lf 1826977) (lf 1826977)) (node (lf 113813212455051) (lf 9298140896832749518900) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 6936741458422261956616) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359055) (lf 846770192461004842) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 127554758180906) (lf 1106053)) (node (lf 1843361) (lf 98963563118608) (lf 1843361) (lf 1843361)) (node (lf 51132458639373) (lf 1116992771199991862) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 113262784528400) (lf 8707773037675025088580) (lf 9597722763)) (node (lf 102816619585683) (lf 7600869289869380583448) (lf 102816619585683) (lf 102816619585683)) (node (lf 12617996332616565440534) (lf 9298167932724164952142) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315739) (lf 7231970430594467725324) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931262867980292) (lf 117660831105070) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94902964506261946789871642) (lf 819740901605031964) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990885) (lf 6375800868) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 9932865556) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 1135024766928781398) (lf 12550627467) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 1008918473160097838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742795) (lf 1062972121162809418) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 1062960569982205988) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3441009) (lf 107764085456946) (lf 872488965)) (node (lf 15503646887) (lf 981894675969933328) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 9150593969139103825978) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 8707529812508821061644) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5167620109) (lf 89620398587928) (lf 129755660517446) (lf 5167620109)) (node (lf 64324987412517) (lf 8265042148516679974936) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825607806998102042) (lf 1135030259722092640) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672121417788) (lf 909804096717406220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 900827139937992756) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 918820093407363100) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 129757338239012) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 801734195516096548) (lf 3375377) (lf 3375377))) (node (node (lf 103914386186389) (lf 136352529055856) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486430125394151096454) (lf 136347495825454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194667) (lf 16375513183) (lf 7584194667) (lf 7584194667)) (node (lf 3391803) (lf 6936741474914936373286) (lf 3391803) (lf 3391803)))) (node (node (node (lf 882786900221427845) (lf 3506553) (lf 1062957271447273528) (lf 882786900221427845)) (node (lf 2885984269) (lf 1008926169741606928) (lf 2885984269) (lf 2885984269)) (node (lf 13826097352) (lf 8265123239698251857992) (lf 13826097352) (lf 13826097352)) (node (lf 16712130743) (lf 6936723446222775697420) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 1134996726496591896) (lf 13892706443) (lf 13892706443)) (node (lf 134702859460757) (lf 981868289167409176) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057693) (lf 666609717040283660) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 846758097832935444) (lf 1056891) (lf 1056891))) (node (node (lf 1253401) (lf 981891933365026870) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 9298167905236374257692) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449944167) (lf 14966734898) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 1044932977064558628) (lf 3375389) (lf 3375389))) (node (node (lf 778273) (lf 1116976278524854288) (lf 778273) (lf 778273)) (node (lf 15638012041) (lf 9298059832039456702516) (lf 15638012041) (lf 15638012041)) (node (lf 7584211051) (lf 74770549080072) (lf 7584211051) (lf 7584211051)) (node (lf 3260743) (lf 8707745999584586399782) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271621) (lf 89620398407696) (lf 8707746011679214305340) (lf 13745036271621)) (node (lf 11142328850567594852390) (lf 702645112269930520) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309182611) (lf 8265123241897275113548) (lf 16309182611) (lf 16309182611)) (node (lf 141303956283625) (lf 6936777489418304241676) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 82814444134824463330082835) (lf 1008913529384468508) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 981870486713909276) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585320401457348640) (lf 122605478903828) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2023663) (lf 7231925398996240449556) (lf 2023663) (lf 2023663))) (node (node (lf 84122707067016) (lf 1008916278633300040) (lf 84122707067016) (lf 84122707067016)) (node (lf 614467) (lf 1008906378532012078) (lf 614467) (lf 614467)) (node (lf 62129454243913) (lf 1004411581708681284) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162407) (lf 1062952873400696868) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 102258474074128) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 1116991671688364084) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706664) (lf 8560054936911655288840) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162451) (lf 1062942977796014122) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1098971775352143914) (lf 1597573)) (node (lf 417827) (lf 963870381587218448) (lf 417827) (lf 417827)) (node (lf 12249124504285601153036) (lf 8265042167208377647162) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 112434676557187077582389300) (lf 111059801817096) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11476787339) (lf 123156241842192) (lf 127556503011396) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 810731503327019032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 9298140915524447191126) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 8560136003903971360780) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 123158389325870) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 837755300114546716) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 122608834625572) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 8707908119275567382548) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 119859854573658) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 1008919572671741998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 115455097012306) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 753700) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 11946131506) (lf 1409392645)) (node (lf 15637733513) (lf 1135017065582231568) (lf 15637733513) (lf 15637733513)) (node (lf 12322920488879339913230) (lf 9298276008120105762874) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549861) (lf 76969572335628) (lf 16980549861) (lf 16980549861))) (node (node (lf 918820095354028164) (lf 819744752580083736) (lf 129755928952906) (lf 918820095354028164)) (node (lf 64325524332597) (lf 8043699234030272217112) (lf 64325524332597) (lf 64325524332597)) (node (lf 999919527894007962) (lf 630578720997998600) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067245757) (lf 127552744914956) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838659603) (lf 1008905283517022260) (lf 5838659603) (lf 5838659603)) (node (lf 4094124061) (lf 8043708243428550230044) (lf 4094124061) (lf 4094124061)) (node (lf 7315693605) (lf 882798991828877354) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 891806189405683748) (lf 3490065) (lf 3490065))) (node (node (lf 103914654638221) (lf 702645106632753168) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259987013) (lf 819754095744565300) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194637) (lf 630578717038575624) (lf 7584194637) (lf 7584194637)) (node (lf 3178813) (lf 7231925408891845099558) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 14093533240) (lf 9597689991)) (node (lf 7315218445) (lf 1117015860944044048) (lf 7315218445) (lf 7315218445)) (node (lf 1728595) (lf 1008916275210747976) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 6567806579146423091212) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 810737553593761820) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098981675319574676) (lf 9150593950447406153752) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12839492372788972978204) (lf 1004396184787566604) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1007727) (lf 9932406804) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 1135014320695902262) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091037) (lf 819754091852234798) (lf 16980091037) (lf 16980091037)) (node (lf 7449927719) (lf 778296) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 107756703383588) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 819740897712504848) (lf 188431) (lf 188431)) (node (lf 58829174317131) (lf 9298077846437966217268) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960527) (lf 9127100424) (lf 7449960527) (lf 7449960527)) (node (lf 3162443) (lf 127554489745446) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143286557491204) (lf 10939121680) (lf 127555966140476) (lf 9740205143286557491204)) (node (lf 32439284441139) (lf 819738698689396760) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 9150593979034708475980) (lf 16443400341) (lf 16443400341)) (node (lf 136905708437736) (lf 801717705660317708) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14161191059) (lf 1134996726765027356) (lf 14161191059) (lf 14161191059)) (node (lf 135252212596886) (lf 1134992876326207516) (lf 135252212596886) (lf 135252212596886)) (node (lf 140752589668512) (lf 1004406080929234964) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 8707664924895688933396) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 1135017070347386952) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 918836583665713198) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 107758515617860) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326247) (lf 13153894436) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 123151745138704) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 8265042165009354391606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7718199347) (lf 97865662087176) (lf 7718199347) (lf 7718199347)) (node (lf 3342675) (lf 846770194608521258) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 8560172049193664806954) (lf 90117)) (node (lf 6509830169) (lf 837768490630152208) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688581) (lf 8265069186607118663734) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662515) (lf 74772965163016) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268778629) (lf 102265520603152) (lf 9003074060844199149628) (lf 10268778629)) (node (lf 92487031301390908245950482) (lf 981868287690653720) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154513055892) (lf 8043744299713359953998) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615675) (lf 891789696731381772) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 107214597963822) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 8043591149838238384156) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 14966489108) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 1098959680723943444) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107389979) (lf 112161125695564) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 1135009369000722478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 108858027245638) (lf 15638257865) (lf 15638257865)) (node (lf 3375405) (lf 13288128548) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3178857) (lf 97862709346354) (lf 1204363)) (node (lf 6778429477) (lf 963872580610506768) (lf 6778429477) (lf 6778429477)) (node (lf 130305886871749) (lf 8265105217603160948794) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028083) (lf 1062924286098636808) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7453250302387237781643) (lf 136350381572112) (lf 8707908145663846449220) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 7527109335172172431384) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553853078) (lf 1008926170815397978) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558125) (lf 882782498953134092) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268876933) (lf 136347495456814) (lf 10268876933) (lf 10268876933)) (node (lf 102816351084699) (lf 8265042150715703230492) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 516132) (lf 1925283) (lf 1925283)) (node (lf 3416479) (lf 891803990382395428) (lf 3416479) (lf 3416479))) (node (node (lf 85835946946058649289785356) (lf 123156241973344) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 113812943986823) (lf 1008926169741606958) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943819) (lf 753727) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 129749620588580) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3309941) (lf 9003074055346641010738) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 963883575726948368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165199) (lf 9298077857433082495048) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 945832893064970252) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 918841536568459288) (lf 127557442535506) (lf 1171471)) (node (lf 64325524299813) (lf 8043708241229526974488) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057755) (lf 891787499385962504) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527037) (lf 1098955282677727244) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429659287) (lf 1135006073083625524) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810909) (lf 9298122869240100470812) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443580645) (lf 1044928579018416170) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 1062942977795899428) (lf 3293461) (lf 3293461))) (node (node (lf 846764701413228684) (lf 900803493189845008) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490512069) (lf 8264979113515059462196) (lf 13490512069) (lf 13490512069)) (node (lf 1135037413930598604) (lf 630578720796672008) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3227973) (lf 882796790993584166) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 129749620588600) (lf 13355835527)) (node (lf 1351112876378849292) (lf 702645107840745496) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 12470512451469747699730) (lf 9298276015816687157320) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440295481) (lf 7453250294686092181516) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224996691971768328) (lf 878304192388087836) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772698647) (lf 810733698323693596) (lf 31339772698647) (lf 31339772698647)) (node (lf 778319) (lf 1004418175020449804) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 6567806583544469602324) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345598984) (lf 1008908582051905594) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548449) (lf 963869282075574318) (lf 1548449) (lf 1548449)) (node (lf 15638257831) (lf 1004411581171810364) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 129749620293668) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 981870486713761808) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 963869283820683316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 91268592222216) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342667) (lf 801734198334734378) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 8560181056392919564330) (lf 155655)) (node (lf 15100813469) (lf 963869282075574288) (lf 15100813469) (lf 15100813469)) (node (lf 51132458688525) (lf 9298140897932261146678) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315699) (lf 7305793433487435923464) (lf 16846315699) (lf 16846315699))) (node (node (lf 1138699) (lf 112161125400592) (lf 111063828348996) (lf 1138699)) (node (lf 133602945179827) (lf 1134990677302951960) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426781003847) (lf 9298140911126400680014) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 1044912086343680012) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182728842672787832836) (lf 109964249595950) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405189058262892568) (lf 9297969746852769595420) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 106994141370981130044981282) (lf 1099000914557960212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 8707745989688981749780) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698127515) (lf 981902379597906006) (lf 14698127515) (lf 14698127515)) (node (lf 13490495621) (lf 1117002666804314158) (lf 13490495621) (lf 13490495621)) (node (lf 16712016073) (lf 111057050501194) (lf 16712016073) (lf 16712016073)) (node (lf 3408175) (lf 13556596772) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3285391) (lf 103366038880306) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1135009369000722448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931085) (lf 9150566947541339553850) (lf 13758931085) (lf 13758931085)) (node (lf 139104664576181) (lf 6567707499954620760076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946296333) (lf 138551552344080) (lf 115462009143366) (lf 1946296333)) (node (lf 33538661834773) (lf 9150422813661565763608) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398212635) (lf 1135026961187209306) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419804) (lf 108861046964236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12147990677) (lf 819754099167117364) (lf 12147990677) (lf 12147990677)) (node (lf 1126003273486450842) (lf 7600977378459460927516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876069) (lf 14966030372) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 91265639432228) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 1135030262339436640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393151111) (lf 123152819290158) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 15571083368) (lf 15772246187) (lf 15772246187)) (node (lf 3309881) (lf 1099008059235991588) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 909834881834975288) (lf 10000375941)) (node (lf 1053944578863022218) (lf 1008923970718318608) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190349) (lf 8043744296414825070664) (lf 15101190349) (lf 15101190349)) (node (lf 16712130803) (lf 1062926485121433612) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 89620399128600) (lf 16375513180) (lf 5301739535)) (node (lf 103915996995733) (lf 9298086838244058185752) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725718605853) (lf 14966390792) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910140) (lf 765693303332306964) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14429642887) (lf 900819991971561526) (lf 14429642887) (lf 14429642887)) (node (lf 12685107357) (lf 9298140883638609985564) (lf 12685107357) (lf 12685107357)) (node (lf 16443547845) (lf 1004411580500721714) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 882803388063301668) (lf 3424537) (lf 3424537))) (node (node (lf 270359) (lf 981868287690473488) (lf 270359) (lf 270359)) (node (lf 13490512009) (lf 8043681235024925491252) (lf 13490512009) (lf 13490512009)) (node (lf 1135037413930598604) (lf 8707529810309797806088) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162439) (lf 103365233573926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 107764756545596) (lf 7305658333200028598407)) (node (lf 1351139265865875468) (lf 7600761203478323494936) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 14430134419) (lf 8043744298613848326220) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259515448) (lf 8707628891700623392780) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570224147) (lf 981874339434151964) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 918820090991198236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 1062926485121916940) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 765693306687799316) (lf 2056439) (lf 2056439))) (node (node (lf 720660063086346376) (lf 1135009371618508858) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1597507) (lf 1116991671687872558) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 12617244732) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 12616957988) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 1134992876326060048) (lf 1269911) (lf 1269911)) (node (lf 129207314784459) (lf 1008905280094470196) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657386792662171752) (lf 7231889363602151653384) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3457359) (lf 882798990016839722) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 129753781469226) (lf 1138821)) (node (lf 303139) (lf 1116991671687872528) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 1135007169977909302) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867123) (lf 9002893888271801679880) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403029131) (lf 117660831105040) (lf 115461874925636) (lf 10403029131)) (node (lf 133603213598867) (lf 7896017195049270280216) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248672278) (lf 9298276019115222040654) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 7453331359479384997900) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931263069331460) (lf 119857706909742) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 94905178124558541550665770) (lf 7379535384781250838556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876163) (lf 122608163455012) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 129752305074196) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 1008926174237950042) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 112157702848558) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 14093533247) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 14093533220) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 8707746006181656166450) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1008916274136809488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197556295) (lf 9298167921729048674362) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114405) (lf 747674506507878412) (lf 16712114405) (lf 16712114405))) (node (node (lf 112710479093899) (lf 83567380381720) (lf 8707908146763358076998) (lf 112710479093899)) (node (lf 64324987412501) (lf 900803495874592792) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 9298276029010826690656) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 8560199054298754662412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910035) (lf 918833290969448500) (lf 1677910035) (lf 1677910035)) (node (lf 4094124085) (lf 9150503880653881835548) (lf 4094124085) (lf 4094124085)) (node (lf 7047258149) (lf 134155384815652) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 93462246801444) (lf 3408145) (lf 3408145))) (node (node (lf 103914386186381) (lf 138549404860528) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486466154191170060422) (lf 138546787516462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 16376389748) (lf 7584194661) (lf 7584194661)) (node (lf 3473723) (lf 7231889380094826070054) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 13288128568) (lf 2617319431)) (node (lf 7315218469) (lf 1117012562409111568) (lf 7315218469) (lf 7315218469)) (node (lf 15034073292) (lf 981894677446475848) (lf 15034073292) (lf 15034073292)) (node (lf 16577880279) (lf 7305658327697637818380) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 1135014318682636312) (lf 13892706439) (lf 13892706439)) (node (lf 103366241173652) (lf 9150566928849641881624) (lf 103366241173652) (lf 103366241173652)) (node (lf 68725718491165) (lf 76972189581324) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 882786895388770324) (lf 1056879) (lf 1056879))) (node (node (lf 31337759301653) (lf 1008913531129298998) (lf 31337759301653) (lf 31337759301653)) (node (lf 139100906021021) (lf 1116978477548830748) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986815079) (lf 1099000916571226162) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 1062947375842476068) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 1134990677302771728) (lf 221207) (lf 221207)) (node (lf 1044945627757707400) (lf 8043699249423435006004) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211047) (lf 846751500763168776) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 108862791794726) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133315338245) (lf 107212584452112) (lf 9002893916859104002108) (lf 40133315338245)) (node (lf 11142328850567594852366) (lf 9150287705672744402968) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 9150566957436944203852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284712) (lf 7231925394598193938444) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10134659219) (lf 89620667564060) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1008892084880785436) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 765693306889125908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 7305712375291212873748) (lf 2023647) (lf 2023647))) (node (node (lf 87971199107208) (lf 1008916280780783688) (lf 87971199107208) (lf 87971199107208)) (node (lf 680003) (lf 100063074762798) (lf 680003) (lf 680003)) (node (lf 62129454227529) (lf 909834883244310596) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211559) (lf 1098981670956531748) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 109955994992656) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 1135006070466281524) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 8707628889501600137224) (lf 1990771) (lf 1990771)) (node (lf 3195219) (lf 1098971775351849002) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 8707908131370195288106) (lf 1138823)) (node (lf 1368227) (lf 1008906378532012048) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601103884) (lf 900822187572265018) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724936103172250681396) (lf 115457848393736) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13624270987) (lf 123158389325840) (lf 129755526299716) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 9297969744653746339864) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 1008923971792142422) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 8707709956493916209164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147925139) (lf 10939662382) (lf 12147925139) (lf 12147925139)) (node (lf 103916399648923) (lf 7527172387765978988572) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 111057050353700) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 765703198936973348) (lf 3293443) (lf 3293443))) (node (node (lf 33537050976269) (lf 1117012562409111587) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 1117005965339246638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 1044950569250971730) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 15570108452) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 127555295051826) (lf 2483134469)) (node (lf 1908873) (lf 963882476215304208) (lf 1908873) (lf 1908873)) (node (lf 13893198023) (lf 7896125307828606435400) (lf 13893198023) (lf 13893198023)) (node (lf 139104664461493) (lf 846753699786424332) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112159649513604) (lf 837759151089598488) (lf 134153975529546) (lf 112159649513604)) (node (lf 31339638464533) (lf 8265060162915189489688) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967331868826) (lf 666607518017028104) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067180221) (lf 129751768203276) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838921751) (lf 98963563118627) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 8265069172313467502620) (lf 8389107771) (lf 8389107771)) (node (lf 7852564549) (lf 1004411579963850794) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 909820588183601188) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 83565970915344) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 7379535397975390371892) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501005) (lf 6272523563778688778248) (lf 8389501005) (lf 8389501005)) (node (lf 3350935) (lf 7453286337776762372134) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 753720) (lf 10134560903)) (node (lf 4093943821) (lf 1135030259721961488) (lf 4093943821) (lf 4093943821)) (node (lf 63228026216531) (lf 9150593976835685220424) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 765688906225369100) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035172900632860393480) (lf 878300893853155356) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134153036538004) (lf 9298167903037351002136) (lf 134153036538004) (lf 134153036538004)) (node (lf 1826911) (lf 882782499154460684) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 81370034765844) (lf 1007711) (lf 1007711))) (node (node (lf 31338296188937) (lf 900822190994817082) (lf 31338296188937) (lf 31338296188937)) (node (lf 1135011022429913244) (lf 837768490630152238) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6912794663) (lf 1826872) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 111055640920100) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 837755296490422288) (lf 778263) (lf 778263)) (node (lf 99740291233317385855918146) (lf 8043708256622689763380) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 1044909887320260616) (lf 7449731119) (lf 7449731119)) (node (lf 3195211) (lf 129753513033766) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205143287027277828) (lf 98966985670672) (lf 129754989428796) (lf 9740205143287027277828)) (node (lf 63225610018867) (lf 837753097467314200) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443285653) (lf 9298167931624653324364) (lf 16443285653) (lf 16443285653)) (node (lf 140754200477928) (lf 8707664920497642422284) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12013723795) (lf 1135014318951071772) (lf 12013723795) (lf 12013723795)) (node (lf 135252212498582) (lf 6862999529118679597084) (lf 135252212498582) (lf 135252212498582)) (node (lf 843877) (lf 882786897200971796) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 9002812830075578630164) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 927853686511222860) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 981886979388424238) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044872) (lf 1062957271447494724) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162411) (lf 107758314094628) (lf 3162411) (lf 3162411))) (node (node (lf 2214830105) (lf 7516569616) (lf 2214830105) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 900819988549009462) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 111830139851395719213236274) (lf 8707664918298619166728) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3359063) (lf 8560136020396645777450) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 8707746001783609655338) (lf 155653)) (node (lf 6509830161) (lf 900818886352863248) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710789) (lf 8265105215404137693238) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 1062924286098341896) (lf 16577880275) (lf 16577880275))) (node (node (lf 13490004101) (lf 107214866432016) (lf 108864805060676) (lf 13490004101)) (node (lf 92487031319405306755432466) (lf 1008889885857529880) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134154513055892) (lf 8265105228598277226574) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255332411) (lf 909804095509299212) (lf 8255332411) (lf 8255332411))) (node (node (lf 7748434236364146507923) (lf 102265520603182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 8264952078723155656732) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 81370236551188) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 103364025614356) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 1117004868713644108) (lf 10537361555) (lf 10537361555)) (node (lf 11953940559313576148996) (lf 981894675969933358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899593) (lf 945866978798223434) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391789) (lf 1044943972181000228) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3211625) (lf 1044932977064607794) (lf 1335435)) (node (lf 10773348927598900822020) (lf 1008908577555300368) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713566560397) (lf 963872582355566650) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114419) (lf 8707908112678497615880) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155085) (lf 136347495456784) (lf 9003056050843736145988) (lf 1155085)) (node (lf 31339638579221) (lf 8043618169236979400728) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 9150593986731289870426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558109) (lf 8560172032700990390284) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12147957909) (lf 136352529055790) (lf 12147957909) (lf 12147957909)) (node (lf 138001260109995) (lf 900805694897848348) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 778276) (lf 1990851) (lf 1990851)) (node (lf 3449251) (lf 909818389160312868) (lf 3449251) (lf 3449251))) (node (node (lf 85837127537679366701088780) (lf 123158389456992) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 119854284357678) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 778332) (lf 16040943787) (lf 16040943787)) (node (lf 3178809) (lf 134148203970596) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9463472261) (lf 3342709) (lf 12616958008) (lf 9463472261)) (node (lf 102266058326154) (lf 1008919572671741968) (lf 102266058326154) (lf 102266058326154)) (node (lf 16040714383) (lf 7896134315027861192776) (lf 16040714383) (lf 16040714383)) (node (lf 8121147479) (lf 9395535884) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 927848735823216664) (lf 134154512400466) (lf 1140973579)) (node (lf 64325524299797) (lf 8265069170114444247064) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555816989) (lf 909801897895477256) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975724) (lf 8707908114877520871436) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282159251) (lf 1135014320561684532) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 8265123215508996046876) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 1062972119015325738) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 1098971775351734308) (lf 3326229) (lf 3326229))) (node (node (lf 846763051944411276) (lf 918817891967762448) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128106595147973) (lf 837768494254080052) (lf 128106595147973) (lf 128106595147973)) (node (lf 138554371817700) (lf 8707493781512778776584) (lf 138554371817700) (lf 138554371817700)) (node (lf 3260741) (lf 11140530214) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 1062977062656868408) (lf 11208417415)) (node (lf 1351139265865924644) (lf 6641530511643681980440) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 12470512453668770955282) (lf 7896134317226884448332) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 93467883945996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 900809546141335580) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 819740897712652316) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 9396019212) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 765693304271880212) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345582600) (lf 1008913531397734458) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2105533) (lf 981883680853491758) (lf 2105533) (lf 2105533)) (node (lf 16040911047) (lf 909830485197799484) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 134148203675684) (lf 3522847) (lf 3522847))) (node (node (lf 1319063) (lf 1008892084880637968) (lf 1319063) (lf 1319063)) (node (lf 120410416455883) (lf 8265123228703135580212) (lf 120410416455883) (lf 120410416455883)) (node (lf 70926084186217) (lf 6567806576947399835656) (lf 70926084186217) (lf 70926084186217)) (node (lf 3391821) (lf 8707664936990316838954) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 8707755008982864412714) (lf 155659)) (node (lf 1319065) (lf 981883680853491728) (lf 1319065) (lf 1319065)) (node (lf 59928551710733) (lf 9150593966940080570422) (lf 59928551710733) (lf 59928551710733)) (node (lf 16309182643) (lf 107761266884616) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 112163272884240) (lf 909834883042984004) (lf 5033271307)) (node (lf 102816485367955) (lf 6862999526919656341528) (lf 102816485367955) (lf 102816485367955)) (node (lf 47834326425623) (lf 1008919573745631310) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 1062926485121597452) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931263069331474) (lf 113260637044782) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1531963) (lf 8043600157037493141532) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 93464864047140) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 111060607123476) (lf 2105593) (lf 2105593))) (node (node (lf 12550627475) (lf 1008923977362178134) (lf 12550627475) (lf 12550627475)) (node (lf 15369609413) (lf 1135017065582231598) (lf 15369609413) (lf 15369609413)) (node (lf 1117020816129425608) (lf 1044946171204460618) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440943) (lf 111056849027108) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 9002857882564526833714) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 918844280247222288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906480269) (lf 9298140900131284402234) (lf 15906480269) (lf 15906480269)) (node (lf 139104933028069) (lf 7231790286609372577804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42333143965709) (lf 878287699444989976) (lf 13288308806) (lf 42333143965709)) (node (lf 64325524299827) (lf 9297996766251510611992) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 9298276025712291807322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 8707754992490189996044) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12147925125) (lf 878301994975412276) (lf 12147925125) (lf 12147925125)) (node (lf 1126003273486385306) (lf 8043699236229295472668) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7315726437) (lf 127550328922148) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 1062940778772611108) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736230924) (lf 1135030264486920288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489772093634) (lf 1117015860944044078) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9224444023324234301610) (lf 15838576735) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326265) (lf 6567806593440074252326) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13153894456) (lf 13221601413)) (node (lf 1053944578863022218) (lf 117655261069328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190345) (lf 8265105225299742343240) (lf 15101190345) (lf 15101190345)) (node (lf 16712130791) (lf 1098955282677268492) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154239495) (lf 83570400452632) (lf 129757942218856) (lf 3154239495)) (node (lf 134702859460787) (lf 8265105198911463276568) (lf 134702859460787) (lf 134702859460787)) (node (lf 68725987057741) (lf 74773166784520) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548161054703804) (lf 801722100888141844) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14429905047) (lf 900827140072210486) (lf 14429905047) (lf 14429905047)) (node (lf 16980091067) (lf 1008892085954936860) (lf 16980091067) (lf 16980091067)) (node (lf 1099008067021611204) (lf 1004418177570586674) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3473689) (lf 11945787428) (lf 3473689) (lf 3473689))) (node (node (lf 270351) (lf 1008889885857349648) (lf 270351) (lf 270351)) (node (lf 15638012101) (lf 8265042163909842763828) (lf 15638012101) (lf 15638012101)) (node (lf 138554371768524) (lf 747672307484622856) (lf 138554371768524) (lf 138554371768524)) (node (lf 3211591) (lf 8707709970787567370278) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3506559) (lf 882808887232200764) (lf 1122313)) (node (lf 25841409253391) (lf 8043483061248158040088) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309248211) (lf 8265105227498765598796) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259417144) (lf 9002776796880513089548) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570256915) (lf 981891931620196380) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 927827290380156956) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 1062972117002059788) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 8707628896098669903892) (lf 2056431) (lf 2056431))) (node (node (lf 720660063086346376) (lf 963880284506996808) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 565315) (lf 1135006070465789998) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 14966816828) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 103360267517988) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 98959536537616) (lf 1269903) (lf 1269903)) (node (lf 120410282221707) (lf 9150593965840568942644) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723052) (lf 7305676339897124077576) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490127) (lf 11408965674) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 134151828045866) (lf 1204357)) (node (lf 319523) (lf 1135006070465789968) (lf 319523) (lf 319523)) (node (lf 59929625468941) (lf 9298276005921082507318) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727597867061) (lf 108860778528776) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476770955) (lf 119857706909712) (lf 8707809066472044118084) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 8043591147639215128600) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248573974) (lf 8265123247394833252438) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 103363488743436) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657363) (lf 119859854393390) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 7896044218846057807900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 107758515421220) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 134150351650836) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 1008926176385433690) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 1117004865827602478) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960491) (lf 14093639762) (lf 7449960491) (lf 7449960491)) (node (lf 3162419) (lf 1044950569250865188) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 108863597101106) (lf 2483101701)) (node (lf 1368201) (lf 109958679560208) (lf 1368201) (lf 1368201)) (node (lf 43435743043599) (lf 1116994970223247418) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641205941) (lf 765688905285795852) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 112710479093893) (lf 107212584632344) (lf 13556744266) (lf 112710479093893)) (node (lf 33538930286629) (lf 9298059816646293913624) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410684874907) (lf 1135043453861691504) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 8707773006888699510796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691192343) (lf 963877534721294388) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 9298077833243826683932) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 11140849702) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 846770192460890148) (lf 3440913) (lf 3440913))) (node (node (lf 88521223348365) (lf 138551552344176) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 1135043453861691438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930637) (lf 129749620613212) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506491) (lf 93469628776486) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 13556596792) (lf 4764803079)) (node (lf 4093992973) (lf 1135026961187029008) (lf 4093992973) (lf 4093992973)) (node (lf 15034073288) (lf 9150566955237920948296) (lf 15034073288) (lf 15034073288)) (node (lf 16577880247) (lf 91268860657676) (lf 16577880247) (lf 16577880247))) (node (node (lf 113259295359110) (lf 89620667023388) (lf 113259295359110) (lf 113259295359110)) (node (lf 134153036538034) (lf 9298140881439586730008) (lf 134153036538034) (lf 134153036538034)) (node (lf 12839492374438441861196) (lf 122604942032908) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1056863) (lf 891794094777729044) (lf 1056863) (lf 1056863))) (node (node (lf 31337759301641) (lf 100066497790006) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 1134992876326748188) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 122608700391480) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 1098976173398310948) (lf 3440925) (lf 3440925))) (node (node (lf 221199) (lf 85764994203664) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 8265060178308352278580) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 882780298319003656) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 115459861659686) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133852274697) (lf 89620666875920) (lf 909830484996472892) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 9297861658262689251352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400389) (lf 9298140910026889052236) (lf 16443400389) (lf 16443400389)) (node (lf 1153058410315284712) (lf 7453286323483111211020) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10403094675) (lf 107212853608476) (lf 10403094675) (lf 10403094675)) (node (lf 100617260679318) (lf 85769423536156) (lf 100617260679318) (lf 100617260679318)) (node (lf 12987084341976450695200) (lf 1004396185324437524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 97866467393556) (lf 1958111) (lf 1958111))) (node (node (lf 87971199090824) (lf 109962102440008) (lf 87971199090824) (lf 87971199090824)) (node (lf 1614019) (lf 1116992771199516718) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 13154115652) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 891820483057057828) (lf 3260711) (lf 3260711))) (node (node (lf 1826959) (lf 112155286683664) (lf 1826959) (lf 1826959)) (node (lf 129206509461643) (lf 9298276004821570879540) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679251) (lf 801715504221143048) (lf 7852679251) (lf 7852679251)) (node (lf 3227987) (lf 7231970447087142141994) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 9003074050948594499626) (lf 1204359)) (node (lf 1400995) (lf 100063074762768) (lf 1400995) (lf 1400995)) (node (lf 13758980293) (lf 9150485882748046737466) (lf 13758980293) (lf 13758980293)) (node (lf 13724918087124272316468) (lf 9127559176) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11476885643) (lf 10939662352) (lf 134153572876356) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 8264961083723387158552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 9298167937122211463254) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 9002857861673805905932) (lf 2072701) (lf 2072701))) (node (node (lf 86321931657349) (lf 13087146030) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001394393267) (lf 7600959364060951412764) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 122609103093796) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 801731996492808228) (lf 3318163) (lf 3318163))) (node (node (lf 51129237020685) (lf 1117012565295038554) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 1135020364117164078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 1062964968028889170) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 15838576676) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 129754318340146) (lf 4630618117)) (node (lf 15570616456) (lf 1008918473160097808) (lf 15570616456) (lf 15570616456)) (node (lf 16040714443) (lf 8043699260418551283784) (lf 16040714443) (lf 16040714443)) (node (lf 16980549813) (lf 882782497342259212) (lf 16980549813) (lf 16980549813))) (node (node (lf 112160656171146) (lf 878304192119652376) (lf 1044946171204436042) (lf 112160656171146)) (node (lf 64325255864357) (lf 918817894384107544) (lf 64325255864357) (lf 64325255864357)) (node (lf 1126021967331803290) (lf 74773166325768) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224719085) (lf 134149814779916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893331) (lf 98966986162228) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 8043744272225569259548) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 909820589593149482) (lf 7852564517) (lf 7852564517)) (node (lf 3522835) (lf 11408850980) (lf 3522835) (lf 3522835))) (node (node (lf 6936696433977169445004) (lf 810731499300257808) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259986953) (lf 7527109350565335220276) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630630988) (lf 630578718380752904) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3547567) (lf 7748434242956652068902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 15570108472) (lf 11208302727)) (node (lf 7315365925) (lf 136347495825424) (lf 7315365925) (lf 7315365925)) (node (lf 63228026183699) (lf 9298167929425630068808) (lf 63228026183699) (lf 63228026183699)) (node (lf 9150697582724241866934) (lf 6936741460621285212172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224988445433233416) (lf 819744752848519196) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 1116976278525575192) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 1004411577950584844) (lf 794719) (lf 794719)) (node (lf 974959) (lf 1044916484390027284) (lf 974959) (lf 974959))) (node (node (lf 10330320810210796666888) (lf 900827140340645946) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516155) (lf 900818886352863278) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 127550328922168) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 458788) (lf 3359007) (lf 3359007))) (node (node (lf 516111) (lf 900805692213133328) (lf 516111) (lf 516111)) (node (lf 99739700883462732043010058) (lf 8265069185507607035956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 1062924286098178056) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 801734195918815274) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10268778631) (lf 107214463729680) (lf 134153036005436) (lf 10268778631)) (node (lf 63225878454323) (lf 900803493190025240) (lf 63225878454323) (lf 63225878454323)) (node (lf 16376283332) (lf 1117004865827897420) (lf 16376283332) (lf 16376283332)) (node (lf 140754200461544) (lf 9002812825677532119052) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14161207443) (lf 98966985670702) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 7379508363183486566428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876645) (lf 909808494965243924) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 846758097833099284) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644179) (lf 963882483530252364) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 1008908577555300398) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028488) (lf 1099000917779185732) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195179) (lf 1044942872669356068) (lf 3195179) (lf 3195179))) (node (node (lf 2214830097) (lf 136347495284752) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 9298059833138968330294) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577896691) (lf 846751500763332616) (lf 16577896691) (lf 16577896691)) (node (lf 3424599) (lf 8707709972986590625834) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3244381) (lf 9002893906963499352106) (lf 286725)) (node (lf 10805813401) (lf 918833285130780688) (lf 10805813401) (lf 10805813401)) (node (lf 42336231399437) (lf 963870383332311094) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 103363220307976) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490135177) (lf 109962102112272) (lf 891820484533469252) (lf 13490135177)) (node (lf 102816619602099) (lf 83570400280600) (lf 102816619602099) (lf 102816619602099)) (node (lf 16376168596) (lf 8265123242996786741326) (lf 16376168596) (lf 16376168596)) (node (lf 8255135803) (lf 9395699724) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 107214866432046) (lf 1220629) (lf 1220629)) (node (lf 1405154423445291032) (lf 810733702350274588) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 876579) (lf 1062930883168428052) (lf 876579) (lf 876579)) (node (lf 17249050849) (lf 9002857866071852417044) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361547) (lf 1008919577168183374) (lf 10537361547) (lf 10537361547)) (node (lf 11953940561512599404548) (lf 1008916274136809518) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016101) (lf 13556768842) (lf 16712016101) (lf 16712016101)) (node (lf 3457325) (lf 1062958370958917668) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3342697) (lf 1062947375842525234) (lf 1597579)) (node (lf 1368103) (lf 102262098051088) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 8265123232001670463546) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641320629) (lf 666609713080860684) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1140957195) (lf 136352529055760) (lf 9003074065242245660740) (lf 1140957195)) (node (lf 64325255864371) (lf 8264979098121896673304) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 9298167939321234718810) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 8707745985290935238668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99516339626117) (lf 138549404860462) (lf 99516339626117) (lf 99516339626117)) (node (lf 846779546229620890) (lf 9150485866255372320796) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990819) (lf 1826852) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 945847186716147748) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280084) (lf 1117015863829921888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118210990497927) (lf 1117012562409111598) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 1826908) (lf 16846250187) (lf 16846250187)) (node (lf 3211577) (lf 1062977062656868388) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 1062952873400696888) (lf 10000343173)) (node (lf 128655344099490) (lf 1117005965339246608) (lf 128655344099490) (lf 128655344099490)) (node (lf 8781650092016033906830) (lf 8043708267617806041160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 76971988254732) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973575) (lf 1008913529116033048) (lf 15570108508) (lf 1140973575)) (node (lf 64324987297813) (lf 927825093638864920) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605901) (lf 945830694914506760) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131196) (lf 9003074034455920082956) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429642899) (lf 837769597188259894) (lf 14429642899) (lf 14429642899)) (node (lf 11658900734477227950108) (lf 981870488190664732) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16443613413) (lf 122607492333618) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 97860293378084) (lf 3375385) (lf 3375385))) (node (node (lf 846764701413179532) (lf 927825091356721168) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 110514274869385) (lf 9150422829054728552500) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233612) (lf 666607514057605128) (lf 130307833233612) (lf 130307833233612)) (node (lf 3293509) (lf 1062940778772758566) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 1099008059235991608) (lf 13355901063)) (node (lf 1351139264657915916) (lf 6862891440528599253016) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 14698602707) (lf 8043708269816829296716) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515496) (lf 765688908641288204) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 837755296490569756) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 14966423564) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 7231889370199221420052) (lf 2105583) (lf 2105583))) (node (node (lf 84122774184073) (lf 102265521045562) (lf 84122774184073) (lf 84122774184073)) (node (lf 2105505) (lf 1008905279020367918) (lf 2105505) (lf 2105505)) (node (lf 16040911015) (lf 945859282216828988) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 882808885621522468) (lf 3178789) (lf 3178789))) (node (node (lf 1319055) (lf 85769423388688) (lf 1319055) (lf 1319055)) (node (lf 129206509478091) (lf 981883682330198068) (lf 129206509478091) (lf 129206509478091)) (node (lf 13577380161132323242088) (lf 765686707202113544) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3457357) (lf 9002812842170206535722) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 11409260586) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 1008905279020367888) (lf 15100813465) (lf 15100813465)) (node (lf 59929625468997) (lf 9298167919530025418806) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224480056519836713138) (lf 882780299929878536) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 113260637044752) (lf 8560199085085080240196) (lf 5033517067)) (node (lf 133603213615283) (lf 7527082313574408159256) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248672326) (lf 9150593980134220103758) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980598971) (lf 1098955282677432332) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836929063844724740) (lf 117658683621422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064487979) (lf 8264961085922410414108) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 122607492284452) (lf 1925349) (lf 1925349)) (node (lf 2105569) (lf 115458653700116) (lf 2105569) (lf 2105569))) (node (node (lf 14698111123) (lf 117660831318102) (lf 14698111123) (lf 14698111123)) (node (lf 13758931077) (lf 981896874993221678) (lf 13758931077) (lf 13758931077)) (node (lf 1925227) (lf 1062960569982378058) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 1044946171204288548) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3408241) (lf 7453367409167124955186) (lf 1089541)) (node (lf 12282290311) (lf 963880277192015888) (lf 12282290311) (lf 12282290311)) (node (lf 1062962225558880396) (lf 1008908578629353530) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980582645) (lf 81373255860236) (lf 16980582645) (lf 16980582645))) (node (node (lf 5167521805) (lf 83565971005464) (lf 127556637229126) (lf 5167521805)) (node (lf 29140480991253) (lf 7527172385566955733016) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 1117015860944175200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 111060070252556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6641530511650192507012) (lf 837768497676632116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126002723126591642) (lf 8265060165114212745244) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852597349) (lf 127558314950692) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 1098969576328445988) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 136350381572208) (lf 86322065875085) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 1135030259721961518) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 15839518828) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 765703199876530214) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 107758314094648) (lf 13221666949)) (node (lf 4093992997) (lf 1135024762163740688) (lf 4093992997) (lf 4093992997)) (node (lf 15101173961) (lf 963880278936961096) (lf 15101173961) (lf 15101173961)) (node (lf 16712130775) (lf 6272640659568023879692) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 107212585173016) (lf 134156257230956) (lf 5301985295)) (node (lf 134702322573461) (lf 8265123213309972791320) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555702301) (lf 1044909887320743944) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609204256956) (lf 81367618846740) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 7896026202252887867526) (lf 963877534855512118) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399665309) (lf 9150593952646429409308) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 11946156082) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 97862709297188) (lf 3490073) (lf 3490073))) (node (node (lf 516129) (lf 83570400100368) (lf 516129) (lf 516129)) (node (lf 13490495625) (lf 900818889037381684) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 765686706262540296) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 107763280150566) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 8560172059089269456956) (lf 13745036271623)) (node (lf 61026049810471) (lf 8264843990133075312664) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698569875) (lf 9298122895628379537484) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554793) (lf 801717703244398604) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570453523) (lf 1008895937198424092) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 963856087935991836) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922204) (lf 81370236092436) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056415) (lf 801722101290909716) (lf 2056415) (lf 2056415))) (node (node (lf 87971199107220) (lf 981894683016511560) (lf 87971199107220) (lf 87971199107220)) (node (lf 581699) (lf 981884780365135918) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 103360469106748) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 1044938474622779428) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 100059182383120) (lf 1826971) (lf 1826971)) (node (lf 129206375243915) (lf 9298167918430513791028) (lf 129206375243915) (lf 129206375243915)) (node (lf 1657395039200723048) (lf 93467615510536) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539279) (lf 1044928579018096682) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1062942977796309034) (lf 1335429)) (node (lf 352291) (lf 900819985864507408) (lf 352291) (lf 352291)) (node (lf 12249124496039062568972) (lf 8043681238323460374586) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13724936103172250681444) (lf 8707754990291166740488) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624254603) (lf 119859854393360) (lf 13154091076) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 8264952076524132401176) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 981902374027870294) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 846753701934104588) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876947) (lf 123156241842222) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 8264979100320919928860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 122608700391460) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 1062930883168403476) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 119857707090010) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848834) (lf 981897974504865838) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255266859) (lf 14966997074) (lf 8255266859) (lf 8255266859)) (node (lf 3195187) (lf 1062964968028782628) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 111062620389426) (lf 4630585349)) (node (lf 1908903) (lf 1117002666804314128) (lf 1908903) (lf 1908903)) (node (lf 12322920488879339945998) (lf 1135009369001164858) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114357) (lf 801717702841630732) (lf 16712114357) (lf 16712114357))) (node (node (lf 85771370446980) (lf 878300893584719896) (lf 127556905664586) (lf 85771370446980)) (node (lf 33538930286613) (lf 7600977376260437671960) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126021967331868874) (lf 1826879) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139105067245805) (lf 9395994636) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838675991) (lf 981891933230809140) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 7896134290838605381660) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693637) (lf 14966636582) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 882798990016725028) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638229) (lf 1135043456478969976) (lf 103914654638229) (lf 103914654638229)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 5460866824533992112136) (lf 8389533805) (lf 8389533805)) (node (lf 3522875) (lf 8707628905994274553894) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 111056849027128) (lf 4765048839)) (node (lf 7315365931) (lf 123152819290128) (lf 7315365931) (lf 7315365931)) (node (lf 15034056904) (lf 9298140907827865796680) (lf 15034056904) (lf 15034056904)) (node (lf 16577781975) (lf 8707610877302113878028) (lf 16577781975) (lf 16577781975))) (node (node (lf 9346855575561) (lf 107212853067804) (lf 9346855575561) (lf 9346855575561)) (node (lf 134152566751380) (lf 1008889886931681304) (lf 134152566751380) (lf 134152566751380)) (node (lf 12839366271999406604316) (lf 765688908842614796) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1007735) (lf 909808493555646484) (lf 1007735) (lf 1007735))) (node (node (lf 31338296188949) (lf 1135007172595253302) (lf 31338296188949) (lf 31338296188949)) (node (lf 16980091061) (lf 9298275991627431346204) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 111057050353720) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 103358120001572) (lf 3473693) (lf 3473693))) (node (node (lf 778267) (lf 810733698323546128) (lf 778267) (lf 778267)) (node (lf 50033081294923) (lf 918833287546896436) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 891787497707962376) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 11140825126) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740205138888510980100) (lf 107212852920336) (lf 12617220156) (lf 9740205138888510980100)) (node (lf 1466419) (lf 810731499300438040) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 1008918474234003532) (lf 14161584277) (lf 14161584277)) (node (lf 140754200477940) (lf 97865930522636) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013707411) (lf 1116982328255512604) (lf 12013707411) (lf 12013707411)) (node (lf 135252212596902) (lf 1116978477548290076) (lf 135252212596902) (lf 135252212596902)) (node (lf 1585337444088922144) (lf 1004400583371014164) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153058960071049438) (lf 8560090972305744085012) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1269787) (lf 109964249923656) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 1135007169977434158) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040712) (lf 14966882372) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309863) (lf 909834881834975268) (lf 3309863) (lf 3309863))) (node (node (lf 999887088542466190) (lf 117653515911184) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8634058124478226456770) (lf 837769593765707830) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679219) (lf 7231925392399170682888) (lf 7852679219) (lf 7852679219)) (node (lf 3277139) (lf 103365502009386) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 846774590507515954) (lf 1335431)) (node (lf 1466531) (lf 1116992771199516688) (lf 1466531) (lf 1466531)) (node (lf 15906480331) (lf 9298059835337991585850) (lf 15906480331) (lf 15906480331)) (node (lf 13724936101522781798452) (lf 127552476479496) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624369291) (lf 13087146000) (lf 1044942872669552708) (lf 13624369291)) (node (lf 1482805) (lf 819738702581776408) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 1117010363386036310) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732084845) (lf 7453367388276404027404) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99516339658901) (lf 136347495284771) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916399583387) (lf 7896107269240841109532) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 115455096930340) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 846767993437601828) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569877) (lf 1135026963804553306) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 1008923970718318638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 1062972121699680338) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 16375513124) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3195253) (lf 134152364916786) (lf 2483200005)) (node (lf 1400875) (lf 1117004865827602448) (lf 1400875) (lf 1400875)) (node (lf 13893197967) (lf 8265060189303468556360) (lf 13893197967) (lf 13893197967)) (node (lf 16443547829) (lf 891789696731217932) (lf 16443547829) (lf 16443547829))) (node (node (lf 918820095354028164) (lf 900827138058944536) (lf 1062960569982353482) (lf 918820095354028164)) (node (lf 64325255864341) (lf 9150503878454858579992) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956382669815962) (lf 765686709819359240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 1044912086343974924) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893319) (lf 98963563241524) (lf 10268893319) (lf 10268893319)) (node (lf 4094074909) (lf 8265105201110486532124) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 11409285162) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 93464662720548) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 819738698689216528) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259970569) (lf 7600896326860307644468) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 7231754255613330292744) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178821) (lf 97867675353126) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 15838576696) (lf 13355786375)) (node (lf 7315169293) (lf 138546787516432) (lf 7315169293) (lf 7315169293)) (node (lf 12470512453668972421186) (lf 1117002666804641864) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 7231889365801174908940) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 878301993364799516) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 1134990677303492632) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 909804096918732812) (lf 778331) (lf 778331)) (node (lf 909407) (lf 1062930883167944724) (lf 909407) (lf 909407))) (node (node (lf 10330428900450345598996) (lf 918836589504331834) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516151) (lf 918833285130780718) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 134155384815672) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 6174474276) (lf 3408159) (lf 3408159))) (node (node (lf 778255) (lf 918820090991050768) (lf 778255) (lf 778255)) (node (lf 99740291179273090748661770) (lf 927840486801653812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 1098953083654012936) (lf 16040911055) (lf 16040911055)) (node (lf 3260747) (lf 6936777505910978658346) (lf 3260747) (lf 3260747)))) (node (node (node (lf 110511187370119) (lf 100066497314832) (lf 1062952873400959036) (lf 110511187370119)) (node (lf 63225878437907) (lf 918817891967942680) (lf 63225878437907) (lf 63225878437907)) (node (lf 14094467220) (lf 1135019264605814860) (lf 14094467220) (lf 14094467220)) (node (lf 2056315) (lf 846753699786588172) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 107214463729710) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 7527082315773431414812) (lf 31339772813337) (lf 31339772813337)) (node (lf 942181) (lf 1004418175557320724) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 9932570644) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107127827) (lf 981896879892283468) (lf 6107127827) (lf 6107127827)) (node (lf 11953940561512800755778) (lf 102262098051118) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136904835915977) (lf 13288333382) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309867) (lf 1062957271447273508) (lf 3309867) (lf 3309867))) (node (node (lf 6509830173) (lf 138546786975760) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 918834387058524214) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 882780298319167496) (lf 16846332147) (lf 16846332147)) (node (lf 3490135) (lf 7305793452179133595690) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p32223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c2ca47738fb61c543e6877d1f051b3e27e84091eda1b3612b8f3e89fb3cec12b8f688593048455785bb1569002601b8035006600bc00480031a2e3b4c879840108420b247bd859107be1f643ed87130e2a208c41e87730f9a1f843be8f211eea086c1bb80690ada434c27e81af036a02cc3bc4229806a00cc01782290d9a1c8c76e46cd845200d4017842b018202ec0dd80950e4618667b782571e81156636686e30d9d153e033802c845300dc01a8f7d21f243dc8798401006a00dc21082c90b2a1f6c38a87730fb21c4c41e8f7b1efa00cc7698007000243ac11582291eea13ec281854f05ba0f242c6865f1eb20b7c7a590571f0243d43538619047e0ae42ac81bb1ecd415e10f82cf20ad43de01a80371efa43dc87cc2371e4143de01b80351efa1454289850f21e6100421082c90b2a1f6c38a877300663b4c68b802f000e000487582291eea0b741e490f5047e02541258559031206d40fb90e101e6019c872814ea1eb00dc01a80331da63cdc12b8f6703762ba2879c037006a00cc769802f018202ec0dd809521e33d9c12b8f368b2b00240018594a1df14b400480030aae1f843b887730e261c5441187db0aee16e41ef4779a1ca07da390c7210ef143ae00480070002156c115839b1c871ddc3e9c80b0fa520a6433882c8fef214c3ec47e78e261f2a3f0c0070002155c115472590a6208a2c9c8350fcd07760ee803108561f82258c5930b223cea0eec031033200dc01a802f03ba3dfc21680c083bb00d401b81dd1e4200c4258819900e6032c061802f0012000c3f0840108420b247bd859107be1f643ed87130e2a208c41e87cd0efa3dd41bb80690ada434c27ec7251f0213f401b803500663b4c68b802f1ece02dc1688023012604bc0a1836303ed1c9629686a70e4a19947ac47e1833200c401780c089fb095c27e47ad805e10ac060479b828607da3ccc7210f591dfe38c87f68efb002400087298aaa0e6a393c71510491c962bc85030c2d12c60ee80cb09611c8e2a2827a896312c40cc8037006a00bc060842b1e4208dc7be46a38e321e622cbc7150f9907760cc8037006a00bc0ee84fd006300d40188e448b2b16441ef4559806e00d401784b109fb030405b809508563cda258c037006a00c4019802f0012001400190ef1c4e38f47248375079a0e4423b847b080210742148e431c8e39347208e4b0bea12a42c883df08ca105e3ee88470fe90a1642a877284f70dd41e6842b07210776064807303be07740ea81cd006e00c40198007000209ec142855704561dc43b987130e2a2014411877d0fe620742ac84fd0a0a164c2ca85970b3215dc2bc86ff0bda20b441788330e521c8c393880110ca1d4c3f288130dc2068c0d284170c8a0d1439284f7096213522acc0c903ba07540e68035006200cc00480070006090c19c81a30ea21d5c39487270f5e1e1c18a826b0d0a14b428542858332032403980cb006e00d40178009000e000c000828504561dcc3bb87150e3a1f6c3e9839b0ab2030405b8401012e0b242cc83de8ab300dc01a8031005e002400190ef1c7a392471f855906ea0f242c98391080210741ef8e40850b066406480cb006e00d4018802f0012001c00185010ab60a1419c825704861dfc38e87e10d4615668778e3d1c9238fc7258375079210a41c842858ab2140427d827b033207540e68035006200cc0d187510ea61d5c39487230e4e1ebc4178787050a09aa2dec71d0fc10a1606480cb03ba075401b8035006200bc00480070006391406080b70802025c16483df0fb21f84389871d10521dfc12183150da21a0c2f785bc84f709ec0648007000243ac11587730e2a0a14187879a850b1e5c3be8007000a000c142850504851e6e875800901960004064800704561dcc38a87db033207540e68037006a00c4019802f0006068c3ab87270f0e09ac2c9879aa1d703240cc80cb006e00d4018802f000e000487587db0e2a1dcc11482df1c8a03042158f58a1d7140487550ef9c7a151472450ed90a61dc213dc1d5039a00d40188033067e068c3ab87270f0e09ac2c9827b0002032400382290ee61c543ed80cb033243ae01b8035006200bc00480030f373914351c0c108020f7c35147258012001423146a3818202dc04b82c988563dda13dc03500620cfc01981d5039a068c3ab87270f0e09ac2c987550e4a1e6c3a98723105e1d4439488650192001c001800105ce0b7c13d82790592090c29a877b0efa1c4c38a8829107a1dcc11585570ab243ac35185bd0bde1bfc30b46a383be0774351869f0dc143ae0cc8035006200bc20080c11c8943a607190e790261cde41a8736a1cb051c0a5802c8b9b173428785c8a1c705240a2802ca1c304fc09e802ca1bf032407050dd83ba075434183170d62436e3d7886710ad436605580d8a1af086c12250d3876611241da505781ee180c14c504f83ca07ac0e1504ba096413c2039056a097102c208904aa05b079c0f681c29e930ee41df8e14855b0ab48698f491ee60a8c81642ad855a0ae415082b51ea94356371818906553d2615382bd1e91434e86982ada1aa0ab41618f46a1ab3d941549028a1a73d5c80f82b12091371e030806503ed0e061b683809b6f434c6db8031006a389a6dbd0d31b8e00ec6db50d3806600e401f8db8a1a3434475d841121914346209840f1d6d) (ReplayFast.packedGroup 6 0xfec12f8e87009a1984109822504ba0b1c05f904503763bfa330c7670e261f2c79d843b077a414a283c5071a5e0df42b7841f0a9914262bc807700f2198410081370926057c3fd88670e8d141e76a837f1c020efc28387bf0e261f2c289850f1e760fea283c52b07090dfe38c837f0efa41321bfcd2f20c21d042fb90210bea416428485050e32022c01180130a56144c2888d5b06fa416c3f0850706fe1efc38987d91d923a1c04b80930122025482a8fed07c2129c2398f5d090e093c82281bb059600c40a18f969d93416c38c87e106fa3b2476b4f4b8fce1efa76bcd2f0ade15323f0c41108063d2a3a0c7e10e82417c2a4904d0e3243ec04b90550806416a3f0c74120be1524826836d1eba084c38c852b0a0e20fc3df871310363b247438097012a41547f685990a16155c3f04ec98a5634bc83087190a924134283883f0f8e1c743b68f5d042643dc01185150a223b247f6822504b60a7c15890451dae40827cbc16903ed1d063a08f5c907f0db41bf47e1846a3f123a0c7db0e3334bc830852b0a2a144c41f8f5d21fe1d0482685490092417c01687e11dfe00fc88182351f8a1c647cb51038bea17dc82c810320411f866979061107e3d7487f8741209a01242a4905f04be3a1c12e8f9520891c663b5871910821f8430f50ff8a2a144c16382b11dfe408402380f700591d0687f8741008a43ee743841120b51d06881876d0e3a1f1c3b587190e823d74021836d107e14ac28a8513005a039487d8eff070a043c1db8151011143ee072876d0e3a1f1c3b387130fe20db469790610a5603dc07c902120b217dc2318385091243ea881cf5d0086084c2958224a203011405d50ff9eba010c1b682131a5e418429590ff008e3bfc16387710f8e1c743b68224a1ff3d740218213107e34bc830852b0a2a144c01690fd0f8e1c743b68225058e0ac477f80f7204143f61b68386a1f7144c28683b707720ecc82950f9841a05ba877c20702dd3e560dd80b6907f3e547ae803b1d0e43dc82f883f21de411287bc5491eba010c826483f907e43d612b8feca1d702dc0d781b503ed3e567ca90eb1eb943be02d80590022356c87750f3837202da877c0b7037206cc0fb50eb80ba3f1410a805b00b200740088d2f20c214ac28a85111ab6089414f82c705860ac477f904520420a6c18c831b1fda07dc1288169036e00c47434f97842a34bc830852b0a2a143c2a48f5d20be08941298f6984ba0ac47b48fec9f2b3d7402f90531f2e41342a48f949f2f1db438e87c706de14ac1dc8384907f143c28a82488ef720fc3bd4d2f9a5e3d742a38f95a0be145428782531f2309247f64f698496411418c90208a0f0edc2834d2f9eba151c6974f4ba0aa025c7434f3b886210ec829855500aa0e6a76ec65b029a0be276bc3190535141e28390551dab028404b8fed1d0e3b261288f5c8a0f141c82e85411a633d74697c7db20bd141e6988d2f0f8e1c743b687bf0e261f641b6852b0a1a022c013801b0026356c1dc83bf20a638041d883b3086203441ef85070b3216447f6905f013a151c7ae90610112050c11281f7058e05a477f4d319ab600f402080371d0e3bfc700877981261de2697c36d0a560e1a561c7d9107f214c3df47e18d4e416a3edc25304be3fb404a8e868efb152482f877d1eb91f3612f8e868efb1df474380950f73094c7f647ad886211423bec54904be417a3bcc01b00260244044877382d2059c0fb47718a7601041c347258c161a6414d46cf81d20442354c65b029a12822cac1ff03c213cc3ae8867101913f61b985f501d21192258c76b10561d021a3c66f0ce21bda164c04d07210a86336827b8e9e205c42841dd86be04d432382eb0cda1e74433884881eb1a3425d40f3812a02da039c5030af100ce04a8248806304bc01180b6801303d407981f6800f030c065807100e603240ee80090062001c01a842b06ea00cc01780c10176024c04b827b05420e44164834719e20f0c2e685c70b36111c2298707041613e21a3c375072202ec04b80c108f606ec1e185cd0b8e16742cd86c90dd21c1c2238452859334c476f8f9108f606ec23b81211f563dc42ac8fa31f2e12e435484a915a90a8601a80330a5615242a58edf1f5606ec7b88fa30d5213f47b1427b88560a84164834704f63b721a3c47702420dd41c8827b078634bc7c78fa11f2a171c25c84a90b36111c56142c9854209ec7d342a18a8a15247d34007806200dc01a8033005e001c0018d171da63dfc21680c1017617340d781b50376025404b869d03ee3d9c79b8f770b3212c47be85950b8e16742cd82c90d7a1bdc36782f320ae3d2c7ac82a1061e090c3bd87130f720d1a367c06d0479165601b80350a56151c7c08f5909fb199415c8621107e1c543d3830a8963173401b80351a2e15042e385170b3a166c25886bd0dee19bc2c6823707923c848758f7489631504164c5cd0b8e167438486c884531c943b8400983ba032403980710196030c018822900120b243d6842b0a5a00d4019802f0176025404b84b11dae43bc76484fd1daa15543be87cb0f9a1c4c38a88230fb615dc2dc859489fb0254765801b08560dd41e1856d076613f412b8ed089fb025c76b809319e206e476d81f70812050c55742c98452002401a842b005e030405d81bb012a025c23d85af0ab20b241e1877309fa)) (q (ReplayFast.packedGroup 6 0x200643388008ff7219c3fd47e990ce1fa23d7c8670f5d1e76433879c905720ac4204809905620223d4c82b0f51201e42388068fbb211c3ee47a790aa1e9a3b2c8530ec91c4642987108fe3214c3f846e190de1b82410c8690dc1207e43686e0903b21ac370481b90ca1b822fdc83b0bf5142e40e850a8ecb206c28547639042142a3b0c81f0a1507863b181e08ebb1d840f0473d8eca078238fc75d03c103c639e80f0801f1c7c007471b8e36003a38bc717001d1c46388800e86230d74188431586ba0c5218bc35d062d12b626f84ac891f1384247449389c2124a248c4e10921125627084948873138c21c43dd86e20f721f0c37107c10f6e1b883da88cb0dcc23244f389ba13ca277c4dd09dd13c626e84f0a2ab08748aa40f589ce03d227cc4e509f144662749118a27f087489f516b840a13d276bc3791dad3cee1bc8f3a9f2318347c8516984161c62392c21f0e491c761ae871c8f970de43e5450986de142238ac3750e290b261ba82c88e57139c395444789d6111a122c21d0489092610e8248a2cf0874123439186ea0e4225bc4e7096d0ffe1bc83fe87f30de41fc43f786f20fda119c21b0465435e04c90d6852b087c14a4299843e0a62239c37b08e50ece1bb83b2894b13a425244a389d2128a250c4e909410a7610f829c852f087c14b429b843e0a6a126c21d04990ed61bb83b487630ddc1d843ad86ee0eb21d7c377075d0fee1bc83fa87fb0de41fe449d89d2127224fc4e9093d12fe27384be8977139c25d44b989ce12e225ec4e70979454e1bb91528497087412546a989d21aa20e3c21f038d1c8e0268722a2cb150c320516382be4586408874b909e1d2a3afc75f03c1457e0208384a2bb1464320515b809e04ba3ffc8170ffd1e7e427879ea2b301840fb4843908618728abc61d070a210e3e38842a2ab0264124456b8ad6158c33a405d80ba01a41e9515380d215b41da5151843e1a3c344829c870b0db41c2514f82820be28a6c179034d452e0ff8819034e1d6e3de875a834b069c13081a4a2931a3c19444f789ba13da8a3c14105e94516333914390222136427884ca2831b9437586c4a27f0de42d58528a27b012c07944f9841e13e23c0c7bb0f0144ee89b820703d6070289cc56b0ace1bda141c219050544de103816aa26b1a3c19551338e120da2396c80b0e5944c6106882986ae0da23c4c8290f1144be0648274a25b1a3c196512b8312070a125c5ab0142092a894c6f90c2a1aba893c5310af144961e98441076944868909099077a4212891d0d307a544861df83bb215d447e52c80ab169d3ac653980ab13a13a7e74f8eb11d4610147604eb19d3e3ac42018ea69d6b0efc29883849d63102474fceb51d62103c74f511d8dd61b8c33d511b8df61aba88cc1430941445e20584072141445601e838682db078c0f5816ca22717fc3018328870f14dc1c347c790161f1a888c1e303d605ca3a1c80b0e851dc62a386c30c8119f61b68411033a1dc433e910f8f921d163dd8744a21b103c2088dc4a217145c28c869aa2131c3c1088368a20f1c2436551058bae0d840648272a2071bec34085b5098e1ac42f690ff90b2216c41750fb8bae16dc2f644f589ba1c0c27a50f78fb21c1437b479590a61e527cbc5b70b7231ea0bac1750a7a14e485341759efe14d47c0417182e207940ba4f91820611ca174c35f05d10dfe1bf87c09ed300dc1c14f3b812e0fe276bc18b030e0fe276ac4e921ca00b40c281f69d93219c3c44d2f89ba13d40d28825901e1d4e42d8752902b08343f0c14302e51f6e41487e88fb31a2c34485288183168c2f040bd817a004c06047cb812e0fea3d6c1d501bd1df634686ca8e8305ec257472b8d2211b425d4729902e20522e4c1410b911c76343818306291c6627284f88e2b013c1c847138c5e1b220e3c60d02060a620e2c1c503c6071a33ec2b301ce044233cc533044914262ad80570739141e3b4837f90aa1caa05fc37f0eda1c743e380bf20ba1514826836d1eba010c2958387017e41742a2904d0a82417c207905a86ff02fc82e8545209a3d7402182130a8641842a0905f0a561454287822504a61f6c7b440bf8ade0dfc11e8f5d017e152482f85150a1e094c3ed8f90817f0dfc7008f5d0426141c69790610a5614542888509017e089414f82c705860ac477f9045204203dc14d8299063205347f682511d0e012c0dd812f0b9308340b940bf86fe380482683bf0a0e02fc82a83710a5619f2284c37f1c0241341df856f1a5e153428380bf20aa0dc429585130a1a142433c8069076a11042e4867d8eda1c743e383848b930dfc7008f5d0426141c69790610a561454288850f1ab6089414f82c705860ac42e48eff208a408435d86c101ee0a6417786f68cf30dfc700904d077e141c05f905506e214ac33e87130cf119f63df83848cf30dfc700905300aa15bc1e9904d077e141c05f905506e21f2c3d687288a130dfc700904d077e34bc7ae82130a0e02fc82a837120c214ac6ac84010cf20e0c82987bf0f821f1c2aa80550e261c5438e87cb0e5620943b6839d044a0b1c284845908f919e6289850d00d2434a039c7c10e2a209403946618cfa1b9433c4507806a3d7205fced50a26143c05f836d06de4134829841d08760fea05fced506fe380469790610a56144c2878507209a15247ae905f083a) (ReplayFast.packedGroup 6 0x4a9602280b6a547119c2505171a2e2068a950c5470c814a7e029822ca53b01d40b1529b821207ec0d3529983fe219a94bc6810d614a5615f82b305d14a4e0b1874f0f414a4614d87250c1a12ea947c04701114a360a282f4a51703248bd88528fd710dc3f58812a5130bd432a829aa50f061408c81bea50b09e438e528381ee0a52940c14d094549fe0a184a2a4fb13cc93dd0fb0d5d49e606580c91735437612090dca22b1bf488a5269a4d2119c93bc6eb097549d61bd8379097149ce0c5811908de06fc21084b8a4e309048829259062d49be1209104a4db06240e0486d83d604fc09e91a1239e21b2935c64905d149a623384b909420fb4872526787da49960c984bca1b343640b981710246438286cc07d0106438486c52638112498600e812e8e931d240d1525f8df607f42db87ef815620e239ec73d0fdd497634186811855496e43181a8a4b31ec43c551bb82f21a0c8dd81a8a33316dc8cc5257809602da92ac0871029494e0be8314a4a31b64358524f85fe479a926c57924971c9c3e05249808e3da40165247a1f613ca922c5690765469634691a4a4871d4c0d45241828205ba8dfc249048a16ac8df523fa25e214a248c13709ee12443fe8810a47b1a3c91dc23f065948e68739200a46f032c06f5235a3ba0e12919c5d5019620e2918c5b5240548be3fd880d09ed47de0bc91f6a45b1e242f6522b830a061c01651f7867a47da914c13502c5489e0c581c297db1cdc3ae4b09905a17b2509cb0914262fb2912c207024205b40de5223830a04640e04bf195860e125b5c47b085d284e5f88a1316d648863818205243f13dc909c5d7019220344098ec90e6e20cc882921301bd487637286eb0d95486e32986f6a433176c21b52178c0e1bda90ac5db04e544ae104912aa42709642f652118af2483e3938768a41b1ca427b520b8d2e0cb2904c46709761bac2504b0996124422903c7070e3148161a28e9aa40703242eb8838a403032406f51ff8dfa13ca8fec23f220947ee3479106a3f305e48fbc683062d47d60e3832aa3e716848b3479b89d21e6a8f8c68d235547be08e8115005947b61208316903b20743fe8494978f01d40704b0996120d645e351eb824205c28f4c68d2307062c8d24bf5a30617b25e3cbf517e22c24198834b178e46045b551e7840a01d48f2c4f722c2058a8e7c0b5025206fa584cbf114262c240fe91cf16120d345b58bc723c702ac8eb51e182c61d2c39a51df844a47763b787c8a3b701d407191d9a1ce13da8ebc0c90482037c88291d59d921cc28e9d0e305f547460678438a39f2c245fa8a1316d62fc48e6c1fd015603242eb86fb239716dc41c51c98e76037a8e3c4d12321471634c84bea32307fc055916b2322204c0ea873701bd463e2ea918ea387012c05c42938d260634149832ea383071c19751bf832a12f28dec7530ebd46ee35888638eb6218a8dcc1830d0e0c5a8dbce6504be404a8dac1a922de037a8d9c38908f946c60a082faa35f0f9425c51ad8dfa13342dd911481b345bc06c51ab831612f28d4c56d076512be34084aea34f1eec43051a587ca12f28d1c6c3090d46460ff9190a343081c09081bea33f17548ca8436a33b0fa405151998df646648b551818d06214c2eb8241105a3b243d7918104e5437634186b121ba215c76482728da70f942f8c1950d3212f22f5c5f10da617aa8cdc1ff09e546664078813107620cc8cbc6b10db217b28cac3d5085d464e2e086390d8946468b588250351463e0658436a31b1cdc070518b82f206a28c4c1a9104a13ca8c3c68d097946162ea839508711d263a98748a30745f427b518183aa0c5a8bfc4f322fb1ca441b517b8e7603828bcc7e90e6145de2ed8274a2eb1cec2f75173835245c6071916f8e6e1d5a8b6c77f0f89455e34084aca25f43fc358511783e205ca88ac4f30d6243ee41d880ea1e745ac875d0e701c143a639484f2a1b300b408b816ea1a7081405790e909e53da602c805b03ed3ad63c3826a8f5b1eb40d44d2fa1d245aa40fc1e1103d20e606f85ed0e771cec41c486f8a76455a436c0b3005921ae1d084a290d3032c07048678dfa134427948658f6e206242dc1030c1a0a6a132c78504c9216602590ea8b2b13742ca485583fe34ba429c6fb21f5077618181dc909f07f486c4847881a445a420c413222920d601b8eb4848f086c123481786c244ba1c3c36d070d202e1b68f688cfb010433e474189be1d0233cc2130cf1200e02290f28e271c143894033843a00ca139c36104e5090e10b824287c70dc41f1439786de0e5a1cec36f07390bae1af82ea845b0854116422b842a08aa13ac36104e90f7e1b883de86270d74189427186c209c2112c21304490a0610c82808f7b0ddc869438386da0e0a231c37308c50e661b7839887370dbc1cd439f86de0e7a22fc37308bd11861b98460895f137c257443789c610da39ec7bd0e7903c63de80f08f6f1ef43db47a38f7a1e8a3c9c7bd0f251cee3de873a83c3205c0f04759902e1d623f6c8170fd91eee40b88028e73205c39c474f902e1d3a007c7bb001d1dbe3dd876e8e5f1eec397471b90161c6a419c83510651fae41a87ea8f1f20d43c74787906a1e1a2fdc84f0bf51ff642787fc8faf213c3eb483b90b621623f2c85b0fc91ec642d87b08f0b216c3c2481b90ce206a38fc8670e3d))) (q (q (ReplayFast.packedGroup 6 0x12a4639899b0c2e04e2350c1a10aa636aa30bc591085236ba2a9cdb30cca356a2a8c73d086d04e625485f50a5e0dc49b787df0b7a20ac3bf87610c2e117c23285510aa6155435086a50272207238bc3711a2e03bc38b46799aee06846d38dab0a6200f49e387c90ede36cc693867905624f646a84d2b89d213ac69b91531b01344e27484e7276d342607b829a99f31394275845299eb45f42f641a18342344c6848cf519f2096c6784cf58a8e1b0c6788251279a33d268bc4a92705344e12f8cf08343369c6d5847b08f206846a08d1304a23472689cd1304a2345a689c599081614c401e90fd0f7e1fdc9b782511a41210630180f7059e0a6a0d0c47908f606846d78d771082097c695484186da21043df87f71b1216449b7825f1a41068623c847b014a36ac0f481ef09ce4f9c68b8d2b1a423474298803d08224f1c25487bf0f8a1fc440493831a1e180c07b82cf05360c640e18d13034213641a08b02a7cf096c6b693e58b424f8e2a393e18d8617129efc04501114f4627384eb27a12cf602b855b07352ce62548b39167a0e5459047178efe1c5a9eed1430cd9458e09b82030dfa458c2794003880a16443fa877f0fba1f141f08003070d4ec61e593b0a7b72f5457f84c517a54f669e4847ca7af101c87e53d5879e4cb29e9c51905314f462108f3a891b139c27580a10b560ffa245c603053510d620f83f68867123424584350866207a9e7c01b016d4f362d085c4a79713942738a9aa79313a427393b4a78f104487e53c58c7a1b229e1c2f905f60a2c1188528a7830d540e04a6d94da4f0456784d115a94f0626284cb15b548560679214a77f07fc9ded3bb09e5042e887810aa77745f42f753b98d0e4ba494253b781f211ca9dac37b1f214ece163822487ef139c275859f07ed4ec602f83aea75f1bf435a53ad8e0e45a29d5c699032a0cb28d4c06923514ea68a1866aa5ab0d4489a4a6d94da4b5453753a7a49615da9d2c05704554dbe046840b26dd4e8e1288df2a6d34da414d53a1a692117a9cfc68d096d4e762d085c6a737167c1fd53998b560ff29c8c08d0b224e429cbc555077a01541cd53958d1e1b1a9c9c7210ec54e4620683dea71f1bac372863b0d8d4b5e32d92d6a71b143c286843b0762006c1fd538b807600d46df516da2da43f29c4c53f270f010c11253858f2a1d9a9c1c0ef0bf2119239fc7110e7d4e061e4858ca6ff005401180baa6fb006c05d533b808a4cea9bdc7c721f9118e2708462a6f315842c653778a82163299bd33710894dd6288851f0b954dce0298078a6e3005400e8088a6df12a41f0536d8aaa15da9b5c22523ba0e0a9b4c51f04994d9e15e8224a6cb00dc1c2837f00ed4d8e3df8384a67f459c99f8244a6c3145c2e1535f8a1a145c2e3535d81ee0a729adc13725a24d6613d815e902f4c643c488168f97167c3e5535180864d44112535780aa01e29aac03f02b24c229a9c51f0c814d463b48727264548d6021923504494d3e14b82950a320074119520fa41e15da9a6c59907bd4d2e28b83faa41b48343d053498efe1f42908c533242219e29a3c0350cf14d1629e82b10449141e28380788963039c15784b0a68715b40348232a68300fc15d815909614cfe28b933d803608ca99dc089003602e299cc29f23be43f299bc76f04490e5e2aa8396a66b017c1d95333811e16641f053318206183414e532f8b3e170a996c04907214cae3018296a653025412244b1821e12c433c439d877a155402a839ca64f00fc08784b104494c9623d8676a6470ee42aa9126a643010c972531f8ac20eca54dca97152b2a542618a9aa63b17dc30e531ba1ce4bc298cc5d70bd94c5e1ae868310354c5657e8bd1067a2eea90bc60b242d4c4e34186b0a623152c164530f8dca128a986c6450ccd48660679218a4f7491c355486789861a0437e81ff10ce0d0c93d47eb840a032c3f584f6a61700d429e82bd261301e42838224a60f014c01b807906fe0e022a7c1f701fa153a982c2032607057c3a5881109ed4c060ca869909754bfe382862f0ced49f637e927ca5fb1c2c33b52fb8e1645a297cc17925ef1a0c18a52f58dfa130c27952f38e161c6291bc205246d4bc610284f6a3f30d1412091f8a5df13440d452ed826e191424952eb885a1732974c7b110414b9e13b861105b14b9629f8384a3770cf48dd52e39022204c42688330cda1b742f352e1a1c600b414482f8a5bf17542f652dd83fe05ec2629188a59b0c0c96642eb860604d432382eaa5b73e5c65885bb18ed38be0cf81a11c5d4b662db86b4a5af053425252d5898629d2969c68122294b46322866aa59b04d4966508d9d3e211c8468413217d03f608080fd03ed2d2e26684cf09822d2a967c467093943468689096a59b1c048f2c20323c930a6341868118514b2e0c4832ca593062c1f584bca45301d491452c7a39e4a1c01652c58e0616dc34084c30d6146761049132830f061c068919ca4d704ec93552c3848246e2960c58d04794afe0db8008a57b0a7c94182aca49b49341c152bb8b42092295cc7af062d4ade0c49134a56b499c0ca91bf06594ace3439270a46307f437d80ad24612c2640d8b088f5b07f439c87590f594abe05692aea563032c957c1fd255b219c955d0e701bd48ce381820524654aa608b812300592fb65f680dea54f08148ecd1d901c1) (ReplayFast.packedGroup 6 0xe24243549f83d60cba236c46d07ca12daa4ec04b025d526e2cd85c4a933086c10f82f6a92f1bb437386c89a1f343c27954958aba1632a49c59b0b8d52461d09484a7fb177c9fe428f851e0caa8b0d16102b94c0e09a820305fe4c0aa47c42d0b8d52361bd83770939522e37386f12913162c33d4f859f0a0eec7be5487a1ca128a234c46922315216234849ca9031bf4a40548381aa07da336c6470cda09e49ee884903961e74a095481899a13ba687c811101e213441d866b0dae44a2278cd0f09e151fe22c84bea8fb1054750547b90c6069aa3cc7b10ebd0c4e3418312a48f491c9895359a6b219aaa3bc31922cd4ee626f93b8a8eb1c0427b42fd829a0bf29d7d247275d51ce09d8492a8e3113c2e64ddf82b2377a9dcc35f2771452e8a584f29a1f2094687546f86920a7416b51e58e064792a36c10902bd51ae37386f10ce951a61a683570535519e0f184baa8cb0a1c96a518b8162133c8c55463826a504a8c5c1ff0672462a890c70122411d260848748a8c3191424a512184064482a2fc70309ed483638184ee8e9307ec3a4815ea24348341754e1fa242387a7bac3bf077a3dd2a2ec5552421516e02190fc8c7f18fc1c6854c873f156c1cf5459880a0e1a13dc16304f619aaa2bc82321da4e92a2ac04300763a9a859c14d05f5036e38080da9c4b389485183bb2165036e10284f721ce036a9d2c55b2749511e07f9446a4b705ec92d9296a8a7388484d83bb21615146a2484bc835b0c6416b41ab835607240d6416588ce4c020b0c16503960582a27c4d1253220940d6524ba24e492c41f49bfa89e51444de8301137d514618183051401513e50f8a1305fe2742a26cc1114262ee41818a98982330441828301153d304660882ff15b9512e7d38ddd077e3dfaa1ec09328794ea60248088988716dc2dc8c42a4530654197407b86fe01ea150c647054248a2603c137026a301a7a4c615275213da70fce1f1e923832a24c19503160d6aa23c31b0535493e09a924ea88b119c23e54438df21854335481f8c8e04d440f54418e0250fe10184f6a79f00449e7543d836602daa1dc405101500c602580308a131ddc3e98508a873110403483b0a84b004ca1254379bb23de41dd8f82a6070424981543582be074c0d1543381ee0a62a18c009025d42261de83bf211150be33290ce806306ec018542d81fa11ca9eed3dd09ed19b6323866ca85700dc03b942986fe202a8a1d14309ed509e41985e68e7f1cfc088542580360222a11c13723c9508602f83b0a83f4e9c1c1541d83fe4b4a38bc09d0491086610c8716a3b708048ed52d389864b4a258c03f0961205e2eb8816a6a314c49a852d98df64b62977c1ff25dd48a61009228a56b1a6495a486d83ca21b28c0c33b2301502e2ae940aa80707fca0153fb840a4fea79dc4c51e754fa601f93e8a7af00f49eb422b8a6208aa9e3c03d278d506e1a291c6a83314fca0c54078292501a9c5c04327154be619e92f8a33b0d548ce483586da20d2898c709226150660218382a82f062419744db8a62136a940c65b250150562ae855f0ded504e32382e8a187119ca0850b7a16e431c25490c2a823062c25d540fa15a42ac25490a88a37146c289858c875f019c1d7540d83d607940df540b8b36150429454098aca0ec2031c06303ed501e11782fa85570aac77a82a91db10aae16082ab1e99501690b829aa807131427944d9880612a468b84d92803201c3fa53ff975a032452c53fd8bba14a29fdc0c9255645aa9fcc5b70df617b221cc0cb0baa10e29fbc2110e1e1c629fac6e70dda1b129e8c7050ce548be10483689f2318dc3304f3b82f6343a695c1ff034d343e0ff81a899b31c049684b398bee0a0a1fbc701040648bc976436f858e0acc687422b8772457a09ccd2b03d207bc273856f045611d41b78ce71b2e04e408381bf1b4e067459c8cd91b1212341fb8ce19a8209646d74cd98952102c5964b398ade04e46d3819d09d2139c2758389083a2ce46c4499b89862b021b7ccd9045734ac1b7822b09ce13ac2b7899b1aee14c47c881391a06338423c93d119ce349c6d78d971aa2084c02185f927ea1d943df83830802101479d8d88a7eb163c2c88cb71b114f462b78f911a0634ac4cd8ce1027235dc420853119ce349c6d78d5b27a2010c6c4840507061f243b78225056a094c6b683191a81353607480e71a994fce27484e727e318042394f919aee34ac4cd853100820e143e4876f020e11fc27484e706f63e446a88d27055e08929f7c0e9264d4fb63018640a7d706ec89e53e9857608929f3c5470ee21b0c28f85c4a7671c0496e538386324ca29aac31906b54d060118015016d4c2629982bb2682002c9aa520fa41e08926cfc1bb24ad364601f93b29a8b00fc087422b8aae155469542298af208a41154d2f80a64c22670c13919ce10b467c4cd989ca13ac2158452996f139c275809707fd109627384eb084a3cea599c0950175266e1dc8d76903b33642468ce08e7b081469746a585320cba350cd910952367a33cc6a116a904e609c8d26886b008c09741398272123421a86788d4332ac2628cb08cf3097c1288d44886b10d409c461781ee04ba26dc3bf10151176388845d0ec904e609c8d0283432ccc2628c78827306846d386791b121a8423b8dab0dd21bcc339840b09b6139c65b8db31b2e)) (q (ReplayFast.packedGroup 6 0x137c1ee55978bea137c270845eab27137c26e9592ab2b025c01655938d4e1352ac8c77f2b194d269a4958c87b7138c26f859107b50e5e27184e1072d0f7604683dca8030674ac6940109ad563e0ce84d6ab1b137c27080e908c1562e1ee88058fee2012ac4c0f90059561e02a8398ab0b05f438855838a9210a41c855818bf20a0aabfc59107c155f6311862d27f955ee32886f6a73302849cc4ddb80d2376a7ffc017004a02ea6e3cdc704653e167ff9003077a37aa7bacea11d560ee475c4e799c8e0ac473c4dd79bae3dd47c24ddb8ada0ec26ebcddb1baa0ee46eb439598ae0e5464546098c12181437b557983f607f44e250dba1b61abaabbc5ff0bfa1bda0d4c1fd068a02ac0d4446d8d2211b23f7c1fd0fdd45de06791769ab7356c0fb55758c9a192c29455738e1a55c2a7cd4f90221518609b9460aae30d54917529d84024a72ab6c57f2ad954163849504aadf1c0c97843f387e6111aab6c5850fb155ae37f92f11022204c42688330cce1b742f75569a04241841588f5caacf193c25155658ad21bdaab1d4150b19558634586caa7e3121c9f8847eaa27175c9f747898bae17b43c48274a7df1bfca8952c184824fba28ec21b0a3a1454960555f8c8252d2aaec1210381556e301829caab3143428b85c4aaaf07f41a280ab24b555562ce85c4aaa718bc2ac555186ae54e2aa5c211240d545637f9514aa7318f42ac53efa42a48643f68790827304e46d541138a7e4fba086c113000a04329dfc703277d54960ea8436aa3b328c65884cb169952162d2954aa8c714fca9c52c98b5e549295bc68f2a3949d61819462a3a3194ca4245db8bb64742234c65308d142ce32d90b288bb1a54964435386a64ada1b9c37308b910ce27184328a9f0ddc2a7455189c61542934d27524d1448ea809122a24b54048924e839d163a0c1dc8e80aa435484a2f554f824a121aa04c4412811458662c8c53098a2c9285ac25f1e653dc684b8eb7080e42d2639c20322c106860d08c729e6f3cd47b84e5f9cbe097c12c8f369cbf397c1298e3c9e6b553c79a53a39f4e4e8c762554f84c2095c12e8e349e6b3cd471d82531cb93cd612f8f34aa9b15742f0554987424a0274ccf6f1d3209447fd554589aa1f0e40387c2896b027c25a8196a6d714fc021936aaa835504127825b1cbd46de8db9544a41b5524aa34cf58e0633d4906517f8e0645fc2f6554b8ace17827f7cf6104a63fbaaa4cf3304b238e2aa3cf631d1a09447f84f3584b2098479a4db9aa8e36e28dbd1b71e7a0964722554784b2097c6e75545a0263aec1288f9caa87159422085e0aa7b10a4a9e534d811e4d32aa0cf3704aa38f2a9fce951ed609447fb553d8a92524aa9dc53b1f513c8e02980551e4554e629b85311f4d54de29985390a7e428a9e2c35727893f1e7e382531f5d54d62fb861eaa671efc3fb83e0aa6317d430f53bd95860f7a278c1ff09e136ee38193bc9b7336ec1298db8a747094480d4dc59b8a4e8c6ee51b784a646daa97ced902b23d72a96cf7f200a093c838552ba1c205ca03dc80b006e01eaa94c24f20f5549e29c8224aa4b14dc0ba4de79bce094c6e855239fd6094c7ac55218e064eeaa8fc2411fe154761a8832ca6b30c0c9ac55198e0654625fac70304062fd2a8dc7b30f1e48527fece9904be3dba7b8ce9b1ffa09447b855198b722fd2a8bc24124295456a2f85752775544e2ba85ee9a5705ec2628d2a980b19146025511a41a45f68be85eaaa1f0904138550d85be0c42a85c12b05b554263818bf4aa0f1d640d155058c6219d29e1d4992785540e1288f98aa030ddc1ba83d2a8f751ec358547f8a8e4fb27a4c7011e9146260bb947ea12307ac0f880a321c1074ea0981d30629423610291889d3f134c51e48479d3e4234423841508224242894d0fb2251462605684cf231153fe02b822ca9fb04ac0e254fb83ca1c62a7cc745104d537606580c91731218e1a18862a2b3166c2e146f58dea53748ac8232a7bb1c0432293dca9730a1ca5c832a873f015c1cf54f7875601aaa1ac1fb021250d250cc64514315246378949127f953d607c847ca9e7216c420847ea9e30e8c03554ef866e2c4aa76ceab077a3ae2a75c1e505f553a61dc936ca9cf414c82e83b920993ace20184111d65491e2689246a9cb010c01f8f08a9c715941da54e18b6a4452a6fc6030531537603294bea9b701540298fd2a5c3501c9704bcb97a22f342618bcaa9b341e483583bf1c0d535e2a19494a9ab1514a4a54cf8a1a533aa69c01f0036004411790e300d5521ea469486a9a3155c7e95125a24a15941e9544f83fe513aa67c50f0bc130163238c04985705ec0bc8c2aa99b134c2658c70a85714dca1554bf8dda1bd437394bea997024c04881f6a993013405b54c78022004c06a54c581fe0c6c14a54c38b4a0922935c27924d5530604e81f6a97f44e411954bd810e5292a5dc2770e3952e60f582f8a96f11fc24386010c8152d61bd837508f952ce1df8dc0a963133427954af80360ec2431c681099605ec4314bd3899a130c5e94d0f8c2a1c046874595898a05ec2ca51c1a60246fc8e054ad86062d62a55c5a522cd52a602d814ea94f16dc2dc8bd890cb07fc0bc945f10ca0c42a1cc565287152960928170a947146428f85e090c7069c4319128a6b304d432393588e2f0ca438b832aa943) (q (ReplayFast.packedGroup 6 0xaa60758bed1b260aa445fc88901d6242c4bb85c9117e08048f188e7a7ee25ca154c9310a4a00ac1bb894d05320aa481a88e726ae25e617f902091cf0de481b853f0a26148439787c9283250ec20085c720790aa64a6893106f20dec157827912de0aa47868f0f09523c42154c94d126209e44b782b106f20dec15490bb218a12a486542a9929a24c413c895d12de0abc15482b10546149429f851306ee0de41bd8385281e1f243978da312f21904340948d12da239c0909641117e25cc261916291cf00ac00c88e7025e575410789729b471494015829900320d4c097815126ad364e6ec8e0106f238641bd8e1b01d624c4292802b054637e414d830d12de12a470e4bed806e010c6ec47118a6e50ea255d42900f105fe37586e30ced03ae28980270a42006407585c7049202ec8db40eb88020ddc1ba83d3076e009c2908237049254cc075900104a2094c750842d213503ae1db953306f20deca0c87bf0fee03ac70d8def1c323874099c4a9266503aea0c87c90e5e1efc3fb90ed00864dac109836b06ee0deca6d807700f208047da825104a612acad1808f269a4ccc09987110196368c860817f01d62fb2255c5130a420de485c948f1d5d04ce10087f706d60decad1808f269a4ccc38880cb095212ac0998d9317d93ed67f690091f6a0bfca7fc55b29fd54ce1ba837906f63e4c7bc8f8b1f32376479e84a9006e0e042ccc08f0b3254cab34c6eb0d8d26464ac92d71321599e1af8361120554662eb9518accb144c29085c6aca7081406f5651840a4aae95584f2a1bb0cec86e44f98e1613e4b29564bac96594447d55f1840a45fa4b7c37906f625748e2896ea4b7251449b86fb0b6e0d1492d49ad934a26b44ca86fb2be1598e1bb837b026a04dc4a992d7131959862db9312acbf078c1b4565dacaa02dab2dd65b13521c0c4d8565b8dfe1c044d2563f8a4a144c1ba837b08fe58fc23e565982424fc2b2bc5b72a8d5956104835922655946b2889acaca700ac1ba801906f611fc23e8637025d594626289a0ac9f3e947a782a71ebd39e673c8ec2ac9b1754a84564bac96132c2688994ac9723c426188ecac93050c24f564790261cdc91b5645850e0b52b21c261246d5906292851325f658fe0958640ac7b11f423f863d025d54062c59500841f083c979548d8c9e5232b1dc70709f158e61bc837b273d41fe0f581e503811b36366907f1ff2094c7b646cdac721b347d15639849e097480b5637848258cab1ac6ed088d58ce91b91d5242958c696a868f059e1b22968c48b10b603fc07a41a782f207fc380940310222034407884d0f5e1d4c38e81a7054a0acc96853c184124f02b17c5b522fd06b60d682daac5b151c2e3562b828605ba31ac6350cc14e6e21d939aac530504b1282faac4f110ca6356258ad2196c99a562383fe13148a5562189a207fc88a561f8ad2193c99a538d883a4e32b0ec59b0b3a1bdaa41d4cb2905586e15e82b520f954de32892fea6a7143c9a954638de21b9c33d452daa6e518c7bf852d1ef918b6311862d0a5158667cd86651f3d50bea1790ccac2f1c349dd44a18dca12825bac2ff16e94e563849394ac2b092412296138b520caa9d3c83f0aae4e9ab08c1bb2939507e2988557283d583e7cf8f6b05a23b6291ac53f2469583642d8edcac17050c32784a0ac1316e4267917ea8eb0814a3a5607a1fe17a2141c5f7054e0a0a17ec65b05f919b62ba866cac0b1a5c19753a1a7420e72b01c56d1dba08ca2d5c0a10b560922b00c5190a2216329c6d38d08760e44008801326960ec2affc1fd015a480a92dc4cb24b556fe38695beabfb15042e155fb84f2407a90dc4e9243557e62669114abef485c14e55f582f20c42ac4c18f08de12e2071c0472b11037606e81cd01c519b6381866cabe707ac19555f18b6e555a147c693051d57be1a09198ab3745f48b541d3866e074a8f8c70d245d1df60c591f10efa07040e184272b355306122809929814eee328867aa43f175c38193bb2add478e381921e918707f48f148c191862304016558181de5602af6c5810b0e14a2af5ce4b049e39aaaf4c2611c7154ee298953aabcf16e42dd8cb4abcb148c28a85c2abc7145c287858cabc3194417c55df85120bd2aeec6512361576e91581bca00b021c0b84e5f9cbe40147bf82511d4d08a602b82288507155c16f8579104643b43ca822d00160a0aaeccd1308f9477e2159310870f477c1c353378a7a4cdca9854438a8217129d7c6fd275d21262a4932e83a70c0413c86470d06074c4249442abaf083c0b741d38f3a1ebc0e955d589a207fc93e55d38d5a1b642f455d181922fb289ac34d2269573e327849cab9b18cc3128528ab970b440b755c9859a3b72addc5610759064e0c995baab2b0114aca55c7ab6e56ac25e55c58a8e170aae1d5b70a520fc425e55c18bfe1804a0855bf841a0da2adec2cd06d1105e20b83dcab570de42a395aaab77063c01655b987d612da8fecec923f90a8618182a0a38b06548e255b78d221a5429455b588ce31c2ad9d55926ed56c629d93c6ab5f157c3298528ab5b0f740ce87df1012135aad5c59f0a5156a62338c66ab4f00f41ee95a595860e0aad1c4e309be023c2cc83e2ab43138426e8c2306763272402c3db100a564aacfc0972201567612e8d60ab37025c02580baab330b1c9a343dd89c6) (ReplayFast.packedGroup 6 0x584b1c81a7040a4bc4409873708663ed446b80ab240222dc47f48d791ea488446b48b7840a02ac19f9201276624520d3c4af2c72225c0b0843310fa3ed443b81a7110a2246106848890a3021c15441a7866a13140d34489869a44ca219c37506f618f46c941618866058445b84af0c7a52d2219c4af2c7212242198851101a225c1ab9109133255bc4ca4851895e58e47da843311da07ec244813709c21e74428891506c21c7c0bb817912c2519496a895104ee0c0ca094851895e58e4219909312291d3e4788e1b113605ec858871e886710cc2448fb5095e04dc270835722120d5c8a680270a4223c470d889b123205ec858875d0f1e44cc12481e3134a4adc882824112c910ce2448fb5095e080c380863d026e13841bb837910a2041ca2083f7102220343a7874b0ffa20040bd84c510aa452c0ae946106621c2489981e303ce1b24b18867f0dda1d0422388e30b2a10cc06b889091c70d741b0890690a318f4854474f90221e7c40688770e9e214438f80c911ad21460bb818311c64b54a32827724ea237a3a7c36111ad12267da802b003204bc24484af00560dd4b1c93f082c305843a788c7116a21cc91088ce8e9f3c3c14f802b06ea00641bd812f08fd0586154806d060a0a7c32284af00560dd400c837b08fa11fc3088107025e05849d6874f10a2596c335514d83f6080443b4bed86962fb280ccfe3056240627eac61509b13e4e96586e3245d12be2928513095e557a47dc6f1088d1eee119823c895f0dd41bd8f9311f50f5e3f687bb07ae549425748fb9faa23ec14f85130a4242ac1db85c5229a16dcb1f88f4a29b0dd47ce90c5a46a426a860c089055142e61a7926c9317138426f898a91f73f54b1f88faa163032448c4fd58332144c01385210b8a09247ea50ab8552008400c8088a1530dd41bd8484a127032444b508b867a45324c8c37706f604dc09a8990a06f44044234fd3864e3f4c1944fd58552009c95291b69fa7078c37183689f6b5954b1f4f93824a11fa7c5d46922653dc622788c09e1f4eb4b1f4f0d83d605ba757c0872a013aae2c586609a2f0dd41bd8d169c370d8448c4de3824a0b4a68bc6371b2524c605693fa8f2f194433b44d99eca3fcc1288e8e88cb0d8447f43e186ee0decb24422384be3daa110c0430a7e0f82001c37508ca41347ae800306ee24c4a7392348007000c111822108ca0dd41bc837b209a416482a905b07c3100c8b68d1680070dd41bc837b1ef23e2c7c980031ed60cfc1a084d91f31000e1bd8f9306f23e2c1ba8f790a2614847cc83e11a2e000c23e93e11f391196013837506f20dec23282a31ef23e2c7c98f9907c2100c68b87f500061f747ce933325763cf2232c4650552378c70d82350f2d386e6f1846505520ddc11d8e1b0ece208c9c48f8326463e6a70dc37706f643b43ca94ff2b0242aa6f1c2a905be08d46f1823b1fb11e5e1bd8f291faa14fcac09385270d119615483750f2e0b7c232479786ea0dec8498377210a0aa4ac08797050a53fc2324e198ca20bda70ac76705be37e687694fe9bc70dd41bb8f291f9e4d447e94da38fee1efc9eb4d93824a120a5f6c189064d25beb23956e81b306ac0fe80d8929b003c3f183e2926308ec154436b9ee20dac845840b1d4122fe82682a320611d9681082b120c1164639284b68a031bf42ca4465846a3f3a1f0c37906f63e2c2548f92870f101c722436b8806104475742a98a4a00ac1ba83770552387c11b943707c20b741b58e1520a642147e988bf006a14fc16f903526720a621b5c3e105ba0dd41bb82a91c3e03ac11b851b06d6514c2328e011bc60b7c1c38df888cb0b741ba83bb209a3f3c16f9031070f00ac292829d05321484a21870522a218c41a886c886d70f8416e837506ee0aa470f80eb286e084c11b851b0a4a00ac1b5837906f614e41c380350776422c849904d1f9e164416f855b20620a6414f95270ece1d942fa863721390e1e1ba83770552387ca1b853907c20b7411b8525005638347008de317da24c416f8df905320a7c1c343e186ea0ddc1548e1f286e08dc1f08501129a514c23289311c19253628084012cc914061f0837706ea0aa470f8237004e14841bc837b0a020eec84590931f9e53fc84b8777095216f49998249200114061bb82a906ea0f8470f9437046e38346f18bed0a7e53fc9bd877688cb14e40138375006a0eec8268fcf29fe43b43b3952704be4fa415a8ea11e12367c83543e186ea0ddc1548e1f286e08dc70a90851fa614fc45f850121620ddc1bc90a90b220dd4842803706f642aca07800321fa1efc87687f7253e0f84281800d08c914061bb8fd306f642ac1ba908506f242a4b32842d215a3aac9e387bf21da1fdc94f850126dd22fe1ba8377210a0de485482a90a26148420084050b8e514a154c2a9053e22fc91a88bf06f225347c584031f3125361bc894d1f15257614382f705ea1bacaf9494d81d6009c290837b1f263e64a9984a9049a0c344b7493186f238642018e1c917f0aa41bd837521260de484580eb004e1484485824912ee2224800824112de25742548349221241ac4b9825527f50aa607582a9117e0dec1ba909306f2422c49885250056253414c903104f225bc2549096855303ac498852500560de41bd82a91f163e4c45f894d05323d3413c896f09523e6245fc0eb117d))))) (q (q (q (ReplayFast.packedGroup 6 0x87c012821b043a005c89888fd228e240418082791e8e3f7412880b71cdd0ba61bc89270c22087c1ec88fd05d20b1c15982bf1e8d0ba63088379124e0f641a98905033200a400b845b06f2249c9fb891703fe18441ec88fd06a624140bc821f04360874aee92ff1202190c3278279121e04ec2858fdd05d23d1c3d082512a0d142e10f82bd1e99116e458812f0a150f6610f837486f30d4c482845b07b222c40fd8513020e0de4845875910c213e448d45138c220d4c482850b843e086c70c82d7120223f417f827902123bba1ecc45b0d3a18441ec44f98df659821ecd5bf06a606641ad821f07b1116e308821f1242185447e837b11620f6609282d686f70dec1bcc4d106f10dee0fd89210df20d4c482868302f2087c16b810728f616dc48d4353843e08741a983491fa50d4e10f821d1fa623f41a98379a7ee245a1a9c34d124e087c10e8bed11aa00ac489837b0c221854490837906a50dee1a68927043e08745f688d50056219c48943798f461d6c10f821b043a1c340bf8e190cee0ca448086430c9e0a04198890f11fa34ac09d929486a700ac48986fd098a07fc40c84f2805706540154317841606fa142c6b50da21aca140c6eb0dca0d24b2f832a82fb0d2c9d5415f8c8e04d43a5879f109a057c93a866b020e4b9a0adc1830d0e0c5c13487870f6501de2fb83bb0ab614ec01b836d00a6085415382df29fe1ddc3ba82850fa61cb43e386a30a162cf49ab807707062ce414085d907b2032c0ad815502fa1542154c32b064e16a40194163812e470a0b0cc5d1646132c628410b8aae14cc2bc40eb8082042c1c2402b843e087434c832e804f14ec1c240199eba1ee482f40038032058432f85250056144c013852101d60924adf8f5d1fda000c129902102c651a42e241638032417a075c35301d6058c43988c7244222d20b1c2a900da0584a4680eb02c6076409b966311261c0c953416381d600640b191e51135058e07580190402058c3a6874b0e6e2044070945f21610d4e00c8161291a42ac154806d0e8e113c226835312f625f44468137040247844344377840a480a1bac35705a903ae075801902c2197c292802b06ea0de41bd948d06ee0a7414c91c5053e41647ae904d0a7e010c112898f13321dac31b845b10561874830437782c2197c0018019204108a66f38e0481d70584154870d04764eea010c44708a9006600c802102c2197c292802b06ea0ddc68b82a9000608d411d95dd053240c481d83b92069008611488cf10e622d401088bd11864604456965511a5008611488cf02c221cc45a80c90bae1c3444288a711a6497c45640198032222448589772442239a00cc1611d5e03ac1148353118e01b41148873040a006422488c5119e1c0c43b401980560084013837500320de446080bb06d50d4e0b0802b0042009c00c82a91d5e1d1c7b8422990fa08d411d835302c21494015870d045219443aa8e190cea0794ade829a845321f41a980270a42093411a823b09f20edc0b0865f0a4a00ac1ba8377053a000c8188f4d20761d1c7df8fe1206a14fc9b585570452090417f894890fb03ac27c44658bae119243bc0cb23b11e9e6dc8dc48ed31e9c3b44851877e402a27cc021003205448604465844e09d21a9c37b06f2471418681610e1a2214453835322120da4b2581f908ca21dc27c887d1156214444d91ff101e227c41d8345258921f688480c9216224a4a0d891c90ef05842cac70d06d207943aa8501846e4eea27cc88502c21c34453835306f60de48e291092c961194b3384f9026a14044d6889a8a030dec1bc91c5061a21dc28089a10b2a1c0c4da45018a02506c4cc48779156140442844f989f2254a3aac65105f513e60b0895912a21404a468137129d119643b910908c90d4e0b0870d114e0d4c0b0887709f2119646b88f086a70dec1bc91c506ee22140b0870d114e0d2444092d7131600640138151005604bc19881fb08ca042405b875502f60d4c4c8892911560d8406480ab0e3e1d440d14755804e14841248513112e02ac7138e2904a617147184353821207ec0b0817b09964a6c3aa87530e96203c8ff835309f2598a1a9c35302b911960fd837b06f247141bb92d713160d244428945126e23fc2328935099605ec09b887d116f03248de81a891030cc445b88db03f6599c0b0895912a224b448184cb291a137c0bd894f253604dc3a8871f0192220246dc1fb05fe21f44a080ab24b522de46d82ff11bd229e1a5922e910b058438680270a421a3c1a6836903c6092419644ab806e12aa428c37906f6225c8e288848f3b15d490f474fa0963a2228dc6eb0d9112be84f8ea50816423a219ce9108063a4a1f0c6ff0aea0a820d3c20528ea02bc91c4161895e05840d384331351069e0b08925114e48844d841618f3a21440b0851b034e1e741f0896d1222263c2ba874e8f3b0dec257802b06ea006423f847d0c7a5954097474fa43e224a3a3c4010a26009c290837506f2171c81b451b895e10ceb1d802b06ea00641bd93ad2c79069e0b084af131a0f84463837706f64b5c4a98303026a58e44ca889b0402069c3a3816306a701b415441a7913642c426f8e1b0f3a1c7c3a79413030609dc1a9896482c312bc0b0963b034e10cc4288972886712bc0b0963b034e2694b1c899506f20dec1db85750a3642da0d3c701095e) (ReplayFast.packedGroup 6 0x4b82463c00327f92316001940a9183000c8f748bd80064aa245ac003258d21b6001886c9163000c92448ad80064362455c00321ed227e0018ed48fb3000c3ec489b8006438a44bc00321c1224e00190e4805b000c0164529800614a2446c5752619179e2f386dd0ccd0cde19b92849113000c1a385a92b992216129825f1c9d220671982591e3521f67db82511cad21e610e920c90ef00f472347b983fe1ee227cc33b09f121ce034960290d3101cad348678d1a1b12425c53f2a75212629993e890531c34414481f828a577a3e9c42310911f1e1e1938c8f731bf492346f58ace1bd23a0c0d329e117de08f8241125d0c9e0c192b284df09bcb2a832687b302bc2dc883886ef1c0c1bb4379810e0de20afd4410606057c408426fa21209ba1bac4c50e8109be1ec821f043a0c9c8a4811f004a086c00b824111c2258c1ba85f704a2094c05b88831ca2032413789670e061fba2fbc375023e09040128017016e087c10e832722921cb471d4375843e08741939149023e090447081ff0bee095412b837512d21c04441920312cd0f6610f821d064e45241ec8963043e08741939149023e009400b80b711063cd43d1896687b3087408f8025002e02dc79a83d911de21d447987a38bae1c0c916910487b3087c10d821d06723ec47ef8e5d01561e8c43f82df04f20f6443d47b3928e17644b4475b840e55723a6c6fb0e991ace261871911dd176610f821b1c310c9e10f832705a604ac28a80250a46087400b85c5016e46da193c6b3064e1d6c49e43278a4e087c28a80250a46087400b82ad0c821c34917836903c60c9c2e280b70bb23cda3adc11f043e087443d875b0dc60ca43b8d181125d1d6e8848939245e506c46c46b391521e8c4ab875b0a4e087c28a89b30ee21acc32082ad12851e8e10f821b0f430bdc17a878d8dca1e1e0f283688ee32344100875b136e047c06487870ee225aa3c3c6ff023e175c1b0821f043a00ac1948327133e19fc0bb84df103d1dc6468875b136e0c0c10086ff023e0904882878d0f3e49d413c815f12851d6e10f80290436087400b870d2b7e0dd491783691c3223444a188f9025e078c4ab8109064e0bfc2ec8efc8e9b581c94b47498412489a3a3c21f0436451a396c8e10156220a35ac20d22651ace10f8de286eb087c1ba46a3885a53f22fbc5f706660cfc47045f7925e0ce446c45d98bb224bc19d89428bb30d04199896a8aa318bc33045218e0617548ba92368a270e24217450b80da0dee2b7823c86f3086c17e43758c6e0b521a9c21f043a505a17ec58b04790ba63879168823f0bf4480811f11620ba40128523043608741bd89210c8e0c0c289850b11fa0d5c1aa8379124e1be41a9884b0cd215bc11e93e312364a94b2b43538a26142c47e8357124e0d4c482868306ea0ba441d85508a17144c17e850b1201144e17e8901023e22c41bd892106060dd41a98905043e0f64afd88fc87b3087c28a8523043a0b547ab8fe90c7a094c2e2904686f70bf44808375043e009410d80170e1a21e41bd922f11aa02dc0558e511cfe0b7c738437b90f2086c48d82fd1202047c458821f0a2a0094291801706f60bfc47e83572ae6249c2e288d5016e16dc0558e5705be39ea1bdc2fd12020d4c482821f06f623f413c83d91e8d0dee48d8515004a148c10e801706ae55cc49385c5016e595a1bcc11f11620dd41ab8355124e0dec46a42fd823e22c410f821b05fa243c09b837506a62414014821d002e386417b82f51242190c37281e506d20de4493965506ae235409788fd02f204241828ecf0e920944772437992420dd41748353120a1a0c37c891b0a4a047c45884e105d20d4c482835d10ba218442b884d0e52206c33385d50aea24344849441089a245a08fc21f0436047c8a38900823f08341ba82e906a624141bc851311fa44c408f892711aa1a0c0bc88790a421d6443085519236149637d85b70d59148605592ef25e6245a289c3792b7e142e1a9890504f20ba410f80250a46087400b891b07b23d5479893e31ea616dc12c89272cba38da1ecc91b05d2087c28a80250a46087400b83d90576144c28585c527c659547f380b704a239f2289c21f004a087412985b704be3b8c4938e592caa495a285c21f004a087477c8fe504a2367c73d43d9843e148c10e90291fba4f8c1ec437986ea0ba41a989050a4e087c10e892106f223f413c83012052407c7ee8f470ee20f66129902686f3047c46a8353120a44c449386831242246c37f837505d21454291821b0b8a16dc35688570f5e4be41bc8f2d05be3d8a1bcc3751242246c37f82e906a6241489889270d0616dc35688570f5e145429185c5023e0f641bc411f843e047c1aa82d287b30d4c48280250436005c46a92f923ee0b7c12880b71cad0de6012821d208e551c1aa92a529490dd61988353120a087c1ba88fd05aa0b4c31e8927067a0f62174c2e9066218441a98905043e0de447e82d906720f6609588d486f30ba41bac35306662412174c37511fa0ba4493861512420d4c482821f0a2a148c10d8e19120209e448d85c50b6e409c15e8f5285d30ba4b2a88d486eb0ba446a8611043e0d5409582d885d3184410f8379124e0ba41ba88fc85d30f6445882e9124206640148017053e0c14084812f08b7087c77782b11d9d0f66174892106f2249c0cc8353120a)) (q (ReplayFast.packedGroup 6 0xc0418283650e8e185415e82a7057e3cc476682410cda220c2938e37015623723a3c57b06020c1400f811f10ea0904441895510e20c0418288b9043608f43a380870aea252a441c21f0436087417b914705ea1baca4f88ba90e3007c2bd8875060a0c04137811f043e148c10d824110e2510c1a68947228e22ea438c57b003e21d410f887110fe3d54129904290ff007c15282a31dc219b47264875843e08747f382a31e8921c610e80a5236d1d1e10f904105463ea2336c26f004a005c7ca457b803e09bc10f8025043a005c2bd90291eca136415780b703763c0a2bdc11f003e09bc1a9824106ca14540128523002e18541bc8527016e38e443c872d069a1712293c26f114e0d644b54379803e0d4c137821f004a005c12882b1058e39bc7ca845a86a7087c10e8fdd1e660ac47f940db84de0cc408f8361043e086c10e889d0bae036c45186ff06a6225426f837910fe0bdc17a86430dd607ac19788830d0e060c97491ec86f30d4c44a889d01b6228c37f811f0bae007c1378331004a087400b83010c8e4ee4441834b069a02dc7ea88a886a7036c451802b1106007c10f835310e20c14ab44353843e086c8a3887f060209e481040db803e176443f80db0056220c1a9837902fe198411d91110d66083c25e850b87ca115a1a9c279023e087c10e887105fe149a06dc0db0bb221fc00f821f02fe19841a9823b110609e48f5897910e1036e2ec887f113a007c06d823b0a1619b40bf857a8cdb21d400f829f0052005c438812f0212116c781457b823e087c10e9111065e220c13c852784823f72285c8950bb221fc08f85d7003e0a7c1378331043e087417f887106ca05fc8888677065e190c1ad88832c764ee4381889881b7198400fc29f04de149c28a88cb0c820d6446586b3023e007c22680db0bae25f4285888b10ea243444c450b8af623dc4d38985099e142a2bdc6ff11d6047c06485d70af60f64474457b8dfe23ac08f80c90bae15ec1ec89808af7047c28584cf098a25fc01588c312bd142e08f80c90bae086c489850b277d036e359889d135e23cc0fe811f0192268c38080db09e6204c39b80ab2ca5036e4d188f3099e11244c1401f853e145429388cb0c82047c137801f002e0d3428e806d01121d1cb1d857b113a26bc47989a3019202ac06d457b823e15ec443895b118623922bdc57b1146220c43f8899060219b22bdc11f0bae0324475857b12d2230c47b48eb840a07f447748cb8c5e262c4bd93f70bb20a7c359826f005223ac4b2889d136625544ba86fd249e232c4a2835b128223ca4a2c12112e643e40b8842b028608ec88e894492cb4fdc4b288ea92e7081c8d081211e1925964b28972932b473408f48eb823e22644d189ab0192175c92f88ea932323ac4d1498f8e0617ba4c6c06d02e1262e4bd8989a7ee115a4bdc97b12fa18bc28a83790b16148c13793e304361c347ff8363047a447433d864f131226349ea8029004a148c4c5884708f250441fe498d823e222c9108982931706fc0c593f093130a7c1378029002e04bc1ad802b079e4fc24bec4490d6525ee9fb86b312f611244c0497ba7ee268c44c862f12ef047c4d5923111d525ce44e8953115125b60648912928b460cb2c488f843e3b8477d82a31e051ace359888f128a2596910811e9263133c49849598e5255ba447c959128a1acc137811f111e22a41ac834d10ea220c0ff8241242a1e44394945e92b32514359895912a7047c4a988752532204c4b0c83310a525663598205128a047c4a7c5b7126b175ca8446b392b2253c4a286b311d709bc08f89ab11de0d2c49a46b392b225144a7870f22d223e437d870f042209bc198811f230216dc42988e1105e00ac41d88eb0d664a5a4acc94f04de0d649fb88ee92a709bc08f834b126d253e4a793f71131253e4a2894f023e230c9fb896292a304d409b8508929f253c4a893f7135525461a6826e929f2514015811f0bae253c064925e929f1bec1378331023e225434084cb0b6e48fa0d4c75303512526120951b23f125169fb889d128a23cc08f8989134609bc4a489b30dfa0d2c4b38241242a1e4439492f092930d641374945913a4fdc4d18989128a26cc137811f069a259c0559636928b02ac958494183fa047c015899702f6132c05581a922de480249cc11f043a260c4b389b30b7602bc1208e6a925b09bc08f834b06b224b44548937a302220a496c26f06b20d2c08f892d040a4fdc4d58935a302258a496c11f2402475c39c896b106e214a031c06700c524a62659556924f1c0c8cd4925815a1eb2490c4cd09e9247638493c4923722c40df491991e206fa3bec2090e120d643be491786e64d8a48ac0d300591d6e0c5875a922708148794911acaa1732329c49d2502194c14c45078086141c9c443d7898e17541eb490f8df616d494b490d83fe5822485c71903ca4a8a316c4cd2c5d15f610080750af745ec9f745098a1253fa27dc57d09f615ea2b2c5652ac911c672193a4820b11c430181048007000c31640e38006038a484c0032bd9241e00195cc920b000cae3490380065652480c0032b8523fe00195b691fb000cad741938006064a47ac0032bb523c6001922a91db000cab648e7800655d2471c00323a5237e001957c91b7000ca9548d78006424246ac0032785234e001949091a3000ca6948cf8006) (q (ReplayFast.packedGroup 6 0xedc2008d771aa2340c152804107021f243a2810f0476221a246c221279222ec67c839507120edc20084791a2617cc28f8d771aa236cc153853b107e1f14415861f0d3a1a9ca218dae844322ec67c839507120edc2fb840111de349c69b8d770436158ca0c87bf0fee08842468d4110f232dc1288ce690f312346a0859f04a636ba110cd2708fa11fc67c84010442362443c88410c064ccc2948d410b420c646d7825d1ad923be67c838908fe11f437981f3044e0bec82b83b7080235dc6a882df11de20fc6fc87be91df33e41c48d770a7e349a475c2df29fd22ee0fa81f303d207bc6ad44a98ac20ed21cac1f503e607a40f78d5b03e61ba427281e909ce0e540b78d030952349c15d823b110e29b4ab893ca8953349c37983951a0607a40f982371a6e22ec6c082fb0dd200fc15d84a90c5218f41b4834d0d860a5c6d78d511c2a549a377cdf90ecd12a637786e90d8a12a42434395846e1bcc0f982fb0bee349c1ca88dd0d3a4bfc6d9858d057a08ec28c8ccb1a2600d499b8d96872b041c11b88bb1b021bcc0f982fb19f210043748d2711ba19dc6d982bd0a7a22546bb95b3072923a60fa81f303d207bc6ad88dd1a4d238631b867691bb11ec82b8cf9080235dc6a888d98a7e0a8c44a488783ea07cc0f481ef110d17de2a185f69197011c09745f78a2215142fb48bb89d213acadd48a999f210a42158daf04be339a44ec53124951a862c185288cdb17dc2f98cf9080236cc6bb86a11a4d0dbe27384e906de4ed43368cfe895310a467c44258a7a0ac4a9a43959b5e1ba437786c51b6633e41c484e709d61a9c6818477113a0e5443a84250951227667c84e909ce326420e8874913313a4275856107920eb244ad45b23ba4e22447c9eb13c6130c4f2488b8a62010487e48879ab6332c0ac8d0291074e2429f91dd28b51f6e2ea8703231e1f6c2f64843819617548e5481d807e4842350c53b1086516a254c4a90d42123467046a18d42097c44144a999da3354671825309522072441cd1d0952348243dd47923d921e623c88759b1212a46cb47b382564f02110cd271aee35446cb82211b111e1e09b93048ee3266c55c47478e5a2cd42618b2c8e5b13142688c748d6700ac5ec466d9b420b1c690436f86de342c67882b119ed0dbe1b78d53055e34ca329c51f0a22171a0cfc19f1ad117deaec84868bb300449be45c3a79235222bdc62f2281147637e91e688b71924a394379850252e417c86e30f0d0c4637e911b10c21ca427742e59d8e094480e42e38b7e170447342e181a2034c45e419581ee584208fc653028e127a06dc1950d324eac19585ab038e4712015cbd317aa131c5f2401f803e09bc01580db11520d5c43d40db8056007c08f836104de087c012821b043a005c06480db12860d341ac85f7125e236405b817903fa02ac1718e5919ae078472d813105c20bd449540db84de0d5c015826f01b607f417240db805609bc06d834912d5036e015826f01b605e4172c35511f1036e08f8241019209bc19882e301b61b6c93889b281b7047c1b0821f0436078409880db05ea255a06dc21b043a036c17082e51f5d0b8e08f824104de0cc43c887b504cb09cc36c91ec81b709bc198811f06c2087c10d821d06223eb43da81e105c63f72015c6b301b61124226802b0d3a007c137811f08b6175c1328995040a18b447483551265036e06d8379005513662dd82052bf10de634e837908b7007c49e85150a46170c1378fff069224e21bcc01f04de047c4ca837908b60d543b8445b869609ba1bcc01f04de23641a4811f23022382015c26f0662047c445889d0bae440c44a802b126d036e359844b01b622744a9889881b71a7406d820503fa264206dc11f0192007c13780db127a268c1a9835511e50d4e05592ac81b71454291869d0b8a1bec08f821f043a46042db88532406205c41b882d014a1ce476490df220a01b412895470a3a3d4c16f865f0bb215ec3d9401f81b6007c137821f06a60d641bc90291eca1364157866d111d0de606d821f06f219b422d82b3058e3d1a1bcc5150a46171443a435384de036c00f8025002e02dc1a9834d09b21d1c39683791c71136610e84d886a7009400b80b7003e036c1a985150a46171443c906704b23a3a43cc5150a4617140128017016e21d606d837910f11d1e1a98241023d149e1638eee84cb25dc4c040db8a4e036c359826f0662047c10f80250436087400b874705ba386417b82f5135e1bac0f5832f0f660c9c132899d1ffe460c05b47478a4e09bc28a80250a46005c44182ff10ea1ecc1a5834d016e17143a3487591060bfc4aa8151003e0a7c137811f043e0874120826510ea00c415382bf1dc5220e00f811f043e0874441888712aa09e41208875057a3cc2443c883061a09bc0128017110e0d6405b8264917308ec330426581b6007c1378331023e09043a3910510ea16bc3c582bd04c9221e14f826f0a2a148c443835a9147193c33b488384de145429183651106229c1ac8967110f17143a380a51259220e08f852701b609bc28a80250a46005c05b87470b5e17141a6896912ce22ec39688e1041e07f44b1870324051d1e10f821d0e8e0af41538e3710ff3cc412c8f528e8f007c43a874704a221c612c8faa8e8f007c10f887f1cf915ee13780ab06962372293c0db04de047c10f821d0af6) (ReplayFast.packedGroup 6 0xcba6adc6eb1ab5332e66588a89ad319948014d638d86151c6afc8ab0b8915ae2b586750ca208ca53cc30114f10c862d483209ab716b432c4d5595ae04245a64d53a66212126a8c699245135360798095069609126a5c54726a617126a4c5c10b7e196266ac01b19a9218e084886286430c848b34d0f8406343a6a3d1531a8b58343544d419d72199475e4d3b81562c1a47bc70d11ed34de03183b29a6719b443a4d2f83ce455428b88749a570fdc5074d278dd60c7417c42b39eca3d1c1598ece9a4301440164d1d9c42426c1df90cc823f071c08f4d198b3a1a4c2944d17a436195c2944aff89a22bfa5feca9706062eda5e8cbd1156a0bfc5fe4d13a13a4134818909905063f3a685d4ed1b810a4e149832f1a071a5c2944b2d965a388267fcea90cca3a9232cc6590caa14a267cc5571ca533de47f8193832612f2678c24d19db147c14e45a78b4e13aa639cc73287d339e7cd8f7907723e0a671cdd91f360efc7bc4ce18b4214a266ec3890b993356011814e8e8f1d1c0db81b11365332e18f81f6996f1aec36084ea961b2c34703416980ce05a264cd04520f2199483e4c758cca41ca621c3bf1bdd2fe671290891c220ee470b48519f0a2fe44288dec97f30ee41dd8df097db239c33a4bd39d7252cc75042838cca14bc14147b993ce289c52b87b914bd2d2e77381591fd52ce604a82a904892cd604980b6965b05647894b0d82b23c12569cdef02b23ba255cc77905de22ac29449e382b229b24eec1ed03ce07024dbc6eb0dc619d24dac04d08562cca4d9c14f03ed26c682482c71df926be2a48429265926b647385c29357111c22949a98a9210a42e349a793ba0d1451c49a59ede0efc6e942c988560b224d1d4a31189268615f8f72933f221c05d499d8cda08ca4cdce490cca39324ccc8f103ed265e07b802c828b122c14b814512f926563ec86c4891b12344834991912e43ba4c5ca13295a29da4c2c475093d260e051802c92ff23fc25b496992d24cc24bec75505f6157c2c6497b8a7a36424bcc90709c9027e04f809b0ee525de3bc829892b7256c4bb8ead04a240324bbc25304be39821ffc5a707fd25d647f84bc89cf23fc273496b90b625a62f893b492cf09744b2c25b1d75258e0c983ed0145257e15782bb2041256e71f8f8704b23ce24abcf3f1c8e09647d1495589a2130c59049538322063401649378cee192c14c41698936491205cc04b02ce05a44438937017206bc379494b828207da4a3c5d72a1d25160688454928718dc16d494185fe57ea1bcc28706920de249ec4672b7124e60bd86fb068a132c94b91a722ad24de00f88870096230405c49338a7e516a497c06500c207da496c53b22bd24ae0d781f68267100c09948bb808e22ea48dcbf906062ac2489c68f069a1b2247cc09d03ed23de328867491e71a0c19e95d4837b08240c4834b03790fee6218c410b7631821fcc3fb07f2169c25d48ef83ee23c445d48e9869a2f0a087d52f1bb1018e08780628acb043c2b248dd821e246a444c10f111122ee08794309163043ca4148ab821e5872454c10f2981226608795f6912b043ca02488b821e558a443c10f29951826087860890f3043cabb4875821e371a42cc10f2af51dce08787728ef7043ca0a4779821e485a2a7c10f0a9d1d1e08792be81fb043c07e46f7821e22c2379c10f1ed11ba608788588cdb043c89c45c3821e22aa1a3c10f068d154e08787788013043c00444eb821e1bda0fbc10f03ed13a6103940d02dd139e08786092859139647386768953043c0d794308763043c03183b0891b043c2d2888886ff043c10d86b70d7a16fc89c852886df2d2c3a341f582f6588a0f9c0351a5d07be01a92e506fe00d49b941e98ef60e120cac01124c104e602380870c2d043e6d386f303e6043c0f48139044e0bec474819483d307a445d8db3057a349a0f4c10f1b56154c254866c832b065424093c908b2043c37986e90cea36ac1b782d70aa6284a0cac8bb021e36ac09c8d03032a33e420084e909d6221c0f48d77091a222c16f87bf21da53fc9d88d8083d3043c37981f30272089c17d8475021e1ba4379867b1a06065445d8cf903d207bc273842b083a06fc6738875033a2d241818b0c832b07d40f981e903de06546ad419fa76a11fa0cac6f303e6043c2728139044e0bec693819511ba340a0cac6f303e6043c2728139044e0bec6d58d270a664fa415d93270eda03943a193f31a9a0654301819e89cb043c6d58d270a6633e420084a910f2139408382bb0962121444a85c289cb21e42548d2709d2139c68184e5057a0a8c2fb8d5289cb043c6d58d2710f212a437986e90cea14cc67c840109ca139c44a8d7d0cca284c092812b14e62b4c2628ad890f312a40878dab1a4e14cc67c84011aaa357c021945b0f921dbc9ec93451a8d17de9da847c895322a4693448d88fe4f246a84395877e48d2110c2270479067e6a280e51a9a0b3414c41959a8a0434074819e821f226408788bb091a06546a582a31a310656246829f021e33e41ca8389044222ec0f984e903d21bcc27393b508fa415c4208d1905f60ad46b183191a7608e40b9819504a23372246c10f19f20e541c48d71076e10049b58d188443043c67c8395071213a427393f1003a360427484eb0951043e2748cf9072a0e24273848d27e2039411093c91176)))) (q (q (ReplayFast.packedGroup 6 0x414271cce3921ea39f2564d2b115910d461a882daa02318a431c8528988740446219000a1170b549ae82da9bb707ac4ba476986161da4112469b8b521a6a1d6cddb0759422690385cca1033e4c14c507d885a2cca7efd12520f90b0e7ef82c2a0fb40841e9406780ce0f4a0b4c169088d40668648f9904be3ada73cce792c9e094480c4889843a2222839c365064213aa82cc1e7222d412e1d3806aa093158469b5043879201aa820c0c921d537be1288dee875f196417d43ada1660eb41d7856905f53fee95d8e649fef094c9b590009cdf3fec737825d04a63fda81bc25320013fee7fd8f9ca06b37641de8f82a0632cb412e810ea05349e41a95027884202ea3c6c49d0f1a127a812d13303c64ada810c4eb0aca1972533ca672302298a7a2c65905ed21c672688711e89407e21584569cff16dc5704e5d8b4a16a41a34e399cba3d8a310c6211cfe38e47b1501d837602f2809c36506c60c8499f94ab21ae13ac1798ccaa01f10b405e500d9f260a72031c19700c538ce02e91228eaf10a42e646219cfe38ccaf441ab868a1bec2db80b109a606ac3ab87591066218492885e88c37188427f861a925316dc37d89289ae304b46b8500b84a24052801c95f1dfd3ffe22485cc92d725ac23e4ffd85460af481f4ffb9e7a095c7b544f5a2fa13d27fcc44901793fce2658a509fd30d047f493f89fe316dc2f54feb965a043c15d82531dd13fa636c85249fcf0d042db852521fe17aa7f2c0ff06593f7eb0d8f6b05723e7a4d8c9b11ead0b0e7ae90450586418279acf93053539fe73f8f5704be411a75cc25b1d89389675c8e2521993bee7fe908092cf147c77d429385260eca4b2c9651e6a259a7ebcf9d1f9b3c4c157903c9f9314cc2ab920e9e6b09841114e719e6a39c27dfc5d70baa2bb2149d10b0ac906360c682929f6f06e40d981f69ab71bc46ad4fb58a1a4572742c29b29462252385c70b27753a0646384468e9f412c3a78e8108063a12780cf011ec20abc8124fb18a8e22ac35b85c49f5f17c442d4f95a9be3e4e07f80fb03ed0ff62d383fc9e873d0ca0c4eef8e123bba7c6c62f2b893e1ea5188788b4f168c2d34f85920e51aa07cc0f911953dde28693609d03412c7404e2d808638b27b8c6e7088d3dbe3828bec9ed310ec9a594209ebf1c143644f5583ce111a788c3cb1355066e75b819b1e2133c637f95fe86470c8c6784f53a4224262235c03d08d538b601d803f1c593d1e31885588c1f1bc4376860f118d3d0e7a58b3c9dfb1c1477e4bf58bae2fd277dc5110b891ee68639097077242b219ec9e70f720cf451343879df60e1c7bd840b1c793bee7208f7708223e3233cc4ed0cf10dfe2e0837e91eb09bc47a472d899e1cb2487c4c7121d223637f888c8c17182c77d4d978dfe365a49ec6951279244e3848912935f0f3c4d74f3f810a020479cc01f005922de0fe88b6929b0dc44a64f378dfe4b8a781c34b1f2520762ab881c85830b041618f029e5b026404e877290c707ec4314dc79b8e086c17a4de785ea0bec10f865891c752644714a97952e2b645538de715b53c7e00186768d4b008c0c886a485570aac7828f6b055e40aa78dcbaf16e22eb45b381d316f9041608292a081fb11fc07e93f09e1f1bf493d4d179a2e13aa1a8c2d706a20a7277ec8e717da1adc2754efb863a0a5a777c68d09d51b2e37686ca91fb1bac47e4ee79296511c8a34de985960bd262bc5651a6d211e76b884692ab3f5c8638f991bd2425a0b0c16112aa2ca42628c569dab09bc0e181c5008e23c2757ce4704aa3cfa754c25b049e399a752c1eb0146226a749ce7f1eae09447f44329865a06344bb83289d1f3fe474b82511ed93996a9f8e8f1cca093c7224e8f84aa096c79e49b38de626ca730c4d1275d11ae0208e26828f051c2354df3a01e540c75b4ddd84a2400230cc61904ba18641298ffa9b9337cc6ee43b584a63722033c06702860ed272dce5b1e593826730825304ba3ec26f9ce091be539f67f48f5704a6411a43ec87d1e5937a6021941e9ba7094c12f8e689b9f37a46e782571ba537a6129825d1bd139ee16693ec9ce33cdcaf5825504b63d0a4b3ce4512ce3a526d0cda111b538261278e089cdf54a48094e6b811e55fa730cf1b04ae3c7a72ecff1049e411a72dcfb7049e3f3272cc897005a00240b74e538b52459a728c05500a63f224b2d07b12ca3e72727ce8904be3d7a71fcdbd1ba2097c7024e3984b63a32719c25d04be39fa712c25f1f35386e72482591e8133561228cd511513866aa38e1904b242d270cce3904a6396a70ad05f0f9a3d721d8c1430cb90c7e19085651c2a0c7c1d84e178abe197270ad167048a145ca574df98c160b526f8c6bb0b3a172a6f6c64f029d379e0e98a9c9bc708044f24dc78cb20be26e2c659229d2ede17f8c0c96eb0c0c1828bb694f31c048a292f09317262c53c830516e929e653c8a889b67008c1224daf87ce16b2235c46b093d36ae1c484829b4f15042e34da1809605c26cbc7010df232c26c9ca9f15be2b740e98aa88a7f14ec29f92c91f55340e2a186b911151a4e19786931a0536462a188790c8136262a093772ab21b0435d888a8227056408944e789ce13aa49cc5b7127136062db92d28cf319e426884c3168d35f637886e70ced35de3498697121123f62d688fc9ae3046c0164d6d8d26) (ReplayFast.packedGroup 6 0x3c1e26684d316093b3e79688bc9d5f239c33d857f12f1211e200884690871bec4214d0f860a343a5f1d2bd05811cb63968be286470274191418d87963da2014c0290319061e05981869d530d2c8954e8f89da43da697c34d2729340e20f939a99c307b46974997843e265a63ac21d19c105163018144957307f48da48b786c222da47ec6f111f9211e0d98846920b1afc6814899843e2ae2254c1e30951146e2a3890489e747cc48993cc8387070c1d1842d0852107c00f94a122a211f409682d50c1a146caac8899288615041e883c90b3a168427993b52502224c14e84a3065a1b94b2f44f38be233dc4ba84f3211522661d181c30852454416a851b089210b4a7e829f089e10041db85af1cca4f3405f8c75113138ce719823c96933aa45a78b5709862d220e1c3a3085a10a400f94a122a211f40e1843525760e8c678c42d1cc9070e9178209205a413c3a4965502521b940e1955912ce0204a03917b209611ca63acc752c31324e76782c095932d445a68af311ab460458b489999e22b2478381fb1132235437d89350bae29649ff87ee91ab32bc8148a5c9133324c65a964d1965146e2df85c112261c2489994970a36079446a889898eb4dac63a49a193423abc747489383d607c44494f07976227f45448b9b175a0804b264c7598ea096c67f41c391e2070a770c0ab160910d600984349da304a408c802c9d634d04a4e4ea9a11e13442628cac99e32d4c5a789e924422bda5b1c59f2885234614c8fe5052d196eb268b608bef488453b44f383da23421d1c5cd2a9613cc678811b025a173489981e703ca078c75480bd003e4d7c384865b0ca617dc5b183a3292e3c425b1c01f118a46f21d1c5cd0e12194c1d18b6306f247ca2fbc4f305aa1734229801f26be1c2432d8653087a16ac8929025211655242fb4c7598ea41ba731c25b2a82093c2018e629d5333c409584f28937126c0fb4cf185b613ce75884f3020e24442e685af2a9633c25b1cb630dd61a34229886b205d33c6509913303f233c438091431d5224d457189ed099e02c442a4ecfa8660ab2758c4f30ca617344898d0905592ee65ac950889e740142794b6387a6114c22083a12041215642a81d52ca1196e2a490e289e716bc2e68911058213cc32d4b5984063ac232dca13226644240fc8cf10e02450c8e584f71d522d641818f37259a4484110c56f00da0882279c2c10b9a2444899910903f2079c2798549177113ce50985af19e21c042e687090b8e524c2cf88ab224a196c8af84f31022204c3fe883316c52ee62e68bb9122647ca5b1ca130e023c1c5b18ecf23952ee62e6913303ca078c896914517713b3ea3083931d525934a8489350b9e111c5b04ea99422069c5b44bb98a360be24d8c0af13ad26867548e8e858b130456a42c185820ade5dc82b713423b4215bc2b9056e3b82160c9b105823d941628ece80ff01fc01651d3810e47aa8e5ca99126a29da8e1cb4f099232928dec453234f0f24223519b810208bc0a48740a2fb133c2608b489e0f2d7c98c8bd69a3334641964bb985760ad415e8f0696b32d6449a8bb88747007c1d183d2a2f708dc8bac05d046545be37294faa127424c17a406780ce05ca8b6cf9305292f8ea668be2a2c717542eb8a80a2bf4f6c26084cf160526ae4d58456a2bb275c2678a0e8c17182ca628d3293570f0c4d550a5836e06c4379484ba14a212c7c0852f1ef941b60f584a29edb41b44418f6c84f7191c09a827aa2b3017c1e59408a05f11f48a884728e8b1d140864e739ce6102c8174be398f613246534b6396c64c645f151578d6e1af44455151a9ea121a8a6c6d922fd452652c9149141d34ae5058d2b1379423e8478cb2a29707fc27b415f8406057a83ad06d080e41d28a1d14319e1452652d8a1b03a628928a2c85b0909450e5eb893516bd44e637f85ec99e3284c5b38b0517d62f546788a0e8cd71c0433551258a363bba88dc0d304653dde9ba8f770a8e56ac8ac8446a22f46a43549342983f216c420847c866b4c5419a94ef16510cd61a18335183d443682b81c708fd29ce57084d114e53efe7df9508a1ef365c37e87031969260e4c184ea922b034448a50f59156550c27550f39f26226228dc6e50a35260e33685e09127028c44943a388a60e8c221843b1305438e3ec86c8a14b212c29e853321491c963929410a0d3102c2089068a17b1b948714ebfa13e3afc20390bca1df00ac5f750eb84065932872c18b097112d620f80208203040425a4e4386c25742720ce4329fd38d672093331c69438e37586f11a2d43862b28528a1b33db4768819d1c75267e0da899e9b7f443470884151b7d435e19c8345183d12fe47f84be80c70a4c00d801d00c5431e51e80ab165d43060648353840a0d4a85bc7012286199e3808666a0a719648d848f9813223e244bc0b50166225a6ebc88724ad056e120815a9b9f3804829904c97f3007406a8f9290a32fe442882531bad19d62bd86748d3701d410290eb287d058e2108162864b0c9434d4dc99b9e3722856c14b215942d610291fe9bf337e484550b18826383a829c3bb20a542b606994f688e311c459e50ab899a3c3a854c5ab085d3fbe7f790649d4b0bdc17a865903e2167c752509383e23a92848c1fd13993ac610281ff13712b267588a7315c227445648ad8a11f132c6524e7daa46)) (q (ReplayFast.packedGroup 6 0x457c165852b1eea09446734893832203e4033900f08aa115c200841f048e509495d85470a8215242d7889300be28640444893a6e2509422a85151126111c0f686f7090d224e22b84010b9e224a50cc047090d224e05f96191126246c7ba8a191925224e05f86611771091e2a385410cc2152428685af047a21d49a18e7303da224c22385cf017e091c48d8bb996b254246088c92848f317c5dc8c5a83231504286820d032208f42e48246832303e422b85c10a8e019c8078549010601f40c8820d01f2115c20f84550a8e152428a88ad0a2a14444a284470de21bb493f8193205d064610684550a2a143499a84430f3639640c8809d2a9e340e1ad8e64992702fcb0c8c79a2be220c1288ea0985731e46498a1281f34fdc07c48ef985623ba63cca1306620d6c2f88b49169631e44f48b5316ae57bc5a74c7981562964530941d14a52d2e7448ec3057a391a477c1fd015645c23a3c349032d04b62ea85d71735049e659925f169d03e62a4854101f2020402e823c81f3151c2a480f90b9a11f4a5085410cc2143447781c306ca2d2c042812d07a608f48918127268612646938746969703e42e685470a924544a5085410cc2143447781c300ce04bc1658b4b07a608f4439912296974544a50850d11de04bc14f8401076e08d4295461d860640e2295c52b017e344c91a96190c3923ee5a58dea81f3151c48985470a921504330847d090e4544033900f0b820e8c1ab85110a1a16bc14d91f311de03e421a83d31a06198447d8c7906d6457c5af8241177931e605f8f372c32286615e900a91f7284c73c88fb0e9f0e1c3a782a31c5d23ee5ca8c7d18f23cbc49a48ef810e23762e4917b0479224e2a085491c3d1d1e94090910d51068681281a089d31bc4b128446848f444443a412787a645d42248d4680cf151c2a085490b5e4fdcb2a85cd25d6107c0338ea90a1e459c1048515024e11240c3824726e2237424381ed008e06c4044922f00be3dc2123cf4909d1049e11a806d1d520824b2a86610a2a144428694cf08aa020404280871daa24641aa83651a12424c4498c850e8e197406184eb0cfe049c12383610bae445c74785ed161220dc41687391d9244e41398a19048228a2449c06d0cc2145444988ef0186049c47d85d7222e3a3c2f68837105a1ce47648273048244e44df8a2b14063f545145139840a437a88bc5d7152e445c41b882d0e723b241398241144a080486f51178bae214c89c8cb291f71984123d44d017d049e330898b017d019eb2a92eb0b9a3aa420f820927ee151c2a086610a92143c286823d048e049c22a83d300ce45d40e183551a8d049e28a85110892061c093889f205e062c49788b4913f145428692810466004406988fb290d049e8d484430756445c439889f10b6049c0284f4980fa23026f6c8591bd9336611d81708a3b1bf48ec851c81d31bf410184f710221ff4a30884d0e960fdc32291b528464f743c38cd91e9201c4297936d01d253e28c6c81303b246328ecc1d9254d46d609b929c8afb03242eb857c9ff7594c39b881328e938c62cf962c9c533fec4b24e279c5238c41298e2688d738b42354f1f8e0a0b8c2df8f1ea1a346d486851cba09a4dac7ae46cb8dce1b2a8e1d31f209d46d68da947d213504a609481bf009a11fa43dc35d019221ea8ded0e701b946d6208840f1d7526b62a089ad26ed45f620788829217119c48587190dd6519a8afd00111063cf2857c6091a2e11ca2adc55b29a242ba8a2c3a90945057e380815e99c753645e9825b19c539d602795829ce716848f98249032221d21c5c38b00a138be7398411080639d22d4c5a90491066e8a28e2f033545167828e95033a41da8a1c54507213206af38c810b6e31f2812d02523853f668c3955912e90c963bc832509d5156e2aa855b1fb1181672b85571d890ffe43383ff0d8915a624b85690c0a1972892c8c102dd448636b8668a1ef4554b0988a8a1af0fd42234ebf8aca0eca759c5ab088d12be75f8eb3095d429e2eb81ff2a2914fea3782da82eb14fc0ba50518c6217047834069843601a40164d1984de3462816d033214e428c7e8828320a13c1e13787d91ebd3b9e0b089a0894b42f42524607a28e46c437286071dce0da25eac68f0e252bfe57f8f0720592bfe5ec8aff17a92ca686b8b2906762c4a877c3ed085d432e3d38e5f0776256a2bdc57b25fd424624b90f49f631bac3718fb0a11f55a4837cffd2c311eee28c85110b1a1eea827d1a9047940e66078b0f09963022676c31919da51da816cb0b099e2fba264d15f09924f6a126d3010496093434a84b6a05340e486582b11f31386e2e6935f21c5374e1308e488d674e8c3598e1a97cb15249ce46b39ba64e8a191c1f71f260c8a264c6b309922f92812c4ed22fa068250cc647143140860fd90909cdb094c7364ff58dfa13da7a8c2531fe93cbeabc8b59165d390e1008e42823f4a0408f4def9bde376230ec83f26d61f143e0882b0e4e18747d4931d1ea118762bc85030aae1874797499f817a012c4cf4fe5812203527b4c5bf08a53d96888905901453cde75e8e7705623912015c02b21dd321626e84e109c63212796c4d1099e2902396c9e513be13344f546b3a2be2c12355c6f90d5500ae359802b09822fa21b7c72d06de2cbc5a884c716893c4623a84b88b27106c358859310bd) (q (ReplayFast.packedGroup 6 0x137c26e95b108225512039c4071b460f72013c53b004e01cc4374f4b9e960e5a8f0c3b9072d439623390e4a3bb1b7c26f81d103be1b5426e8c7114a20f64651418d884206328ecc4e309c201541dd839887b710141ed51bf808a2eda1d8d16720fa22a428b851f02820ec2892c2e32a090c8ea538bd70b762fca032c065045e0c8a212c6a7084926660c4834b038101fe090807e823b007c08e816713310346103801f03e201640689124a36b007c041807d133145fe32586769b4301146d051719212447217ec08705f9457e10080ab02f20ce406e815903453b2e0bd8ab88a4f16dc8bf42b39c4e096412f8eca85630acc1588f15055e40fa158c2b10a4d455e0848f049fbb4f3c1194ef7964e307462f8a3711862e2a779d32921513b9677282af1fb93bc615182bb1dee3bc41dc8ef2a2a30a8c15d8ef69d0b0af478a4bf99d0a008c5fc5145940a2f3c57e8bbb11862d7289cc0ab16492f1e1008bc68a031c3428095dca26f0344768512f8c5618ec29449798cf6161c4bc50fba2d2114a615c3b7185526661038998a10705c40418e58a0d3193c9515021a1f61ab2088c0e7054a044210dc5470436180ca3f85290d6e1af43364f7387ca111a47ac20711e9000e2a086710cde160445580031abd3b1ea2b90209d3b019c8464e63809e185a726ce4d1cc63dcc12f90829cc7096c1308faa9c9b3934763825d1d3910ce03e816a870f0e1c4d08e6320d210ca368c6d10d594486b0c8f5ca22f01f40418952a0870f44821510f8cca3c52086c159021943c629c81f28cd7191c33550dd80fa020c01650db8a62493284bc77b0cf5095e12b825d049e3bb212bcedf04ae3b2a7a8cf512a59424e229838908a941d690f8a62a0d341a483a50918a624e9a846c59f083e171a30fc82b0c3d3d46878825d1ea141f6a559072a0ef4fe42db86fb225d05de0bb912ca0a316ac4548e53295605a42754bd384aa2f4a13ac5d704e93d1e8288f46a07316dc61946d18da24482813d14127a14096166848a92c702e41e7928f267604ac0ca4025804a258a73cc1ed1cf1408629894e88c0f083430345a98b5246fa383c70710cd05a637881689eef0d348fd46578cae4512235c37d08d50fce06883f29c8307fc810492b836a24aa19ec69d067905162a18144967b57947bb49638036258a339ce41167912460c5801f23d2460c1f2844b18c21bac37186ed21ca562462c86fd08b2119c8058a35189e111c10283930ce6081c2488ab28ce7313c22c801f239e41240fb854f10da02cc55981bf07ee11e43398c5ea017079c8e78914875b0eb49404ff383aa42327eac8f904910406080842e8d4316243504fd18dfe1bec6314fb38b82222c3bd8f1e9c931b4c0b04db780ce4e726a3c6fb1a8d1d1e7248f4104aa3a6239dc3550e8d0386070873b131d161631985850cc100be01780b71b6d3dc687c93de9e934c6cb294f2f8a8e17123e5c43b0f953bf61d495ce8c3b2d2430e8a6c9dcf07b40f381be9dab3b7444c90b2995b19e4a8e4c0ba212115a199c333064d2ede04b902696eb13447f9460f8c1e111a56acc0b15a905260a482f4952f2a5c5ba8bb68ee30cd40b09076858b1dc426682c4981732b41818c0a8d0b1a1413f925282230104088910f21f906162a3915680ff081c00f81c1038a05b40498185008a01fa246c48d0d253b0e00f86f711b53a2682b89369113397444484412a9939e60f58cca8937126c275461f8a76187a739d4631df9224e2cf88929c8f0a7c9aa82c09c5f122c1604deb85a611ec16a4d478bae16dc86e4d2785960bda32cd38f0cb11e5e38687969a071a0c37e84c321b646e2671d0bd0939324e0f381f102dd31ae090886d226d30ae209942a977321cc8d441138576044a44fc53d006a4d9a449c5490846171a3e1d00f2caa4baa390c0910ee519d6022907c822b04549a044a985ba0c1a086c19d021906560ca8059002212a40da86f28a7f0114a1e8d9f01221dcca12410b8aae1f543f387210ede208c11682250602042a295cd171d7d145621080bc8a23188c484450d8dca59a2274c01f002a00749bf891886cf138426f8c6a864b3ecc1298fd0848f1b1433a868b0d1224220c8c7c321f905a60f8816881f34bcc22a4067a7ee091c1b181e703c6064407c8457083e115403385490a8e1454288915108fa121c192942509d2232c07192bb2116017cb1a832c864b1524288854701f214342a0845508ae107c123847d0a5640bc11e8325113e4a0499e43258a8208f42a485110a8e03e4286845508ae107c123847d0a5640bc1b183670b82019c807943910e6125c1928bb88a57079c0f184bd08ce1bb42239335209d091e0c880f908ae107c2e084550a82019c8078515048e13a411e822f0a5614fc4498013257630ac3698d711a0530ae95d8541047a08bc07c8457083e170422a854700ce403c2a485150a2235c4817889f1dba053422181f7288e2ee66718ee69433220c84b48938b8210042a385410a921454288812f005a245414f837923e6258c8178edd0596338c59481611ed914fe2a4854722a114ae2a38549090d13a62a385490a2a509411a93711432245427488e2848f064407c8457083e170420084550a8e15043308067201e152428a85110b5e091ca12823526e24aec4498c2b053e14fc0238089122a017c22386e706d2) (ReplayFast.packedGroup 6 0x82c1c88b3a84171374224820b165e0e460ce8d788417137405880af13c902b61b38ce509c213741058391167e32142248c6d015a292a1c8c4e309c2113c2268b3718ca02b4521420b86ce08ac1cc840d038a138c270844f089a595410585cd18ca211c0df43678732339427184df09c213741b38c4b189a31142258c3b145e02b458f831783160c5a1b3c399045633ec672804109c6137c27083971af206741c88b1d1642239458d840b082a35cc6bd83f10a8e4cbc35e868d06cd0e5e1158ce50082138c26f84dd1af20e5c20b8c51189225c4ae0818b08760ea46b9851b081610bc61f4417845635e41cc8ce509c6137c10581bf0316311c225843b187a102c6b94397845635e41cc8ce50082138c26f83972caa082c0df81ed0316311c2258c3d167a10546bd439784560e64a068ce50082138c26f84dd18a231244b895c10316105c2a38396882f195c480422b8732010427184df09c213742a5822b08a2118c20b8c51189231344b895c10316240446381bf07523d5220bd40d00820f0c20b44638456503427184df09c2082c0df818b08c60f0c2269169261e320a231c04109be13846258475094245a2228c22b281a010426f84e1083a1f1c228820b037e3b5c0c5844d130a312a228c22b0f8e50340208417930a103626f84e109ba3254204c18b05d708240df422b99ca0bac115439189c61374204844f08922cea175cd01083a10040208475071210240ce8d991b16105cac6422b8082152c67293d505d60f0c1e68475072232ec6618cc7269208aa1c8cd011afe06460c887d12b223652175c0410a960e4423a801705d634040ce8da485d701042a584e309be138426e8b1d16462c7c59082eb07521f1c4bf440989c6137458e844b16450e660208ce508f6345412f825b04a235ec6b093e51a710e5e1cc8d7a86cf1144b2a843d1a2e2c7a115c3970322333a0edc5f901de118a0dac0410a8e42320b1c3b91e9608aa02ac59d068d01060ed8ce5008210ac02a8db106ce36b46d281b51b0e058cacf8cc882c701043e38d7f02c634046d884e3272e1f543b795991a490d9e02087231b51058e020842b12c61c8c6d8816319920d9c69695970ff21dbc44f8d5c86cf0104215896302c633246d885f509be13841b393a11afd0d9e02080551b621f1c6c38da5036a36b20c8c4e309c2561a0b1cd9508ee01060b18041006e01546d881911b49058e6d880551af635e40da8d7303b6336c243816303761352020c1db00aa36c40208cdb1af635e466081b5237e35ca0dac4091009046602d805912550106206801f00aa15246da8ccd00823414694804306ce362c04b8163035e06d408c86f6808301546da804106ce46fc6c545499a4a01546d88043032306446d6440d83b610340218cd289ab567468a41918a760642206cdb10a76076c02a8ceb19d2064620781912b250e7601b804119750d9e1ed8ac328b1076e0ed8db10b8e00f429a841321fa1f1440484d50a91076e2e3840d0e2a076c20e81dc83b7171c20681db03ba36942e380551b621384353841504be0964686939910d21c1c30d41dd84be346a0edc40d0b8e36c40ed8d852b2e1fd440384d51b15076e38a85c71b62138426e841d0f8e076c0ee836718da10546d24367893e12740f5927683bb1f1c0ee82eba59e1b9448541dd80aa1c1c2e38db1083a13840ee82eb1476293c2da8a4c85d713841758c6f0d4e1522175c0ad168616d45a041dd84165044371871883b7107426f84e103b60d9c2dc8c9683b710743e381db093e45bc24e41dba5ae137c26e8c7118121054ae78ca52c922b3c6c181db0fa21dfc12f95971a3d076e18181d103b61b54270839f03ba0bac1ce929290d3119c63747158732171a206cdb1081a171a30dc4df09c21374ada8c6c881b103427193910fbe2024ac9854984be34a21cfc4e309c20e7a046c08d09c6137c2a445c780aa36b22a4c40b2b1626a226ac4152b250e6612f8d1486a3138426e8351089a47742338c6c86a3138c26f84e12b523192039c3b7072e47646cd83d1198d01563e18ce500e60d4402a859f00ce171a02acdb100aa35d429d8073076e21a430d83518b5e1b7c27184df03be1b5426e841f089e11246438c8d190a29143f790e5167501562a4807300aa42346c34055879a0f0c1db8d7f0a9210a49ea84e309c20d441cb839900aa333a1a8c4290f9e1f74ad18db71a7d01ce43783510f8636c40338a930a7601cc674840309aa24cc66944d589be13743df87c50fee2024ad1871509a92a4e03384df09ba336c6bc840b07ba1f7c40484d50d3a34549e682511a7121be1a88e9d0f8636c466f8d731b1621bc68d869d00ce4f341288d3c9353137c26e840b2b1d1c5666b869d2799186e2e6869d10de362a1a8cdb10f8632e474e8715020e1524270842927aa560c00a861b1a5a369c2e695e30ca61c14a9b88a302e2043c6888351057e2a4a30dc2c712f61dac41587670fee10a42a489a90b9a4e7434e861b0cbe578c6c695a31a851c5638a8e7519a11c5621485490e2a33bc9ce825119e532e63e18e75197233bc668842904a22f946794cb99b621f0c74e84290a924f5426f84dd197233146d18d1b23c634a2662c4df09ba331466691e3881656b26d1d5991b0e1d9c3fb83dd0816369265cccdf19a632e4acc87670fee568c9ce8cd690df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48d44cd4017800a04ec1af8811101a1ff438f918908b500362a188790a51001600b80050f8636b2002c005001a15840208073111234941298d3e80e700140ed800c800b00146bf400d800a35fc05681d7011a36a46928d951ab2044c68083bf00da005c006809708761084039911107f100361df803709c6137c270818d106a0e543df87c90f821fdc3f8872f0e4e118422f800d00161414281807907c6449c1828d56831b36140e881d2811b34946d28d5903ae02b40208da9077e06349b582bb0119063600b84010806103c6c387cb1b5902b66ac8cc903ae36a42988005002e35fc69283cb015a1f8c3b7938927d20ad4680853f1ad502b600b80051afe06346c395a307b602b20ebc0411aea152c00280171afe075c6ba418d812e06320edc1630081075e1e182c883a31c4456183da832b0f2c02f93de82c7150c2b0938081cb0a7c91a40738a6200dc1c287c10e4e1f1440487bf0fe2005c05286df09be07440ef86d509c213741ca829f00e6118422f800b01ca140c9b29611293a15dc0cc83d91072135c12e8d6e80e7005c0188d6704ba074a002c073000a01046ca808d88f23402039c08d00e6058c6d440ad9b5a19d469f408d815a35d2039c0ad1aea005c0398421032a02343e787dd1b5a0f6c6c3408d8ade47641cf808c832b10b400b4055918a150c9bb80550a5101ce0398dad032a005a039c23b0ade02b46ba81d7000a14dc115840f03b620fc3df87e706a201ca115c1d7000a08ac1ce83850f7e1f9c8ec8ccc8457010423c8d9883b7005c05286df03a2077c36a8c41145a47242f741d7815a35d41dd8cc883a7005c3e18d9c832b2444807419186ae441a056c041000a11d46ca4005802e010422c80050a9611ec21582c91a024f541db8191199100166ba80050f7e1f9c056400589be13840e9958d03b6118422f800509fe0e1487e83b70776100400b80411a0233246a7804b0aa60b3c05c8195132d074e3f98597015b47641cf91e1011b332469a82391b51005e9fb84df09ba005c0e98b4519ca02ac5284017802e0df4020808d015a1b4c1f2842f003e151c7d88fd9096e07b430088c7088e06d423386db03ae138426e8c232b42292c64d9271173d06d62a386bd0b7e4382056c1d319ca138c26e8b3b01562912046c4e309ba023463484dd011a31dc0e98b2f008206d430d84b7273e3ec47cb80ac836b137404681d3165e01041f8843b1c6202b496d84e109ba31b44c080410c3618e407a81eb0949023602081b51c620232056c0ad19ca341c0ce8db483a702b402081d304560714150845d27c50a86020822b015a071436183310b5e184436f86db09be1b5426e8ca3194e1ab442f883327f108ae17581d3003e112420080ad002e0df402084df0daa1374a06842f087e10ec1f2822b07ce31446518a510946559c94090bd194a30242a185750542387c8da8ace83a702b426f84dd03a602342048c7083a702b40e2804109be13742a386c30b9637c42cf91ab03a50bae26f84dd09c6321c0c582eb015b0d9c9fb80ad0082138426e8479036a12dc25c86eb03d64a8c6368fb116d50d9e9fb80ad19ca010427184df09c213744c98479192a321c1b381b518e22dac6518547072e582c09291192c9211a432086f10756082a1cbc0410a8e137c26e8a5108f2138464a86a9181231442718c87159e01d41f08ca50c4a573c77e83ab18ea4a3c65f825119790d9e26f84dd27ee138c64380ad0892074e63881b5802e339420384111b1502b60da808d020e010430884df03a21b5426e847906ce1aa49fb80ad0876573cb24849d093e1bac0f584bb181232949ac8ace815b06d4046804108f20d9c9fb86a909c6137c26e8c691806321c4c39301127a30840e980ad19c5074e020854303a502b626e84e3036a0234020847906ce4fdc26f8c872602308463483ed127a261c3548c0307220e9c1d28d71120e40440564391a7ee11521b3d3f70457137c27084dd190a31b41f28c9483a7010427184dd0c7e18cc31c80ad97ba323c0e98c90811b005c6728413082236d200bcce51aea005c200804108f610742148475015a08ac12f808c815b137c26e8d8b19fa50046c2408d87ba1f7c3bf8cef011a56346cc4017802e35d40568ce50082152c1db932d08f634046648da51b5202341de8d870f8e35fa0eec70d0cf5005e0208d75015a0edc0ee841d2286005c1b386710cde18942d3890886cf02b41db8d7519ca077420e9143002e01042a5847506ce1f1caf18ce30722369420a8dac8723138426e93f718d90d9e211859f0fa63e340c241dd808235d423d8ce503ba0d9c11580411aea11ec672842917ca0e5c1c88d6504b6346a1cbcd2904b635ba1c8c08d19e60954782436783ba35d4672804108f60e441308d6483bb35d402080ad076e11ec672836703ba0e4612f8cef011a34a21b3c04108f60c5c115c22b1b690c5e9f185230006578a115cd07011a363a105c5470d7a16fc35b852a815b08ac056836707220e8400f8449062e33941cc820b19f601046bc940d10d6195c24f85fd011a35ccad58d7b082a186a1c8c31719ca0e6411583670416138c26f84dd0812321a18bcce5073208ac1b3820b09c6137c226844f2caa51c46bd83171912319c2da8c8a841733ec271820b089a113c1cb839116550e5e27180b1015e2782105c4e309ba) (ReplayFast.packedGroup 6 0x8342fc81730aa60f8405c934100590f8602f83e0817302e405988c08bf3004c6d042dfa44a008610683690042020c03e86e3221209bc22b82df1cb2008c2058b350856154c3cd926727e1102e4b28335813a399216fd10908aa09bc30d4021804208341b486e7221209bc82c8173102a04fc16f931f115a04f622a813d08ad0b7e10688150dce413c82c81711c3e013c22a845711b604f61f4844681c724542054021866a08341b486e3221256fc35a802102e2416488881730b9204fc00c87bb1ed6038c196900d20560a8c732804b016e02f404b840126d641ac23d82d5097a1dc2071d13d01c608f4af1944312c9038e31c88748043038c00c8335041a0da437186e50d6a054411d823500fa3dac2fc90791f9618ac209816f1e0a04f415d8849103a1dac64c87a9060e0b7c8158603053a008419683b3072e18e6aac89648c5709bc0b38dd71d9e3992071c20d06d21b94137911902861f840b7807d01c623e42a98e648947318c62d8b272836317a19ac335041a0da437191090d6a09bc59494a500da445c91d862b0c72269c2518b23068a317231ccc61068a2c92251c205094518ae57483451719128e2eb80c921be47541394335841a0da437186b504de0cd4251802102de05cc041807d222e1dcc195832d0132265a010c20d06d21b9c371910903d607c419685ab0041128e251820d06d21b8c37291a9236218ac0f5813d06564f4c69b462b841a0da4371826f02de05cc88b93350ee60cb428b9154894708341b486e30dca09bc88c81430fc2128c11a91172c5247d230dc2e119251646ac48590804f199401346099ad2401a2fec5c1003e1af4361841f0c52231c223807983ce0da2006c5fd00f21ad48848709003e162c2c189a303863da400645fd80f244cc0f386b50e12007c2c58583038617f42cd90108bfb469c2cf800c80f344cc0f391090e12007c03c8003030901e62a0801f1c36525c03c84b4813f027c45e45f98b9208d48d844d7841a10346498f94880b0bbc4ce43c39362108a110c5811e8d02fe384834d20a1006605f8e010bf234c470a91010856006482640bf89ae02fc11082c9209a135c3e18019a0be3d7400c825d208a4fac77f905b22fa4e0c4af42218bf2006411085ab20a908862fc905f076e135c7ae8221209a10148e5801904ba41149f5938320050886110905d0bf20f0a2fac4290aed0f0e2fa8576844317e482f80bf04423d741e184d70592413400c825d0b560254122904520aa367c18c84051dfe257c8e544d78bf238521e1c2210bf202fc1df904d05923852110c22120aa17e42d58018844317e482f856f00da08847e28f5d07860f4c3e685f9136a00621e1cf5d076e417c2b683c3209a097c202936b1d0e0a7c00c825d012a41146cf824522f60c64158961709ad17e67ae809d0f863fb41288e868beb10ac70a41b7883a15da0d8c1b1036e07da2e5c1432411171e5b490c1160d1686885877a8b2f1c1443342b38566389c76f82511dd915de1e689888acb0b1c1d290608a93056482d453d89d60c7444a44f79d1e13da29bc2cb286514ae7d886bd10f206d21cec4290b9a54f444993f7073a26ac291c1e722650e7621485cd06ae0f344d787c3073a10a49af85cd1b6e54f4449806727ee26ac0f681e7230e21d4899965506ca585c44c86c31be6068484784c88a0b1dec2b283d28a07021c88844ff9dd63b6c1298f16851f0a3c90586a089fb356c17b44e383121eca270cae11512460455544df86b6512434c92672381038610280e089bb221443e411d823a23d20ebc79303ad135e04a803326a63ddc12244d586320ac2252c209133112862b0877b1ee6442a24fcff50dfa4082039c62f00e512761e7839c88d308bc0a4426582f20904132446383f60c14a36422ba48608aa230cd772239108e2118b3113be4884575445f8df6117c42686d10cd2217c36e942688bf1bec418885d2ba5116e9fc834108a343fc96c4423a7ee2cba20bd2f1102620cc2ba8ff0882b0bfc3c3441383c63c321d7c0470062367ca1e8720813b16848b392bb0046027403385c50d1e0d3438491350b4208741b481e50d9218f42a3862f29be086c1d7440d841a4902205c41d088d102637386f111c1101e8de9474880711f4304902e87f301847f243b58a7a25ec1128035076a372a1f0c059088d0f76a12808d251e016437443bd88f61b1201fc03f07790f6e4478b7514aa131452d43bd92f61db43a187670fe20b1c99b84fd09961b3a1ddc72d1e5a3a7c52d43aba84a01149ef83a7a87a200c37943a585763a12032c06100c90e864ba93b6873f08148209474873b0f3411e4399a95636cc44a4397812a4a9214bce091cb5087e10f82cd069a53ca10fc603059a0d3414b821f031a0bbc1cb823d0c060b341a683990a960a6c07d884127aa112487c937087330b341a686bf06c62fe210fc54b0c06087c46393f721250e5e2a586bf0d720f34317888a870b439cab7437d96ba2f345029221179d0d9e36186bd245d0d4689d907f13ba46d2002c0051c850bae002887a854300145844247800a22da11cc005262d08ae002875e83c300143ae41df800a07820edc0050e3d075e00286e083a7001441041d1800a206a0c6c6bf0d7213aa089c62b0c76231a056c705048d023602d928e80f316fc2b089ac80e726dc7af404199fe)) (q (ReplayFast.packedGroup 6 0x4941ad82971ea24c1c6e4408b8c5225242c5820d22661c2411d85c920ae205423c8173027e4164281858300060edc00f81510a861a8432e88ad0b4e063404580a3118e538c80e840104320abc0998f211f720a8c7e141339e524c847e387bf05461fdc7e08fad1f7a04cc7dd42af864a4c1c1578dd9054637ec1298de4864b22fc7bc421982a208641928e0d213643c47bc4325a6d64c1c6ec421984320c947904219a6d637347958f1d1e4a3c9c79180370431141e72890f10a0e41c24abc2cf27d925261e8817092671a5c195492b9cde00cc4b249279e5209747ed49259cde4ca44b2491d94c629bc53596331371244656d8a8b13a658cc565490b94de2a9c56d89491509242654b880284af095c78245ef8baa17ba47ec47905a517be37f85ee855f000c6e882af1c7d0f5e1eb883725bd23e66be867702fe0b8c8a046358b0e18d247ad0dd02d52396102943f231a31ca470c4cd21a5232e37e84cd255506463468190918b080ca904427884e02f2460cdef1b8122de06991371dcd0d9e2e683670179227e4a9832c913305846f942df871a0b7a44ac55721b5224e02f8ebe911f0d0c8ab43c59c822d646f140a18a8a0f149bc409981320284223488bac0a0d6a444d335222234da442c8c70969189e1828018829707b40a541859252329202ac70d09c9000e00180550b060614975801f225e0d9c2df80bc862f46045534185862e000c1aa80550006007c0c283d1062e0b4402886c30b163cbc4b385cd200a150c9e682cd27ee18442b780191be608dc1b28ea51abe190c70b893d14da0f6c5a4861d040242da18bc0030a8618f49e68e64830b0154001863d19b901560018185062e55649bb862700a90c5e18b826e8007221418b8885030a000c2b44185830a1b0c001c26f000522162c593e7001a352a43fc8fd1ab6385a43dc421088d21e67588f0490ef130c85a41a989a206a2437d1fd10590fd61fa83ef08a51fae51c8c5d18c248845c646958baa1c0c3f5415b8156056a348c6910d2a45c2435c87104be39b2434d371251e42944654849a89a0062423c08907c2115241ac5ab29860f82412cb0d2089208613790e2903b08f440dc56126ed20262af9376900f0d345ea4805aaa60034039475d89a6249213dc30304f51d1e32786370e1a19da38fc64f0e1a52221e1c3c30e3e1c82158c2b10e8e0af43ae480397fa284a3ffce7f15b91fe64e789d31382351c4dd424782f6091a115c17b04551fd637e8ff3255d1fce0f181eb1bae05b23f8c2cd1aa50d4609083508f471ffc39c849303b2072c06f426184aa09843d143ff8e120ffa3eecdbf0fb91f9e229845508560f4a3eecdc32162388a3eacffd1e6e21c4153887e8d4f255c353825304be399a3e9d2892361195632a82fa887710ec21745a78a3e385c2d347d1a85e00623e7d07f05f51d967fe87648297052c8254433827e10ca235c64d212d00960098024807311ac01c45978c5e165a3e6c09904891f2e10f8e7a8f8f078c73c47c185fe0b123c3cded09d51dfe87b81f68cb309bc32c47718b0a3aba3b6c21d1d9d135626a82c08ebf25dc177853c8ebb0a9c15f8ecc8e8f3c5481f82a50561128e2518a368e5f29cc56c472d9de2339a393c0ab147d1c860558a068e3f02c41e14353815e02c44f441a986a64a640ea81a9101d1c66055918f0e2b45e491b4711a316209449347078d1a247237bc4cd29c11ba637e94b08dbf1bf497842c594fe1ba455d86df15822af44e2941b084616dc2eb87a3230257c411f8aa302fa0b12379c34503fe13442db85270db25882374c2e908461ba455786df15822af422689c5156e1754065925e8dd3271455e86df15821bec37484232af216dc055920314fd1ba638786df15822af497d88a72ae22afc5518a8f0aea1a0c30a8fe685b352ec16c46df938a2af43748abf0dfe29fcb2a85d70192108c3f788c30dbd1ba655e86e1138a59542118a7f11862a8c1a68c0a8dc318bc75546df8b5e3ddc55146db81923d2236ac7a71c32056415946d1873a115a367c09529911af615d82b51e091ab615f82bd1dbd06beadf8a12822b02cc4c88207035e04547614119808a0e5c9f58119023911962eb827086f7487cab7856f101a3b24232823c84eb175c39887391d9220dc13a85ef044e0dea32ad1470caa3422354c3e708ad1a9e7608251202d1a6634c8ea300763dea34cc04310ed0b8e38282e309d502360b3808c81c7007c22a80e308ad00e67168e3d00723b4a132cec90f5e099233ac019021e19d47fb8b2c8ceb3fac00c44119b3e007c952804513220eaa157ce0504ba08a46fe82af136a1042157d3831bea0abc9f58efe882310444418dfe882337fc701840f082238143e18dbc8cd3194447146578c4a231c1a343a7803600441d3463b803e242231cc0b500a118ae061916c8ad358048b242df9d321d1c127825b1cd10b261e782df059226bc1f4d07b04463a521c6ccad02c215d45a442df871a302a04fc07d013d047689e8095035e265c59c40d18de215a422340b99df602e475c8fa6817309746e940218172104c10681c1004102e68848455041a0da437380b905be05cc02383e907c20084068811c87d3083416f81732212115421f804704de115c1f4807d1cb10b7e0b382df0173442422b8455041a0da4373826f084202e444b80208173) (ReplayFast.packedGroup 6 0x2a12016c38b003e04440b18543005a014423c878d07ea338a028c02d00060444028828d00f2000c04580d31ce24dfc2ec814f133d034e09994ab01a50146016813300f2000c045836305a233540a2402d82660e2c00181110a8600b41e687230aee578c2c69495027e0d94495402d82660e2c03c801f047604440b18543046e052c22481ef215a051c46991d1053a459435082d306aa02f4028891521ae00b20f7c14b08920edc1c58003011608ec0888163046e0a3c14b829f03dd0a5e1c581110a8652da147c133071601e4001808b0222150c1b18cd507e60d54a5b414b82660e2c03c8003011608ec08881632bc615a422b9167053e10044958355029650dca298883206d052e00c8ef70cea246c55a89c314d2506c559413380060444099828f02960a3622495e31255052e088838b051e0c948b2829f0a86442409984010006007c045823b046e11541e686a10d2e0cac4ab814b014a129495a828d047e00642888a6d097e3db2146c0790a8604441c5828f064a04cc0019165003e1a8434b832b12ae08dc0b1823b079a052c14b842112d20cb443f906c82971a5c195828d12ae007c028842f256a4fc41f785ab005a052c196432b9fa60cac16985ab03c607ac0c48dd716d50c9628f85ff06490a3e099838b0222150c1b283490ad219042248f8682670e2c00181110a860a3c1b2834b069202f42b486411b2218047c3843d238a1134099428f8aee0e2c00f823b0a86044411b910908ae114c28a80d322263f4c8b28957051e07ac0c48741017a01444a945158dda177446383258c061c5a069c5ab2212115c1db84530aee0e2c001801f011608ec0888163046e02648d3824901a64d4c14f8d7103df0064192892720620b1428385bb1c423e740f7909a8717007c08881630a860e2c28a834d226644240f181e708a644d489686030b563a0228ac38b0222058c9fb84530a2a52ac04c82448a2b000c1c5965507e702f48db438b8222000c7bb954b0802595403c808b047615bc00c8925120a0d5c1db83cd289a26fc4c58ef3243e051433a828994de230c55340798006007c2a1828900f20e2c2c187d9220e007c14480790e120e2c2a183f308923e1c088823700061f2c1a682f71de621fc234c421236d0fce14480792caa150c08882370006058c05e83f30f960bdc17a93f70de207c42298447089f16ac8db43f3851201e4b2a80bd08150e2e1448079022224141c58c0a85130f341c5857680f3007c2a18111046e01e414495e308ae3d143e59108851301e42a18111046e007c22790b30476058c23491090f42114c30193ed0512231c8cd83f32ae21b943e743f3803e02f41f98d2088d301e42a18111046e007c22790b30476058c3e58f4505ee4a3417a93530de20d5405e805111364fdc1f9c45307e64fc203cc543022208dc00f844f00f20e2a227c9571e8a1e841fac2d126a50e2e2a18111046e007c0b195e3292a25f47a281f10f96442422a887b081501e62a18111046e000c00f823b0b06113c03c8f450f4211a49a983490716108499484fc8717007c7a282f5251a42cc028838b113501e622785830a86044411b90b3003e180c3e593ed05121a841bc80790026006c1c5c3f519ee4fc203cc01f046e09141c588e3113600b4372807920850e2e2c18543022208dc8598003003e08ec31c838b0a2a21fc9f88ddb05f514e62da84cd2b35144681888248a0f2b7c5458adb2442274a25fc91d068a24420c6c18d14dd0c9670388251ed6141c7e542af8d1a499a088c637022108662a48e1c8223044410e8003011605167378031236d044600f862f043a086411b823b0b16000c2a18019165a0abc32b8d77028a0c9423a93f708ae10040888e6f094306641ad4111821e14e412988fb1fc2044477443258476086400182970da90abe07c821108a90a5e391847e843b16043378671043a39744bc4219803e086427685810b1619bc04585430c22115422b82af052e2b7c4e78a87035229c48f8834b06622aa41208d0315a21a448c142978b16086427684550a8619bc2c0801f055e19c4045856f052e274c4dd85d7131e20dc394929913720c940fc8369069612368c089c0864b15bc04589bb0bae263c41b87290a8619bc2c0801f055e274c97a89cb0d22195a14bc2190b1613b422a85430cde160400f82af01160a5c9108331151647c43798a62852f150c3378581003e0abc04586110ade488454586f3052e298c53d834b23e10abe46f85c2852f3fc4341882f1076149210cc58b0ce2022c14b833127ee2b5c4e6845508ae2a141578aa7114e0d34537821915b50abe193918111862b3c56d91e914dd0a5e88491f1011629bc56b866f139a086497f8ada8433473454240e18bae0324070418d937241d4538413f827e16820b9cb5902e6273c53881a915bd05ce8b18dba827f12841f281ed1e2210ba045ccd9011604fc0b986f125fe535a0b9c08b027e05ccaf1868b068d05ce09f808b003e14444828020827f08ec0458237027e577482b85812222048400f854300420b44246835a827f04942b4408b929211ec09f8237011504fe4a4823b08f2416428185830006048400f8543227a16ac25f93f70a26114c8d388c70c5204ce1b790188117252411d85030b06000c2a1808b0266048420080bd21a104ce2e49057003e1a4c09083b702a2))) (q (q (ReplayFast.packedGroup 6 0x7c08a42e3803e0b8a04fc01f013d17e600f85f88c37007c30d4461803e1182272c01f09c913f600f84fc836b007c0da47a1803e4492056c01f01591e3e00f90828f1b007c80546a1803e1a823bfc01f1f651dee00f89528eef007c7394771803e3dba3a0c01f1e3d1cee00f90ae8e37007c4ca4713803e3f62364c01f1da11aa600f87708327007c0c94693803e3d12348c01f12291a2e00f8d708ceb007c44b4673803e4042338c01f0d2519be00f90528caf007c72c4641803e352231cc01f12e918ae00f8dc48c1f007c48c44e7803e139a300c01f17d917fe00f89068a37007c28d45df803e240a2e1c01f120116a600f88fe8b4f007cad545a1803e23c22c6c01f11d9161e00f88da8aef007c46b4569803e233a2b2c01f118d153e00f854e8abf007c45e455d803e22d2284c01f24d113c600f88ac833b3c4c75d819d219112461a590d5114d109e016867a87430d741d043fb8bba177c7c243f7871a29e41ed430d803e239cb0f86a9088d0b962db807285b310b41b341df90e221ac17240ed86c23b243fd91770a1253fc4a892ed0eee076c076871a82df081c43691a118d6221c2084135a25247fa074c0af119501ce0b78135164a4fdc62c80e918a60b6451a9139061a54e40ef800d183601cc19c93b318bd0c3609a816f05b228d489c86b5156603a49fb9161164a2f3c19f810910f23a5a16cc135164a31841a293f718b21bf40748c5325ba44e451a41df8c7a244a0b7ca35066203a46298135164a05ec9fb916118b244e42784135a7ee115c09a965518c104d600f8209026a0484436816e826b4fdc62c8ab3040603a462984c30d02082451a8135179e04ac1aa90b9183621dc19d880d24fa1ebc30882d8826b2acc9fb8c5901d2314c26183411a1e317c3868135114e306a09ad3f718b22acc0748c5309860d046878c5f0d0208240c1813503be47b45c441df89861a0437e87af10ae1abc3088796826b03a46298183061a0d7414f93f718b2080c5fd9285026a0bfc13c87b503be18ac81140e9a7ee109c62c83f718c21bf42b28a35040a310437484cd0fea203c592883b01d20d2c60d83fb2625109e22a83f718c228d462c84910abd0fde22b87090d1a464c1fb81ed0efa28d400f84550aba11b41f28ab3118e4e7c2238467112644421fbc0f508ce313c2b4834d0e0e216c22c9187146a1df489c8bcf0e121a3462c84270b2e1b1462f847907ee101c4c68ab2884f1b0c2138f368ad31c1c5e7877d164a1c2434687130d92317c89986b503c62acc07a8109060a11e477f45658aca31843be8707164a0cfc5e74565866228d462c80e90abf06a459240e9946a31640cc818b0eb648bc3d98ab323e21b8c5e78c5f21860c140748c4e8abb316459281fb227215740d4965318c21ccc39b87070d1a1d4c4098bcf28820cfc0848c5f03461c4c0bc834d183515760648b888aa700b411e425d84ba096c75342878efe0a1c454428f851e30022a4cc1718a6351c5c2452b8de6299a255c67312b503ae16e934280174364782840108523d9c0058003090d002e7ab815900da41e44d2853101d6002c25545298be216a47299264884b20ac212411d8096047228ac01f008a03cc44f45119c5e0aaa1a7c12b05b60b5c1a787f089ff129c71a43b1841a0ec21ccc319073106b60d682da87bb13fc1ee4507803e064c8d593ce89ff04842a992a48233046411e44f58a961f2a26ec18b20d249a40f291ce83c30d8406795170f1e078225fc34f12b9126e2698ec088cb21cc8a943f59a7628421f9ca15141e130c50643f1873a0fbe214898885c3007c294420f841a07760ee900507e607761f7820f08ae115420e81dd08f6007c330854508ee0b84b0584650c1d07761078457083a10ac22a801f02de05c40b4804907e2235c10e81dc87df0fbc07b804f041e11ec23b86611afa582c1fa80e308cb158444443f587de0fce23d8eaa87df324c1f783f1917205c21f7d2410c6e3e521dcc5651dfd0e860bc81de87174534787432b8c52259a153c22708c90a5e2dc84f4851f16dc5ff40a3928a028a0d6c2d7035a36cc676428d8b021982144c5d50bae2e72137c70b0ca200b497e42198036008c3c3420ba06a3e6a0f7c87d09ba22020cac07511c9063623d866082e7157c2ae8cb72ab1058e11b82f680bf0f2c02f928f090e058c1e5942500be4dc4044819522b2007c105854702e602747d896270b8a399449e873b06ca0d8c24d417382c645641e5805f003e082caac87bc82c74fdc0ca843b079611520a5cfa91f020ee47c44147a9ce08ec6e7413f84be3f32089c01f022614ac2fe413385b60b5c1a4933081a71c1447c408b81a600b4045848682230f9c22340d38b0e1c341b481e3221200b4045826f114605fc6be867709ca11f4201877b0c960e841f883eb08a5022e39185f512c901e629b8c93210101467a682a71f3d00b69fb8133071601e4001808b047604442b7802d08aa114c1db83cd0802034c09f836306ca33547c3916505a20d5433a818d0a0e0144268890b158904fe016845308aa0f3409980031de639ba069c133071601e40888163028e474414e916501a623f43c640d3805a114c088801f0716058c22a91d10d4224f48b28401079a0edc0998003011608ec2b782d106aa3bcc069867514d9034e27f821900a31fe40b98ad70512) (ReplayFast.packedGroup 6 0x86c17d40a38076000c385947f00f1023e23e8e63090101e6214841f08960eb44b5400384de4ddc40495e30ac60bec0f28003240e57f2001c81b023e000c2fa841f12d500ee01e842d007600a401e8547005a180c03c961727d901e61bf823c807700ec3cb803b007a0a343a08967038e01e201dc09d007501e6a198480807700ec306803d085211f201dce650052362411e836306ca182c11882ef1156019c170402980f200a4a128335011e00ec05192bb06ca0d6c9b895590476259c01e854727ce358ca4d96172c3e0a6433881ed0969028e19a808f005221a41d5803d00f24f9c9f1845d1dce0d8c21383ef0c9e03f203cc03b00520cd404788690eae121a014c335007a00a4090841302dd00a622a8335011e00ec4b3955904760d6c01493e706ca00f4369861b135e019c23e902f1abe125c3ec402986c6198488e96170a8e4f94352807900521fc2047c03b066a00f422a89af083e019c1b183651abe05a404795cb2a9d023e01e841f08aa00ec033833506ca357c0b48235135e526c1f0928f090e556411d8f910f960bd44b3805f067a18443218355013a10b400c88990f7218741fb8b4881073a846ee8f7880770d4c19a836309e2006401e85c108aa16fc011835300fa020c19a86bb22621b043bf86c306c6122411a866f01464a0c20f8193135e595423e873b0aca17cc4a280d301a243d429f84f302a21a74200803b1dee41bc8a2403b90963dd4673803b1ffa1da40478116814700f419a86c30b8213cc1a9808300fa0d8c64984130cae10b420f80a286a70cd41ab88690d8626bc2434335807a10b419a41a18aea54420a5cb8d170e27cca0d8ae8822f182467f825107ea15d47be408f909643f444187c50c3e052a01ec5cd022e115c75583a306a659541ab900f007a0f0c0348a12807b0d4c22b8067022e3aac846803d00d2023c0d08b4a811f0a7c9cf85f110b63cda034cd411d0d00f61a9845700ce045c9af8eab0ca60b842c7908d08a610c46db86d1024600641db830500d219941b5909d2176405401e8531011e56941ef4069895e01a4162435388ae045c03394931d560e8c846865308a61b4411d91a703da4164b2a891306ae461c807835306ce048c1c3835f20510e1e23e801910b60c143a782c486cf045c22b806729263aac229908d2caa0e8c1ab91a703da461c80783531226194c3688f3706bf34248d143538786132475b412386a61c9c21141178b9a1b0c1b38547273a3992034d005010e048c08b8f65047a01a41e9434789864662088c4b50222151ca35433d8fb207b42e14329a23612d20adc5af19462d345d58a5702b630ba189ca33170e31441938c18836b188c35b81b50bf90be62d7833d14bd074e0ca8a948183074c2a886611f22295c06082f883a71f0c52c809d00ce423452b86ff073a16bc4fc85d70bda20b476481d3044e45dc4a38a45144a3ffc224834d070e28f20e9c01914b20edc11e8087079627341828303141e286c1bc8a250482251ca8b836b200240247a18f3c82cb112452240c183a6296c50786110df616dc060831314b24d4c4e6830506520d2c4f283c510c604249ad8a5102ca292a194c9f9144a459ca8f4313941e296c1a08a570b6e03041898fb514b2074c19490650aea28cc802808708f62372194ca0f14b60d0452b85b701820c4c9a98a5903a60c041068a1b02823f544fc9181144a0d2c194857514660cae04385c886533e9c35982bb1bae3c62189d35314b2296c50786110ade150c22f93ed060a0c044e6862b1435030652b802d14b60304512918113f1030688e80c083a7352c2a395552936295c0608347144a585c0e942f994ae283c52d834105f2352c2a3832b2aaa526c9e695bf0e1a216419488d1139a286c4a08a2485f3283c52d83410b6e41ea173c5ab0a51030650786110c5e296c189835f0182173c0f5818906360be4173845a8627194418940c18c5e296c198861106be27e40608a510d0214944b0885e818318cc31285650dce12f423580c086bf1c34275431383a628941a68a5b06960d24198861113f20b9c189885f1066214c52b4313a5b2295a173c3db09be0eea0e9c1d30c5e296a0e9c9f90482286c1af83310c221a0c52b86fb0a4a175c42b883b03a63b243d7894705ce0c4a213c70d084d13a67d78590881f083c1e94323a21e3bfa088c2e10aca0442186ca0f259a2802147cfb7279d06c60d8922e808700f40218e4a801316bc004834b04120d641988973250e1e4c8128869284a06fca068ee7048a512470c8365046a00b417a86b3051e18cc97d8455003e0c3433d428f931651344df85b715aa2f441938575187100262d7834b04120d641918009037e13a43e390251c320acc15282bb1e62096471b4009824221a4023847b069621048528359064608ec2d78235001207c43e682f51c321a9c72f840f0f820a3a004c2090c1e0d2c2d0835903ee00241b287b7291644743c347b78b5e4d4c8b391b68f2716bc1a58389085e092c8db43fb944200645308301142a0fec52f835513d620643c993f714b51e4e0ff945e87f70c0450a834914560d544f5817914be0cc44ff87b70f260904a86894686672a145678333154d007e00f83fa82df007c0b744dd803e13723fdc01f116d1fd600f88f480ab007c02a47f1803e43723ecc01f1109034e00f80d2822b)) (q (ReplayFast.packedGroup 6 0xf400e8389001a005c00c84872a9e070c1658edd008201de1c4955922e9010601e842d013a0104001801d0712121c7c8954f03860b2c00b9445076e08f41e58076808300f400e8389076e000c14f84012242010444180d280ef05cc0068003053e00f42008b490d32045c9b58f2b1e9e3e841418fa480cf00741e48003005a0074006811f0a8208dc9e6803d071208ec243842d05960edc14f840100ed007622a809d001a5564001801700ce1d1c00e406780ce08dc006949b011e556400b803d030a3b549a18328830b000c7c88017007a003403385c5127a10a40b9829f08020d9416f811082e7000c01e83550d45003600183572266079c01e800d0f4244c438485c1002e05cc4109497038612d41d48454802f005c001416995be0cec55441138a5629d2047c42d0079018e1aa950a80530e14b29400b9c0e41e47498f052612002a00bc1690226005c01e80292ab2018c1c4902f005a154c02e808e80c700f40898063033e151c1688184833f00f40b48029002e0e248174063807a00a41c48487005200f400b838900c6008c9f84063822600a4797803d002e05a4aac823b1f2208d41c48f3f103e19744558365033e0b4a014c029294a00a40898017007a16bc0da833106920d541b2836300c608442148e1f00e61fac0b0854906261a045ac9114842305a40168017007a10a481741b580ce044c01e8185a79a33c20b4c11312cd045e7bd909f28ba421a089c169022e00f42248117007a148c0c280030226525c01484b5235220720c2c03d0a4617042df81b50ee23c1ca4b85610afe12d208bc117000652f422a4117807a16fc2e0800302d2045c0b981c308a905ce31e8002822f18c4110877081a313148c84017802e03440018117023f52f475581c2822f005c068803d022e0e24aac8967005a3ec428d9267031e3cfc7194117800618f43468f5f297a070a068c00306ae259c01e841f002e000c1b280d10b161a8401682370a8222ac3898e1703d637a4a5040d1802e00f41b280672ab2259c0018429083e55543898d5f24ce063c7c88f3f0cba08f4117912280d73df46ea8f811ef63b4c7ac866502b21cba00bc03d01a2150408b81730b52499c6c48331046e00b42b7802900061d049e68d7d16c612f425b94a503c607ac0f6870d0f2e139c09986431b3e1a2c23b806b072600f4001829f080231e425b8459235617c479e811f002d045e068808b0a82578c00685c481a3045c001870712ce5564068870d06d2078c28d866081a3045c00187072ab2259c01e92b523e600a40c282110a36169c0c584b708ea0344a6c8c43085a2f4a108c03d022e000c383818524ce259c95a8029047a422c16d822f0d1506160339554822f045c0b4c3570005005e2d780170bd620c441787fd0f0a123c1358a2301562c5200bc2f9155230945fb8b7f186e30bc06483c5002e3fd208fc5af0482047c2f582f915ea2ecc0d48baa823f20c441787fd0f0a123c1358aef015627da08bc03d022e167c2ce84bd03da166c014823d235212d208bc0670b89044650c8f98820b04dc11540ff996632bc0c28a5881a301cc7e895590b5e052c00e85d7044e17b43c48817106e0734519872909ed028e1b2853c810707fc730403b8dfe17a2001c03b0006014406880a307a24fdc04e803d085a08dc1e4839d076e100401d800300ef006404188c126d63d347c18f9f1e52348c03b40d1a7ee00f405185410076000c014823701a2525440d880905ee12d40619059003221240288803137e0dec4c540d1a7ee00ec0bf803d1afa0b8c4b3803b051a05fc9fb803d1afa0b8c051854105c2167c386808b114617d4a28902e8147000c01d805101460e7405183b727ee00f4200803b0cc2284c068912126d608d40018d1281a7094430440d181464fdc01e8003073a11241e984650479028e1f880a300064fdc014823d1772387c1be40a38076000c028c0190eca014201dd3f701a2000c05183f1076e00ec9f3802d0cbe4f9401e8401046a034c21680190ab6020c44e8f9b11b240ea07dc89d0aaa33e2069c0a30796034605183f100764f9c016961700f20f4a051d3f700764f9c9f186c327ca00b40018029014611544b39559007a10b408881ed0ff6222a051cbb9047901e69a1823c8077151c01d93cd05b2399201dd3f7005a00f42a380030b7e1ad4899877703ca371c01d82ab109200644df898b2442200a01dc6b52caa3ac421a8e28802b141433940038006005414c94df052a244c4b3401d80524ddc11e40158006005403c801d04664d3c28c803b2ab1023e1ce912280f34fdc01e401581ee03ec00a80790006071c2a9848080f300a4aeb9370802b000c00a93f7007a0e248864015a7ee00f407b8003038e36aa001c00327ee00f403c808f01a2028c00a802301f6040c07b80ff0cd204146d540d1865608dc177961700ce51fc6af83650385028e03380790536000c9fb803d011e0cac051875528fe070c1b1800327ee01e414d803d011e4f34781832b01a2028c3aa947f0386511c09781f71ffe531a068c00327ee00f403c808f0536028c3aa947f2941028e9e6955903d60bc468c83651abd023e2e085bf05c208c46f381e501f63e2a03cc0030656259c301860d2caa023a01dc37f1225000e01d82110006422401d40038076000c38580a3240e16fc320807903ca) (q (ReplayFast.packedGroup 6 0x133c005859714261a341b286c50c22070c1a68199244255ac5af8575089245120e4c34d05c6061c3818101066207248c884c51782230c5b241c98662280c50681790d0e500c40687af23da27b20e1c34d030e040419882e30392098c0e18a0884c71c0c13180ab2322032c91b84c50e622f040208b6484c7280c50689ed2806033c020880c83930d340c382e3020207fc1b2800b0392029405580b10e42282450183df0baa284c4f69515258228141ea851283930d340c382e3020207fc1b28331001607245048a0302f20f7c50989ed019e545c02082410f1620343a88783105a098c3d89441034617bc25895f483930b8c0c38703020207fc0e4881324261cdc91b8b6083930b8cab7818683872efc4618b60830f04041718b69142203240cc83f503fe06a49008bf30e620d340208bc48203040450882e3160e59545f9833106962f1434184d917ae1bf41a381c306c62da40c38be709864b0c87487b4803b460c376818b235e0f948e79589003904060e4810113ae595450a410183920b8c381834703860d8c198800b020259541a58bc916da175c064832723ae0f645f480a517b2062c1f2816b87c206fa080c10106620724585834d078904060e48b0b069a2bec1718703068e04041e191d715c50406346834d03860d941b182e3001646941f282af10ce07ac25b84750202029492b92a5089205ac57e91db14c907261a381c306620b8c34e85b725a607248cc838716060d6c3698afe870f0b8c19881c9233213341a385b725a6070c1b18387024225cc052837716be2d941f28675016656243fa438786960b8c19881c9233213341a385b725a6070c1b1838723022d7c5b28187a3060f940c582e70dda12e4ac491cf030e007600e854f088d0e1e3818bbd151a2d6c064869b08922eea0e4c9d7069607221a3c2e3040a28444eb9655069628540e4c38713d9070e19882e30386284450489d70e061754b2a834b142a280c9fc835d0d0620dc416907703a21ca43d783f30c86062ca2f81c904064bdc4de83a904ee453c3248a0083870d1c1dd81c287bf18bc43341c383860b8a1ddd65506960eec1ef8be1177e46045b043df87760f7c052845305c6062c1b1800b037e0f841ea869487c312e423b842e87bf0eec1a5965505c608144218bc923ae2db21ddc34b05c62f145ef80cb0776029491b87311d92545c5b443bb86620b8cb2a8bf306962f143418205235a2f5c0c5872b08ba1bf41b28363001646840df8a991a121a6c03983890d5243bc00c855d289a24bc0a4434785c6081419883bb07be59541a38bc517be2f9c5f986830306032c37e92f509864b4c406965104b24ae21a3c2e307c22f841a38bda87c317541f7883707c24fe45f443ef92b20b8a1f0c5d505c61c0c3da883727f24b7c5e491b904b20be21efc2e3040a0eec1988b07078b2c0c57d832715c50eee198834b069a2c1c5818d8116150ea64de85cb14150b8e5b382e307522fbc5f58a0f0bae0324429918124be20b45e18b051d9248bc0c491050dc648ea1d6c33b25ed0b8e5f583a917de16dc37d8a0f075a2f0c1a58b0505c607f49018b66875b2fac1d48bef23022d9a1d4cb67141e595458281fd05c62fac90091d70e622f0c474819f9d921a3c0cf43a3822a21a48f843a183fa0e821cec797005a585a1c3d1811405051e3968146870b37e43634043808651547bf43818882538a1bfd1472362087c8a0437ba84a154a1b5c3cf090d0d9e158829f09aa4da21afc77b065d0d4e5b38a8505fe2dc219ec9cf14220bfc50e433596a602ac52e432b976a29844b68cb28653386415d82b2862727343fc89d30986272a17ccbf3142a2fbc4b78be085ef279c2db89ea85eb29d42db8a7085e3274c2db89ce85cb0b9414c42e39dc2283a170c50522450b7e60a82ff0ffd0046008801b00fa161a14cc29927ee317216cc42f059f0f9422a42c78876115a14ccb8d00e6488451c42958dca15a2146c9d315be2b8456d879d15150a261d286ad1f550a163678e6e850710ac05e426f884217c2132cf6120ca097c74542519c9e418a115c2c71dfd089e0268b32844317742d6421b8b02193433d42118e2a10e20e1c9d7160e488457141b58c5e1c14362858d204d067e899910503c648ea0c2c0ab0e0621520b9c1410fa5019e649806682b702747eb413d95a63fb208fc53b2a61045e37e88e0822b011c931410b803620d2069c0b502290306090913a813b0a7c001408f9c8e0ac203bc0f71d11019e219878e80bf14cc08540418672099201ec0750a3900760f6878c802f251409e400da7ee002e01e801d0892005c01e800d003a01042a393cd0006019ca5e8389076e0a7c216801900ee0b749408edd2b92017c16784010072002caa0936b0702043c3e48799060d01de001801d297a023c01e800d00ce01da047c017003a019c11e806d216600f400680411e5e24f400c842d0a8e4f3430880031f2205cc04780c10c3a53744d083310692056c04e8b511866230c5d7409d82e616bc142886110be1ce4419884f10a62bca047c017001a01042a393cd007a3cbc49e8611011e05cc5ac8017003a019c0068041076e00f41c48f2f127a10042d7809d0512542204ec67912a9023e0b98b59007a10b400680030b5e023c33c8f0f13420d24614408f82e62d642d786f31f7d010600180671f22) (ReplayFast.packedGroup 6 0x2c409b89cf137239044e6800b0b2e274408f89c70baa54544e1817707d60e24157868d08de1c241ff8f3f002905de1c482af00161a34015939f09d2144c2339257254a4f3c24382ab005a1afc170411f82d6274c058800b0b2e274409b89b91c8227344e784491386047ca8a415b82d6274c05882af005604dc0c389c7234a11b4369817703c607b479a925702b5061e09b89b91c822734b2689ce82ef05ac4e980b1001604dc8d283e502ee063c8ad842e82ef002c09b819d137102c64e6800b026e26e44e782c5017a02c42dc84cf1d8105ae09b89b9139a1bcc4e74137826e1c34b2a89d3139e26ec453848c826f0ba44e6965513a605ac16284cd139e04dc01589d10c2a047c22d416bacaa274c17489cd13a205ac4e7870302ee272432281871396062c22489c705e21754b2693f90396073c418882d03a21ff433f849308b212ea0c3c9d105d204dc015965513a618544e689cf0d02130c1a0831082ef0ba44e682092caa274c00581771396130c17890c882ef062c8e7850882d705acb2a89d282d705dc17489c3139a04dc01589cf106221340b589d10c2a15d433386d71fcd05ae41b87ed0e52061c0e6820905d2270c4e789cd0e06002ca4084ef058a130c4e5818b09ba27248c289c7003a0f94059816a830f0ba44e68ff5102620cc0bbc9cf10a626ea09bc35522124674104812b0f6642e40c58312823f175c4dd410183760b52076c3010cd500ae9fb802a819b4474016817e80df09cc13880cd045900ae0158a1105c62da408f8a1300de069c5eb406f85c600ac508810100de2a6435a8bf306a2171a038c20524725102037c11f14260b8c380802b14222da40648205127624fc080800b0d365104039880d10263b243f4873721be037c038806f014e11245ef85db242a03b412c82550606411a08fc02b14220b8c08088050e1a2fcc91785c6805704dc4f681010056201450982e3030e04dc4de9441102620cc40687e91d92080c08f85b9140e0d842eb93ef033628242ed921522ee033ca8b823f12a2076c0bb8a02826f04dc0c38101023e16e4171956f2442204c39b85f700ea2d7c0cd8b61246e590c111419b88920df209bc187020200ac4028a1305c6002c0d789bd28820c344068ec9026e070411f8e6e826f06bc080802b100a284c1718187137a5104408874b0406002c5058d2b026e11640ae9655020e275c0cd828508fd07064f682a7216506be080802b100a284c171800b080e06860528964830f040435a802b8056061c171411f85c600ac08f8187942a48845b6411f8202047c005921d0d960b8c0c386b513da2fd44de4187a44259547778ae3098a2d9208fc02b05c61c0c0808187040a45ac909811f100a2db208fc11f05c6061c102870322d6484c50981a116b9047e171818722d608143819213023e2d7c171818722d6081438192132be217542248b60830f0b8c080802b142a201450981a1140a047c5038cf50baa1124504411f80560b8c0c380f18e0608148b595f12b3602bc8698811101a203c40c92130dba1b642ea85d30ba259443d788010f0a1f940ea81d9018a031c003841908360dc41df8531023e06bc25683e3129a1f8c2de807f0ec209fc34280f10bf506be48b8bf107c5047e109821704cd03c629883bf06e206bc3b7807f268e099c10b830f001e07041f187df0fee20ac3df811f125a03c20e0c4ad06e620f408f41af8fc621141f1811f095901fe3c0876f04864d1c133402b85c61c0c2db807f035e0814015916b233257c4acd838b101e484c19d85d10a5e1e143f28b5f015e045c074841b018a001c1df81c1072a099a0e0c1e9048500ae34e810115fe00ac104818b0e9207041b4804b0dc62edc28341af85c601fc50384cd0b6e061e67a85d713d901fe03f82e30de61a7408081c313ae28140c389bd038a061c4de85b72a2215d40d741c58eb60fca0c3c5b7040624d44f6407f8b6e0b8c224807f141243ac103407f8d3a04040c3807f0389081e17186f30d3a040450489d7137a1754103812127f207044178189031620ec50183f309f1074e44e9070838b070c0c384490b6e040417181d32332096c0e291f1142507160e282e284b70b8c102810115222a6c42180a50e91074e2db82e3040a04048f88a13038a2a4453b82611085071638182052882484c32d41c3838616dc0c382e30e06040400582f9038a041c090832703a6466412d8fa283a70b8c0e98bca864f0b8c0058ec11796476c54a42f98386115421885b705c6100400580a5203e10841bb826309862d92131c5b70e060814293959b217e594439e90a10ba203149de84da838711540c3810100160f940e180b30393082400e41c383160f840e2418785c608140058187161616dc0e18b0110861f6c05283d50a2611520e1c1871616070c3698afb23022b8a0e1c18716160b8c381820516064bd49098ae2830f0b8c055941b030e2fa426293fb16d9061e0c382e328360f940e185f11791070e171941b11862db20c3c2e3283602ac17c410185c60cc40808199030e1bcc0e18a1506b6464457f84c517d21b4c2f88be107aa1c620e1c2e3030e04040ff83650016070c0e48263064e281c1f283df10ce4e7c509861128be20444268449140a22342338a0a864f0d341318a03030e04040cc82e322ba1c42131c1c905c6040419881872322))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec18d95e1008a26742a982b0820b00cc386806306920d2c280820d268217e42308b3501e602dc19786a529be45fa019c06306920d3401980311b3e0834049809112961dcc0828fb510ea154a082c063069200cc0188d9f012602443b9820d0f360d2c05e93f72682012c89e93cf020a35441af8d6d0dda11cc8d991c3002d0416018820d1b3e024c0488773129602f49e78537038e46cc3dd40f996a632d452e8bb1048e32a2019c06300660d2c051c0bd0856121a019c06306964f3c9a0834900660c6c3e594df0a8603e411e82ed05de0d8c05188b1088a07da07cc06306964a9407c80ff86c6221a07cc06306960d2401980bd063a4a94933934129be13d40a693f08067018c1a58033041a58ac9a080bd085609bc9f8403381f20064031834d06924d4c0198d511dba00ac9f38fd706960cc405280ff0b6e001c1828b5314ba2ec46548c9f03f60d8406484cb020903fe031834d06924d4c019802b27ce3f5c1a581191aa200ac05293f701fd04660038305196903fe08c830516922d5c07f8bb527f6298208cc0df05e903e6031834900564f9c7eb834d003251342db82df060a0c0455040df94da03e2031c0df0312229c371832d00661b9424891f100c6046404a8379280e0a440159353023a0adc1b3411981be062445386e3065a00cc28f850f0a2e12448f88063041221d409a811912ae50cc391834e826b129406fc0df24ae44f4049920b2212002c49540dfa682047c01680df0e1a0da40f182a9026a585ca6f41359286037e08f91090016037c34b892a823f0b0416d802a81f3005419f919115b624a456740f195f203be5a8922116a9037e88493cf00c600b428a80ef0066037c11e93530dca101414040efa79e145405e92b500c60cb40f181eb0fe6375c00582570d9a38e44f18dc881bf4f3c019823d0a2e4d4ca5c823280c74fdc0058f76801f13b400a820500f60b1410480072caa018c05280b3001e10c41088521108611541c9856f004a1f9c1a592231e7d018e03d82c509da002cb2a8209000e005475480df1516018c2db818b037e0f841ea83e50fb62a0206fc00724420052007c07b058a595400a8209000e029405984210856003c9108a8a801f13b4005807b058a001c00a85b704c60ddc007801d15010096012801480c700541028a7b15162a0c19d8d80804b2a2c8eb8aac801f00541bb84c31505001e03d93f7004a2b440038a71002a2b5c102800f15be1bf434084c325ea203440787af1076037c07786af0c2247c456e813500c600aa077cadf068205a4271802a81bf1a04198834b06aa1abc554802b0c2218540c183ad066e2b7413b8a9f0ca2058c47b400fa7ee01ec0128ad1000e5954538400795ae002c00a80ab02f613140038ac701964ac455c816b15bd001e56b800b0862005405584c502f6081446488cd03522b7c0b58f771e762ae43d6917315521d4406280c7000e1ed4343871d237220041ba934d095a1f8c077800e804b01ec162801527ee2b5c102800b01e203e401283890892144c8778ac707aa032c08f8a71015606a406f8adf0e621ccc0c8816b1eee1ebc3f4875300562aa421b817900321b6418a82a50345047e0c58ea90efa08243d9855d24e600ac948892f0292364a012d3f715ae01ec07880f915ba1c04162800b002a115497886d307ca20345549589085e0e3c3488a8705ce03240208025039229c207cc2c515ae002c00a85970e1a2b7c0d48a710316117410481bf0d520b3c1f040f180f60b149fb8ad70016005407885970e1a2b7c0d48a7108ba02cc10486a9003a03e2078c0a5002a4fdc56b820515ba51d4409873724022a1a03dc07b023e2b7c9fb8ad701e2133c2608a710efa2b42078c07b023e2b7cb2a807b023e2b7c00a93f7001602bc2008a71017a05ac74b807b002a047c56f80af069a2aa40bc80f1157105ae19f833900562aa40adc63d1a5d047e00a807b27ee2b5c10280af119603c60648a8680f701ec08f85b9002a03c420093f715b229bc22b815b0dc22b6a0adc6fb09a60d14097c75d106e21848cb411f8b721bfc00a80f100f64fdc53795ff150903c69fb80f100f6595456d40f5a33a00aa078c07b01e24fdc54280152302214c553882d23fa05f2078c07b080203c409780f5023e2b12097c0f100f61004567811f8e1e43ea078c07b01e22b3c3878a832302229c55240f181e21bfc2dc8015015e01ec2638681023e04bc48791030b26218442f85d70e7220cc06e85eb077e113453e412f8662442208fc6810dfe16e454283610bae460488182a1154e0d04323802b06f22a7207ac6fb0b720f5a078c07b01e20d641a593f715b60c5c54240f180f647c49fb8ad881630d54015407b802a02bc00a85b906ee01ec0589655151502c600a85b906ee22cc45782050dd21334af780e90a4e045c1c5880f052e466401580c50ba617442978785067655cc03f8a890c261d8a03dc5b9002a02bc00a807b099e506c8c8833f01e101ee00a837714c5005609b89b9002a272c0bd89cf27ee002c4e6870328061bcc40689d30f5e3ddc4e08687067247b44dd4015a7ee273409b89b9139e005437989d2802b1c1c0b589d30162273c09b89b91c822734005859713a2047c4e385d52a2a270c1c4815b0b660abc200801501ea11fc126818f293a04bc0238e5f00f636e200ac16b13a6) (ReplayFast.packedGroup 6 0xa6417284a300ba012c036928b1715017651b80730ade566c2618c5517160b9c8c0817d1839012e009823c803f01cc8c08c190de62c4a009d3f70025005e0078ad88027005c009800b236d006e00589648027002c00b89650026005c025901306920c6400d802b00162dac028401b86c60d94190866d0f8e21d411b801b10b2007ca42401ba0260c641a4802b00163f5c11a836306ca0c8433687c710ea02ec009892f1dba1ef41a68237002e4d4c7ea82f3130611241728d0b027e082a009c01300360174809831908ca4d0c1b184430882332c179907280bb002c00b91b68037005c20540138016005c025845308ae08d4030805d00ca004c1b1836506421f1c1a4834d063219b4699802b0036023c2e484350492143c31c836f2051006e00b800b08a6012c030805d08ae004c18c836306ca1f1c1908d33069200ac1a6806500361bc42d294c3229e03e421a8fd70d5200ac00580170096320425e830506de094200dc44710b24d4c8aa40138096004c00d8447013207b40f381f122aa3384b0a913306d2143c143870d27d9006e02e8013064a08d411b85650a960f4a009c0170096188411b80b900ca017408f8e4d0cca024422386e70dda1694a6183690e2e004c00d820d0c2e5914a5f409183da079c0f88ce1050e23dc015812305720af471d406580ba005c10481bd0922229c03286e701321b2202ec04b29561f34223404d84a63b94013c25305460aec771401780c6005c026802700ba0b34a79405d81220134013802d046a0f4c2b68005002e4014031901300ba1f0c4399123017a03e41aa810f027a00ac1298fd681231f0c04880632651024600b8235009a009c016804b012200ac03193f7012608bc6a28231076621443f394f3000a3f5c17286b9044219ca049c01706ca018c002802b046a0134013802d26564d0c7eb885105ca595435c93cf1339024600b8235004e0b3414f804d005a0d5c1aa8bb9017a214420082e5005e4dac7ce401780c64ca40138005012e180c11a802d009a4424005852d00c63d4471c8257012610046e4809102b2202c3e48799002e0a7c3a28199268212a414e401780c6122c00b9340812f0b4c155802a812708d405e91090016001412b8e391b92056406080f8812337247a883bf0c3241e480d824f2895013605b842b017a009c988937f012201343e18063013640940158fd723a6089c048823501f2043c129813c812311ec013c027000a047a035c0b501663ce2017d09b206e3de2013c02707f2111400280bb005e04740818480805f001401380912992121a013c00501760d8c1b28063004e07dc17686f521e5009e0d980bd000a02ec1b18f9300c6024c0cb84a7046e0d940f5828f0ad6532411a802f02da012c06a86ed297e12dc16e885b0c1a0d5c216854d0aca4fdc05e804b085a001405d806310b60a7c2009329046a08dc22a83b7025201ac0138e112146025c785402791063e9c0138faa825308a473e8fef072a136c7ad85991e6501ae425812900d6094c47d860909c2001a094c38311061efc3e487f70f320c1c18481291f1e39ac7a04129804e377c19140d5800a02ec7c980630ef243cc7c5823105de13ac2d492eb0a9902ee16b82b10055026e05d80bd01264f0204bd3091efd012e025841f0b5611a2025c5ab009602f4030c00d236d012e02585a30ace10f42f0404b8096026c030843f01a9012e02581311f6e17641b280970dd60bcc4ce409780960d940dc81b3012e02ec1fe84eb096604a2025c235001a16ac6e48e711c72025c05d80bd0096095c0ac835101f104c6006844e823b0d941aa802b0ebe0ac2088c50b08a903e603d82c481e7175c8eb9039107100c6015898b182226fc9108908802f082400280630056488c2884005802e001401880b7801a018c9948e6e802f04841068dd7028605040b38005279e02f4031801706b656fc0794017824208346eb8143009602dc05e800d0e120abc00b802d08564fd42014017824202f402580b7055e08346eb86b50e12050c0a08167166a08f400b8d330a321ae4215902e81e700ac1ad802117c60e240168fb52245005e7ee823c800b0414168804b025602dc04b800d01e6001438684090c6a05fc2d684e4800b0414092800507560edc00c806d025602f49a093f7009602dc04b82d1059610ac1ab83310122003420080f3166a0a7c03180a506c608d411d8dd70c7e04c427e89b30a12005c5a480f906561bec92e85b70d6240b442f88831d69005e89087d1246a094c3044005825602f49a093f7009602dc04b810505a210ac09283570662003459a93cf053e041c03180a506c60d946eb813108fa11640888017000a3a3c0fa944f185a295465588c31751001608e80071756295c6518c2f0306001208ec11d175e296c4618c32823b24e461391811745005e00b8ac882272d3446a8b50802f005c0894111824a14240c9814f0dd6349c11b82310c7e18e200bc47d0222005a089c113000d005e2008403205e0e04a518449002d04462008499002e11241e9856f02220f6c6568b490a4201c4576401796b2005c2e78111071a5484656411981163e42082c12b001a012c0798e6e80c7018c1a5834d06924d049e7802b00661c34082949d08c2046408e832f073a537c49b411d8e1a086c1cb808f0aa60874b0b8fdc82331c341a4802b03d6)) (q (ReplayFast.packedGroup 6 0x2bd408d8ae9023a0cc40098341067600ac57394bd12ba298c0af8ae4823b04bc08e8129005504beab78af48253185457a880f102620ec4198fe8823b2bd408d8ae9040a1bf4a5e8a63288220344098833023a0064332866306062b941bc8ae70d0608e42f1849e823b3fc457a411b8dfa105a088d5730055043637f86f9176503de161802a81c708141018014809f0f3402740a186920ec2027d3f70e46002c027802d0176047c00b865f2bc651dc8db4051a94a00aa027c0a100a2046c9fb804f08125352027c04f01c501462a293f700560284027847b021a525407180f700a10436015847b0e1a1e5c03b805081430284081c65f002d03c61db802081cf0a8c81d40c18182047a06ac3a50771033e1f683e080bb002c02e40c780160b62061c6fb0b6a134c09740c1aab6025a05cc00d03be0acc15f8e18816f003405d8005012102d607889ea8167276c9108ae6815b005446180068153175c1b086fb0d06075c93740a794e200549108a6e811f11c4756407b84ee451a011c0231e9901ae0068ef91d9a019e12f8e2a80ab0d5c0154023801a40f412f8e76803f296c2db8a56802f008c002806100aa008c002808f002e1c3400f801300ce00b4168802b0732033433d823d00d6193c449406b801a539c6738f750546097c81e4067802e198411d8023011e005c3cb870d0cee192c29b80cd08d6228c02a836327ee007c3e38d3708aa50dc828876500b70d2401540558046023c1b180170e1a077423d818d0a8a4c9402a86eb0de2192c328864f0a6e016c66a834900a200aa02dc00d036e16b2011c08f06c6005c386802300b602ec18c87cd29561e5c879405b80b601ba011c05b0046023c1b180170026154c03387230cc1019e0ee93f7001a1e9c70c86d50566077c03d80f9057e1074015830b105255cc3d287ab0f521a9c3fb87430ed629b408683b509fd016e0478363002e008c0ee800d27520eac02d8059199646da011c023015a00ac05480a7005a023c00b870d003e0e64059867a804702b405480a7011e0d8c035802300ce4dc2035c0170c5e4fdc047800d236e115c1d3806300d60d6a059d61f028d02b600b8637014d02a603780a7802e02a4ab9808f06920d8c053801f001a004c05d80b3015a42cc3aa8651051608ec82481f1016a41f486540b5802e4fdc05e845510f6177431d40ad815a02a2059c0170152004c0f58755015b04cc24240a980560ac4054860d090902a60478363002e00ac158801301521e5c84040a983e21d540e38482814f023c00b870d27ee0034a3589b711ee153405d860108aa115c1f385ad035a0e6204dc6370055023e006808f013639c400b823b27ee1c341b484550cf6518c0f3961f1d65026e047823b002e01148df93f72b7e518c423408f802e022c025406f8026154a032c2d5055a00aa02ec2c708a900f6164800d1ed63a4412f9070802f007c00993f700ba005c01e8a5913fa229445089e90bae1bcc4868a61147e023c06181d5019e291c04d913306620d5c1a680bf005628a4120806f002a181c50f916d04f23f8c262806480df09040ff85d70e0650fc462880d126a4c0c43285710ae63b242d8806f04fa4e4a04dc5d7121a28fc3798a6103fe1c0c00681e3041a469400a8a53287e131440789350ea606940848093aaa200aa047c6f314c2175c381808f03c608341b18015287e2034764804104e648f4514408f8bae243451f86f314c21c0c899834d14520104406943f28060054032c01d14a500f600b801f27ee017401e85d701920194910812680cb007c9fb8017007a0174032911f169e07f4461920118621cc41a6819e80cb007c9fb8017007a488402e403d80ba2eb457b87030de602ac8ed8bb515121ad410683312322133c2628b95174e007615784f0802f007c9fb805d2caa00f4047801d002e2ed45d68a890df6476a00ec05d2caa023c1048121094a01945c08bb5175a0cec34185b7040a48cc37b92d317362e545d3897301660072032c09306ee0194640409399664604618408f93fa2984049918102421294514403d814a59540cc801f27ee017404780930152029c00b8bb5175a247c4918a890df616dc10286df032a00f434d880d2a12041c0ea80c70f5e1b640de8b8106760c5407382a50e7d005e00f80930192005c03a8201251632cc381869a812729644fe8a61026e16dc5fa405d995e29745d8820501920174b2a8cb51d1e03a434d8c7d00ca001a047c0a512e50196069897280bb2974064800d066a2d4cb2981a90e6232d40208f771869007e9fb805d003e1c344539573005647c4104965505ca003400980650126154c04781bb01360244a558e53048a0864454409ba3e20034ab9802b2caa0b94009870d114e01940498553011e06ec104928301ee0e6442d872517f20b748598651280e07bc14984310955024e015886926e2023c2458fd680cb00ac00685010242023c9958fd6803f0174049862f0c22019403680730136052c22b8455053201cc00f88531c92114204dc29900e60d144d38b2315d20814945409380ca22e402e40918faa3862047c2891ec608ac833406580ba004c11e800d0ade00b4056808b053201cc198814b0bae023c032801e811f0a64172807302c21d346288b21283628c2032c1110be1017602e965500ba00347bb8ef680bb01cc51b8c5b040a) (q (ReplayFast.packedGroup 6 0x1ee01f801d023200ca03ac03f003a56fc019401d805200fc008870d018a201c8f895bf01160da43818af915160794009875516ee3e44981802a802300fc00e8010807f00a44fc8bab007e0cc41a5834d15e62ebc0fe80ab1252210c0618ba317321b4c5c8403f80f600a403189f9001600fc57980ab1d360cfc1a2802b015e056c03a407b80522eac00585b7015e3ddc03a403f8052018c8954011975a004401f4075975e00fe00e807a805301d401f9655005244c435a807f0762033c068c02b0026451c0a081730caa087c05cd3410171033e01f93f700ea00a403f80cf175a44c4015811b16e1033e00e801080ff004c32f80ce80534fdc0068a850af600a201fc07527ee00fc03f812123a6103400b80210cbe00741aa8f1a80ff003c542403fa7ee01d401f8015150e2a14545941b14c500fe9fb8013007e005c17e807b175900fe04d820d27ee01fc32f801d021a2ebc4fc8bab15e62dc478d833b03fa02ac2db81790c8e46eca5e8125170e58ac2ba8b9f1fe220c441b882f109a1d643d18785111a068c01f826a813708340099147028246c4372836906b60b2c87c408383be1acc332801680eb020c03a809b27ee2eba041c075013602bc9fb8bad01a2026c9fb8075015e2eb4005870906d20794ab0801327ee002c8b38e3906062dc4041865905f503461ab8082815f197c9fb80af175d031632f8bb3015f18bc755801681370544014809b02a2040c014c01d005201ea04dc4ed001606d42c580751d56585c00c8b7705fe026a03ac15100fe0d7434e868327ee002c05786fb0b6e0cec03a803304061bdc32f870d002e0edc2c5871f1d56585c88e94630cf61844321852510c2215c3548f910e5207442ea85d3018a0e24068835b03a641e2068c20919aa36bc22e92d3172d0316ab789f480eb01fc19d93f7015e1bec341815106ba01d432f870d002e162c38f8eab2c2e19ec5cf861116e2190c292885d10ae1e7c0e885d517320314579957300560d4c93540c593f20cec0618449172101d69fb89f9040201fc19d80af0b6e1bec3418bad01a22bcc05580c310862e445cc8449170e01d4062852481a34fdc03f833b015e16dc00580d106aa41ea068c083175902be5d580330cbe005c2c58eab2c2e18445b988f300322bd417f811080eb080437d86830aea01d42f58831106e20b4417874b0fae1ce43d7883b07822f1c06e931303aa02bc33e8314818b217c419885d109a15d42f3407f80fe2e049fb801d16f901fe062807f1705033e17e8016818b4fdc005870507be0314b2a8ae6818b201419893f716fa03444f8407f93e24fdc5be807f03522b9a03fd3f700fe0442057c1d901ae057203fc9f116fe2df4102865f0e1a01fc0578ae7002e16dc8cc92d31d56086c2668b7b16f211742ff40af96fa02bc34e829f094102be5bf89f123e256fc5738a7b09a204240c2407f86620d0c8f88ae680f700cc5da4011976200a405793f70016047410686b515ee0cc48c88017099e1314281900500222e545d38005019e157a014c0af00f600acb2a801d17622a2457b8109002e02ac0c284cf172a00a4224927880f74fdc03f401d815e00cc00e8bb300f62be405580c5151651040148811101e204c0ec874b0ea61cdc231802b00320c0c8af8b7706f22e0a062c01d006602bc03d8af90156101c0368019294a1724015830116ed01ee019801d018a01ec54540c58106007401980c5002604acab8815f0dca1f3c5bb40c586aa020e313802a80f700cc00e812923a600645bb8021060202c200ec01d010600aa00ec627015e007403d800f14c501ee38496550d6a224457a833115ce004cab78811101a21343d7807b15e213b4005886706fe18440768ae480f7060c3439285062a01ec572401d815e031400e86b506621c04055812d25ba2e92096c6b50662004c276800b232213141bf8b6f02370c0400c40d196fe03445bd401d8d1a1c2410684ed0016219c314802d003a046c09683bd02e104b610687e108ae00442e48fde823713b40438456818b0a7c38480af09da002c54380f900260cfc7bb9191098a2a0c34682e710ce4b448c980c513160062062c69307d613f2057c9fd006627fc05784ed0016046c4ea80c5101e1d4c408874b00560cfc09686b5002a06841829434825b004c276800b00320c14180801506fe27ba08dc3590412122449240c593f61bfc8a540af806627fc041c4ed00ff002caa8403389da002c03f89fb0b6e020c057835520f60cec4f8803312c902be4fd86f313a9020e03f89fd13f616dc276800b005618541a080af01062752057c02b13fa27ec867802d219a00642ba830513e6474c00a407f82362ec410280170b6e04bc03f812d172901fe00b83b70b6e081426685390c5a248405780e9022e46641c585d10ba6203c062833b0a5e15e43c2807f104d04b60968bb0825f046c5d885b7002e0814af784cd172a04b6224812d2a1104768e980168237046c08e8121094a04bc5bf86830676474c20984d9004205bc5c9412f824255bc409873712e602944c680dc82530484206411d823604740158627001d047608d800f003204742db9441102620cc407883b040a1bf496f85eb0bda15d433286d90d5642ac26187b303162e5c5c7844917090476276800b150e189c0158355002600641818b73097e249208dc1a915ee) (ReplayFast.packedGroup 6 0x4b6a021c03303323fe401d801b0066002c2248043035202ac2248c7f1d76004400780712bce01bc7554043803602ac0058cb125b6126c63b403b803600cc1db80ab0026002c0cc806d00ea037439987850076015c658834500ee0f3c1e583d108924b6c63b8e571c963b140218ea71d5a09a426980871f923b1c1368d5501b101de01d805f806606647fc4057807601b405580dd0e7220dc03a801b006606647fc8431076e004c00583cf07960f4422492db0bd6395c725860500863ab402b839b00be3a3201dc06d00660edc0558013001607f403b803b079601ec94585b71086023c72b407b815600ec2298033079e01dc03680dd0e621fa403a801b00163244065919e807701dc03a806d0036018c03d803b186501ee0fe928b002101de03680ab01ba1cc43f480750066323403b8063007630ba03bc00b079e114c0089195243101d6036801b015607f406e8737102613dc01980870066006c005858b2c2e1c3432f81990e3e004400780190cf6190c03b9341254a01d4a5480fe80ef01b405580dd0e623b2439a87fd03520edc1e783cb00ee32846098c07092a0bfc7128e4526a23a8203bc06d0156004c498910501c208fc07d8e5e8037006c01980ab001606643848d2f00f601fc363811f000a01da03fc00b1a5e0dac1ab802b0e1200140238f3707324a0c068861680f700cc00d800b0e12004c11e85830b121c6a03bce531ce1006e0198013005a08f400c80ab00ee002c00d821f1eee0d5c1b191b704961f3428980870056066445d80f9021239141518e2a80ef006c35c821f066218bc0168033002606649a093cf047a01b402285df072e0064283835f06ae00940158109060a23ba00dc199003600b4009800b047a01d61cb8e6e80830544012403b802202ac0fe80c924020104398403380160664019803b00ea259435a801303324f3c9ef855280eb00b400983630d7208f403a800526824f3c1d58f71008a177c0a18c930a0e477c07e407586c6002c22a80bf236d00ee05580330332002c69787090ab20d5c01580751e6e0e6401d40759a5e4ca401dc7090ab21b141ab8689005602dc68480b9053500ce00b8d970022032405581fd240200ec03a87310e72010441b80332a26115422b86d319620d140558199195a3b2c6514075802201cc1729202807702ac00880c91ff6005a019c0c901e630ba014c6db002100969fb800b004a003c89888910d6a01d41d8802b010e1724802800500de4a0c0484025801e4fdc0038025006600a45374033802a002c8ce877d00563ddc1994029801600440568f77154d0096003801524420042007d3f70052003c00380150022488400980070bae00540648adb15b21bec2db802521662a7432380a9154e018c7548032804b001c56d85b70bae0054064800b159a19140548aa700c6009401d8ea914dd00ee0559204804b2b6c2db86fb002a0d2c019400f802200a400385d7002a03249fb870d0b16009433d8643001e2b6c37d85b701522a9c45380338fde29ba007c58b2c2e001c00a80f90022038c381921322d63e4400784df14d900969fb870d06d2078c9178011000e005407c800b004a29bc17a8a7506ee14ac052808a804b1c3433d864306d20794009875503f248bc003801500160044055802515b616dc1a280a91d36018c5534025802a02ac00893fb283629b40128f9101b500a603a808723a617240378029297a00ac1ad8be2805300a48028005010e17248e993f7001600cc5a98b1100320c04015834912c900ce0148087200a01bc00285c900264fdc00583b7006600ec65a8a5f182602ac00c8ebb1d7a39546e083010a6a07cc722403ba00a041c8e9834500760cd4a27403b810e17240d48a1d00320c0403b4033810e00a4802806f000a4fdc0058a57195e02ac034804f236e3aec2d5842f25b500a604393f7001600442eb802900c600cc01f803b16a2296c65980c903fa02ac6cb83d918f601bc034804f00f342a48db403b807e018c00885d7010e16dc802810700de01e401d8a5927fe049a01dc5b70022175c00587d10ade06ac01d91b71d76431c416823f01563b2490a816480f3175c00589e5169e1f442b7803b10de46da01fc121094900ce01493f7002200cc043800b076e004c2db806f00323f6c71090cf00a64c2c7ce4033810e002c2e4806324420fec4b2402980224fdc01480330022021c00585c924420fec492403380224fdc014803323a61bcc0594033a3020042014c0870b9249540058033005228942db900523a6001458b80ab1d7500a6019803f0052303460280a880ef52f40154029848202a48e980290c8e2d3a01fd4bd229100ce52d8c9d181e30cc064813b24de1e448e983a116a100a6882925923ed00469fb8010803b3e440154011803a00fc014801106960d341a4865f005600cc0628af90e0601fc00b8a8b0e3e162cb0b8109174210545bb4033802201fc019801d00520d2c198803f14c62a1c8e3801480eb162c280808700f2103a019c029003a0d24015834b00221c3401f80af0b1619ec328801905fe2b945b9941b13dd007601f801d0066165403a803f003a1a74014803300f600ac38691f106d2036c0f180c300ee037c5434077805600a401980af111e1aa403b893281872bd457884c32bde2752057c1030065022e35485850a26145c28f913f2415)))) (q (q (ReplayFast.packedGroup 6 0x7400c80270066080c02480630cca0cc4058805b00b20bdc0a9804b14be23cc513404baa3216dc5208a2b089205e40f08a488067002c001801f003a054400980630096018402d83ab06f600ca00ec011002e0094101801d14c2253c52e401f8016024c005801f004d000e00880030016024c00d807b24420edc00d801300160124031823d009a02c403680b5022e42442118389008501ee005809300eb002c0138063016202d42db8b4c8007005c00e8011019201d4910870100e60e7c34d806d000e17240014075802e006c005807500ee00840378007156203d414685750b6e433203bc0b100b601540894075801601c40588063924a018c4b240718192006c00b807124421c0434d807280e32c8c2be8b4c80df005400d80a6800708f49a1800280d70a7c0684069853e0cf2015c3850055000e001820a80130a7c0044067853e0e62032c29f02890186001912080bf0a7c21a405d8006043a02cc02b0006583a026c0031e5101260018f9a808f000c76c404380063de201dc0031bb100e60018f3c806b000c722403180063e7a017c0031f05009e0018f9c80473dac001c00d004e00bc0018005012d000e0118027008e000a011c023006a000c14f8401006200ec1db936b1c2200e41e4802f004608f422484648073000c14f8401076e4dac01a8023005e37dc1e98237005a00e47098e0f084a1dd201dc031080200bc0118043047a2ee401d4043804e00bc0168005017500ee011803500060a7c70f936b1c1900c62158027801a008c018804f006a383401383b700bd009e9fb80270062013c02e4027806200b4027823700464e2c001829f02ea08943b390ed007200d40134039804600d400c802f1bc237dc4758e0a806b003401d802d007200ec0018049009a0a7c91a8039006a010c01d804900ce11e4030403b807200bc032803b0086100402c40678092008c01c945300060a7c862406180060a7c29682250ece1e54011823d005e40cc84a80eb2b01017e0728002807300ec200804308f6013c33080490fa200e40018ebb0256048a01cc043000600bc01c8dea807700ec0248003053e220c84d405786ca0d8c02b40498092100401d8043005e008c037806500b340748684049809200ec0218003053e4dac002825f1d4101260218059009200b40178065076e000c1b1800506ca0d240309051063d012601d804880b300ec0118e1f076e010c001802f005a0194002836306ca0d248db8057a0a20e42024c3b7005e008c024823c80730b4401c404d804600b468e40499772387a023c3550179010e011802f00de02ea01cc1010505000e01580470072000c002802f008600b40738264808f008c2b7804a807300bc158802d0071010e3b2802f805e00ee0278030805f00ec017804320ae03dc01d802f020a102a022c151004a0082021c02f006200b407b8031005a00bcb22800d124900f6899850d29d500ee017811f004601ba017c02f059600ac04e8365073200148db40318046012a017c02300de121a013c7dd1105008e017802b0032008c35e8005003200bc0158023056a00341f4402380620f3c0178027075e00ac01880190546008c09c834b183d009e0188019005e00ac00680850076018c6a6803d004e3f5a01ec85b08fd00ee00c802f00560d9415d82a3001a0ca41cc806a806300c41ee802f0056011401883dd005e000c01583ab0822025401d84d7009a3f5a018c049008600bc018803d047600bc001801700d2097c3e84031808e08d404694250112045402c93f703623aa4b2a80190dca238c01840498086011c11a808d005e03343aa83a3024208ec2a886612b7e415c1ad807d0eda0d7a021c02f000600ac021823500320a8c15d83a50d7a012427a80671fad0126107802f005600641d282bb054601249b894250cd2537c77a4043805e00ac02180458d7a0062021c03b020608ec01780030056010c6498413041a0d9426b879b1fae0ca409f83b10642224462b82e51de23a0a021c02f0006040c015942500760ca41b28399049209143e3913526a500f60178003013e2dac4c4403b805e03540154039a2a23c02017c02f024a4fdc01c803b079e115a01dc02f007200ec0028081076e002c14f868b246a0f2c2298e5f04ba026401e8349295500ee22b803980720e24017823b046a00e4200829f076e4dac002800d0076097401e403b85960b446894039a7ee00bc94783dd0476002c01c801908f611540858082807300bc22a800b251e0f74200829f1106042c72f402f805e0f3c0178087005e00ec07c823b001a0dac3088019076e0a7c11a83cb246a00e201dc02f076e0a7c200936b04760dac308800d003208d41e5802500734264296806d29ca3c24842909b1f9e00e41128fc902ae179413d86ee807353942ad8f52805f4fdc22b802f085600bc024823b00763e4487c802106920ec420e8576805f1004005803900c64ca414f8883005d00e6021840100160a7c01c88831cbe0974050803c807308ec005852d053e00e4112876b0f52010c0a8865f06160062021d371284a00ec02292a50756018cab88295018100eea12840b00160d24019c245236d006e009803b047a066400d802d000a028a00dc01b08a600cc009800b093a01e200dc0330156017c021803b0036004c0fe823d0892162c00580110192480413a8ebb1d1e) (ReplayFast.packedGroup 4 0x13ec2ab882321da08b4a7f8001005e22541e3804280134fdc00b865f0022000c00d8009003e00c401080332caa22441d8806b00320c04588403380362d5465891eb00da0e7a018c01f002e00b60168002803f007c01080090036005c32f8011000600649108301006259544488b0f076201aa018cb510252303a00fc009002e197c008801f2caa1fac2be828c801300ac01980210006005c30a869d003600440068013004e00c42a9806d073e2d3496d80d3001100ce00b8003005600b63138006805716dc014c00d004d007e00d801100e2029a00ec2ff0031003e0a8800e80074fdc001400b8cbe162c00b40038016000c0168237003a08ec00c8063009a00ec02d80530052007c0278043004e00ec02e8005236e00d46158056805308ec01d804f008600dc1b68237009a014c10a800b0022018c02d80b1066200b4018802702ea15bc00d80c9005201d407783b7004a081490f80e90d3e20fc0aa8b1905d61efc0c095848053005c6cb8011003601c4037802b243e069c01480730846029497880f1101a0cc402d87af16324b0c0638b46805701dc0788b22803f014400a401d80aa1c2401e8d2f0055000e00580930022000c00f800b003a197c0198015008a02c402d809b00730ec41fd8027007216dc1208a268067002c0018011003e)) (q (ReplayFast.packedGroup 3 0x103401c400b802e0044000802b14b60a6485389ea8013005c32f80110002000c1828301002a1ad444883b100d6286c50b90a713b1001e182802480034fdc0048003001e00040048003003a0092000c00b003600040039655196a0e74609400b80160024001800f8c4e0092005c0090006009400e801100360004005800f2caa48845a7400fa44232ca005c0110002002cb0b85512442303a000c69d001200ac000800f0059000634e8009001e0002003cb5300162d4cb0b8b10800300ac004800d000216ec0134001800e00340098001047a0174027800b000a01e463e4001800e004c001823b00320bfc1db804d0092) (q (ReplayFast.packedGroup 2 0xa42db800b2caa002419f8109001a000c0118047069a017c122806480170004530839d1441002600089d9073a27a2002c009002e000400680130006189c00c80150602008450e8365081a451c0028067236d00269fb800b2caa002400c400b8032005c32f8011000200340018305002a00840058121007e) (ReplayFast.packedGroup 1 0x20024001800714b9000e00480050002000c020839d00d20062004c009000f006400280070005002600c800500820004001801505fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32223 : (runProg 6 (evenMask 217) (s32223,get4 s32223 0) p32223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [40, 43] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h92 h96 h104 h106 h108 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32223 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R (R Z7448 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z4813 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1924,Z5624,Z1924,Z1924⟩,⟨(R u113 Z2946 113),(R (R (R Z6824 u44 44) u92 92) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4000 u72 72),Z7730,(R u84 Z177 84)⟩,⟨Z1257,(R Z4958 u87 87),Z1257,Z1257⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5816,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3127 63),(R Z6972 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4318 u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,Z5107,Z1398,Z1398⟩,⟨(R u49 Z2514 49),(R (R Z6151 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R Z7115 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4606,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1734 u42 42),(R Z5452 u87 87),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u84 Z2682 84),(R (R Z6584 u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3525,(R Z7256 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3774,(R (R (R Z7573 u44 44) u92 92) u108 108),(R u65 Z27 65)⟩,⟨(R u22 Z881 22),(R Z4837 u72 72),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u104 Z1954 104),Z5683,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2991 u42 42),(R (R Z6876 u44 44) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4041 u72 72),(R Z7764 u110 110),(R u65 Z239 65)⟩,⟨Z1289,Z4990,Z1289,Z1289⟩,⟨(R Z2238 u108 108),(R Z5861 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3183,(R (R Z6996 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u106 Z498 106),(R Z4362 u87 87),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1482,Z5152,Z1482,Z1482⟩,⟨(R u113 Z2535 113),(R Z6212 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7178 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z691,Z4708,Z691,Z691⟩,⟨Z1796,(R Z5498 u87 87),Z1796,Z1796⟩,⟨(R u113 Z2733 113),Z6672,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,(R (R Z7287 u82 82) u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,Z7631,(R u1 Z44 1)⟩,⟨(R u22 Z1025 22),(R Z4875 u72 72),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2009 104),(R Z5758 u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3013,(R Z6909 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z4086,(R (R (R Z7833 u44 44) u108 108) u110 110),(R (R Z299 u72 72) u86 86)⟩,⟨Z1305,Z5028,Z1305,Z1305⟩,⟨Z2350,Z5991,Z2350,Z2350⟩,⟨Z3218,(R Z7032 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z544 79),(R Z4412 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1518 22),(R Z5180 u120 120),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2568 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3417,(R Z7199 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z720 u110 110),(R Z4739 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5527,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2796,(R (R Z6726 u44 44) u108 108),Z2796,Z2796⟩,⟨Z3633,(R Z7328 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R (R (R Z7681 u44 44) u92 92) u108 108),(R u65 Z126 65)⟩,⟨(R u22 Z1096 22),(R Z4903 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2105 u42 42),(R Z5787 u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3073,Z6937,Z3073,Z3073⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4142,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1344,Z5056,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6072,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7052 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4496,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5423 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6495,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3464,(R (R Z7235 u82 82) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z741 15),(R Z4760 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1896,Z5565,Z1896,Z1896⟩,⟨(R (R Z2855 u87 87) u120 120),Z6769,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3668,(R (R Z7418 u44 44) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R (R Z7456 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4818 u72 72),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1932,Z5643,Z1932,Z1932⟩,⟨(R u113 Z2955 113),Z6837,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4012 u72 72),Z7739,(R Z189 u72 72)⟩,⟨Z1264,(R Z4964 u87 87),Z1264,Z1264⟩,⟨Z2189,(R Z5829 u120 120),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R (R Z6978 u92 92) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z471,(R Z4330 u87 87),Z471,Z471⟩,⟨(R (R Z1416 u20 20) u32 32),Z5113,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u49 Z2521 49),Z6164,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7132 u44 44) u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4638 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 Z1749 106),(R (R Z5470 u87 87) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u84 Z2689 84),(R (R Z6612 u44 44) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3536,(R Z7264 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R Z7577 u92 92),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z4847 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1962 104),(R Z5699 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u106 Z2997 106),Z6886,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4046 u72 72),(R (R Z7771 u44 44) u108 108),(R u22 Z259 22)⟩,⟨Z1293,(R Z4999 u120 120),Z1293,Z1293⟩,⟨Z2300,(R Z5866 u120 120),Z2300,Z2300⟩,⟨Z3196,Z7000,Z3196,Z3196⟩⟩,⟨⟨(R u106 Z503 106),(R Z4368 u87 87),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1495 u95 95),Z5156,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2540 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3341,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z695,Z4716,Z695,Z695⟩,⟨Z1808,(R Z5502 u87 87),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3585,(R Z7291 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R Z7642 u92 92),(R u65 Z65 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z4882 u72 72),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u104 Z2057 104),Z5764,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u63 Z3037 63),(R Z6914 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4109 u120 120),(R (R (R Z7844 u44 44) u108 108) u110 110),(R u15 Z308 15)⟩,⟨Z1314,Z5034,Z1314,Z1314⟩,⟨Z2357,(R (R Z6011 u44 44) u108 108),Z2357,Z2357⟩,⟨(R Z3226 u110 110),(R Z7037 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z555 79),Z4424,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1527 96),Z5185,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2573 113),Z6412,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3433,(R Z7216 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z726 15),(R Z4745 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1850 104),Z5531,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6733,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,⟨Z3641,Z7344,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,Z7689,(R u65 Z130 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4911,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u106 Z2112 106),Z5792,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3093,Z6943,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z415 1),Z4154,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R Z5092 u87 87),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6087 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7077 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z602,Z4506,Z602,Z602⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R (R Z5428 u87 87) u120 120),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u113 Z2634 113),Z6512,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R Z7240 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),(R Z4766 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1901,Z5580,Z1901,Z1901⟩,⟨(R Z2881 u24 24),Z6782,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3680,(R Z7423 u92 92),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R (R Z7480 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4823 u72 72) u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1942,(R Z5650 u120 120),Z1942,Z1942⟩,⟨Z2965,Z6846,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),(R Z4020 u72 72),Z7746,(R u65 Z221 65)⟩,⟨Z1273,Z4971,Z1273,Z1273⟩,⟨(R Z2211 u44 44),Z5834,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3162 127),Z6982,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4348 u87 87),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1468,(R Z5124 u120 120),Z1468,Z1468⟩,⟨(R u113 Z2527 113),(R (R Z6187 u82 82) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R (R (R Z7163 u44 44) u108 108) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),Z4692,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1761,(R Z5477 u87 87),Z1761,Z1761⟩,⟨(R u49 Z2706 49),Z6624,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7270 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R (R Z7592 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z4863 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,Z5703,Z1977,Z1977⟩,⟨Z3004,Z6899,Z3004,Z3004⟩⟩,⟨⟨(R u22 Z267 22),(R Z4062 u87 87),(R (R Z7789 u44 44) u108 108),(R u22 Z267 22)⟩,⟨Z1297,Z5017,Z1297,Z1297⟩,⟨Z2321,(R Z5870 u120 120),Z2321,Z2321⟩,⟨Z3201,(R Z7012 u110 110),Z3201,Z3201⟩⟩,⟨⟨Z512,Z4384,Z512,Z512⟩,⟨Z1500,(R Z5162 u120 120),Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R Z6228 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z7189 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z703,(R Z4724 u120 120),Z703,Z703⟩,⟨Z1814,(R (R Z5506 u87 87) u120 120),Z1814,Z1814⟩,⟨(R u22 Z2757 22),(R (R Z6687 u44 44) u108 108),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3591,Z7296,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3863,(R Z7650 u92 92),(R Z87 u82 82)⟩,⟨(R u22 Z1082 22),(R Z4894 u72 72),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),Z5779,(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R u127 Z3051 127),Z6921,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4118,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1333,(R Z5048 u120 120),Z1333,Z1333⟩,⟨Z2364,Z6031,Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R Z7042 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z565,Z4452,Z565,Z565⟩,⟨Z1533,Z5189,Z1533,Z1533⟩,⟨(R u49 Z2595 49),(R (R Z6432 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,(R Z7224 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z730 15),(R Z4749 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z1863 104),Z5550,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2808 63),(R (R Z6752 u82 82) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3647,Z7360,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z152,(R Z3974 u72 72),Z7695,Z152⟩,⟨(R Z1151 u24 24),(R Z4918 u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2119 106),Z5807,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3108,Z6960,Z3108,Z3108⟩⟩,⟨⟨Z429,Z4176,Z429,Z429⟩,⟨Z1383,(R Z5097 u87 87),Z1383,Z1383⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6104 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),Z7097,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4574,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5439 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2653,Z6536,Z2653,Z2653⟩,⟨Z3498,(R Z7246 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4801 u72 72) u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z5584 u120 120),Z1911,Z1911⟩,⟨(R (R Z2885 u24 24) u40 40),Z6790,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3697,(R Z7432 u92 92),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R Z7485 u110 110),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4832 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1948 u40 40),Z5668,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2987,(R (R Z6858 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z232 65),(R Z4034 u72 72),(R (R Z7760 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1285,(R Z4976 u120 120),Z1285,Z1285⟩,⟨Z2230,Z5856,Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z6989,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4356 u87 87),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1478,(R Z5135 u120 120),Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R Z6200 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z7170,Z3324,Z3324⟩⟩,⟨⟨Z671,(R Z4700 u120 120),Z671,Z671⟩,⟨Z1787,(R Z5484 u87 87),Z1787,Z1787⟩,⟨(R u49 Z2719 49),(R Z6659 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R (R (R Z7623 u44 44) u108 108) u110 110),(R u1 Z40 1)⟩,⟨(R u84 Z1006 84),(R Z4867 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2002 u40 40),Z5707,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3008 106),(R (R Z6905 u82 82) u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z295 u72 72),Z4070,(R (R Z7810 u44 44) u108 108),(R Z295 u72 72)⟩,⟨Z1301,Z5024,Z1301,Z1301⟩,⟨(R Z2343 u110 110),Z5955,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3210,(R (R Z7028 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z525 15),Z4406,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u22 Z1508 22),Z5167,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2548 49),Z6311,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,(R Z7193 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z711,(R Z4733 u72 72),Z711,Z711⟩,⟨Z1821,(R Z5518 u120 120),Z1821,Z1821⟩,⟨(R u22 Z2769 22),(R Z6714 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3598,Z7322,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R (R (R Z7673 u44 44) u92 92) u108 108),(R u65 Z115 65)⟩,⟨(R u22 Z1086 22),(R Z4899 u72 72),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2083,(R Z5783 u120 120),Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6933,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4134,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1339 u82 82),Z5052,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2373 u42 42),Z6044,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3238 63),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z579,Z4468,Z579,Z579⟩,⟨(R u96 Z1542 96),(R Z5418 u87 87),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2607 49),(R (R (R Z6475 u44 44) u92 92) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,(R (R Z7228 u82 82) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),(R Z4755 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1874,Z5558,Z1874,Z1874⟩,⟨(R u63 Z2820 63),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3661,(R (R Z7389 u44 44) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z3990 u72 72) u87 87),(R (R Z7724 u44 44) u108 108),(R Z165 u20 20)⟩,⟨Z1236,(R Z4953 u87 87),Z1236,Z1236⟩,⟨(R u106 Z2172 106),Z5812,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z6967 u110 110),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5101 u87 87),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6128,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3265 63),Z7105,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4588,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5445 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u20 20),(R Z6555 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3506,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z758,(R (R Z4809 u72 72) u87 87),Z758,Z758⟩,⟨Z1919,Z5613,Z1919,Z1919⟩,⟨(R u49 Z2932 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3706,(R Z7440 u110 110),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7450,(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z4814 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1929,Z5628,Z1929,Z1929⟩,⟨(R u113 Z2947 113),(R (R Z6825 u92 92) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4002 u72 72),Z7732,(R u84 Z181 84)⟩,⟨Z1259,(R Z4961 u87 87),Z1259,Z1259⟩,⟨(R (R u106 Z2186 106) u108 108),Z5823,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3128 63),(R Z6973 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4320 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z5110,Z1404,Z1404⟩,⟨(R u49 Z2515 49),(R (R Z6152 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z7117 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4610 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1735,(R Z5453 u87 87),Z1735,Z1735⟩,⟨(R u84 Z2683 84),(R Z6587 u110 110),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3527,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R (R Z7574 u92 92) u110 110),(R u65 Z28 65)⟩,⟨(R u22 Z882 22),(R Z4843 u72 72),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1956,Z5694,Z1956,Z1956⟩,⟨Z2992,(R Z6879 u110 110),Z2992,Z2992⟩⟩,⟨⟨Z244,(R Z4042 u72 72),Z7766,Z244⟩,⟨Z1290,Z4993,Z1290,Z1290⟩,⟨(R Z2240 u108 108),(R Z5863 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3188,(R Z6997 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u106 Z500 106),(R Z4363 u87 87),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1490,Z5153,Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R (R (R Z6213 u44 44) u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3331,(R Z7179 u82 82),Z3331,Z3331⟩⟩,⟨⟨Z692,(R Z4710 u120 120),Z692,Z692⟩,⟨Z1798,(R Z5499 u87 87),Z1798,Z1798⟩,⟨(R u113 Z2738 113),(R (R (R Z6673 u44 44) u108 108) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,(R (R Z7288 u82 82) u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,Z7632,(R u1 Z45 1)⟩,⟨Z1049,(R Z4877 u72 72),Z1049,Z1049⟩,⟨(R u104 Z2010 104),Z5760,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3018,(R Z6911 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z300,Z4088,(R (R Z7834 u44 44) u108 108),Z300⟩,⟨Z1306,Z5031,Z1306,Z1306⟩,⟨Z2351,Z5995,Z2351,Z2351⟩,⟨Z3221,(R Z7033 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z545 79),Z4418,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1519,Z5182,Z1519,Z1519⟩,⟨(R u113 Z2569 113),Z6339,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,(R Z7200 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z721 u110 110),(R Z4741 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u104 Z1845 104),Z5528,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2800 u120 120),(R Z6727 u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3635,(R Z7333 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R (R Z7683 u92 92) u110 110),(R u65 Z127 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4906 u87 87),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2107 u42 42),Z5788,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3080,Z6938,Z3080,Z3080⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4144,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1349,(R Z5088 u87 87),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6080,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7069,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4498,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5425 u87 87),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2624 113),Z6500,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R (R Z7236 u82 82) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),(R Z4763 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R Z5574 u120 120),Z1897,Z1897⟩,⟨Z2860,(R (R Z6774 u44 44) u108 108),Z2860,Z2860⟩,⟨Z3670,(R Z7419 u110 110),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7458,(R u1 Z9 1)⟩,⟨(R u79 Z788 79),(R Z4820 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1933,Z5646,Z1933,Z1933⟩,⟨(R u113 Z2956 113),Z6839,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z194,(R Z4014 u72 72),(R (R Z7743 u44 44) u108 108),Z194⟩,⟨Z1265,(R Z4965 u87 87),Z1265,Z1265⟩,⟨Z2203,Z5831,Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R Z6979 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4332 u87 87),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1420 u20 20) u32 32),Z5114,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u49 Z2524 49),Z6168,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),Z7135,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4676,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1753 106),(R Z5471 u87 87),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2693 84),(R Z6615 u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3538,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7583 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z4848 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1963 104),Z5700,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2998,Z6888,Z2998,Z2998⟩⟩,⟨⟨(R u22 Z261 22),(R Z4048 u72 72),(R (R Z7782 u44 44) u108 108),(R u22 Z261 22)⟩,⟨Z1294,Z5000,Z1294,Z1294⟩,⟨Z2304,(R Z5867 u120 120),Z2304,Z2304⟩,⟨Z3198,(R (R Z7004 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u106 Z504 106),Z4370,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1496 u95 95),Z5157,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2541,(R (R Z6220 u82 82) u110 110),Z2541,Z2541⟩,⟨Z3352,(R (R Z7184 u82 82) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z696,Z4718,Z696,Z696⟩,⟨Z1809,(R (R Z5503 u87 87) u120 120),Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3586,(R Z7292 u82 82),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R Z7644 u92 92),(R u65 Z66 65)⟩,⟨(R Z1074 u86 86),(R Z4890 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2058 104),Z5774,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z3045 127),(R Z6915 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4110 u120 120),(R (R (R Z7845 u44 44) u108 108) u110 110),(R u15 Z309 15)⟩,⟨Z1320,Z5035,Z1320,Z1320⟩,⟨Z2358,(R (R Z6012 u44 44) u108 108),Z2358,Z2358⟩,⟨(R Z3227 u110 110),(R Z7038 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z556 79),Z4430,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1529 96),Z5186,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2575 113),Z6416,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R Z7217 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z727 15),(R Z4746 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1851 104),Z5546,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2804 u86 86),Z6746,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3642,(R (R Z7348 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,Z3883,(R (R Z7692 u44 44) u108 108),Z139⟩,⟨(R (R u22 Z1102 22) u24 24),Z4913,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u106 Z2113 106),Z5802,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3094 u44 44),Z6944,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),Z4170,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1366,(R Z5093 u87 87),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6095,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7078 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4510,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1659,(R Z5429 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R (R Z6515 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),(R Z4767 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1905,(R Z5581 u120 120),Z1905,Z1905⟩,⟨(R (R Z2882 u24 24) u40 40),Z6783,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3684,(R Z7424 u92 92),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R (R Z7481 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4824 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1943,(R Z5651 u120 120),Z1943,Z1943⟩,⟨Z2966,Z6847,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z225 65),(R Z4028 u72 72),(R (R Z7754 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z1280,Z4973,Z1280,Z1280⟩,⟨(R Z2212 u44 44),Z5837,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),Z6984,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4350 u87 87),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1469,Z5128,Z1469,Z1469⟩,⟨(R u113 Z2528 113),(R Z6192 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R (R Z7165 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),Z4694,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R (R Z5478 u87 87) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R (R Z6653 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,Z7595,(R u1 Z37 1)⟩,⟨(R Z969 u87 87),(R Z4864 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1989,Z5704,Z1989,Z1989⟩,⟨(R u106 Z3005 106),(R Z6901 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z282,(R Z4063 u87 87),Z7794,Z282⟩,⟨Z1298,(R Z5018 u120 120),Z1298,Z1298⟩,⟨Z2338,Z5871,Z2338,Z2338⟩,⟨Z3202,Z7013,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z513 15),Z4386,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u22 Z1505 22),Z5163,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2545 49),(R Z6232 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3393,(R (R Z7190 u82 82) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z705,(R Z4726 u120 120),Z705,Z705⟩,⟨Z1815,(R (R Z5507 u87 87) u120 120),Z1815,Z1815⟩,⟨(R u22 Z2766 22),(R (R Z6688 u44 44) u108 108),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3594,Z7297,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R (R (R Z7655 u44 44) u92 92) u108 108),(R u1 Z91 1)⟩,⟨(R u22 Z1083 22),(R Z4896 u72 72),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z5780 u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u127 Z3056 127),Z6923,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4120,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5049,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2368,(R Z6035 u82 82),Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R Z7043 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z568,Z4456,Z568,Z568⟩,⟨Z1536,(R Z5190 u120 120),Z1536,Z1536⟩,⟨(R u49 Z2596 49),Z6448,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R Z7225 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),(R Z4750 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1868 u108 108),Z5554,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2811 63),(R Z6753 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,(R (R Z7365 u44 44) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z154,(R Z3976 u72 72),Z7696,Z154⟩,⟨(R Z1153 u24 24),Z4919,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z5809,Z2135,Z2135⟩,⟨(R Z3118 u108 108),Z6961,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4178 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,(R Z5098 u87 87),Z1387,Z1387⟩,⟨(R Z2477 u44 44),Z6111,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3258 127),Z7098,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4576,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5440 u87 87) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2659,Z6539,Z2659,Z2659⟩,⟨Z3500,(R Z7247 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4803 u72 72) u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,(R Z5585 u120 120),Z1912,Z1912⟩,⟨Z2912,Z6791,Z2912,Z2912⟩,⟨Z3699,(R Z7433 u92 92),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,Z7486,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4834 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1950 u40 40),(R Z5669 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2988 u42 42),(R (R Z6869 u44 44) u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4036 u72 72),(R (R Z7761 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1286,Z4978,Z1286,Z1286⟩,⟨Z2235,(R Z5857 u120 120),Z2235,Z2235⟩,⟨Z3175,Z6990,Z3175,Z3175⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4358 u87 87) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1479,Z5148,Z1479,Z1479⟩,⟨(R u113 Z2532 113),(R Z6203 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z7173 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z688,Z4701,Z688,Z688⟩,⟨Z1788,(R Z5486 u87 87),Z1788,Z1788⟩,⟨(R u113 Z2727 113),Z6663,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3566,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R (R Z7624 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4870 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2004 104),Z5755,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3009,(R Z6906 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4074,(R (R Z7811 u44 44) u108 108),(R (R Z296 u72 72) u86 86)⟩,⟨Z1302,Z5025,Z1302,Z1302⟩,⟨(R Z2344 u110 110),Z5959,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3212,(R (R Z7029 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z531 15),(R Z4409 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1509 22),Z5168,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2549 49),Z6316,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,(R Z7194 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z714,(R (R Z4736 u72 72) u87 87),Z714,Z714⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨(R u22 Z2773 22),Z6716,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3613,Z7324,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R (R (R (R Z7678 u44 44) u92 92) u108 108) u110 110),(R u65 Z116 65)⟩,⟨(R u22 Z1093 22),(R Z4900 u72 72),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2095,Z5784,Z2095,Z2095⟩,⟨(R u127 Z3063 127),(R Z6934 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4136,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5053,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2401,Z6063,Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R (R Z7049 u82 82) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z582,Z4474,Z582,Z582⟩,⟨(R Z1551 u86 86),(R Z5419 u87 87),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2610 49),(R (R (R Z6476 u44 44) u92 92) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R (R Z7230 u82 82) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),(R Z4756 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1892,Z5561,Z1892,Z1892⟩,⟨(R u63 Z2826 63),(R Z6761 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3663,(R (R Z7390 u44 44) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z3994 u72 72),(R (R Z7725 u44 44) u108 108),(R Z167 u20 20)⟩,⟨Z1239,(R Z4954 u87 87),Z1239,Z1239⟩,⟨(R u106 Z2182 106),Z5813,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6969,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4188,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5103,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2509 49),Z6131,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7106,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4592,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5449 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u20 20),Z6563,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3517,(R (R Z7253 u82 82) u110 110),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1920,(R Z5614 u120 120),Z1920,Z1920⟩,⟨Z2935,Z6816,Z2935,Z2935⟩,⟨Z3716,Z7441,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,Z7451,(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R Z4816 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1930,Z5639,Z1930,Z1930⟩,⟨(R u113 Z2952 113),(R Z6827 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4004 u72 72),(R (R Z7736 u44 44) u108 108),(R u84 Z183 84)⟩,⟨Z1260,(R Z4962 u87 87),Z1260,Z1260⟩,⟨(R (R u106 Z2187 106) u110 110),Z5824,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3137 63),(R Z6974 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z455,(R Z4322 u87 87),Z455,Z455⟩,⟨Z1410,Z5111,Z1410,Z1410⟩,⟨(R u49 Z2518 49),(R Z6155 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4614,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1736 u42 42),(R Z5468 u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2687,Z6607,Z2687,Z2687⟩,⟨Z3528,(R Z7262 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R Z7575 u92 92),(R u65 Z29 65)⟩,⟨(R Z888 u20 20),(R Z4845 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1957,(R Z5695 u120 120),Z1957,Z1957⟩,⟨(R u106 Z2994 106),Z6881,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z247,(R Z4043 u72 72),Z7767,Z247⟩,⟨Z1291,Z4997,Z1291,Z1291⟩,⟨Z2241,Z5864,Z2241,Z2241⟩,⟨Z3189,Z6998,Z3189,Z3189⟩⟩,⟨⟨(R u106 Z501 106),(R Z4364 u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1491,(R Z5154 u120 120),Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3333,(R Z7180 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z693,(R Z4712 u120 120),Z693,Z693⟩,⟨Z1799,(R (R Z5500 u87 87) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2739 113),(R (R (R Z6675 u44 44) u108 108) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3581,(R (R Z7289 u82 82) u110 110),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3849,(R (R (R Z7638 u44 44) u92 92) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4879 u72 72),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u104 Z2013 104),Z5762,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3024 63),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4092,(R (R Z7836 u44 44) u108 108),(R u15 Z302 15)⟩,⟨Z1307,Z5032,Z1307,Z1307⟩,⟨Z2352,Z5999,Z2352,Z2352⟩,⟨(R Z3224 u110 110),Z7034,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z550 79),Z4420,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1520 22),Z5183,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2570 113),Z6344,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,(R Z7201 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R Z722 u110 110),(R Z4742 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1847,(R Z5529 u120 120),Z1847,Z1847⟩,⟨(R (R Z2801 u86 86) u120 120),Z6729,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3637,(R (R (R Z7338 u44 44) u92 92) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R Z7685 u92 92),(R u65 Z128 65)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4907,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2108 u42 42),Z5790,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,(R (R Z6941 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,⟨Z1355,(R Z5089 u87 87),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6083 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7070 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4500,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5426 u87 87),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2632 113),Z6503,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R (R Z7237 u82 82) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z743 79),(R Z4764 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1899,Z5577,Z1899,Z1899⟩,⟨Z2870,Z6780,Z2870,Z2870⟩,⟨Z3672,Z7421,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,Z7459,(R u1 Z12 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4821 u72 72),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1934,Z5648,Z1934,Z1934⟩,⟨(R u113 Z2958 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4016 u72 72),(R Z7744 u110 110),(R u1 Z201 1)⟩,⟨Z1267,Z4967,Z1267,Z1267⟩,⟨Z2204,(R Z5832 u120 120),Z2204,Z2204⟩,⟨(R u127 Z3153 127),(R Z6980 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4338 u87 87),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1447,Z5122,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6175 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7147 u44 44) u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4680,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1755 106),(R Z5472 u87 87),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2694 u120 120),Z6619,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3539,(R (R Z7268 u82 82) u110 110),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,Z7587,(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R Z4859 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1966 104),Z5701,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3002,Z6891,Z3002,Z3002⟩⟩,⟨⟨Z262,Z4052,(R (R (R Z7787 u44 44) u108 108) u110 110),Z262⟩,⟨Z1295,Z5001,Z1295,Z1295⟩,⟨Z2318,Z5868,Z2318,Z2318⟩,⟨Z3199,Z7007,Z3199,Z3199⟩⟩,⟨⟨(R u106 Z505 106),Z4372,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1497 u95 95),Z5160,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2542 49),(R Z6223 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z7186 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z697,Z4720,Z697,Z697⟩,⟨Z1812,(R Z5504 u87 87),Z1812,Z1812⟩,⟨Z2750,(R (R Z6683 u44 44) u108 108),Z2750,Z2750⟩,⟨Z3587,Z7294,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R (R (R Z7647 u44 44) u92 92) u108 108),(R u65 Z68 65)⟩,⟨(R Z1075 u87 87),(R (R Z4891 u72 72) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u104 Z2061 104),Z5775,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3049 127),(R Z6916 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4111 u120 120),(R (R Z7846 u44 44) u108 108),(R u15 Z317 15)⟩,⟨Z1321,Z5043,Z1321,Z1321⟩,⟨Z2362,(R Z6015 u110 110),Z2362,Z2362⟩,⟨(R Z3228 u110 110),(R Z7040 u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z557 79),Z4432,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1530 96),(R Z5187 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2593 u82 82),Z6428,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3436,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z728 15),(R Z4747 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1856 104),Z5547,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6748 u82 82),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3644,Z7351,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R Z7693 u110 110),Z141⟩,⟨Z1141,Z4916,Z1141,Z1141⟩,⟨(R u106 Z2115 106),Z5803,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3096 u44 44),Z6945,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4172,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,(R Z5094 u87 87),Z1381,Z1381⟩,⟨Z2454,Z6096,Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z7080,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4568,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5430 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6516 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R (R Z7244 u82 82) u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4799 u72 72) u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1906,Z5582,Z1906,Z1906⟩,⟨(R (R Z2883 u24 24) u40 40),Z6784,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3686,(R (R (R Z7429 u44 44) u92 92) u108 108),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R (R Z7482 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4825 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1944,Z5652,Z1944,Z1944⟩,⟨Z2978,(R (R Z6851 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z226 65),(R Z4030 u72 72),Z7757,(R u65 Z226 65)⟩,⟨Z1282,Z4974,Z1282,Z1282⟩,⟨(R Z2214 u44 44),Z5853,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z6987 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z486,(R Z4352 u87 87),Z486,Z486⟩,⟨Z1470,Z5132,Z1470,Z1470⟩,⟨(R u113 Z2529 113),(R Z6195 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R Z7166 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),Z4696,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,(R Z5479 u87 87),Z1770,Z1770⟩,⟨(R u49 Z2713 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3553,(R Z7280 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R (R Z7600 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4865 u72 72) u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1990,(R Z5705 u120 120),Z1990,Z1990⟩,⟨Z3006,(R Z6902 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z291,(R Z4064 u87 87),(R (R (R Z7808 u44 44) u108 108) u110 110),Z291⟩,⟨Z1299,Z5020,Z1299,Z1299⟩,⟨Z2339,(R Z5872 u120 120),Z2339,Z2339⟩,⟨Z3203,Z7014,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z518 15),Z4400,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1506,Z5164,Z1506,Z1506⟩,⟨(R u49 Z2546 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,(R Z7191 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z708,(R Z4728 u120 120),Z708,Z708⟩,⟨Z1817,(R Z5508 u87 87),Z1817,Z1817⟩,⟨Z2767,(R Z6695 u110 110),Z2767,Z2767⟩,⟨Z3595,(R (R Z7302 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R (R (R Z7662 u44 44) u92 92) u108 108),(R u1 Z92 1)⟩,⟨(R u22 Z1084 22),(R Z4897 u72 72),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z5781,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u127 Z3057 127),(R (R Z6927 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4130 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5050,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2369 u42 42),(R Z6036 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3235 63),(R Z7044 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z573,(R Z4458 u120 120),Z573,Z573⟩,⟨(R u96 Z1538 96),(R Z5191 u120 120),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2597 49),(R Z6456 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,(R Z7226 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4753 u72 72) u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z5555,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6754 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R (R Z7383 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z159,(R Z3978 u72 72),(R Z7708 u110 110),Z159⟩,⟨(R Z1154 u24 24),Z4920,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2170 106),Z5810,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3119 u92 92),Z6963,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4180 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5099 u87 87) u120 120),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2478 u40 40),Z6112,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4578 u120 120),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5441 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2664,(R (R Z6551 u44 44) u108 108),Z2664,Z2664⟩,⟨Z3503,(R Z7248 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4804 u72 72) u87 87),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1913,Z5586,Z1913,Z1913⟩,⟨(R u49 Z2920 49),(R Z6806 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3701,Z7434,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,Z7488,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4835 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1951 104),Z5670,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2989 u42 42),(R (R (R Z6874 u44 44) u108 108) u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4038 u72 72) u120 120),(R (R Z7762 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1287,Z4987,Z1287,Z1287⟩,⟨(R Z2236 u108 108),Z5859,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,Z6991,Z3177,Z3177⟩⟩,⟨⟨Z496,(R (R Z4360 u87 87) u120 120),Z496,Z496⟩,⟨Z1480,Z5149,Z1480,Z1480⟩,⟨(R u113 Z2533 113),(R Z6204 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3326,(R Z7175 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z689,Z4702,Z689,Z689⟩,⟨Z1789,(R Z5487 u87 87),Z1789,Z1789⟩,⟨(R u113 Z2731 113),Z6667,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R (R Z7625 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4872 u72 72),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 Z2006 104),Z5756,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3010 106),(R Z6907 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z4076,(R Z7812 u110 110),(R (R Z297 u72 72) u86 86)⟩,⟨Z1303,(R Z5026 u120 120),Z1303,Z1303⟩,⟨(R Z2345 u110 110),(R Z5963 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3214,(R (R Z7030 u44 44) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z539 79),(R Z4410 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1510,Z5178,Z1510,Z1510⟩,⟨(R u49 Z2550 49),Z6319,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3410,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3410,Z3410⟩⟩,⟨⟨Z718,(R Z4737 u72 72),Z718,Z718⟩,⟨Z1828,Z5523,Z1828,Z1828⟩,⟨Z2774,(R Z6719 u92 92),Z2774,Z2774⟩,⟨Z3620,Z7326,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R (R (R Z7679 u44 44) u92 92) u108 108),(R u65 Z117 65)⟩,⟨(R u22 Z1094 22),(R (R Z4901 u72 72) u120 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2102,Z5785,Z2102,Z2102⟩,⟨Z3068,Z6935,Z3068,Z3068⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4138,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,(R Z5054 u120 120),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6068,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7050 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4476,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5421 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6483 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,(R (R (R (R Z7233 u44 44) u82 82) u92 92) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z738 15),(R Z4758 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1893,Z5562,Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R Z6762 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R Z7411 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z3996 u72 72),(R (R Z7726 u44 44) u108 108),(R u84 Z175 84)⟩,⟨Z1242,(R Z4956 u87 87),Z1242,Z1242⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z5814 u120 120),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R (R Z3123 u92 92) u108 108),Z6970,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4314 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1393 u95 95),Z5105,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2510 49),Z6139,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z7107 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4600,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,(R Z5450 u87 87),Z1712,Z1712⟩,⟨(R Z2673 u20 20),Z6568,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3519,(R Z7254 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4811 u72 72) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,Z5616,Z1922,Z1922⟩,⟨(R u113 Z2940 113),(R Z6818 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3719,Z7442,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3745,Z7452,(R u1 Z6 1)⟩,⟨(R u79 Z785 79),(R Z4817 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1931,(R Z5640 u120 120),Z1931,Z1931⟩,⟨(R u113 Z2953 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4010 u72 72),(R Z7737 u110 110),(R u84 Z187 84)⟩,⟨Z1262,(R (R Z4963 u87 87) u120 120),Z1262,Z1262⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5828,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3140 63),(R (R (R Z6977 u44 44) u92 92) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R Z4324 u87 87),Z459,Z459⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5112 u120 120),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u49 Z2520 49),Z6163,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3293 127),Z7127,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4634,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1737 u42 42),(R Z5469 u87 87),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u84 Z2688 84),(R (R Z6611 u44 44) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3531,(R Z7263 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R Z7576 u92 92),(R u65 Z30 65)⟩,⟨Z917,(R (R Z4846 u72 72) u120 120),Z917,Z917⟩,⟨Z1960,Z5698,Z1960,Z1960⟩,⟨Z2995,(R Z6884 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u22 Z250 22),(R Z4044 u72 72),Z7768,(R u22 Z250 22)⟩,⟨Z1292,Z4998,Z1292,Z1292⟩,⟨Z2295,Z5865,Z2295,Z2295⟩,⟨Z3194,Z6999,Z3194,Z3194⟩⟩,⟨⟨Z502,(R Z4366 u87 87),Z502,Z502⟩,⟨(R Z1494 u95 95),Z5155,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2538 113),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3335,(R Z7182 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z694,Z4714,Z694,Z694⟩,⟨Z1800,(R Z5501 u87 87),Z1800,Z1800⟩,⟨(R u113 Z2743 113),(R (R (R Z6676 u44 44) u108 108) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3582,(R Z7290 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R Z7641 u92 92),(R u65 Z63 65)⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z4881 u72 72),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2029,Z5763,Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R (R Z6913 u82 82) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4108,(R (R (R Z7843 u44 44) u108 108) u110 110),(R u15 Z305 15)⟩,⟨Z1308,(R Z5033 u120 120),Z1308,Z1308⟩,⟨Z2356,Z6007,Z2356,Z2356⟩,⟨Z3225,Z7036,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z551 79),Z4422,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1523 u32 32),(R Z5184 u120 120),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨(R u113 Z2572 113),(R Z6404 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,(R (R Z7215 u82 82) u92 92),Z3432,Z3432⟩⟩,⟨⟨(R Z723 u110 110),(R Z4743 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1848,Z5530,Z1848,Z1848⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z6731 u82 82),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3639,(R Z7341 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R Z7687 u92 92),(R u65 Z129 65)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4909,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u106 Z2110 106),Z5791,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3092 u44 44),(R Z6942 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R Z5090 u87 87),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6084 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7072,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z593,(R Z4502 u120 120),Z593,Z593⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5427 u87 87),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2633 113),Z6511,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R Z7238 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4765 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1900,(R Z5578 u120 120),Z1900,Z1900⟩,⟨(R Z2880 u40 40),(R Z6781 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3675,Z7422,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R (R Z7479 u44 44) u108 108) u110 110),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),(R Z4822 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1941,Z5649,Z1941,Z1941⟩,⟨Z2961,(R Z6844 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),(R Z4018 u72 72),Z7745,(R u1 Z213 1)⟩,⟨Z1268,Z4970,Z1268,Z1268⟩,⟨(R Z2210 u44 44),Z5833,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3154 127),(R Z6981 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4346 u87 87),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1452,Z5123,Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z6184 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7158 u44 44) u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4684 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1756 106),(R Z5476 u87 87),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2700,Z6623,Z2700,Z2700⟩,⟨Z3540,(R Z7269 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z7589,Z35⟩,⟨(R u84 Z951 84),(R Z4862 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1975 u110 110),(R Z5702 u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u106 Z3003 106),(R (R Z6896 u44 44) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4061 u87 87),(R (R Z7788 u44 44) u108 108),(R u22 Z263 22)⟩,⟨Z1296,Z5012,Z1296,Z1296⟩,⟨Z2319,(R Z5869 u120 120),Z2319,Z2319⟩,⟨Z3200,(R (R Z7011 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z506,Z4374,Z506,Z506⟩,⟨(R Z1499 u95 95),Z5161,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2543 49),(R Z6224 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R Z7187 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z702,(R Z4722 u120 120),Z702,Z702⟩,⟨Z1813,(R Z5505 u87 87),Z1813,Z1813⟩,⟨Z2753,(R (R Z6684 u44 44) u108 108),Z2753,Z2753⟩,⟨Z3589,(R Z7295 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R (R Z7648 u92 92) u110 110),(R u65 Z70 65)⟩,⟨(R u22 Z1081 22),(R Z4893 u72 72),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2067 104),(R Z5776 u120 120),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3050 127),Z6917,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4112 u120 120),(R (R Z7848 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1324,Z5047,Z1324,Z1324⟩,⟨Z2363,Z6019,Z2363,Z2363⟩,⟨(R Z3229 u110 110),(R (R Z7041 u82 82) u92 92),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z562,Z4448,Z562,Z562⟩,⟨Z1532,Z5188,Z1532,Z1532⟩,⟨Z2594,(R (R Z6431 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3437,(R (R Z7223 u82 82) u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4748 u72 72) u120 120),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 Z1857 104),(R Z5548 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2806,(R Z6749 u82 82),Z2806,Z2806⟩,⟨Z3645,(R (R Z7357 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z146,Z3886,Z7694,Z146⟩,⟨Z1142,Z4917,Z1142,Z1142⟩,⟨(R u106 Z2116 106),Z5806,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3099,(R Z6959 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z426 1),Z4174,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R Z5096 u87 87),Z1382,Z1382⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6103 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3255 127),(R Z7095 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4572,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5438 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z6519 u110 110),Z2647,Z2647⟩,⟨Z3496,(R Z7245 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4800 u72 72) u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1907,Z5583,Z1907,Z1907⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6788 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3688,(R Z7431 u92 92),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7484 u110 110),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4828 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1947 u40 40),Z5667,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2986 u42 42),Z6854,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4032 u72 72),(R (R (R Z7759 u44 44) u108 108) u110 110),(R u65 Z227 65)⟩,⟨Z1283,Z4975,Z1283,Z1283⟩,⟨Z2229,(R Z5854 u120 120),Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R Z6988 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4354 u87 87),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1471,Z5134,Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z6196 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R Z7168 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z669,(R Z4698 u120 120),Z669,Z669⟩,⟨Z1786,(R Z5483 u87 87),Z1786,Z1786⟩,⟨(R u49 Z2718 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3555,(R Z7281 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R (R Z7607 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4866 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2001 u40 40),(R Z5706 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3007 106),(R Z6904 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4068,(R (R Z7809 u44 44) u108 108),(R (R Z294 u72 72) u86 86)⟩,⟨Z1300,Z5021,Z1300,Z1300⟩,⟨(R Z2342 u110 110),(R (R Z5934 u44 44) u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3208,(R (R (R Z7027 u44 44) u108 108) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z519 15),Z4404,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1507,Z5166,Z1507,Z1507⟩,⟨(R u49 Z2547 49),(R (R Z6276 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R Z7192 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z709,Z4730,Z709,Z709⟩,⟨Z1818,Z5517,Z1818,Z1818⟩,⟨(R u22 Z2768 22),Z6713,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3596,Z7305,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R (R Z7663 u92 92) u110 110),(R u1 Z104 1)⟩,⟨(R u22 Z1085 22),(R (R Z4898 u72 72) u120 120),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),Z5782,(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u127 Z3061 127),Z6930,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z354,(R Z4132 u87 87),Z354,Z354⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5051 u120 120),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2370 u42 42),Z6043,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3237 63),(R Z7045 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z577,Z4466,Z577,Z577⟩,⟨(R u96 Z1539 96),Z5192,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2598 49),(R Z6463 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R (R Z7227 u82 82) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z734 15),(R Z4754 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1873,(R Z5556 u120 120),Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R Z6755 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,(R (R (R Z7388 u44 44) u108 108) u110 110),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3980 u72 72),(R (R (R Z7723 u44 44) u108 108) u110 110),(R Z164 u20 20)⟩,⟨Z1235,(R Z4952 u87 87),Z1235,Z1235⟩,⟨(R u106 Z2171 106),(R Z5811 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6966 u44 44) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4182,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5100 u87 87),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6120,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7104,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z618,(R Z4580 u120 120),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5442 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u20 20),(R (R Z6552 u44 44) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3505,(R Z7249 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4807 u72 72) u87 87),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1918,(R Z5595 u120 120),Z1918,Z1918⟩,⟨(R u49 Z2921 49),Z6808,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3703,(R (R Z7439 u44 44) u108 108),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R Z7567 u92 92),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4836 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1953 104),Z5671,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2990 u42 42),(R (R Z6875 u44 44) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4040 u72 72) u120 120),(R Z7763 u110 110),(R u65 Z238 65)⟩,⟨Z1288,(R Z4988 u120 120),Z1288,Z1288⟩,⟨(R Z2237 u108 108),(R Z5860 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3182,Z6993,Z3182,Z3182⟩⟩,⟨⟨Z497,(R Z4361 u87 87),Z497,Z497⟩,⟨Z1481,Z5151,Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z6211 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z7177 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z690,Z4706,Z690,Z690⟩,⟨Z1791,(R Z5495 u87 87),Z1791,Z1791⟩,⟨(R u113 Z2732 113),Z6668,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,(R (R Z7626 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1023,(R Z4874 u72 72),Z1023,Z1023⟩,⟨(R u104 Z2007 104),Z5757,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z3011 106),(R Z6908 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z298 u86 86),Z4084,(R Z7813 u110 110),(R Z298 u86 86)⟩,⟨Z1304,Z5027,Z1304,Z1304⟩,⟨Z2347,Z5971,Z2347,Z2347⟩,⟨Z3216,(R Z7031 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z543 79),(R Z4411 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u22 Z1517 22),Z5179,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2551 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R (R Z7198 u82 82) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R Z719 u110 110),(R Z4738 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1834,Z5524,Z1834,Z1834⟩,⟨Z2787,Z6721,Z2787,Z2787⟩,⟨Z3632,(R (R Z7327 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R (R (R Z7680 u44 44) u92 92) u108 108),(R u65 Z118 65)⟩,⟨(R u22 Z1095 22),(R (R Z4902 u72 72) u120 120),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2104 u42 42),(R Z5786 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,Z6936,Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4140,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,(R Z5055 u120 120),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6071,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),(R Z7051 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4478,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5422 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6492 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3462,(R (R (R Z7234 u82 82) u92 92) u110 110),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z739 15),(R Z4759 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1894,(R Z5563 u120 120),Z1894,Z1894⟩,⟨(R u127 Z2849 127),(R Z6763 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3666,Z7412,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z176,(R Z3998 u72 72),(R Z7728 u110 110),Z176⟩,⟨Z1254,(R Z4957 u87 87),Z1254,Z1254⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z5815 u120 120),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3124,(R Z6971 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),(R Z4316 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,Z5106,Z1397,Z1397⟩,⟨(R u49 Z2511 49),Z6148,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4602,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1733 u42 42),(R (R Z5451 u87 87) u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2681,(R (R Z6583 u44 44) u108 108),Z2681,Z2681⟩,⟨Z3524,(R Z7255 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4812 u72 72) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z5622 u120 120),Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R Z6819 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3722,Z7444,Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32223 ok32223)
