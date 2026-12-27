import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s14086 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1004393986301149204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 64324987412501) (lf 8929278100447367282850) (lf 3178869)) (node (node (lf 86321394720901) (lf 7231754255613330292744) (lf 86321394720901) (lf 86321394720901)) (lf 1581241) (lf 16040911023) (lf 7895990173451506008088)) (node (node (lf 101715631349897) (lf 9002758786880050085908) (lf 101715631349897) (lf 101715631349897)) (lf 130305886822541) (lf 16980599003) (lf 7516553256)) (node (node (lf 1351717) (lf 9002893911361545863218) (lf 1351717) (lf 1351717)) (lf 8120885273) (lf 3309861) (lf 864791190456238134))) (node (node (node (lf 4630814725) (lf 1004411579561197604) (lf 4630814725) (lf 4630814725)) (lf 31339772813353) (lf 1892455) (lf 89620398899224)) (node (node (lf 9731956877) (lf 7231925392399170682888) (lf 9731956877) (lf 9731956877)) (lf 125357547602052) (lf 16443662515) (lf 7527136356769936703512)) (node (node (lf 1286173) (lf 8707745989688981749780) (lf 1286173) (lf 1286173)) (lf 1671312) (lf 16980549869) (lf 6443139112)) (node (node (lf 22542605918217) (lf 8707773037675025088580) (lf 22542605918217) (lf 22542605918217)) (lf 138003407855771) (lf 3408183) (lf 981890277923520576))) (node (node (node (lf 11208302727) (lf 1004418177570586674) (lf 11208302727) (lf 11208302727)) (lf 105565532897432) (lf 7315742795) (lf 79171279978512)) (node (node (lf 12013723795) (lf 8707529812508821061644) (lf 12013723795) (lf 12013723795)) (lf 99740291233316286277107722) (lf 138554908754148) (lf 1134990677303263256)) (node (node (lf 1319063) (lf 7305676355290286866468) (lf 1319063) (lf 1319063)) (lf 51132995624981) (lf 2023663) (lf 119852807913516)) (node (lf 59926403915789) (lf 53332555767837) (lf 3227973) (lf 119854284357716))) (node (node (node (lf 2885787659) (lf 1004423676470984774) (lf 2885787659) (lf 2885787659)) (lf 12886425756) (lf 110016824881924623630630988) (lf 864774695634141208)) (node (node (lf 85771907383428) (lf 8117450174931155845132) (lf 85771907383428) (lf 85771907383428)) (lf 59929625468997) (lf 2039929) (lf 864776895999770652)) (node (node (lf 4362346513) (lf 9002902910864219226148) (lf 4362346513) (lf 4362346513)) (lf 5839052823) (lf 3285391) (lf 105559559241780)) (node (lf 12886327440) (lf 1827035) (lf 3473761) (lf 1004400582565707784)))) (node (node (node (node (lf 1335429) (lf 1004410478975811604) (lf 1335429) (lf 1335429)) (lf 64324987297813) (lf 7852564517) (lf 3375481)) (node (node (lf 918813498284261508) (lf 6567707497755597504520) (lf 918813498284261508) (lf 918813498284261508)) (lf 581699) (lf 1657395039200723052) (lf 963853888912785432)) (node (node (lf 828750302635278472) (lf 7305712375291212873748) (lf 828750302635278472) (lf 828750302635278472)) (lf 12322920488879339913230) (lf 2072701) (lf 864791188308672552)) (node (node (lf 88255274414894044026257412) (lf 9003001997752602951730) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 991317) (lf 3375401) (lf 1135007169977679926))) (node (node (node (lf 13221568645) (lf 1062972118612672548) (lf 13221568645) (lf 13221568645)) (lf 31339772715033) (lf 1892551) (lf 117660831105108)) (node (node (lf 9731940489) (lf 7305739390291907379208) (lf 9731940489) (lf 9731940489)) (lf 1035945575865442498) (lf 16846315699) (lf 864774698855563288)) (node (node (lf 10805813397) (lf 8707773011286746021908) (lf 10805813397) (lf 10805813397)) (lf 102158438020455122562727954) (lf 1056879) (lf 138546787385384)) (node (node (lf 1400875) (lf 8707854102468317904964) (lf 1400875) (lf 1400875)) (lf 9224371956933029675162) (lf 3391803) (lf 981890278326222912))) (node (node (node (lf 11208417415) (lf 1004410481391730744) (lf 11208417415) (lf 11208417415)) (lf 11584834533905444192282) (lf 16846266603) (lf 79171280076816)) (node (node (lf 14161436819) (lf 7231862344203410636812) (lf 14161436819) (lf 14161436819)) (lf 8634058124478226456770) (lf 8121147447) (lf 9298122867041077215256)) (node (node (lf 1269903) (lf 7305712384087305895972) (lf 1269903) (lf 1269903)) (lf 6241820741) (lf 8658067577) (lf 981902372551442476)) (node (lf 11142328850567594852390) (lf 68725718556701) (lf 3162443) (lf 138546787385428))) (node (node (node (lf 11476770955) (lf 1004423676739420234) (lf 11476770955) (lf 11476770955)) (lf 16913006748) (lf 138554371817700) (lf 963853888912687128)) (node (node (lf 12282175639) (lf 8117477196528920117260) (lf 12282175639) (lf 12282175639)) (lf 13758980293) (lf 136905775554745) (lf 981870486714220572)) (node (node (lf 10805813393) (lf 7231952430489609371686) (lf 10805813393) (lf 10805813393)) (lf 999917328870719638) (lf 3293453) (lf 117653516222516)) (node (lf 92487031301390908245950482) (lf 843877) (lf 3260771) (lf 1004423672310235144)))) (node (node (node (node (lf 1335443) (lf 1004423673115541524) (lf 1335443) (lf 1335443)) (lf 101717107859607) (lf 1876165) (lf 3375485)) (node (node (lf 5301985295) (lf 6567779555349635563528) (lf 5301985295) (lf 5301985295)) (lf 1630403) (lf 202318730371180) (lf 7084369463003828371480)) (node (node (lf 6107389979) (lf 7453313349478921994260) (lf 6107389979) (lf 6107389979)) (lf 16040714439) (lf 14020102025499227553884) (lf 963875879145439272)) (node (node (lf 125355399856260) (lf 8707746009480191049784) (lf 125355399856260) (lf 125355399856260)) (lf 991257) (lf 3391789) (lf 927843784262795322))) (node (node (node (lf 11074183301) (lf 1004413778987139114) (lf 11074183301) (lf 11074183301)) (lf 31339638497305) (lf 16577781959) (lf 136352529055840)) (node (node (lf 1204243) (lf 7453367386077380771848) (lf 1204243) (lf 1204243)) (lf 8486466157489704943750) (lf 68727597867061) (lf 918817893310365720)) (node (node (lf 14832345237) (lf 8707854076080038838292) (lf 14832345237) (lf 14832345237)) (lf 1089990970752647314) (lf 115457138689183988937637950) (lf 117653515960364)) (node (node (lf 102816082649227) (lf 9003074068540780544074) (lf 102816082649227) (lf 102816082649227)) (lf 53332555817045) (lf 3375425) (lf 1135020364117213262))) (node (node (node (lf 1122313) (lf 1062972119954849848) (lf 1122313) (lf 1122313)) (lf 12550824091) (lf 16040943787) (lf 79171280338960)) (node (node (lf 46732801155093) (lf 7305676342096147333132) (lf 46732801155093) (lf 46732801155093)) (lf 8634058124478159274122) (lf 16712130775) (lf 85765396955164)) (node (node (lf 1826967) (lf 7305739405685070168100) (lf 1826967) (lf 1826967)) (lf 5704818709) (lf 8657969249) (lf 136347495694380)) (node (lf 11745452175) (lf 121510733389981) (lf 3490127) (lf 9298140915524447191126))) (node (node (node (lf 13624369291) (lf 1062972121699680338) (lf 13624369291) (lf 13624369291)) (lf 516143) (lf 138554371768524) (lf 83566373732376)) (node (node (lf 12282159239) (lf 9003074034455920082956) (lf 12282159239) (lf 12282159239)) (lf 112713566560397) (lf 17249018041) (lf 1134992876326518812)) (node (node (lf 303139) (lf 8707691958588081111082) (lf 303139) (lf 303139)) (lf 712789) (lf 3490065) (lf 138546787287092)) (node (lf 1089973376620322978) (lf 1892581) (lf 3309933) (lf 1004400582834143244)))) (node (node (node (node (lf 2483134469) (lf 1004396186398179364) (lf 2483134469) (lf 2483134469)) (lf 9076653869361651826838) (lf 15906676901) (lf 3506557)) (node (node (lf 13892968591) (lf 8707601867903835865096) (lf 13892968591) (lf 13892968591)) (lf 97926681115943859833552900) (lf 7718199347) (lf 819738702581776408)) (node (node (lf 14698127515) (lf 9002839851673342902292) (lf 14698127515) (lf 14698127515)) (lf 13826097296) (lf 16980599021) (lf 1135019264605519912)) (node (node (lf 1035927981531652258) (lf 9003002001051137835064) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 104576584825608357357895706) (lf 3457327) (lf 1135009369000935482))) (node (node (node (lf 4764803079) (lf 1004403883919212594) (lf 4764803079) (lf 4764803079)) (lf 106115288719513) (lf 16644882660) (lf 684626313834856464)) (node (node (lf 10134659219) (lf 8707773004689676255240) (lf 10134659219) (lf 10134659219)) (lf 565257) (lf 139104933028083) (lf 981868287690965016)) (node (node (lf 221207) (lf 7231871364596804927524) (lf 221207) (lf 221207)) (lf 7852433491) (lf 2105535) (lf 105558753935404)) (node (lf 1053944578863022218) (lf 51133398294557) (lf 3506497) (lf 117654187327572))) (node (node (node (lf 84122371432583) (lf 1004423676336767044) (lf 84122371432583) (lf 84122371432583)) (lf 12953542813) (lf 1941613) (lf 702645110390882328)) (node (node (lf 86321931657363) (lf 8117396131735627300876) (lf 86321931657363) (lf 86321931657363)) (lf 42336231399437) (lf 16577781975) (lf 85767544537116)) (node (node (lf 4362346525) (lf 7305793448880598712356) (lf 4362346525) (lf 4362346525)) (lf 64327672045589) (lf 17249050817) (lf 100062001020980)) (node (lf 12953444497) (lf 1826911) (lf 3244381) (lf 1135026961187078234))) (node (node (node (lf 42334217805837) (lf 6051162634893771505672) (lf 42334217805837) (lf 42334217805837)) (lf 1564847) (lf 7449731119) (lf 963853888912719896)) (node (node (lf 3825410057) (lf 7305649324896429572116) (lf 3825410057) (lf 3825410057)) (lf 13758931085) (lf 8389615675) (lf 3490021416)) (node (node (lf 1351843) (lf 8117396152626348228658) (lf 1351843) (lf 1351843)) (lf 8120967255) (lf 3391773) (lf 119853210615860)) (node (lf 31339638579221) (lf 1925351) (lf 3457393) (lf 1004418175020449804))))) (node (node (node (node (node (lf 1106053) (lf 1004396185324437524) (lf 1106053) (lf 1106053)) (lf 31339638464533) (lf 7315693637) (lf 3277173)) (node (node (lf 112710479126669) (lf 7453115184498247565320) (lf 112710479126669) (lf 112710479126669)) (lf 1581217) (lf 16040714415) (lf 864774695634239512)) (node (node (lf 720660063086346376) (lf 6789167512429386874900) (lf 720660063086346376) (lf 720660063086346376)) (lf 8707854107422429315212) (lf 16980598971) (lf 136347495268392)) (node (node (lf 29140078370853) (lf 9002902918560800620594) (lf 29140078370853) (lf 29140078370853)) (lf 794709) (lf 3326245) (lf 9150449851752004452406))) (node (node (node (lf 9463472261) (lf 1004413778584485924) (lf 9463472261) (lf 9463472261)) (lf 31339772813337) (lf 6912794663) (lf 107212584943640)) (node (node (lf 1187983) (lf 7305712368694143107080) (lf 1187983) (lf 1187983)) (lf 1026932878448541828) (lf 16577880275) (lf 864774696976515096)) (node (node (lf 10478164982626875817996) (lf 9002893894868871446548) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1728595) (lf 16980549853) (lf 117654187327528)) (node (node (lf 31338833174537) (lf 9002920942854914785348) (lf 31338833174537) (lf 31338833174537)) (lf 138003407790235) (lf 3424567) (lf 105559559405632))) (node (node (node (lf 13355786375) (lf 1004423675128807474) (lf 13355786375) (lf 13355786375)) (lf 136352328261814) (lf 7315742763) (lf 79171280011280)) (node (node (lf 14161207443) (lf 9002677717688710758412) (lf 14161207443) (lf 14161207443)) (lf 120410416455883) (lf 138555110105316) (lf 8043744270026546003992)) (node (node (lf 1319055) (lf 9002776810074652622884) (lf 1319055) (lf 1319055)) (lf 64327135158341) (lf 2023647) (lf 6443139116)) (node (lf 1351139264859291684) (lf 68725987057741) (lf 3260741) (lf 1135026961187029076))) (node (node (node (lf 5033271307) (lf 1062972120894373958) (lf 5033271307) (lf 5033271307)) (lf 16913006778) (lf 110016824868412175078228012) (lf 918817891967893528)) (node (node (lf 85772108734596) (lf 8707745985290935238668) (lf 85772108734596) (lf 85772108734596)) (lf 51132458639373) (lf 8121131065) (lf 864776896805077020)) (node (node (lf 6509830161) (lf 8707854084876131860516) (lf 6509830161) (lf 6509830161)) (lf 135804116164807) (lf 3318163) (lf 113255335444532)) (node (lf 1573008) (lf 1827031) (lf 3490145) (lf 1004403881100640264)))) (node (node (node (node (lf 1138823) (lf 1004411578487455764) (lf 1138823) (lf 1138823)) (lf 93696104730989123407855654) (lf 6778560549) (lf 3449251)) (node (node (lf 918820095555379338) (lf 6789068426640514777096) (lf 918820095555379338) (lf 918820095555379338)) (lf 614467) (lf 202317723713644) (lf 83569326587928)) (node (node (lf 828750302635262088) (lf 9002812830075578630164) (lf 828750302635262088) (lf 828750302635262088)) (lf 100949364644899552838074382) (lf 68727329366109) (lf 963870381587218472)) (node (node (lf 11074289796) (lf 9003074055346641010738) (lf 11074289796) (lf 11074289796)) (lf 696345) (lf 3162411) (lf 981884780768084022))) (node (node (node (lf 10000375941) (lf 1099000915631702052) (lf 10000375941) (lf 10000375941)) (lf 35737953542185) (lf 1892519) (lf 13087014996)) (node (node (lf 10805715085) (lf 8117396129536604045320) (lf 10805715085) (lf 10805715085)) (lf 963883583311200390) (lf 16309182643) (lf 9150449835259330035736)) (node (node (lf 10805813389) (lf 9002920916466635718676) (lf 10805813389) (lf 10805813389)) (lf 1089990970954113218) (lf 1007735) (lf 138546787516456)) (node (node (lf 32438747504683) (lf 9003002007648207601732) (lf 32438747504683) (lf 32438747504683)) (lf 9224371956933029609626) (lf 3473723) (lf 112156629172300))) (node (node (node (lf 13355901063) (lf 1004411580903374904) (lf 13355901063) (lf 13355901063)) (lf 11585104751532957909018) (lf 15906726091) (lf 837748701165731856)) (node (node (lf 1220629) (lf 7305649320498383061004) (lf 1220629) (lf 1220629)) (lf 8043708269824413548682) (lf 7986667575) (lf 83570400690200)) (node (node (lf 1564827) (lf 8117369123332002562084) (lf 1564827) (lf 1564827)) (lf 7852499029) (lf 8658067569) (lf 117654187327532)) (node (lf 11142328850567594852366) (lf 105181121517887267174711324) (lf 3293515) (lf 138546787516500))) (node (node (node (lf 13624254603) (lf 1062972121162809418) (lf 13624254603) (lf 13624254603)) (lf 532543) (lf 130307833233612) (lf 83569326489624)) (node (node (lf 14429659287) (lf 8707773006888699510796) (lf 14429659287) (lf 14429659287)) (lf 14832738507) (lf 16712130745) (lf 85768350105628)) (node (node (lf 12953329821) (lf 8707691956389057855526) (lf 12953329821) (lf 12953329821)) (lf 1108007568553951382) (lf 3326221) (lf 119852807913524)) (node (lf 92487031319405306755432466) (lf 876645) (lf 3178861) (lf 1099000913752653832)))) (node (node (node (node (lf 7158066364012550996100) (lf 1062972117538930708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 100617327796375) (lf 1876133) (lf 3391869)) (node (node (lf 9731956875) (lf 6789140484234552836104) (lf 9731956875) (lf 9731956875)) (lf 1663171) (lf 1990771) (lf 819738700702728216)) (node (node (lf 10537361555) (lf 7748461254658811691028) (lf 10537361555) (lf 10537361555)) (lf 8781650092016033906830) (lf 14020102025498824900700) (lf 981890277923356712)) (node (node (lf 1368103) (lf 9002893914660080746552) (lf 1368103) (lf 1368103)) (lf 51133398278219) (lf 3522861) (lf 981886979388637242))) (node (node (node (lf 13221666949) (lf 1004418177033715754) (lf 13221666949) (lf 13221666949)) (lf 66524279119913) (lf 15503777959) (lf 684626311150501904)) (node (node (lf 3422724115) (lf 8707745983091911983112) (lf 3422724115) (lf 3422724115)) (lf 581701) (lf 68727329169461) (lf 927825091759816728)) (node (node (lf 14832345229) (lf 9003001981259928535060) (lf 14832345229) (lf 14832345229)) (lf 8929206034056095482002) (lf 2105595) (lf 6442876972)) (node (node (lf 837765199679471754) (lf 9003002015344788996178) (lf 837765199679471754) (lf 837765199679471754)) (lf 68725987057755) (lf 3408193) (lf 981897974907617358))) (node (node (node (lf 1677860873) (lf 1099000916973879352) (lf 1677860873) (lf 1677860873)) (lf 12550758555) (lf 16846250187) (lf 1134986279256752144)) (node (node (lf 46732801187861) (lf 9002812825677532119052) (lf 46732801187861) (lf 46732801187861)) (lf 1679437) (lf 16712130743) (lf 85765396987932)) (node (node (lf 8191210140627507527822) (lf 8117396144929766834212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 7852433429) (lf 8657969217) (lf 138546787385388)) (node (lf 16040452267) (lf 138553297944780) (lf 3162451) (lf 1117010363385905238))) (node (node (node (lf 13624500363) (lf 1099000918718709842) (lf 13624500363) (lf 13624500363)) (lf 1581247) (lf 1957999) (lf 819738698689380376)) (node (node (lf 14429905047) (lf 6272631656766815633428) (lf 14429905047) (lf 14429905047)) (lf 130305886871693) (lf 1153058410315284664) (lf 981870487116922908)) (node (node (lf 319523) (lf 9002839863767970807850) (lf 319523) (lf 319523)) (lf 8120885333) (lf 3522833) (lf 117654187327540)) (node (lf 1089971177395601554) (lf 1925349) (lf 3285391) (lf 1004403881369075724)))) (node (node (node (node (lf 4630618117) (lf 1004400584444756004) (lf 4630618117) (lf 4630618117)) (lf 9076653868811560468630) (lf 16443547845) (lf 3359103)) (node (node (lf 1187857) (lf 9002749773083725561864) (lf 1187857) (lf 1187857)) (lf 125358017388738) (lf 16577896691) (lf 9150404799263056248856)) (node (node (lf 14698111123) (lf 7453367392674450538516) (lf 14698111123) (lf 14698111123)) (lf 13826097296) (lf 16980599005) (lf 981897974504865832)) (node (node (lf 1035923583015338118) (lf 9003074058645175894072) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 121510733439179) (lf 3162419) (lf 981886979791339578))) (node (node (node (lf 4765048839) (lf 1004410480989077554) (lf 4765048839) (lf 4765048839)) (lf 136902151184567) (lf 2031846) (lf 7895891089861657165840)) (node (node (lf 10403094675) (lf 6789068428839538032652) (lf 10403094675) (lf 10403094675)) (lf 1663051) (lf 139104933028069) (lf 83569326850072)) (node (node (lf 221199) (lf 8707610890496253411364) (lf 221199) (lf 221199)) (lf 5704933397) (lf 2056439) (lf 105559559241772)) (node (lf 24741897609229) (lf 68725718605853) (lf 3522881) (lf 1117010363385823316))) (node (node (node (lf 79174032212100) (lf 1099000917779185732) (lf 79174032212100) (lf 79174032212100)) (lf 16980123835) (lf 68727060930605) (lf 702645111196188696)) (node (node (lf 86321931657349) (lf 8707691942095406694412) (lf 86321931657349) (lf 86321931657349)) (lf 59929625469003) (lf 16577781943) (lf 85768349843484)) (node (node (lf 6509830173) (lf 8707745998485074772004) (lf 6509830173) (lf 6509830173)) (lf 64327135043605) (lf 17249018049) (lf 918839882200645684)) (node (lf 1573038) (lf 794719) (lf 3277149) (lf 1135043453861691488))) (node (node (node (lf 81000834017446539126980612) (lf 6124949611188743929864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1441187619047669792) (lf 16040943823) (lf 83569326522392)) (node (node (lf 101715094462613) (lf 8707601874500905631764) (lf 101715094462613) (lf 101715094462613)) (lf 15906611405) (lf 8255135803) (lf 100059182366760)) (node (node (lf 1368227) (lf 9002839868166017318962) (lf 1368227) (lf 1368227)) (lf 6510272537) (lf 3490079) (lf 1135026961187029044)) (node (lf 64325255864371) (lf 1990887) (lf 3482023) (lf 1004423672578670604))))) (node (node (node (node (node (lf 1138821) (lf 1004400583371014164) (lf 1138821) (lf 1138821)) (lf 64325255864357) (lf 7315693605) (lf 3309941)) (node (node (lf 112710479093893) (lf 8707493781512778776584) (lf 112710479093893) (lf 112710479093893)) (lf 12953526433) (lf 1076488969238724782) (lf 918817891967991832)) (node (node (lf 828750302635278484) (lf 6789203541226405904404) (lf 828750302635278484) (lf 828750302635278484)) (lf 1695823) (lf 16846315739) (lf 138546786959400)) (node (node (lf 88255274378863047984037892) (lf 9002920932959310135346) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8120967253) (lf 3162407) (lf 981884780365381686))) (node (node (node (lf 10000343173) (lf 1004418176631062564) (lf 10000343173) (lf 10000343173)) (lf 66524279136309) (lf 1958119) (lf 107212585041944)) (node (node (lf 88520417976457) (lf 9002812823478508863496) (lf 88520417976457) (lf 88520417976457)) (lf 5839118407) (lf 16577880243) (lf 7896071238244798824472)) (node (node (lf 10537361557) (lf 9002902902068126203924) (lf 10537361557) (lf 10537361557)) (lf 50033618231379) (lf 16980484317) (lf 119853210615848)) (node (node (lf 31338833158153) (lf 8117513256112264724548) (lf 31338833158153) (lf 31338833158153)) (lf 9224371956933029675210) (lf 3473719) (lf 105560633147456))) (node (node (node (lf 11208351879) (lf 1098983324385181746) (lf 11208351879) (lf 11208351879)) (lf 136352328261784) (lf 7181262891) (lf 79170474770448)) (node (node (lf 12013756563) (lf 6125057699778824273932) (lf 12013756563) (lf 12013756563)) (lf 129207314784459) (lf 2023543) (lf 963853889584152600)) (node (node (lf 1826977) (lf 6789203550022498926628) (lf 1826977) (lf 1826977)) (lf 46734814781461) (lf 2023615) (lf 136347495596076)) (node (lf 1351139264859242508) (lf 53332555702301) (lf 3293509) (lf 7516979284))) (node (node (node (lf 5033517067) (lf 1099000917913403462) (lf 5033517067) (lf 5033517067)) (lf 138551351525532) (lf 139104127639757) (lf 927825091356852248)) (node (node (lf 10268893331) (lf 9002893890470824935436) (lf 10268893331) (lf 10268893331)) (lf 59928551661581) (lf 13872528070710259515448) (lf 927827290783072284)) (node (node (lf 6510092321) (lf 9003001990056021557284) (lf 6510092321) (lf 6510092321)) (lf 118211661586583) (lf 3178765) (lf 981897974504865844)) (node (lf 1466419) (lf 1827023) (lf 3514795) (lf 1004410478170505224)))) (node (node (node (node (lf 1204359) (lf 1004413777510744084) (lf 1204359) (lf 1204359)) (lf 93696104730989123407855638) (lf 1941733) (lf 3187075)) (node (node (lf 918820095555379332) (lf 9002677715489687502856) (lf 918820095555379332) (lf 918820095555379332)) (lf 680003) (lf 1657395039200723052) (lf 83570400329752)) (node (node (lf 3959660571) (lf 7231952420594004721684) (lf 3959660571) (lf 3959660571)) (lf 13893198023) (lf 14020102025499227619436) (lf 100062001020968)) (node (node (lf 15302172834) (lf 7748515317645549535288) (lf 15302172834) (lf 15302172834)) (lf 991329) (lf 3195179) (lf 864793388674187322))) (node (node (node (lf 11074117765) (lf 1004423674323501094) (lf 11074117765) (lf 11074117765)) (lf 35737953542169) (lf 16040911047) (lf 136352529055828)) (node (node (lf 1187981) (lf 8707691939896383438856) (lf 1187981) (lf 1187981)) (lf 1035941177349128326) (lf 2007157) (lf 9298023787849274884120)) (node (node (lf 10537312397) (lf 8117513229723985657876) (lf 10537312397) (lf 10537312397)) (lf 981902380672499858) (lf 1007727) (lf 105557411659820)) (node (node (lf 90068884478223274941366282) (lf 9003074065242245660740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9224371956382669815962) (lf 3506491) (lf 981897974504915022))) (node (node (node (lf 13356032135) (lf 1004418177973239864) (lf 13356032135) (lf 13356032135)) (lf 11585104751532957843482) (lf 15906726059) (lf 864770298930003984)) (node (node (lf 29139004497941) (lf 6789167508031340363788) (lf 29139004497941) (lf 29139004497941)) (lf 8634004080183119200394) (lf 16712130803) (lf 1116976278525444120)) (node (node (lf 1826971) (lf 9002812838871671652388) (lf 1826971) (lf 1826971)) (lf 6241820693) (lf 8658067553) (lf 119853210615852)) (node (lf 11142328850567594819598) (lf 105181121531399715324264476) (lf 3359055) (lf 981902372954128470))) (node (node (node (lf 11476787339) (lf 1099000918181838922) (lf 11476787339) (lf 11476787339)) (lf 516155) (lf 138554371817676) (lf 83570400231448)) (node (node (lf 12282159251) (lf 9002920912068589207564) (lf 12282159251) (lf 12282159251)) (lf 15906480331) (lf 17249018101) (lf 85769423847452)) (node (node (lf 10805780625) (lf 7305793449980110340134) (lf 10805780625) (lf 10805780625)) (lf 1108007568553853078) (lf 3375377) (lf 6443139124)) (node (lf 133603213631667) (lf 876647) (lf 3244397) (lf 1004392886252634124)))) (node (node (node (node (lf 1409359877) (lf 1099000914557960212) (lf 1409359877) (lf 1409359877)) (lf 9076653869361651925158) (lf 16443613413) (lf 3416479)) (node (node (lf 9731956871) (lf 7231862342004387381256) (lf 9731956871) (lf 9731956871)) (lf 1728707) (lf 7852679251) (lf 7896026202248525037592)) (node (node (lf 10537361547) (lf 8117396136133673811988) (lf 10537361547) (lf 10537361547)) (lf 13893214353) (lf 139105067245805) (lf 105559559241768)) (node (node (lf 30239724216359) (lf 9002956965054864048184) (lf 30239724216359) (lf 30239724216359)) (lf 67626206978123) (lf 3359023) (lf 102261024522298))) (node (node (node (lf 13221798021) (lf 1004423674591936554) (lf 13221798021) (lf 13221798021)) (lf 66524279119897) (lf 16644882660) (lf 684626311687372816)) (node (node (lf 5570207763) (lf 9002893888271801679880) (lf 5570207763) (lf 5570207763)) (lf 4765294601) (lf 112434528969722038816768052) (lf 7896134288639582126104)) (node (node (lf 8117288054694580748428) (lf 9003074038853966594068) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 6241820755) (lf 2105583) (lf 100061195714604)) (node (lf 1053944579064422562) (lf 53332555816989) (lf 3440961) (lf 1135020364117311566))) (node (node (node (lf 2751602697) (lf 1004411581708681284) (lf 2751602697) (lf 2751602697)) (lf 16845856939) (lf 16846250155) (lf 702645108243398680)) (node (node (lf 83418980840614172431630340) (lf 7231952416195958210572) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 51132458688581) (lf 16577880279) (lf 85767544471580)) (node (node (lf 2214830105) (lf 8707691955289546227748) (lf 2214830105) (lf 2214830105)) (lf 64327672045637) (lf 8657838145) (lf 981880382318870574)) (node (lf 16040452263) (lf 121510666272924) (lf 3277139) (lf 1135024762163822678))) (node (node (node (lf 1155085) (lf 1062972122370768988) (lf 1155085) (lf 1155085)) (lf 1564859) (lf 7584211023) (lf 864774695634173976)) (node (node (lf 1677893641) (lf 6789140490831622602772) (lf 1677893641) (lf 1677893641)) (lf 14832738501) (lf 2056315) (lf 9298140883638609985564)) (node (node (lf 352291) (lf 8707746001783609655338) (lf 352291) (lf 352291)) (lf 5839167513) (lf 3178773) (lf 117655261069364)) (node (lf 1089973376418857106) (lf 1990885) (lf 3375473) (lf 1004411577950584844)))) (node (node (node (node (lf 2483200005) (lf 1004403882979688484) (lf 2483200005) (lf 2483200005)) (lf 1515577) (lf 16443547813) (lf 3383707)) (node (node (lf 1224996691971784716) (lf 8707610875103090622472) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 112163408068740) (lf 16846332147) (lf 9297978751853001097240)) (node (node (lf 14698111115) (lf 7748515297854340235284) (lf 14698111115) (lf 14698111115)) (lf 13826097296) (lf 17249050869) (lf 117653516222504)) (node (node (lf 1035927981061849222) (lf 9002902928456405270596) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 138003542139091) (lf 3309875) (lf 927847081992372288))) (node (node (node (lf 9597689991) (lf 1004411580500721714) (lf 9597689991) (lf 9597689991)) (lf 136901614297241) (lf 2031844) (lf 79167790317584)) (node (node (lf 12013707411) (lf 7231790286609372577804) (lf 12013707411) (lf 12013707411)) (lf 58829979639883) (lf 138555110105330) (lf 83570400591896)) (node (node (lf 86441664369572614215221262) (lf 6789167521225479897124) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 51132995625029) (lf 2056431) (lf 113256140750892)) (node (lf 59926403964965) (lf 53332555767885) (lf 3547567) (lf 1135024762163740756))) (node (node (node (lf 83572548509830) (lf 1004413780866187334) (lf 83572548509830) (lf 83572548509830)) (lf 16980074653) (lf 62129722466349) (lf 83565836828696)) (node (node (lf 85772108734610) (lf 9002839847275296391180) (lf 85772108734610) (lf 85772108734610)) (lf 51132458688525) (lf 16577650871) (lf 819740899725983772)) (node (node (lf 4362346521) (lf 9002893903664964468772) (lf 4362346521) (lf 4362346521)) (lf 5839151175) (lf 3162371) (lf 105558753935412)) (node (lf 1425552) (lf 778331) (lf 3318163) (lf 1004384089891045384))) (node (node (node (lf 81000834017453136196747268) (lf 6272523563778688778248) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 11806492703664705568800) (lf 16040943791) (lf 1134990677302935576)) (node (node (lf 101715631349909) (lf 9002749779680795328532) (lf 101715631349909) (lf 101715631349909)) (lf 14832738445) (lf 16980599027) (lf 105557411594280)) (node (node (lf 1400995) (lf 7305793456577180106802) (lf 1400995) (lf 1400995)) (lf 991319) (lf 3178789) (lf 7516979252)) (node (lf 29140480991253) (lf 1892515) (lf 3506545) (lf 1062972117002059788))))) (node (node (node (node (node (lf 1204357) (lf 1004403881905946644) (lf 1204357) (lf 1204357)) (lf 64325255864341) (lf 7852564549) (lf 3252619)) (node (node (lf 702640716170477700) (lf 6051198663690790535176) (lf 702640716170477700) (lf 702640716170477700)) (lf 565315) (lf 1657395039200723052) (lf 83568521281560)) (node (node (lf 828746454143238280) (lf 7231925398996240449556) (lf 828746454143238280) (lf 828746454143238280)) (lf 43435743043599) (lf 16846119099) (lf 6442876968)) (node (node (lf 88255274414891845003001860) (lf 9002956961756329164850) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6510256153) (lf 3211559) (lf 100062001266742))) (node (node (node (lf 11074084997) (lf 1004423674189283364) (lf 11074084997) (lf 11074084997)) (lf 35737953558553) (lf 2023655) (lf 1116999920173121560)) (node (node (lf 9731940489) (lf 7231952413996934955016) (lf 9731940489) (lf 9731940489)) (lf 56630687948871) (lf 16846315731) (lf 864774697781821464)) (node (node (lf 10537361549) (lf 8117477200926966628372) (lf 10537361549) (lf 10537361549)) (lf 102158438002440724053245970) (lf 9445872513900345131228) (lf 1135026961187029032)) (node (node (lf 1333096278779019300) (lf 9002956971651933814852) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 8191345281055680184474) (lf 3359035) (lf 1135012667535818816))) (node (node (node (lf 13355835527) (lf 1099000916571226162) (lf 13355835527) (lf 13355835527)) (lf 1531963) (lf 16040960235) (lf 981863889644191760)) (node (node (lf 14161240211) (lf 6789140486433576091660) (lf 14161240211) (lf 14161240211)) (lf 120410282221707) (lf 8121147479) (lf 9150548914451132366872)) (node (node (lf 1269911) (lf 7231925407792333471780) (lf 1269911) (lf 1269911)) (lf 64327135158293) (lf 9445859000902036996286) (lf 138546787287084)) (node (lf 1433647) (lf 68725987057693) (lf 3342661) (lf 136347495694420))) (node (node (node (lf 10403029131) (lf 1004418179181199434) (lf 10403029131) (lf 10403029131)) (lf 16912957596) (lf 139104127590605) (lf 83568521183256)) (node (node (lf 10268893319) (lf 8707754992490189996044) (lf 10268893319) (lf 10268893319)) (lf 59929625468941) (lf 16712130805) (lf 963856087936303132)) (node (node (lf 10805813401) (lf 9002812839971183280166) (lf 10805813401) (lf 10805813401)) (lf 1108007568553951430) (lf 3244301) (lf 113256140750900)) (node (lf 32439284441139) (lf 12987084341976450695200) (lf 3162467) (lf 1004411577682149384)))) (node (node (node (node (lf 1204363) (lf 1004418175557320724) (lf 1204363) (lf 1204363)) (lf 101717107957911) (lf 2007269) (lf 3219847)) (node (node (lf 5301739535) (lf 6272631650169745866760) (lf 5301739535) (lf 5301739535)) (lf 1614019) (lf 202318730371182) (lf 1134990677303001112)) (node (node (lf 6107144219) (lf 7305739396888977145876) (lf 6107144219) (lf 6107144219)) (lf 16040714443) (lf 14020102025499227619420) (lf 105558753935400)) (node (node (lf 125355399856260) (lf 8117450199120411656248) (lf 125355399856260) (lf 125355399856260)) (lf 794649) (lf 3309867) (lf 927843783457488954))) (node (node (node (lf 13221601413) (lf 1004403883382341674) (lf 13221601413) (lf 13221601413)) (lf 66524816023605) (lf 16040911015) (lf 117660831187030)) (node (node (lf 1187977) (lf 9002839845076273135624) (lf 1187977) (lf 1187977)) (lf 1035945575395639430) (lf 68727597867093) (lf 918817892505059352)) (node (node (lf 121506572181645) (lf 9002956945263654748180) (lf 121506572181645) (lf 121506572181645)) (lf 1089988771729391762) (lf 974959) (lf 5637570604)) (node (node (lf 90068884532266470469812234) (lf 8707854105766852788298) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1810525) (lf 3350935) (lf 113256140800078))) (node (node (node (lf 7305658333200028598407) (lf 1004423675531460664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550824107) (lf 16040943819) (lf 981863889644453904)) (node (node (lf 46731190542357) (lf 7231889365801174908940) (lf 46731190542357) (lf 46731190542357)) (lf 8634058123378647646346) (lf 16712130791) (lf 1134990677303361560)) (node (node (lf 1237135) (lf 7231952429390097743908) (lf 1237135) (lf 1237135)) (lf 7852433477) (lf 8658067521) (lf 7516979244)) (node (lf 11745452199) (lf 139103053766861) (lf 3457359) (lf 9150566962934502342742))) (node (node (node (lf 11476885643) (lf 1004423677276291154) (lf 11476885643) (lf 11476885643)) (lf 516151) (lf 1135037413930598604) (lf 1134990677302902808)) (node (node (lf 14429642899) (lf 8707854071681992327180) (lf 14429642899) (lf 14429642899)) (lf 13758980237) (lf 16712114361) (lf 1116978477548601372)) (node (node (lf 12953329817) (lf 9002812842170206535722) (lf 12953329817) (lf 12953329817)) (lf 6510272597) (lf 3457297) (lf 7516880948)) (node (lf 837769598262853778) (lf 106994141370981130044981282) (lf 3260781) (lf 1004396184787566604)))) (node (node (node (node (lf 2483101701) (lf 1004393987374891044) (lf 2483101701) (lf 2483101701)) (lf 9076653869361651925142) (lf 15906676933) (lf 3473789)) (node (node (lf 11745239183) (lf 7305649318299359805448) (lf 11745239183) (lf 11745239183)) (lf 1613893) (lf 7852679219) (lf 819738701508034584)) (node (node (lf 12550643867) (lf 8707691946493453205524) (lf 12550643867) (lf 12550643867)) (lf 1687756) (lf 16980599029) (lf 112157702848552)) (node (node (lf 88859811084653856798556166) (lf 8707854095871248138296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 51133398212635) (lf 3408175) (lf 102262098264122))) (node (node (node (lf 2617319431) (lf 1062972119015325738) (lf 2617319431) (lf 2617319431)) (lf 35737953443865) (lf 1884388) (lf 7084234350616960499728)) (node (node (lf 5570453523) (lf 9002902895471056437256) (lf 5570453523) (lf 5570453523)) (lf 581641) (lf 112434676543674628493180980) (lf 963853888913047576)) (node (node (lf 270351) (lf 6272640672762163413028) (lf 270351) (lf 270351)) (lf 5704933445) (lf 2105567) (lf 102260219002924)) (node (lf 1053937981793255562) (lf 68725718605909) (lf 3473729) (lf 981902372551442516))) (node (node (node (lf 2751668233) (lf 1004418178778546244) (lf 2751668233) (lf 2751668233)) (lf 9224227823600260169882) (lf 15772246187) (lf 7084252369413516525592)) (node (node (lf 83418980840616371454885892) (lf 7305739392490930634764) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 59928551710789) (lf 16577880247) (lf 85768349777948)) (node (node (lf 2214830097) (lf 9002839860469435924516) (lf 2214830097) (lf 2214830097)) (lf 51132995510293) (lf 17249050873) (lf 963870381587218484)) (node (lf 8781505959233624260750) (lf 138553297944732) (lf 3391835) (lf 1117012562409160794))) (node (node (node (lf 24740957921293) (lf 1099000919389798492) (lf 24740957921293) (lf 24740957921293)) (lf 1564855) (lf 7584210991) (lf 83568521216024)) (node (node (lf 3825410069) (lf 7231862348601457147924) (lf 3825410069) (lf 3825410069)) (lf 15906480325) (lf 8389615707) (lf 1134992876326617116)) (node (node (lf 417827) (lf 8707755008982864412714) (lf 417827) (lf 417827)) (lf 794711) (lf 3326229) (lf 1135024762163740724)) (node (lf 31339638579237) (lf 1876131) (lf 3408241) (lf 1004413776973873164)))) (node (node (node (node (lf 4630683653) (lf 1004410480049553444) (lf 4630683653) (lf 4630683653)) (lf 35737953558581) (lf 15369543845) (lf 3473791)) (node (node (lf 1224996691971768328) (lf 8707628889501600137224) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 1026932878448541828) (lf 16443662547) (lf 837753099212242968)) (node (node (lf 14698373275) (lf 8117450179329202356244) (lf 14698373275) (lf 14698373275)) (lf 1687696) (lf 17249050861) (lf 119852807913512)) (node (node (lf 31338833174565) (lf 8117477227315245695044) (lf 31338833174565) (lf 31338833174565)) (lf 121510733439131) (lf 3359031) (lf 963875879145603136))) (node (node (node (lf 10134560903) (lf 1004413779524010034) (lf 10134560903) (lf 10134560903)) (lf 136902151184537) (lf 1925227) (lf 981863889644093456)) (node (node (lf 14161191059) (lf 7453151215494289850380) (lf 14161191059) (lf 14161191059)) (lf 99740291179273090748661770) (lf 136355885498596) (lf 1116976278525345816)) (node (node (lf 1319067) (lf 7231889378995314442276) (lf 1319067) (lf 1319067)) (lf 64327672045651) (lf 2056415) (lf 117653516222508)) (node (lf 59926403964941) (lf 68725987057749) (lf 3178821) (lf 119853210615892))) (node (node (node (lf 83572548509828) (lf 1004418178912763974) (lf 83572548509828) (lf 83572548509828)) (lf 16980123805) (lf 68726792233005) (lf 83566373699608)) (node (node (lf 83572884127876) (lf 7453367388276404027404) (lf 83572884127876) (lf 83572884127876)) (lf 59928551710733) (lf 9150697582724241866934) (lf 837755298235498524)) (node (node (lf 6509830169) (lf 8707755005684329529380) (lf 6509830169) (lf 6509830169)) (lf 7986667603) (lf 3227907) (lf 981890277923356724)) (node (lf 12886327440) (lf 778319) (lf 3408225) (lf 1004392885984198664))) (node (node (node (lf 86321394720907) (lf 6789032397843495747592) (lf 86321394720907) (lf 86321394720907)) (lf 1441222253865320480) (lf 16040911055) (lf 783709903683698712)) (node (node (lf 101715094446217) (lf 6789149498030877360148) (lf 101715094446217) (lf 101715094446217)) (lf 15906480269) (lf 16980599019) (lf 6442811432)) (node (node (lf 1466531) (lf 7453367409167124955186) (lf 1466531) (lf 1466531)) (lf 712729) (lf 3227941) (lf 138546787385396)) (node (lf 64324987412517) (lf 1990891) (lf 3539313) (lf 1004392886789505044))))))
set_option maxRecDepth 524288 in
private def p14086 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14b6288852d0919187e2b885b889ff15542614123936a13fc09145fb8aaa17ea30ec501075507162dd85fe80f301e422e81c48c3704ec1264615807e016a309c475091d18362f185fc839b11e40e646078856278a2b0c5610b85180e23a84868bf7130c2dc85e3032d00fe01e803f02a517e604e848d0ae715cc2ff43ef8bb60fba255c0270315032606484ab03e917ce001800d01c117964ff89f8802b00544b445dd8a9627922e8c26b13a50b7616f82dc8b7b0b944f643e782f627ea046c17b01190f7614389ea857f07044f04271888a24e2052c0230149035e00f80d6817705f405d41cb84e2072a0d7c175035d06b60ba81ac832f0f6c1f3417382e6065a0e6c271039909be14582be841709bc10541c984e207220c3c171030d06260b8818883d705dc0f5427d84d609f213dc26b04f50a661438298864f0a34193439987ba0e622ddc5bd0b75164e2de85928ae716f42b9413d8bca04f22d7c5e50ba115c62f285708b0716bc2c1456b8b5e15aa2b4c5dd0ad117a62fd85f88b9f17ec2e745998bf616622f3c6150c25175e30a85d68b5318542d445918c2a16422afc61d0abd173630e85cc8b4f18742d3459f8c3a167a2edc5f30c0517662f985da8ba7181c2ec45678c0e159a2aec60d0ab90f7e30683de8af718342e945318c3e14c22afc61b0a610fbe2f483ee8abb179c1f7413d8af604f2000c55f00010f7e2ae8000849309b4124424b84da092a126c26d04990c2e1ef830a86130f7c18442c185160b02194c28d06510a3e1a889b680530a3c01449e382f627ba4ecc29513e526d60b189e28b2b15544da4293852616524eac4ab13b1273614989d4880f0a1c20349c1880a27020bcc26d1399038e0bc80e293af0a4c4eb429f851e0a7a25ec4110b0900c6018818a853b00cc14e41d784f2075a0c6c17903190c4e1f28312836705f40d941b782fa06da0dac17d03690e961f083a485370a3c14d42d185260b42165c29305950b2614982c882ff05fc25e421584ee085210cc2770431086e13b821a86570a54195425784ea095a0cec17b033906660bd8198837305f40dc41ef82fe07ba0f9c17f03e50cce14a8332865b0a5419642af85220aba1b6c3e306d90dae1f1836a842f09dc10b41f182fe07c20fac17f03e90ab614882ac85530a4415442ab85220aaa166c29305990b3e14982ce86630a54198436787c60d9a1b4c3e306d10eb61f083ac87530f841d443a787c20e9a1d5c3e107550ac614882b0940b106401648ef852a23ba240c17d0901280e20e818e93770f8c4dd49c982fe27222c6c02f0b19280609880dc8c17116c45645a38c16168a302c5c50c0916262bc85888563013421982b093ff0ce41a9834f123927f61a389a48543103421c402980520a824fdc1cf036923b620c8190883f0b5c17288ec806b107c01a49f992460cec4d349f7926626ac1a289b293eb00ac02f49f3817e0cc24f8c827066a20924f7c041033923be1f083e3065507a60bb81e8865f0a5419748eb82da0422474c29108520ab2470c17b08560662240c45700e606e223ec48108fa10022c5c1bf0b15237e46f88e911c20b5c47748e991be23a416a88e291d30b6c46fc8eb11d20b8446f49a98baa159216ec2dd05b226a24f6c01b13d504fe09f8147020527ae20182988b170b942018443050e05d4030801b035e162c14c45c58bba17124f4c13f028e04224f3c523046915de2d78576806b00d40c8408d881a10ac046427f8a9a09ac0b2827e93cb11dc22d848c93c70f6c2a883e693c31014221817500c227040d685d50af9277e04685570a8d277614883e507c60ac24edc4eb09e2151a4b4c0f506a6035249cc0650359166e306859a831f05e4018818e8217042c0d281a31271042e4b481a1129d041e0838141021527660648332841b09bc10649b584d626d22cac06b059515e630e859489ff177c30a857889fb05bc0758108811b13fc27e84008117022c002808c833705ec0cd49d780d60b324eac06b059d274e1ed8165136a0f9c2dc85e38bca178a4e8c413005b00b40c849cf805602e4009423981d205bc11c8108939b13ec088824a93970f8413a85070a8d0a7e019829e939312ac06481f281af08041ad80b301ad271e015812d01c12716095857e938305c400c81c1031117b60b381048257181c2f640a582560294043458b9382162a4e1c0af00b5270630685be937f002c002805a8b931724306857c880f101c00f835b053126f61a380b501ad26ee26e80f306d51f5e27384ed0a8d038e209818c81bb038c00380dc80bf01a4043405d80be000c02e47cd85261f323e7c44105b6118a3e6c45700e60b3205dc069039e06da05cc0bb0172054a3c1c3e509060c4a355c17f0f99183e30685c885470a3c15145d58c1a162a14ec28f053915862b085d48ac7158c2c7458d88220a3c2c645cb851e0be420d82a28b1b0be414f418b82f2062a2b1c5630b95161e2c3860f0b19161614782a08adf18342c2419182f20642238c5fb0add11b623883f308d903b607880ed00251a6e07380e50025130e135827e897b02f40f9423589860fd425e422f845e1a6c11a82250d211a6e117878304461aaa117c22f043e08b434d47cd817a12840f9418582e206121c2c7cf070a0dcc3e647cf8fae0dbc3e749b9805603824dbc337069224b24dac16504f9) (q (ReplayFast.packedGroup 6 0x2aa6010829894a30b5c1ee4a4781e60862448ca510af909462118890818b03141284a318032291c5188184910f0604443888d03fa22922e4c5c905812586024819c929310ec47cc23f00b9021e4b088f904022522033c067010d017e550825900bd2a66064821a879f0f3c29345938b2617fa53ac11f04ad26be026819a8e33116c22e87189137221c44d4959823e0464133425184a207d237ec38f135d161e11686fc810f049c04341738b0e05ca44ac959112a0acc44b4959856e0ae44ac49b18266022a4d6c00f010d23c602188e88e5701a40444717935a26c416c88f0818303040f947018e021c5c22f872a8a27152c2894a6d884a2aa20c4c40b0311284e0538a12949f00645274a19803a2a624b4c01b14e91f4600d8a6c8f7b1f443de45bd876a28621e8c1bf15610a1e1e8896884e30a1c2de417582ea09c2559c26304d2045c12b4ab180c2110c0d640b981720382163c4dd058d2abe21284270a8d290e2158a42955b13241064aab828e050409a4aa9888e10342004aa7885a0ab2023c04702a51b3e55387c907161b3a553c383071e1b02484c90903fe07f44924909921208244c1499d933a07fc4be447b88f610022e8c5550ba12a9622d854b09192a8e0478475061106260108188954301a40dc4a9f8a6a14f42934a9b86760d4c1a88a9b10b528760b18a1c83d3125c0f44a9d8412080440d45cb805e172a54dca6310ad297652e86ea9533080c0c34a97839e06ca54ac24f04cd090e140824295170f8c1f28a8a933f267c3354a59825a27e244fc59b02ee15740f5843f113d035600e80d491df02f401580de8fef01a452c431985fe23ba178c3e107ca01ac168429387c20f94178829285fb0f9417e83188fdf1fbc53887f6952721ac1c9887095230eec41bc3c70f7d15ae0e081bb106d01f614c856b00f92a3e09880ff01b929861f08a60951b11340dc4a8b902e0ac44104a89817e215a543c0af063d2a163f48a5f10c12a0e41682b110c111be290846e95030d2442b4a7f889a11a2194c393065129f605e81f494f728cc2b583dc94e70f841f28a7287a70f8429182f507a5277617c88ee860300bc20b830091df0f9418cc0ad06310cb61f183e1065a23bc00683fb13b929e628587c294ef00cc2c24a5f87c60f9452f4a4b87e2292a53ac2d905311786140826483130a642f0818894e70bbc14946f187c21bc43e183b50f9129c61f083e500e6115c16842cb817a12840fa42a385d20f841f282cb059200141f982a2940b05140a6818f140a04d2016c41d005929ae1f08a6a94df0f8c1f089d494db0b8c14c461f82c6023c30f4a6b8d721aec1da8658839702440e543d787c204c429183d694d30bfc293448f82b6123c0cb47d187c60f841d983bf0f6d1ef61f183e10f7a0ec43e8460d87ca0c5a247c60d091d299e0568a658502078a05fc3e307c202fa531c49f11dd02fe05f832c93ab0a544ea4a618a4a04c41eb48ed804e23b20c7c419031d297e02182aa94bb1bc452dc3b30dd1227e12381b8912300ec0b948898376227a443c88903fe08044434889911208244484a59849e06e2237c44d08dd295e226846a94ab073c4f642cd88960b32521c1cf033509be1378a4300c60b7c03d426f80c6110416f826e831300840c445618ac20a6224cc0ad01150ca605b84990651294e186831a94a315bc0b9443987f60fd421c4381870212d2527c1c103092936207858494970fe42374a49800606424ebc44b13ad291e030807a948b11141374a43860a026c18d4a4180c616042b4807c947f0c343e64a3d80860aba51dc065088a0b0214dc2f5053528e6208829a946f00cc25e430186020a8a51ac27504f226d20f8c4a103e128ce030807c9463159c2bf412f825e26e2517c2fd011528b621482ae945709cc13c81da9453104417a829e944f10440144a25883a0642511c26d09f2157a510c5530953058430f44a58952129250fc0eb02050ea608f8507075128762a683b3032d17e60b185f894370bfc23649cf80d205f44e74a1987760ee43e447d38fa61b341be86c48fa70dfc1c887d2935f0e341c186be8d8f0e3c363499f86ee19a2289c45b0a251b1e1c683770d8d031e46f82dd133e0b944d740c3818e030c0a94a1784ea045c0a94a15825202e22d9c4c30b5316a42d949ed889a06da27fc16509fd10f62af89ec887710ec1f8843c8ae715440b185729427008c0434a0b9416046c0f74a0b9392282c0f84a1187ea00b2507c4550371283627b8510941712a41d44a0983ce05e2503c5fd091927ee05e81ee858f03cc1b6411d858e04741d5452d88b614b24fcc02b010d27ce0f282168ad715ac2e349ef883a06322efc40f097d175e2eb85de8bf3023c04e457388ea023c2fc409f80aa122c2b9809e93db17d424644d589aa151a252c4a50a8d072e23c81ca936b11340da40db81b603640094969823225a22fdc1650bf517862c185c6875b0244184413b8a0e0eb2091c15b00ee26d409185e1027611c404e461f8986187c04e49eb8286053c08149e581d208624f1c42b13c301040cd49d38a0213742a349c58856066a4dbc417053525a616183aa8c372714231412382b6048a296c54b0a5a26d22eec4f90bba11dc0d585f50af2169c30d81ca8923047c28383aa89171244294848a8a5b177c2f085e70bd214b249cc5530985) (ReplayFast.packedGroup 6 0x35e0b1809e81ab19dc12f86c10d0e0eac27082350502199c0c1823312ae062c4e8818d04b2001446e83f3083206e44cd81bf12e501b60d9806d157d02ee55d820a816f0d1444d40b387f20ffc0fa8ab48163060447b898103fa248a01dc2c7132a137201cc4d3042d00a6464897512b606ec471401d861a23c2000c029000200d4413401587c60f9409d4001800200544ee8858802b005400e87e8802b00041f2803a80030f940008a870fd100060008869054600e2000c00110ee10243fd8015034220b421588cf0073007442c401580c60a2c01c8019002a05c41f28185003a15f42c0885907be15a40598811082202ec03d82d3053d0006000803987c60f9401b8039150500061f2800101530b4c18b40018ff602a44348a71106a018400e88590836298c437828d000202c405980b701aa2042054c7fb0516018c00e8859000202cc05440d5908600cc16584a101c209742604001803200540b883e50002159c03d80bb81360c7a054c41b14ee204201dc0a9063d005600a802990b200743f48a5f0566218200ec3e307ca0ad409d8860802b005420d801d0ff607040dd8875106a0bdc237401d8b96005600a8835037a06ec16e401590ee0fa42048a7110d20c6410480150ff607040318875089a007442c835b12d2170c2ed84b70a1202d200ec44d0412007405983e9081205c401d857d030e00a44168a550016290a014c1a100521fa201dca7110d20a2c2cd83df01760f9c416803b006e2a1205dc247049e07ac421401590ee0c6410480b314e221a414583e9081201a406a81e9108600542cd889f03d6108406b8247152e20b200ac209003a10242be8187002a0aa405d882c802b1024104801d0afa061c2ba80b307f20aa441681cf13c200543f442a98342289c3f441e980d2082400e8a7110d20a2c1f4840902e229bc127886f037206cc21f83f9039e20b406b855d0aea15f44de8187024206841f540d787c60f9421182a910c1035603488770632082400e80b314e221a41f4840910b20d6c06b884314de093c4378a8d10ea0b5c1ee85bf0b8e170c2bd85770bb60c9c1c080d481af0c6443b835b041200740598a7110d20fa4204853f0a6e0fb443a852705ae0f742df85c70b3615dc2c181e903d6035c06a81870452091c09085e1109d0fb61ad820908122a3412381eb0b3a166c2e28601080e12dc25a82d30a12138452582a0863321dc1f6840d089a20445388869081202d4235850906321fec17b8859092a07fc421824f14fa0fec21b4495892a02fc4374495868625a4302887c87db204443a81c10ff601a409680ad13f10fae50987e885bb1fec18c8874816b103423440b3816a02cc16e43e9892e125416ec84314de21ba0b9c06105ba0fac1f4817303590b760c282dd0afa0fb42ea81ac85bb22440c24225844a079c26484f90a9212c416e860909c90b762cf85a705b901364ca8099009904ee21482a8819b03343b6411f823e04ea4a3c1c703b9016602c88ea85831104160447b897212ec23d490784ee134c2a344338306116c4aa404d809a10ca47bc8f7041207fc483443388660ab231ac05700aa18d2498c255141d23de47b8201128d248645182b31141129e498892105aa24a2251c4a70946151a267c42b0339126e24e849b0a8d0a6e27789e6839b104414d409181220732266c4cf099a10024f2c23d13c929162a886129463155c29345d3804a168a1b6c4d106d90f2e2e983ca93ff0b9453d49bb8862151a4d7c13f0269127e24f832a8b6b0fc41fc84688b47010c02d420d889211a209cc5b50b62168c2d381390419252607982c71376265454c47cd9292078a247c429086d10d620683f90892276c21a44798aa2123a187c30f0f990eb623c83ac9343101452744dd89ba291a4cac433135d263624181da92e30c44553496b838224f2443c8870ced24fe21288cf882210da464c8c9038206fc49f48c9919e06f446445e58bca27fc1a88337125d1b863d186e1076a1e82014c4170051174e2e985c086eb0dd4391493b882610da49cc67706fe1cfa44ec89d12aa24e444c489d927624e40cf889c927722b40d0896a927306940d1893a911f255446d81bb12e1186e30d81bf0382223a23fc2f708fd24b60328a4492270cec1a689b291bf0d4c1a58339125911fe20b847e9137243448c8343122510be21781d503350d1e07a86ba868b0d1c1ad834513290d1e4c98347131922262df860f058121f624a84b690f310943e9c40d086d19e644d86788c3721f40de887882bf2214444889882b3070430d415582b2057c0aa46fd925a0d0c48f46cd8dfa1f4c35d83890d9907162a98489038a24e232dc1bb146105660af815d02b2196a164c44f061e0b2216ecaad027304e412540c791be031c16e82e705c6268255dc5990b491f4e1c88aba8dc7154c13e465785b224820afc16502b6057c32b46c78d8e1f4a0aac6a702aa1b8a228c451036d2afe037815281a7196c069868a957b07940bc4abb871e0e2c3e34ab988a206d255bc425086d2ad610b821501e2066a558c21b028e095a23fc44708d511ee23f847a8cf319dc1b8867886cf0a541488366921303a411e88ea91370e2c443c38f0e8503be1b680ef06cd12be03681b6875712bc2588686874b221c44d40ef81de0cc208dc3ab074a046c19740879212021a1f7c3ef096d))) (q (ReplayFast.packedGroup 6 0x213411586fe86e70f8c3a583730ea213bc1a5887287bb04e41e783b7047a1d4a1edc3e30faa0dcc1a583790fb50f3e11e83e10e990e16115872486f313bc439428b87c60f841c2423d82720ec411e83e307c21d2211ec36f02730f843a083cf0e8e097c39c83e30e7e1cbc3a1855504ba1cdc27d816502721cd40a88543047a085c0f2828a847b0f8c39f872f0aaa13ec0b281390e6a0dec33b823d06f21d121e7c3b30e850f2e15287ae864b0f8c1f0874b0e9a0c943a1427d87c60f843ea87d9064a1f2209cc4cb043e079c09c827c878f0f1c1e58a710ad620a40df881887972a4c0e083c4879320fc09681fd10190f1e3fe87ed0ff206f41c987ee878b208c1c9882481770f8c1f080bf14de127c05d4257837e20a2059c0b303fe21cc42d825710d902ce3f88841107e20ec059839307950f06439820910490eae1d588150ffe07fc40243ab953a211c0fe882a874f0e0c1c586b087331194233836887230f0c2fd4389841224121c0c501079d0db626884f280e70a3c48f404b881e1302023c04b008d013e0398457036d004e1fe842b0852013c009436b885610da0f6c42d137506a60f681a886d307b426640db83da036a1b3c1ed139d0d960f6847c811b07b4046434583da277a076c1ed01d90ca60f6869a802707b4009401183da1002004c0110012037a193c8c5037e24da18cc28103b509ce0a58272853f0d2c14f4257867a095a078c55b01e10926010824880b3039c02c430d86a6244a179c40308c10b761fb83fd086d0b56075836c859b11d4162c16503890ab61e285fa8553073c0ed42a38d1a116c347429f869e0ce44d2429586960d2419a89a685230ee41e483c10fb10a361de85d0851716cc0bc415f8c36057a143c717083e268c16f88e4842b0cec4d2420b866a24720f6c20b03da18aa105c377050e0854105828b0c5a0e44311428b8716085410583890c4d0a1e31783830c5108561488295042909ce0a6854684af008420582d50ac20ca20b9c01902e509262058184846b14ec29984f280cb01942228888846725944a581fb12a508560758368841713441b341ed852a0e0c1c5838906e2189431881950c5d07ae04c878283d316a40bc40f18476134c13b8217042a0544078842f0a8d072e383838f0cbd07261c7867083870c3416641b98862134451e40b191ee02c20d9c22d04461c220d5c4470892151a0d4c4b909761002087c9230696247a03cc10f09ee01e20d3c2f313ad065e031807a80ef01dc351419581d6061e268836a83031134550416381d2258208fc11f0c7a015c319411f80aa014c32e40b181622572054c11f05ca0b4c054897d02c605c6057832082d7128c1984163856e2282054c11f05ca0b7c4bf830d0151048e18682ac823f0b4c51c411b89a6279208cc3c10ba1035e1f983ff098103561f184d481670cf420587d0813f023c5104079832e175c1cc40778d7a19dc03c81dd00f218e406a865900ee055c05986c108b6027a059c6bb00f218e406a865901661abc1e28122816702cc35f855b01aa196413986210c46035c1d783b50d720f8428081190a4e12ec25c847d0a8e134426682c50235046606a865901ae0ed435c850107c201e431c807701661afc2ad82730c42188c22c846508ce15cc26686b30906151a06bc0790c720354091865881671384366409f813e199a03cc67703b202cc33f81ab0d3e01e435f825b0d821a1c11a83ab05021b0403c86bf0d7a199c22d8233133616d4150407983b201e43608677016619fc0d5816a80f319dc35e82810cce116c2a586870306035432c80d70a1202cc0d4826703b219fc08c8693044206540b18511141a14ac27a86b912b2095c0f289c90416047c2d085a50b22166403c80910d5e0b0c359416388ee185c2f48aa48233156c0ec867f08ee142406a826708b6152c06b80dd016606a408c86170bd2122208cc4d308b6152c33386870306142431086230a26144450684f50d7225644e580e304ae07b453688fb040e10ca059c0b30d82076433f86770cce1af42a5847708b61a1c0c181188167076405940bb8ffe2a7441540b381761564333867701aa058c11d84d301ba1a1c0c1825b02e202cc0718180816706cc0da800f0165060640c88f3127a241c1038517128505c606a865904b61a7c08686670cee1a1c0c180dd09a608ec33f86210c462ae421280e3156a23cc49e81e5040e09244a185ab08f616640e586b282c702ec0b186bf0a821aec1bc86b704b625220b1c67f01aa196435e847702c60f8435c86bb076a11e20b1c6bf0d7a02ec2ac867f08ee035432c82730d7611e41bc83b50d6e274c35c41198386164c24440bb8d7a046436086770d261a1c3338221030605c405d852f02c606540e48589034d05c634381e702d7096c34f40bb8cce1a4c34382210176058e0ec867e817711dc0ca80bb0391046608c867681af035406b865882331af422d86930cce076433f819508ee07242cb85910386060c34340d7878e1aea06ac6bd0502097c36082590cee1a7c06a85dd0cfd035612f86c101aa1afc2ad816b04b21a7c27c826d0cee09cc0ec86390cce1aec22d854b07b614b41e183b3075e1abc35c811901ae01d409a81630d6611d430185f50bee157c2f384c50a1a12b4279416382320f842418099050e0b0c0a98a150a0a0e9c1898365065d) (q (ReplayFast.packedGroup 6 0x5340a280b3026a0214104818b104500b600f8177075e05340a280b3026a298c016834106ae219c1498856805b0ebc0a68145016604d430682ff075e05340a280b3026a00b4531801f02ee1834041808500ea04e41f28065011e09fc04e817900be29cc549405f80ea09fc1f281bd013e035c3d382f100be20c204fc25d04be1e34326879d09f60444145824c813b0ebc0a68145016604d4016801f14e6208a047c01f02ee18341d7814d028a02cc09a808300ea048416983e107ca19443d787bf0f920f3412e825f0bb21e543d185ef09f6044404f826b104620a41788293087e0bcc40f4065875e05340a280b3026a00b400f81390a12035c178882310d6069c0de876d10621fdc1e4401f82ee18341d7814d028a02cc09a8083010a01d416983e107ca02740f4827b047a00b40b087ad0c9e09fc04785090a9a035c25482f905fe1e8440f882900be007c201829900ca206211ec27b013a07a430683af029a051405981350a7e14dc1f0827d047a0a263b583b314d21dc213ec27b013a07a415d860d075e05340a280b3026a020c03a827d10560f1413f850b05fe20a213ec3af029a051405989d1026909ee04e81e9057605dc1d7814d028a02cc09a853f0a6e0f843b687bf0726058411e83c110e6281454985270a161f2211ec3e307c20cac50880ba83d305dc1d7814d028a02cc09a834103ce298c016882482c3027415d83af029a0514059813514c600b41e2409d82720f8411e809d077e0edc3bc81830e4902760bb860d075e05340a280b3026a020c03a813904fa02740b0877f03061ca20b0c25f0ec2060c38a409d85120f8c0b081e9011e12a404e85290ada11c42e685b7061209ec10182a50ee507a61f083e50f661ed43b3825d040607f43c881e904f50a2632481830c8109f611e860d075e05340a280b3026a020c09c83e1076209f432381830c7d09f61d8813907c20f9413e876503061c6a13ec3af029a0514059813500ea023c13e83b102720f8414481830e260f8412f872685131dec12f875e847b18341d7814d028a02cc09a808300ea0f8411e828904fe1efa144c23d02ee18341d7814d028a02cc09a808300ea04e41f28395072e09ac0bc828904b2097c3b887b10ca61e640fe824b051716b42b885f885131d740c1870e82f315540bc87630c3e19120bcc20303fa16542dc85b10ae2169c0bc82890bf2194c12e864a85131ec412e878e84d719443b687c9040607f412e825f0f2a1e8c12581610b5209ea11ec139034e0a2c3b641a782720f841d9828882ef0ebc0a68145016604d409c83e1047a05dc407826b005a1ffc0d3880d07260a263b581830e3d069e1f28a71034e200c0de881284ff0f841f287ad0c9e1f0c047825f0f4209f62aa84a884d702cc0bb880f047a18341d7814d028a04d429f853707c220540c8880d07260bfc409852714f1064605983af029a0514539813482ef08f430683af029a05140598135010a0f8c1f083e514de127c195832d100a205424983ff07ea202c0bb82f103220a2440683ab0ffe1da43b6876b0ec610241d982a7057a0fba11ec60d075e05340a280b3026a02141f183e1047a203c24f818e847b0cfc19e8815149a20220f3c3af029a051405981350c1a063c1ac835705f2216a0c7c34b102904de1be87b8816700c409b80b3047a0dbc3de40b3827200c409b80bf025a048430682d3031e0ecc1e381e70bea17fc2d385bb09fe09ac12e825f04fa1e343ae817905da0bdc0f280b3078909ae0a885430ee202d43d383ff04b20a0453e8799042e28243c441e7827200c409680bf031e0f1c22c813707660f940f387b10f9608962a8860283cf063c12f8139006204b405f83c708b204dc245876f0f4a079c2d484fe83cf04e409680bf04fa097401883c708b204dc1d981210c1a0b4c17682f709160f140598abd0f2d063e018813707c2063c12f87a109fe16dc2f483e107ca1eb452287c0831f0f841f287ad07c61edc018813702a20f642a187c30a9a063c22c80b507fe1f0423a84870bea17fc2dd827f0f420964140879314fa288c10b84cb0f09063e09c803107c21f0c3b587c10e3e116c0c18828826f079c3b681e7026e1e8c12c83e10f7e04b409c80bf078e063c14080b50f2a1f240a885370a860ffc06b8a7d09e6085c3e382250f0d04de1f081e70f7e04b409c80bf031e1f2427b83e30f720f943d7854f0f8a09ac1e383d908ea04dc3fc8825037602d42268832831f0f8c0f387b907c21efc1f287af017e04b409c83af0a7e14dc1ec825d04be1db43ca87a304da13ec13e8527031e1f1423a8553026e2094145c1830e4104de1c9835d06be157c29885b10b9e130c09b830a84fb148450183c683cf079c11ec335017e04b409c87f9069621cc2908a0310e2070441241e7817e079c13e877f07b6213411e80bf1406012c41284a103ee210211eca3710e60d5442b41e7817e04e41f083b70ef212cc19282590f360b2c145823d047627ec3c5872501c6079c0c1881a859702fc1658873067a28dc42d42cb817e0ebc50182cb13e207dc19a8840864b0f841db87790f520e141f083b70ef212cc05f828b047a0cd41bc423d866a213209cc32502720f3c1db823d0c1a0ebc0a2814d07ca04d403a80830c861cf43a9825f0e76027c3a74325847a04e405f83dd04be0c94399873b06e6) (ReplayFast.packedGroup 6 0x24600087d6811f00042a340858002054a032c16715560412019c99f00661c841bd871c80670e1c1ba401f86d213ca00ac0af0109000605d80650066007c00083e511e2023c04887f50c1a0bec431801504e1023e0328297011e0cdc04e401580660f9447880150b8e160c4e084ab104102ee159806580ca02ea065c3fb01fd02ee05d808f006600541f183e511e221543b483e506ee0f2a05fc3770f7502ee06b80bb0222202205dc01501ae2a6c1f18a6310ae0f9401988f110aa0d743b4409d94c6217a048c01f05fa0002019c0650065023e54d808f10b6205419b80bf10e5023e54d834f06722a244044065803e00041f282f5062d017e343868b06de1a22019c08f012100560198413002900ce0c6801580be00cc00a8820806700cc02f8015025e202c1048864806700cc032405f80be007c00081cd011d024600a87e705722152019c01f000205440a2805f020604c40488033013a02f4070800301760f8c1f282b9021902ee07b8854813b017c09780bb1036027415c883a8067007c0008131017600cc07080bd002a20f2048c3e1003e00040a8814500be040c09883d505ea023a032c01f1402000202fc139019604bc048805f102a0ce403240918122007c54780008273024400f8001151e032c09783e500be0d74478880a8197032c09783e5078223c409c835d10ca08244104139825e032c1e0833b00cb0f8c3dc809100ca007c1c7838d0ba21adc3dd823f0f3d04be00f80010536024206bc01f07a60002065c32314c602fc02f409180ca032c42980e3103a08244038543017620e40a880d7043202444fd40d780ca032c42980e3103a082440380bb107204e4048c24700ca035c41780bb1072032c42980e3103a082440380bd07c20f8c4ea884d003e000451b8a61025e212442880910fe504e62158a7d01ff0fd421b40d780ca032c42980e3103a082440380bb107205442a1824f13f629f410c83ff07cd032e03280bb027220e205dc0bb03fa080403280cb10a6207403284ab0fc6035c15b884a81af107452480f6819702ec07180cb03ca007c06b800081770794032801f000202ec40380e301af0a6c1d540bb80ca02ec06b80311039035e00f80010176280401880ff0fbe035c15c881e81af007c51480008177007c0008a0103fe007c00083d700ca214c0f280ff013a007c00083d701760a7415c885a8177007c00082b905ea216a048c3430b15019607180bb022202ec531809100ca04ec06b820307c60f940ad82b1101e0d74405413b87ca068c0cf88250fbe0d744788820812302ec0328221046208740a883e3028a150c0488193043204440828694812302ec2568065045608c410e801f000205441f1814507c20f9409d81050a461b1436186b50d4a1b2427b854d0a1e186430885e30af22874048863b03b21a0209dc1110175035e412835d1515019603280bb827a02ec05e801f0002087429b8543026213cc0a883e3028a04ea05dc0bb01ae211a032c21d0a860544032821702731284025801f0a460002032c13914c608740a883e3028a0f94088810502b60ac43038065101e202c3ee835d01f219a2032c1390222056c303821d028a05440828a6307c6080c4128a8b00ca0d74334415b9002080c40b4139803e000409c813d0a46058410181f702b620120b0c139003e000409e85230ffe07e440d815b8942012a0a6c1bf13fd04f609e882b040e1ffa09ec203040a205209cc21d0a86044429b84f3043a150c0a881930432044405d801f0002051409e882b1036138c05e81310e0604e408880bb103627ec1278819017a07cc1ff822f11de096c3f680b504ad04f610e801f000205441f18145040a211c05e813102771b1c09cc0e1004a0422088c01f07ae0002086c2ab0fcd03de1f183e50555035e102881a817707ec0fb882a8167088c3c0409f84be078a04ec7eb03fe1f82047c2b705661f92042c0ff00b9017e1f083e3075627541e0880e805b02b40ee401f811e0214016801f02a2051402f408587ca2a1a02fc10901ba021402f408f805a13bc20784bf005a13bc21c408587c61b1c2778065100e03e43ee406581ea03dc3f1405f80be007c535405f866a00b45318a81005a298c20d834d14ee203a016c5370a7e0ebc02f85270c1a0bb4016405f803e017c03286f080bf0f84148805f07620edc37b405f87c20a4437a83bf0de500b6016808f00be02fc0428359031d0216306881506ae0212047c60d067e0cf4042c2f710b5017e306887306aa0bdc42b402d88b2007c1f083e500ca1bc402f802d0dd61b9437486ed072a0e5c23a82c50dc2096c36f826d07ca1b9423a86eb0aa20f8c373815107b2150c246843d0bea131c26585a70dde1b74125823b13e500b600f80650de211641f183d907c20f9401683b502b61edc3d687c10aa211d40e286e104b61e4c136810d010a0c1c5038361027902161f083e50f5a02142fe85af15460eb432781d90ea902161f083e5044a1eb2016c3e10f7e00b41c9874301c61c840c180bb1049019600f83e100ca296c375406587c22a4202fc05f07c61ee41f287af054a04ec42e405f87c60f8402f83b506ee1eda02fc01f07c60ddc373402d803e0f843b6876b076a1b6200fc60d075e14fc29b8145029a0f840598135005a079c00f82890ed9007e00f802d032221b40bb860d075e)))) (q (q (ReplayFast.packedGroup 6 0x38c02b821503061a2c0da84d1011e156c2e8868280af038c1c780570716224c0c1876c823f060c08f40338d9a00cc14d410b82160ae415988a8806706cc0e4803281ab035434541c980be27bc117811e836706cc14d419389a2064a0d9c1b3023d06d61bb838f0d1106ce019805f007627bc0c18117881e2adc1528437028a10ac2148459112a0c8418f858d05d206fc0f584af0625014e05681be8077014c10c86790392045c0ec803a80a7014c08f41459456103c27684e7156e10dc047842b028a227208fc0d504da1a2a06ac38301a9014e4f78183045608c4515840f09da139c55b8437012210ac2148145112a16340df80530d4e07640da405387060b12022c22d071e1c52019c6cd03ca081c07c803301c608d45188045023e014c13e8635115e22ac456850b03661a3a08fc11f115e22ac456850b0e0a09a433e427d80a608be0c18215842a224a029c2351462014c33583770cd2134427982278ab6078a029c38f0c821ca4029822e808b08d45188033044e07240e581e5046a09f434582a306ee011415e868884fb0e3c02b877d0c161dfa113c227053509a61c780570ea608be45788ab0a1622b2113c03300be08d451880e30306255c4a989550a161b3a10ac2b9056e253c4a882138822123a02fc05f033b19ac1c1866680bf0e2c1c78720806700cc1038235033a072c0f1855b09e60444268805f06fe08a43ab41b3871e1dfa0cec207046a078c2ad84f3022213440c9899f06fe088c38541938462088434a83770d2d045e08b8231044219ca08bc65d04461bea019c03304320af433c4033846a081c0f280f91462038c01981170ab613cc08881d909a2238417881cb113a116c151837f0eed045e0e5804505460e3c11b8760808b098c134811702d2038c44e842b008a06744e2809701ee084c1548ab281f30a942068469086e109c0fd403381c6081c11a8a3101f2156c279811103b2134447080330462088444e869908b61a7207cc2351462076c04b80f701f20c540c9823104560884353869106ee03cc3524193832606cc11680f304f9064e337866d0cd61994330845b059903e613180e301f2064c0c182310456092c353845f0786258a07cc227042a22644b180f90cc619bc1e1866a844f07dc10280ad044e03e4331866f0cd60e443304227914a093c0af421986120bcc16842158e321c02105c291077e0a4a039c28f00e60d341054073851e0854039410f8432043a06ac38f0d0d023606a808d06b2089a0d9c23103650896112822f05be0b9448d4145882a051428a846885e31df4346837b0ee9064e17883068187064c061430b8aae0432184c72d0ce208dc37c43078d0a08dc3ad42fd841a0b3a179c231045619d2178c23104561a82106c44f04190b462c3865c8597093412042c5845608c403b42bd8ab60db213bc1430625080613b820085630cbc2f242a7825e09ea152c3f907e610da0cdc3a703360e3c3d54265892209920bac1750ac628ea0b9c1bb02e5049e03f812684f3154c309414d803605320b3c167135d04be223812e84330d2413c410f8432043a13cc34f04f1092e11582310d59089e1a0824b134d02ce05982270d16087c34b4227844e08b43ac419b874e1aba09bc1370f8d062e45382e51159058e0b1888305ae22120b1c2e505b222e206ac9f701aa27f404640bf87060e3405f40c3818604f2008c011011d02c60b1816d008a062c0cd4087810e0acc058429d808a066a07bc26901ee098a0e4c1c90e650a6e4438383071619ea09cc1390bbd042e08588a685330544129427d84fa1c5205cc02b01710a4e1d886f4837f06fc0af81a503460c9c44e41bf911e0a4c0df896a8527231c0de88cc85170ae415b899c851302c415c83a484ff043421b427d8cc20dec388427b881a11aa13cc219126509b61c5876c840f150429a84f280db081c03641b588aa06d212ac50714e906d612a81b484d704ec19742578ab60442129c001055d085e0b481348403085c04741f992ae251410088f4824f0b74093808103f109362ab811084970d5c04640d5811a0d6c4fb40b38ec202cc353401181aa1364008423d81ba05bc05c423b81860cba117c6571251089645e88c105ae22fa10cc35106a60d344d5421789b6135c008420d88a6023a104c25304c101be129806f1519081e129808483f7146428f808e83f309e4194818a83db21fc46a82b511ad02ae04e8468805f00bc17c872a813b0da404e40a18156028404241e9865217b20f3c405081224d20cbc019032d07962a2853909e506ae22085c881ff03fc0f941a78746069a0c7c18f0356239c0dd8976835706f40e088d0834f114c1684193874209ca0c8c23f0ab613ca0c7c8cb12be06fc4a0418d8e660ddc39840e984ee03a404240f782d203da0c5c16d012e02120bcc40d091d05de12780c882d70d8c1ce839f011e00044b8416188162aa2027c1cf009d011602480450109056e05787cc82a7003c06f408d811a054c49783551239054e19e833f1245023637e8932808f1034046820c800300040234151800207b20a2c001035504f6000816a80db0004036413b8002128a09cc001093504c60008614825f000421a41118002241a05cc001017104360008aae81ff000425240f78002285a06bc00106cd030e00080c2807f000401f40bb8002276a04ec0010689) (q (ReplayFast.packedGroup 6 0x253401788d3037607044b7898b05ee062a017c109129a02b4017896f037a0c044c540398302022c12e8a1a805b234c084894d130a041c0cb40178072005c0ad88a4802f00b4422817b03aa10ac01c80411316005c53388d28083103405582a0807325ec01681cf12de071c02488a50082011c01c898a808f181c057842b0542078c02380f08093014401840178152005a01cc9c302122534011802511a6242c10182be805b00e401688d28073271402489e3114a10ac0cc8845002e0b4c054898b05420a9c01c40178856005c0cc89c5009e012401c843a802f04244a681131316070400b81cf021625bc2c785d500c215a42be807b00aa2682027c04f05020782027c109129a044c4c58017013604244a681c1009e01ec2b285d50632042e0e381cf0215013e0318061130a013c4b7411388561f4a085c3d112dd042625588a5006a0ae44c040a593060acc513898080cf008c03389bf014a04c2007c2fd001e04f206fc0ef01bd004e0a481130025040e208836a81f3129c0c1891f05b6246a058c153016204d2037c40d04fd006600c8a4100dd03ae19780ea81eb01c412040ed815e00c2072c0af01c70a040184027815e009c2d140db93920ea450540d98daa0e0c36b40ab825e02aa05fc071053501164988044813b110c0d740958efa08b43654093881a0274150408d8852048a043c4f1087501be00c81848023120c53f8ab913da11fc12e8005001e038452b8093146a29fc52b85210a4a05f404381fb00220e6404680be802329fc03785250c3a147c28c844d146a05f404381fb040200441cc817f001e07ac4f640938906051418a81de802304ec008833280b7001c006805a810f147c28c84650021020603886cc80ff042407a822480e328ac038808701b2024c038808700fe020416e81e8812701c40818087815e00c403882dd012610ec48480cb02da087427780ed01ca030c0b38a1f027e0ebc0e681b504761794071808701f1024e0388093012a036c4f540fb84be076a061c0fb0185040e09383188187049404240b9880a05644d04071945602bc01880710822161455b843b000a02ec498819c80e302bc07680a3087624240b680cb01ca038c27884eb09de087406180fb0be602e404284cf00e20c54474820900ae21e40af81030215030e50f8289047617940b14071854a10ec18b898d018601c20a8c151055d030e1888a2d018606520b1c76d06ee1da2081c8950516040a084c163021101c6189807104e60e8c1674103912a040c159818c8053063c159802882bf057c01482b5031d06360c68896833b10441b580ed156e015a0c6c8a303fe22da0c5c41714ad060e17082d7124d042645988b105be220207fc10901fd05fe09d81a282df0bb40e1415380e2069a073ca5d0416039a0a2c9b504b629fa08ec4910a020474546413780c228cc4d481ac823702640ef4045808a023a08cc1d30909042e397872d0e660464369403f8252049401f410984ea07ba081c8b503fe2282076c23f0875037e19585e4817b040c06f80ed017a086a083c98505b2234a081c00502a503ae14a80ea81f31d742e8876c81d70a7c4d583371365039e37b83b70de503960bf81f301ca040a05fc0bf026d036606c89c681af001c4d640b185de08344e6408b85fe022a04bc18b10fd014e029809705c60b944cb409791b60b8446c40898a060982035c06b011101661da85d080a726444c782e711a900ce215829c806300cc01880530e460dc4390405386ee0e0c38e4033806603ac27e88eb03c500c621d8a2b0066041c018805308b210340a282a5086e08d418580b480a700cc0298a2b13d202c402c8033020e28ac21d8031012e23ac0b680cb01d6039451b89e9036a046c0ce40598066041c51b803313d228ac08380310876014c02c809711d603ac0b681b50305025e02981e280b3076c0f1805902da025c0d980d680a700cc0838a37006627a4515816f09fa06d407c81070472042407384cf0062014c12c812d13f6060c085818c8307060c44e4053806627a4515816f09fa06d408480e70472133c083803101f2039402980cb033906d62148252833b06340f9810b912a042c0ce81f7124103e643c80f880a700cc0b7810901ce08e42678107006206d40ec8053054a05bc0848107029e28ac0db8005047906d6019816f0212039c11c84cf020e00c407281b5137206fa0dac03302de04240738239099e041c018889d029e10ec2ad84fd145627a44fa823d000a24c414c8183912a060c0e081ec8367081c2078ab6816310ac05881e281af035c02b4133823e24341a98992822f04cc08b41a585ee26da04cc4830132075a0d1c08f02a2137a0cec1a3056e0ae44b6419380520ae40af4183833e06940e0887a823f0d3c1a88918822f02b451740d585fe126202bc1e300ae076a02fc3530d75015e05181d6809b11743d5404583a6114201dc8ff0342222a019c29b0d9a00cc0e580330076015c1038235033a0e3c111804504ae1c32019c03b00ae00cc103823501aa0e3c11b82290ec2095c3ac403380760794103823500ae00cc1d782310456017c2ad86a706ee156c2ab824b046208ac354804d0a5a18da02fc08f0222064a026c231044208ac34886a5049a137416380f3009a03da01dc05f00ae00ec08f89ef022d015e02f8033075e072411a820703ca) (ReplayFast.packedGroup 6 0x40403d4027802a00944e18a870366009a00dc01b0131009e02180288037087400d82328047049401740218422015a00ec2cb0489006e1028038803309dc18f40038032000c0e6890c8007000c48b80210061000e00c8003022e22ea001c0030572222a001c01b05ca0a5c013848f11ea103c0e0811f0005006e159890e8033006c4868019127610a448782b50956222a00dc0350033008c00c8037121e006c4458021003a0c0c0b8401b8032006a01bc01905662432001c0030311006601188bb11ea24540d289170076006401b8910807710441b58a270075008e056858d121a0ae4159888b0046243a010c17111da1034513890d05a623d4039802112050106057822680430084205805105f60bfc02a8911122a22ec0e38063088a06ec0d68175026e163c1dc85c50fa1006e15c890c8007243402088f50812000c0e082e500c2240c1278177090202dc488827100c611042e0801b0256048423185091529018648682e511ea070402084090006110c030807508c617ac2f885d50b8a02741388247019202da03ac509096605342c58121048e099a039c04703c61134206803108d2096c4df8a8c80b301c4122824109a6084403e80f6807b21e40568425127603b418c893f03a602fc0578192805300f4189400d8a2e026c006851d022212ec55b400d80b2026c25d85230a2e148425081f3000e16140f88a250a3a00344e480c1030e022c12786ab018a01cc49c809100ea00a2048c5230a2e148404d89c9094203040c381f100b212ec0f980070b0a1aac0398939144a1474006808b049e02440144059813612ec29185170a4212840f980070b0a07c4512851d001a272406081870116096c12780db0d5600cc038809100e600a406c87350e821cbc39c8743043e016204dc4a10bbd0246048825b03c50246250809f01ae07d2037c40f00de10da019c4b90976024428b85570065024607d82dd06c901ae28e8090806701ac01940999332254c0ff8978805f04a40174069815e0874018400180020aaa025c4e70096103c276849d156e01a2049c6bb019a1baa026c04d0e4201c41c78666809b01c402686bd071e1f12026c07101260264026822b046e1a1a04cc16502ba1aea026c099012601c437185b70bd2013404d848b08ba0c54357404d81261b8c2db85e901320e3c13c87af062a0134245409b84f21aca04cc071110d024e072807100ee0e3c3d140918a2e01a2044c0890a4d023e18688df0081000e0fc808f008207f4001408f83fe0e22007ca2b001d00fe515803e80cf28ac033408d945602c2022ca2b0089022e5158150810b28ac135407d945607ea03dca2b02d501d651580a0800328ac000406f94560432036ca2b017501ae515809080d328ac047402f94560212016c0e70b7a0a4441b87c2801328ac140802f001201a4121824501860824074400994560a0401684eb09e201140f1800500e2002407a4069850a03f41224033945604e2016ca2b039e076c141802d006501560ed80e503b9014622582ed08d5003e1cd82eb0592003a027c071033500662028018805b05240164009801202f2024c1a91461011e0578a3500e2038c02481d30062090412284d303f6011a024c0e303b5011e2068a7e8083010449182b9008d01060248a3905d224ac17a893305ee24d42c688c30082079c00c40418082223420881a106d6240200cc2df00c626840d5844105be070400c83bb0171012601a88fc8047008c2d14047911a01060208a2712450106020843b015e01740dc819103c501061598924807307dc001403785d228e200dc01b00f900be0e88318805b051c0a5806c805701c412240178a7a2ac2008c143029e0412005c4ef0875000e084894d002e259c00181a1114a067c0ad897a800700444c0800305722292001c0af008216042e28109129a00444c0800305a605841a880a50ba6242a001c011130204244a6800b1316101402085810ad2000c04d80af015a229446982b5038202a44c1802d0cb628fc4b740038212253400889810042002c4c580410b0215a42be860f0006234c0e0826f130a00ac0b888a480570ad45298982800704244a6801113020084005898b008216042e2802f0006008c01588a5121600dc4c28a5106ae26c44c440378022260415a808d130500be00889810016262c020857d0c1e1cac4b7806b130a0b5c496830506350046008858d11a5004651c800b131602a40178109129a1014020857f025615f430782e905ea26144c480630f9e00641dd82c08017069400b800b0072234a005c9810016026c01b400b808e2294084894d002225bc0dd8075008216042b482b5005a260c0b7800b011900de00b8967130200444b78109129a011c4528037128e05ca023c0410afa15bc00b8967015e05e44c1894704a1004602085810b8a11340be8109129a211420680b504f60b4c17682fb02c2262408e833d06ae261c48589d907f600440494041808e02bc4528109129a010446989a1131605e415b8982808f04244a6804111a626844c5840d002e011c124898105ee0c6c52b809903b9011e084894d0082234c4d0898b081a21140dd896f14fe147c28c806e8023004408c4041802e04244a680ad0b1a260420582490072262c0de896f00d229644858a1914ca25ea01cc0ad05fe0354236803904be046c18e402f8212))) (q (q (ReplayFast.packedGroup 4 0x6e00d8035007a007201ac51b002d006e003801707020c5407280050112149c0b4808301460c0c011801a804f039403880270d4e0e2c3d1402f8e6608b433d402d80e20252013c071004e0e0c03b4017802e03b2013c3870099005e07280f5005a009c07284d300aa00bc10884f104c600d400b8056806b06c4022402f8146039407b4027814603940388241041e03da009c28d0099001e05780270061001651c82f505d203b4072803d042610ec00280cb00da13ac00380ef0a020992003ca3901da002c04384bd000e28dc01e82f5010a023c0264005882228e421b843b09d6040c043803d01ca0bd417c82e9015e29dc0098005008a015a016c07101ca0912014c0d3019e034436d402794ca21e4072804700ae028c02c4025821e013200cc5e50099004e2148013026a085c00c401f88e60712008c0110875004e0a38012803714cc0464013822a004a00ac0a700cd0046020801100de145c0254011815e004447c81e28023009400a80af063e0c8425582a500ba016c16e8011003e08d410384f307e2103408880ff03720c4c15d82eb05860194024802d003619143b6876f0ed61b643b881570aa201e2012c0af00b600944e1803f01c1005605783210196017402d8a2700520054013836d05d603aa014c2b10bca043c16a836d0662) (ReplayFast.packedGroup 3 0x8407a400b8026009a004c027003a007c009801f003a01c400b80810066037400080e5000e0014004800b001a13a4291826100d603e400d82c8803f00740728071002e02040198155004e00a4059802f005a134c22e801f00d500a600e8017010200cc0138071005208b42fd82ad077a1962014c01d00e2005c0408033004e0ab432a82370da10076000804e80370c3c12a4001800203b2005c0dd00060026014809280030394015800b002e155c18a80e5000e001407a838109a6007400d8147028203cc000803d0196015c026800901bd006e07280f509a6005c2ab80710035007607280f509a6005c2ab80710422)) (q (ReplayFast.packedGroup 2 0x1a40388001033600340048005004a004c006800b0012001c00280af00e202b4007800302660d1c04b400f8012005c072800501ea00ac2ab84d3001e0062009c00d001600240038005015e01c40568225050e01fc02f400d80e228040038009002e01c406e80a3004604b40728005153e014c063825d0902) (ReplayFast.packedGroup 0 0x828100620054008400183c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14086 : (runProg 6 (evenMask 217) (s14086,get4 s14086 0) p14086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h84 h86 h88 h90 h94 h100 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s14086 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z6108,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1298,(R u113 Z2540 113),Z3842⟩,⟨⟨Z284,Z6721,Z284,Z284⟩,(R u94 (R u88 Z1643 88) 94),(R u127 Z2850 127),Z4960⟩,⟨⟨Z608,Z7067,Z608,Z608⟩,Z1969,(R u127 Z3153 127),(R (R (R Z5205 u84 84) u86 86) u120 120)⟩,⟨⟨Z864,Z7596,Z864,Z864⟩,(R u44 Z2252 44),Z3495,(R Z5604 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6200,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1396,Z2594,(R Z4094 u106 106)⟩,⟨⟨(R u88 Z382 88),Z6808,(R u88 Z382 88),(R u88 Z382 88)⟩,(R (R Z1762 u100 100) u106 106),(R u113 Z2947 113),Z5003⟩,⟨⟨Z671,Z7135,Z671,Z671⟩,(R (R (R u104 (R Z2082 u100 100) 104) u112 112) u120 120),(R u94 Z3221 94),(R (R (R Z5294 u84 84) u106 106) u112 112)⟩,⟨⟨Z973,Z7746,Z973,Z973⟩,Z2340,Z3574,(R Z5733 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6428,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1441 u84 84) u90 90),(R u49 Z2706 49),(R (R Z4780 u84 84) u112 112)⟩,⟨⟨(R u65 Z446 65),Z6899,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1896,(R (R Z3016 u90 90) u106 106),(R Z5041 u106 106)⟩,⟨⟨(R u79 Z743 79),Z7193,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2143,(R u127 Z3257 127),(R (R Z5398 u86 86) u106 106)⟩,⟨Z1095,Z2361,Z3635,(R (R Z5844 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6588,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u94 (R (R Z1547 u86 86) u90 90) 94),Z2774,(R Z4926 u84 84)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6997,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1941,Z3071,(R Z5141 u106 106)⟩,⟨⟨(R u15 Z766 15),Z7264,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u44 Z2198 44),Z3324,(R (R Z5538 u90 90) u112 112)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R u127 (R u79 Z2443 79) 127),Z3761,Z5980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6132,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1308,(R u49 Z2550 49),Z3858⟩,⟨⟨(R Z296 u86 86),Z6735,(R Z296 u86 86),(R Z296 u86 86)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2881 u24 24) u52 52),(R Z4973 u90 90)⟩,⟨⟨(R Z616 u108 108),Z7098,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z2002 u40 40),Z3177,(R Z5236 u84 84)⟩,⟨⟨Z889,Z7629,Z889,Z889⟩,(R u44 (R u36 Z2256 36) 44),Z3508,(R Z5637 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6228,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1402,(R u116 (R u113 Z2623 113) 116),(R Z4652 u106 106)⟩,⟨⟨(R u104 Z392 104),Z6820,(R u104 Z392 104),(R u104 Z392 104)⟩,(R Z1812 u100 100),(R u113 Z2956 113),(R Z5009 u120 120)⟩,⟨⟨(R u94 Z709 94),Z7150,(R u94 Z709 94),(R u94 Z709 94)⟩,Z2108,(R u63 Z3234 63),(R (R Z5309 u84 84) u112 112)⟩,⟨⟨Z1023,Z7764,Z1023,Z1023⟩,Z2344,Z3591,(R Z5743 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6456,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1468 u30 30),(R u113 Z2731 113),(R (R Z4822 u90 90) u112 112)⟩,⟨⟨(R u65 Z452 65),Z6907,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1918,(R u63 Z3025 63),Z5046⟩,⟨⟨(R u79 Z748 79),Z7218,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u44 Z2147 44),(R u63 Z3265 63),(R Z5403 u86 86)⟩,⟨(R Z1151 u24 24),Z2367,Z3661,(R (R Z5849 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6616,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R Z2801 u86 86) u120 120),(R Z4931 u84 84)⟩,⟨⟨(R u79 Z544 79),Z7012,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u104 Z1951 104),Z3101,(R Z5173 u106 106)⟩,⟨⟨(R u79 Z786 79),Z7333,(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2237 u108 108),Z3378,(R (R Z5566 u90 90) u106 106)⟩,⟨Z1259,(R u49 Z2509 49),Z3771,Z6016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6156,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1375,(R u116 (R u113 Z2570 113) 116),Z3873⟩,⟨⟨(R u15 Z320 15),Z6751,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u113 (R u65 Z1701 65) 113),(R (R (R Z2885 u24 24) u40 40) u52 52),Z4980⟩,⟨⟨(R u15 Z634 15),Z7110,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u104 Z2009 104),(R Z3201 u30 30),(R Z5262 u84 84)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z7650,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u44 (R u36 Z2262 36) 44),Z3528,(R Z5683 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6320,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1408,(R u113 Z2634 113),(R Z4716 u112 112)⟩,⟨⟨Z406,Z6840,Z406,Z406⟩,Z1817,Z2978,(R Z5025 u112 112)⟩,⟨⟨(R u94 Z716 94),Z7168,(R u94 Z716 94),(R u94 Z716 94)⟩,(R Z2134 u106 106),(R u63 Z3247 63),(R (R Z5334 u86 86) u90 90)⟩,⟨⟨Z1063,Z7817,Z1063,Z1063⟩,Z2349,Z3614,(R Z5822 u106 106)⟩⟩,⟨⟨⟨Z141,Z6488,Z141,Z141⟩,(R u94 Z1479 94),(R u113 Z2739 113),(R (R Z4885 u106 106) u112 112)⟩,⟨⟨Z475,Z6937,Z475,Z475⟩,Z1923,(R u127 Z3050 127),(R (R Z5059 u84 84) u90 90)⟩,⟨⟨(R u79 Z753 79),Z7229,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u44 Z2151 44),(R u63 Z3272 63),(R (R Z5413 u86 86) u112 112)⟩,⟨(R u88 Z1158 88),Z2383,Z3686,Z5856⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6668,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u63 (R u15 Z1573 15) 63),(R (R Z2805 u86 86) u120 120),(R (R Z4938 u86 86) u90 90)⟩,⟨⟨(R u79 Z555 79),Z7036,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1957,(R u116 Z3115 116),(R Z5177 u106 106)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7432,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u44 (R u36 Z2244 36) 44),Z3397,(R (R Z5571 u90 90) u106 106)⟩,⟨(R Z1283 u90 90),(R u113 Z2525 113),Z3816,Z6052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6176,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1392,(R u113 Z2574 113),Z3878⟩,⟨⟨(R u79 Z346 79),Z6762,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1737,(R u49 Z2932 49),(R Z4988 u120 120)⟩,⟨⟨(R u79 Z648 79),Z7117,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R u94 Z3212 94),(R Z5284 u84 84)⟩,⟨⟨(R Z965 u84 84),Z7684,(R Z965 u84 84),(R Z965 u84 84)⟩,Z2319,Z3540,(R Z5692 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6404,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1426,(R u116 (R (R Z2697 u84 84) u100 100) 116),(R Z4744 u106 106)⟩,⟨⟨(R u65 Z434 65),Z6861,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u44 (R u36 Z1833 36) 44),Z2992,(R Z5037 u106 106)⟩,⟨⟨(R u15 Z731 15),Z7178,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u44 Z2139 44),(R u127 Z3252 127),(R (R Z5366 u86 86) u106 106)⟩,⟨(R Z1074 u86 86),Z2355,Z3618,(R (R Z5839 u106 106) u112 112)⟩⟩,⟨⟨⟨Z172,Z6556,Z172,Z172⟩,(R u94 Z1529 94),Z2753,(R Z4914 u106 106)⟩,⟨⟨Z486,Z6978,Z486,Z486⟩,Z1931,(R u127 Z3061 127),(R (R Z5108 u90 90) u106 106)⟩,⟨⟨(R u15 Z761 15),Z7248,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2155,(R u127 Z3294 127),(R (R Z5517 u90 90) u112 112)⟩,⟨(R u88 Z1216 88),Z2401,Z3745,(R Z5865 u112 112)⟩⟩,⟨⟨⟨Z267,Z6714,Z267,Z267⟩,(R u127 (R u79 Z1599 79) 127),(R u63 Z2826 63),(R Z4946 u86 86)⟩,⟨⟨(R u44 Z585 44),Z7044,(R u44 Z585 44),(R u44 Z585 44)⟩,(R u104 Z1963 104),(R u63 Z3128 63),(R (R (R Z5194 u84 84) u86 86) u90 90)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7574,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u44 Z2248 44),Z3452,(R (R Z5577 u90 90) u112 112)⟩,⟨Z1291,(R u113 Z2530 113),Z3829,Z6080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6112,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1302,(R u49 Z2547 49),Z3847⟩,⟨⟨Z288,Z6723,Z288,Z288⟩,(R u94 (R u88 Z1646 88) 94),(R u127 Z2852 127),(R Z4968 u90 90)⟩,⟨⟨(R Z613 u108 108),Z7070,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1975,(R u127 Z3154 127),(R (R Z5206 u84 84) u86 86)⟩,⟨⟨Z875,Z7604,Z875,Z875⟩,(R u44 (R u36 Z2253 36) 44),Z3496,Z5606⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6204,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1397,(R u49 Z2610 49),(R Z4096 u106 106)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z6809,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,(R Z1763 u106 106),(R u113 Z2952 113),(R Z5005 u106 106)⟩,⟨⟨(R Z695 u30 30),Z7136,(R Z695 u30 30),(R Z695 u30 30)⟩,Z2083,(R u94 Z3222 94),(R (R Z5299 u84 84) u112 112)⟩,⟨⟨Z978,Z7747,Z978,Z978⟩,Z2341,Z3575,(R (R Z5734 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6436,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1442 u84 84) u90 90),(R u49 Z2707 49),(R (R Z4795 u86 86) u112 112)⟩,⟨⟨(R u65 Z447 65),Z6900,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1899,(R (R Z3017 u90 90) u106 106),Z5042⟩,⟨⟨(R u79 Z744 79),Z7201,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2144,(R u127 Z3258 127),(R (R (R Z5399 u86 86) u106 106) u112 112)⟩,⟨(R (R Z1098 u24 24) u30 30),Z2362,Z3637,(R Z5846 u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6596,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u94 (R (R Z1548 u86 86) u90 90) 94),Z2778,(R Z4928 u84 84)⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z6999,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,Z1942,(R u44 Z3087 44),(R Z5144 u112 112)⟩,⟨⟨(R u15 Z767 15),Z7288,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2229,Z3326,(R (R Z5559 u90 90) u106 106)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R u127 (R u79 Z2446 79) 127),Z3762,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6136,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1363,(R u49 Z2551 49),Z3861⟩,⟨⟨(R Z297 u86 86),Z6736,(R Z297 u86 86),(R Z297 u86 86)⟩,(R u49 (R u1 Z1678 1) 49),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R Z4975 u90 90) u112 112)⟩,⟨⟨(R Z617 u108 108),Z7106,(R Z617 u108 108),(R Z617 u108 108)⟩,Z2003,Z3194,(R Z5241 u84 84)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z7632,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,(R u44 (R u36 Z2257 36) 44),Z3517,(R Z5643 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6232,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1405,(R u116 (R u113 Z2624 113) 116),(R (R Z4660 u106 106) u112 112)⟩,⟨⟨(R u88 Z393 88),Z6825,(R u88 Z393 88),(R u88 Z393 88)⟩,(R Z1813 u100 100),(R u113 Z2958 113),Z5010⟩,⟨⟨(R u94 Z711 94),Z7151,(R u94 Z711 94),(R u94 Z711 94)⟩,(R Z2130 u106 106),(R u63 Z3237 63),(R (R Z5311 u84 84) u120 120)⟩,⟨⟨Z1025,Z7765,Z1025,Z1025⟩,Z2345,Z3594,(R (R Z5798 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6460,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1470 u30 30),(R u113 Z2732 113),(R Z4842 u106 106)⟩,⟨⟨Z459,Z6908,Z459,Z459⟩,Z1919,(R u63 Z3037 63),(R (R Z5051 u112 112) u120 120)⟩,⟨⟨(R u79 Z749 79),Z7223,(R u79 Z749 79),(R u79 Z749 79)⟩,(R u44 Z2148 44),(R u63 Z3266 63),(R (R Z5404 u86 86) u112 112)⟩,⟨(R Z1153 u24 24),Z2373,Z3668,(R (R Z5851 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6624,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u63 (R u15 Z1563 15) 63),(R (R Z2802 u86 86) u120 120),(R (R Z4933 u84 84) u112 112)⟩,⟨⟨(R u79 Z545 79),Z7014,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u104 Z1952 104),(R u116 Z3106 116),(R (R Z5174 u106 106) u112 112)⟩,⟨⟨(R u79 Z787 79),Z7341,(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2238 u108 108),Z3380,(R (R Z5567 u90 90) u106 106)⟩,⟨Z1260,(R u49 Z2510 49),Z3810,Z6028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6164,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1381,(R u116 (R u113 Z2571 113) 116),Z3874⟩,⟨⟨(R u79 Z328 79),Z6752,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u113 (R u65 Z1704 65) 113),Z2912,(R Z4984 u106 106)⟩,⟨⟨(R u79 Z645 79),Z7112,(R u79 Z645 79),(R u79 Z645 79)⟩,Z2029,(R Z3203 u30 30),(R Z5263 u84 84)⟩,⟨⟨Z917,Z7651,Z917,Z917⟩,Z2300,Z3534,(R Z5688 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6328,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1409,(R u113 Z2636 113),(R Z4735 u86 86)⟩,⟨⟨(R u1 Z414 1),Z6846,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u44 (R u36 Z1820 36) 44),Z2984,(R Z5029 u106 106)⟩,⟨⟨(R u94 Z717 94),Z7169,(R u94 Z717 94),(R u94 Z717 94)⟩,Z2135,(R u127 Z3248 127),(R (R (R Z5336 u86 86) u90 90) u112 112)⟩,⟨⟨(R Z1070 u86 86),Z7839,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2351,Z3615,(R Z5828 u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z6492,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u94 Z1481 94),(R u113 Z2743 113),(R Z4888 u106 106)⟩,⟨⟨Z478,Z6970,Z478,Z478⟩,Z1924,(R u127 Z3051 127),(R (R Z5074 u86 86) u90 90)⟩,⟨⟨(R u79 Z757 79),Z7234,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u44 Z2152 44),(R u63 Z3273 63),(R (R Z5414 u86 86) u112 112)⟩,⟨(R u88 Z1159 88),(R (R Z2395 u106 106) u112 112),Z3697,(R Z5858 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6672,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u127 (R u79 Z1589 79) 127),Z2806,(R Z4939 u86 86)⟩,⟨⟨(R u79 Z557 79),Z7038,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1960,(R Z3120 u108 108),(R Z5183 u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7433,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u44 Z2245 44),Z3399,(R (R Z5573 u90 90) u112 112)⟩,⟨(R Z1285 u90 90),(R u113 Z2526 113),Z3823,Z6056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6184,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1393,(R u113 Z2575 113),Z3880⟩,⟨⟨Z353,Z6763,Z353,Z353⟩,(R (R Z1759 u100 100) u106 106),(R u113 Z2940 113),Z4989⟩,⟨⟨(R u79 Z657 79),Z7129,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R u104 (R Z2079 u100 100) 104) u120 120),(R u94 Z3213 94),(R Z5287 u84 84)⟩,⟨⟨(R Z966 u84 84),Z7687,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2326,Z3553,(R Z5698 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6412,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1427,(R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120),Z4745⟩,⟨⟨(R u65 Z437 65),Z6889,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1871,Z3002,(R (R Z5038 u106 106) u112 112)⟩,⟨⟨(R u15 Z732 15),Z7186,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u44 Z2140 44),(R u127 Z3253 127),(R (R Z5369 u86 86) u112 112)⟩,⟨Z1082,Z2358,Z3619,(R Z5841 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6568,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u94 Z1530 94),Z2768,(R Z4917 u112 112)⟩,⟨⟨Z496,Z6980,Z496,Z496⟩,Z1932,(R u127 Z3062 127),(R (R Z5111 u90 90) u112 112)⟩,⟨⟨(R u15 Z762 15),Z7255,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2156,(R u127 Z3297 127),(R Z5533 u90 90)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R u63 (R u15 Z2411 15) 63),Z3746,(R Z5871 u112 112)⟩⟩,⟨⟨⟨Z270,Z6715,Z270,Z270⟩,(R (R Z1627 u24 24) u30 30),(R u127 Z2846 127),(R (R Z4948 u86 86) u112 112)⟩,⟨⟨Z594,Z7051,Z594,Z594⟩,(R u104 Z1964 104),(R u63 Z3140 63),(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7577,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u44 Z2249 44),Z3465,(R Z5580 u90 90)⟩,⟨Z1292,(R u113 Z2531 113),Z3830,Z6088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6120,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1303,(R u49 Z2548 49),Z3848⟩,⟨⟨Z291,Z6729,Z291,Z291⟩,(R u88 Z1649 88),(R Z2855 u120 120),(R Z4970 u90 90)⟩,⟨⟨(R Z614 u108 108),Z7095,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1977,(R u127 Z3162 127),(R (R Z5207 u84 84) u86 86)⟩,⟨⟨Z887,Z7611,Z887,Z887⟩,(R u44 Z2254 44),Z3498,(R Z5633 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6212,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1398,(R u116 (R u113 Z2621 113) 116),(R Z4108 u112 112)⟩,⟨⟨Z390,Z6817,Z390,Z390⟩,(R u36 Z1770 36),(R u113 Z2953 113),Z5006⟩,⟨⟨(R u94 Z703 94),Z7144,(R u94 Z703 94),(R u94 Z703 94)⟩,Z2084,(R u94 Z3223 94),(R (R Z5303 u84 84) u112 112)⟩,⟨⟨Z984,Z7755,Z984,Z984⟩,Z2342,Z3577,(R (R Z5735 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6446,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1446 u84 84) u90 90),(R u49 Z2719 49),(R (R Z4819 u90 90) u106 106)⟩,⟨⟨(R u65 Z449 65),Z6901,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1905,Z3018,(R Z5043 u112 112)⟩,⟨⟨(R u79 Z746 79),Z7215,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2145,(R u127 Z3259 127),(R (R Z5401 u86 86) u106 106)⟩,⟨(R (R Z1102 u24 24) u30 30),Z2363,Z3639,(R (R (R Z5847 u106 106) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6600,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u94 (R Z1550 u86 86) 94),Z2787,(R Z4929 u84 84)⟩,⟨⟨(R u79 Z539 79),Z7000,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1943,(R Z3093 u52 52),(R Z5165 u106 106)⟩,⟨⟨(R u15 Z768 15),Z7289,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2230,Z3372,(R Z5561 u90 90)⟩,⟨Z1235,(R u127 (R u79 Z2447 79) 127),Z3763,Z5992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6140,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1364,(R u116 (R u113 Z2568 113) 116),Z3866⟩,⟨⟨(R Z299 u86 86),Z6747,(R Z299 u86 86),(R Z299 u86 86)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2883 u24 24) u40 40),(R (R Z4976 u90 90) u120 120)⟩,⟨⟨(R u15 Z621 15),Z7108,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u104 Z2004 104),(R Z3199 u30 30),(R (R Z5243 u84 84) u112 112)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z7646,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,(R u44 (R u36 Z2259 36) 44),Z3519,(R Z5656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6280,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1406,(R u113 Z2632 113),(R Z4668 u106 106)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z6827,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,(R Z1814 u100 100),Z2965,Z5011⟩,⟨⟨(R u94 Z714 94),Z7159,(R u94 Z714 94),(R u94 Z714 94)⟩,(R Z2131 u106 106),(R u63 Z3238 63),(R (R Z5329 u86 86) u90 90)⟩,⟨⟨Z1046,Z7768,Z1046,Z1046⟩,Z2347,Z3595,(R Z5818 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6472,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1471 u30 30),(R u113 Z2733 113),(R Z4852 u106 106)⟩,⟨⟨Z471,Z6934,Z471,Z471⟩,Z1920,(R u127 Z3045 127),(R Z5052 u112 112)⟩,⟨⟨(R u79 Z750 79),Z7226,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u44 Z2149 44),(R u63 Z3267 63),(R (R Z5408 u86 86) u112 112)⟩,⟨(R Z1154 u24 24),Z2374,Z3680,(R Z5853 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6628,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u63 (R u15 Z1569 15) 63),(R (R Z2803 u86 86) u120 120),(R (R Z4934 u84 84) u120 120)⟩,⟨⟨(R u79 Z550 79),Z7015,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u104 Z1953 104),(R u116 Z3108 116),(R (R Z5175 u106 106) u120 120)⟩,⟨⟨(R u79 Z789 79),Z7353,(R u79 Z789 79),(R u79 Z789 79)⟩,(R Z2240 u108 108),Z3392,(R (R (R Z5568 u90 90) u106 106) u112 112)⟩,⟨Z1274,(R u49 Z2514 49),Z3813,Z6036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6168,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1389,(R u113 Z2572 113),Z3875⟩,⟨⟨(R u79 Z331 79),Z6754,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2920 49),Z4985⟩,⟨⟨(R u79 Z646 79),Z7114,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u104 Z2060 104),Z3208,(R (R Z5264 u84 84) u112 112)⟩,⟨⟨Z922,Z7677,Z922,Z922⟩,Z2303,Z3536,(R (R Z5689 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6336,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1410,(R (R u116 (R Z2695 u84 84) 116) u120 120),(R Z4737 u90 90)⟩,⟨⟨(R u1 Z415 1),Z6847,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u36 Z1822 36),Z2989,Z5030⟩,⟨⟨Z719,Z7172,Z719,Z719⟩,(R u44 Z2137 44),(R u127 Z3250 127),(R (R Z5345 u86 86) u106 106)⟩,⟨(R Z1071 u86 86),Z2352,Z3616,(R Z5834 u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z6536,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u94 Z1482 94),(R u113 Z2744 113),(R Z4907 u90 90)⟩,⟨⟨Z483,Z6972,Z483,Z483⟩,Z1929,(R u127 Z3056 127),(R (R Z5081 u86 86) u106 106)⟩,⟨⟨(R u15 Z759 15),Z7236,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2153,(R u63 Z3274 63),(R Z5489 u106 106)⟩,⟨(R u88 Z1162 88),(R (R Z2396 u106 106) u112 112),Z3703,(R Z5859 u112 112)⟩⟩,⟨⟨⟨Z247,Z6696,Z247,Z247⟩,(R u127 (R u79 Z1595 79) 127),(R u63 Z2814 63),(R Z4941 u86 86)⟩,⟨⟨(R u44 Z580 44),Z7041,(R u44 Z580 44),(R u44 Z580 44)⟩,(R u104 Z1961 104),Z3124,Z5186⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7451,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u44 Z2246 44),Z3412,(R (R Z5574 u90 90) u120 120)⟩,⟨(R Z1286 u90 90),(R u113 Z2527 113),Z3826,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6188,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1394,(R u113 Z2576 113),Z3881⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6777,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R (R Z1760 u100 100) u106 106),(R u113 Z2943 113),Z4990⟩,⟨⟨(R u79 Z659 79),Z7131,(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R (R u104 Z2080 104) u112 112) u120 120),(R u94 Z3216 94),(R (R Z5292 u84 84) u106 106)⟩,⟨⟨(R Z967 u84 84),Z7740,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2327,Z3560,(R Z5725 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6416,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1430,(R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120),(R (R Z4768 u84 84) u86 86)⟩,⟨⟨(R u65 Z440 65),Z6891,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1885,(R (R Z3014 u90 90) u106 106),(R (R Z5039 u106 106) u120 120)⟩,⟨⟨(R u15 Z741 15),Z7190,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2141,(R u127 Z3254 127),(R (R Z5393 u86 86) u112 112)⟩,⟨Z1083,Z2359,Z3620,(R Z5842 u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z6572,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u94 Z1536 94),Z2769,(R (R Z4921 u84 84) u86 86)⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z6981,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,Z1933,(R u127 Z3063 127),(R Z5120 u106 106)⟩,⟨⟨(R u15 Z764 15),Z7256,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u44 Z2191 44),Z3317,(R (R Z5535 u90 90) u106 106)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R u63 (R u15 Z2417 15) 63),Z3756,Z5960⟩⟩,⟨⟨⟨Z272,Z6716,Z272,Z272⟩,(R Z1629 u30 30),(R u127 Z2847 127),(R Z4951 u86 86)⟩,⟨⟨Z603,Z7052,Z603,Z603⟩,(R u104 Z1965 104),(R u127 Z3151 127),(R (R Z5197 u84 84) u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7588,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u44 (R u36 Z2250 36) 44),Z3488,(R (R (R Z5581 u90 90) u112 112) u120 120)⟩,⟨Z1296,(R u113 Z2533 113),Z3831,Z6096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6124,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1304,(R u49 Z2549 49),Z3854⟩,⟨⟨(R Z294 u86 86),Z6731,(R Z294 u86 86),(R Z294 u86 86)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2880 u40 40) u52 52),(R (R Z4972 u90 90) u106 106)⟩,⟨⟨(R Z615 u108 108),Z7097,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1990,(R u127 Z3166 127),(R (R (R Z5231 u84 84) u90 90) u112 112)⟩,⟨⟨Z888,Z7622,Z888,Z888⟩,(R u44 Z2255 44),Z3500,(R (R Z5634 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6220,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1400,(R u116 (R u113 Z2622 113) 116),Z4116⟩,⟨⟨(R u88 Z391 88),Z6819,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1782,(R u113 Z2955 113),(R Z5008 u112 112)⟩,⟨⟨(R u94 Z705 94),Z7148,(R u94 Z705 94),(R u94 Z705 94)⟩,Z2107,Z3224,(R Z5306 u84 84)⟩,⟨⟨(R (R Z992 u24 24) u52 52),Z7758,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,Z2343,Z3589,(R Z5737 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6448,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1447,(R u113 Z2727 113),(R Z4821 u90 90)⟩,⟨⟨(R u65 Z450 65),Z6905,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1906,(R u63 Z3024 63),Z5045⟩,⟨⟨(R u79 Z747 79),Z7217,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2146,(R u127 Z3263 127),(R (R Z5402 u86 86) u106 106)⟩,⟨Z1129,Z2364,Z3641,(R (R Z5848 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6608,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u94 (R (R Z1551 u86 86) u90 90) 94),Z2796,(R (R Z4930 u84 84) u106 106)⟩,⟨⟨(R u79 Z543 79),Z7007,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1944,(R u116 Z3099 116),(R Z5172 u106 106)⟩,⟨⟨(R u79 Z785 79),Z7331,(R u79 Z785 79),(R u79 Z785 79)⟩,(R Z2236 u108 108),Z3375,(R (R Z5562 u90 90) u112 112)⟩,⟨Z1236,(R Z2478 u40 40),Z3765,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6148,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1370,(R u116 (R u113 Z2569 113) 116),Z3868⟩,⟨⟨(R u15 Z309 15),Z6749,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u113 (R u65 Z1695 65) 113),(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z4978 u90 90)⟩,⟨⟨(R u15 Z622 15),Z7109,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u104 Z2006 104),(R Z3200 u30 30),(R (R Z5261 u84 84) u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7648,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u44 (R u36 Z2260 36) 44),Z3524,(R Z5680 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6304,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1407,(R u113 Z2633 113),(R Z4680 u112 112)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z6828,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,(R Z1815 u100 100),Z2977,(R Z5022 u106 106)⟩,⟨⟨Z715,Z7162,Z715,Z715⟩,(R Z2133 u106 106),(R u63 Z3241 63),(R (R (R Z5333 u86 86) u90 90) u106 106)⟩,⟨⟨Z1048,Z7813,Z1048,Z1048⟩,Z2348,Z3613,(R (R Z5819 u106 106) u112 112)⟩⟩,⟨⟨⟨Z139,Z6480,Z139,Z139⟩,(R u94 Z1478 94),(R u113 Z2738 113),(R Z4884 u106 106)⟩,⟨⟨Z472,Z6936,Z472,Z472⟩,Z1922,(R u127 Z3049 127),(R Z5053 u112 112)⟩,⟨⟨(R u79 Z751 79),Z7228,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u44 Z2150 44),(R u63 Z3268 63),(R (R (R Z5412 u86 86) u112 112) u120 120)⟩,⟨(R u88 Z1156 88),Z2382,Z3684,Z5855⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6660,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u63 (R u15 Z1572 15) 63),(R Z2804 u86 86),(R Z4936 u84 84)⟩,⟨⟨(R u79 Z551 79),Z7032,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u104 Z1954 104),(R u116 Z3112 116),(R Z5176 u106 106)⟩,⟨⟨(R u79 Z790 79),Z7422,(R u79 Z790 79),(R u79 Z790 79)⟩,(R u44 Z2243 44),Z3395,(R (R (R Z5569 u90 90) u106 106) u120 120)⟩,⟨(R Z1282 u90 90),(R u49 Z2524 49),Z3814,Z6044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6172,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1390,(R u113 Z2573 113),Z3877⟩,⟨⟨(R u79 Z334 79),Z6755,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1712,(R u49 Z2921 49),(R Z4987 u112 112)⟩,⟨⟨(R u79 Z647 79),Z7116,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R (R u104 (R Z2077 u100 100) 104) u112 112) u120 120),(R u94 Z3210 94),(R (R Z5282 u84 84) u120 120)⟩,⟨⟨Z940,Z7683,Z940,Z940⟩,Z2304,Z3538,(R (R Z5690 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6344,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1411,(R (R u116 (R (R Z2696 u84 84) u100 100) 116) u120 120),Z4740⟩,⟨⟨(R u1 Z426 1),Z6855,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u44 (R u36 Z1827 36) 44),Z2990,(R Z5036 u106 106)⟩,⟨⟨(R u15 Z728 15),Z7173,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u44 Z2138 44),(R u127 Z3251 127),(R (R Z5356 u86 86) u106 106)⟩,⟨(R Z1072 u86 86),Z2354,Z3617,(R Z5838 u106 106)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z6548,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1499,(R u113 Z2745 113),Z4910⟩,⟨⟨Z484,Z6973,Z484,Z484⟩,Z1930,(R u127 Z3057 127),(R (R Z5084 u86 86) u112 112)⟩,⟨⟨(R u15 Z760 15),Z7237,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2154,(R u127 Z3291 127),(R Z5515 u90 90)⟩,⟨Z1181,(R (R Z2397 u106 106) u112 112),Z3735,(R Z5864 u112 112)⟩⟩,⟨⟨⟨Z261,Z6700,Z261,Z261⟩,(R u127 (R u79 Z1598 79) 127),(R u63 Z2815 63),(R (R Z4945 u86 86) u106 106)⟩,⟨⟨(R u44 Z581 44),Z7043,(R u44 Z581 44),(R u44 Z581 44)⟩,(R u104 Z1962 104),(R u63 Z3127 63),(R Z5189 u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7459,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u44 (R u36 Z2247 36) 44),Z3420,(R Z5576 u90 90)⟩,⟨Z1290,(R u113 Z2529 113),Z3827,Z6072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6196,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1395,(R u113 Z2577 113),Z3884⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z6791,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R Z1761 u100 100),(R u113 Z2946 113),(R Z4995 u106 106)⟩,⟨⟨(R u79 Z660 79),Z7133,(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R (R u104 (R Z2081 u100 100) 104) u112 112) u120 120),(R u94 Z3218 94),(R (R Z5293 u84 84) u106 106)⟩,⟨⟨Z972,Z7744,Z972,Z972⟩,Z2328,Z3572,(R Z5732 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6420,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1439,Z2700,(R Z4779 u84 84)⟩,⟨⟨(R u65 Z441 65),Z6893,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1894,(R (R Z3015 u90 90) u106 106),(R Z5040 u106 106)⟩,⟨⟨(R u79 Z742 79),Z7192,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2142,(R u127 Z3255 127),(R (R Z5397 u86 86) u106 106)⟩,⟨Z1086,Z2360,Z3632,(R (R Z5843 u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z6580,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,(R u94 Z1542 94),Z2773,(R (R Z4923 u84 84) u90 90)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z6993,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,Z1934,Z3068,(R Z5131 u106 106)⟩,⟨⟨(R u15 Z765 15),Z7263,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u44 Z2192 44),Z3321,(R Z5537 u90 90)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R u63 (R u15 Z2421 15) 63),Z3759,Z5964⟩⟩,⟨⟨⟨Z275,Z6719,Z275,Z275⟩,(R (R Z1630 u24 24) u30 30),(R u127 Z2849 127),(R Z4959 u106 106)⟩,⟨⟨Z605,Z7056,Z605,Z605⟩,(R u104 Z1966 104),(R u127 Z3152 127),(R (R (R Z5204 u84 84) u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7589,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u44 (R u36 Z2251 36) 44),Z3491,(R (R Z5583 u90 90) u112 112)⟩,⟨Z1297,(R u113 Z2534 113),Z3832,Z6104⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14086 ok14086)
