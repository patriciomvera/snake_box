import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s22906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117015865977405536) (lf 57349) (lf 57349)) (node (lf 133602945163411) (lf 138552827412566) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553499295962) (lf 118753631862864) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050865) (lf 909834882237677636) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013723795) (lf 981897974504865808) (lf 12013723795) (lf 12013723795)) (node (lf 138551351550138) (lf 1135043453861691476) (lf 138551351550138) (lf 138551351550138)) (node (lf 16577781927) (lf 7231970428395444469768) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 119859250946194) (lf 12885426204) (lf 119859250946194) (lf 119859250946194)) (node (lf 15772377291) (lf 1004396186398179364) (lf 15772377291) (lf 15772377291)) (node (lf 7852679251) (lf 945837291111841812) (lf 7852679251) (lf 7852679251)) (lf 3252619)) (node (node (lf 88859811084653856798556166) (lf 136347495596072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726248130400632900) (lf 882810542673657912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980599019) (lf 972868784883367974) (lf 16980599019) (lf 16980599019)) (lf 11678277678))) (node (node (node (lf 2483200005) (lf 229392) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925142) (lf 864793388674187322) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564942040) (lf 1099000918718709842) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211529) (lf 9003002007648207601732) (lf 3211529) (lf 3211529))) (node (node (lf 3691192343) (lf 1117024657037197328) (lf 3691192343) (lf 3691192343)) (node (lf 1153027620231151800) (lf 1004392885984198664) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726059) (lf 6789140490831622602772) (lf 15906726059) (lf 15906726059)) (lf 3293515)) (node (node (lf 1319055) (lf 1116998268757737500) (lf 1319055) (lf 1319055)) (node (lf 1071978770998051014) (lf 1004418176631062564) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867093) (lf 7969741127546529169444) (lf 68727597867093) (lf 68727597867093)) (lf 3408255)) (node (node (lf 31338833158153) (lf 136351119769646) (lf 31338833158153) (lf 31338833158153)) (node (lf 1777753) (lf 1062954528037240892) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 1062942977796210730) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 14631329882))) (node (node (node (lf 7305658333200028598407) (lf 136347495235600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106115288719513) (lf 8265105220901695832128) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 6936642379230459625480) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 9002983996548232970314) (lf 3359007) (lf 3359007))) (node (node (lf 48932092846101) (lf 105563317338136) (lf 48932092846101) (lf 48932092846101)) (node (lf 11953940565910645915652) (lf 1098953083654496264) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177963) (lf 9002776801278559600660) (lf 16175177963) (lf 16175177963)) (lf 3178841)) (node (node (lf 4362346525) (lf 11677319208) (lf 4362346525) (lf 4362346525)) (node (lf 102158438002440724053245970) (lf 882810541465698342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 7969840206738331500580) (lf 16712130803) (lf 16712130803)) (lf 107212584484888)) (node (node (lf 1548453) (lf 131953610063926) (lf 1548453) (lf 1548453)) (node (lf 16711950553) (lf 990899682979577924) (lf 16711950553) (lf 16711950553)) (node (lf 1056887) (lf 8707746009480191049784) (lf 1056887) (lf 1056887)) (lf 1080971125435793466))) (node (node (node (lf 11745222791) (lf 15033171984) (lf 11745222791) (lf 11745222791)) (node (lf 138001260109995) (lf 9298122896727891165262) (lf 138001260109995) (lf 138001260109995)) (node (lf 1941733) (lf 7969741112153366380552) (lf 1941733) (lf 1941733)) (node (lf 3211569) (lf 9003074076237361938520) (lf 3211569) (lf 3211569))) (node (node (lf 119309428072601) (lf 9150512885654113337368) (lf 119309428072601) (lf 119309428072601)) (node (lf 1630405) (lf 1004413777510744084) (lf 1630405) (lf 1630405)) (node (lf 16175194319) (lf 7453331363877431509012) (lf 16175194319) (lf 16175194319)) (lf 3490145)) (node (node (lf 1351843) (lf 1080963973643681832) (lf 1351843) (lf 1351843)) (node (lf 51132995625029) (lf 1098983323848310826) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130805) (lf 8707836070477622345764) (lf 16712130805) (lf 16712130805)) (lf 107214866432028)) (node (node (lf 3154452497) (lf 117661569302606) (lf 3154452497) (lf 3154452497)) (node (lf 1810525) (lf 990900776048754758) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 9002893916859104002108) (lf 2023615) (lf 2023615)) (lf 131954482479188)))) (node (node (node (node (lf 90119) (lf 1135039060579942512) (lf 90119) (lf 90119)) (node (lf 1089971177395601554) (lf 138553095848026) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778319) (lf 129749620613200) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 945863679390908484) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161436819) (lf 123151745450000) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 8855446079352376918102) (lf 516151) (lf 516151)) (node (lf 2040039) (lf 7969840191345168711688) (lf 2040039) (lf 2040039)) (lf 3260741)) (node (node (lf 10478164982626875818004) (lf 14630469660) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663173) (lf 1004403882979688484) (lf 1663173) (lf 1663173)) (node (lf 7718199347) (lf 7969939277134040809492) (lf 7718199347) (lf 7718199347)) (lf 3506553)) (node (node (lf 1035927981531652258) (lf 1117010363385823272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 103367511432038939215151174) (lf 101161445752888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315707) (lf 8707836071577133973542) (lf 16846315707) (lf 16846315707)) (lf 107214061338670))) (node (node (node (lf 2617319431) (lf 5637373968) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558569) (lf 9298167921729048674362) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564909216) (lf 1062968272133914712) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457297) (lf 990900775847329862) (lf 3457297) (lf 3457297))) (node (node (lf 10268893319) (lf 10200875032) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 860290892048072712) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 8117306064141126238228) (lf 16846250155) (lf 16846250155)) (lf 3293521)) (node (node (lf 1269903) (lf 1080977167783411740) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 990896932388569124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 765702101975515172) (lf 139104933028083) (lf 139104933028083)) (lf 13086457872)) (node (node (lf 10994736874783047434250) (lf 963865983540953134) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526963769431) (lf 909834883244310596) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719085) (lf 945853783786258482) (lf 141304224719085) (lf 141304224719085)) (lf 16913031292))) (node (node (node (lf 9740061023700435124228) (lf 927837185984806928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105565532897432) (lf 9298167925027583557696) (lf 105565532897432) (lf 105565532897432)) (node (lf 1990891) (lf 6125057697579801018376) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 1098993765584617552) (lf 3522847) (lf 3522847))) (node (node (lf 84628054252200188107210760) (lf 123155503644696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12027736550504854511682) (lf 1004392886789505044) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177957) (lf 9002812830075578630164) (lf 16175177957) (lf 16175177957)) (lf 3391835)) (node (node (lf 6509830169) (lf 1116988373152940072) (lf 6509830169) (lf 6509830169)) (node (lf 120410953375891) (lf 972882534013272102) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 8707745998485074772004) (lf 16577880279) (lf 16577880279)) (lf 927848735823216664)) (node (node (lf 129754989936804) (lf 117660227125306) (lf 129754989936804) (lf 129754989936804)) (node (lf 1117015867454570648) (lf 1062957271447494724) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 115457138689183988937637950) (lf 972878680488017976) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 113262784577614))) (node (node (node (lf 1140973577) (lf 864791188308672528) (lf 1140973577) (lf 1140973577)) (node (lf 1548349) (lf 9298140911126400680014) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 6789203534629336137736) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 7969822190145161576596) (lf 8855401009271242670104) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1777861) (lf 1004418175557320724) (lf 1777861) (lf 1777861)) (node (lf 16040911055) (lf 9002857866071852417044) (lf 16040911055) (lf 16040911055)) (lf 3342691)) (node (node (lf 1351717) (lf 963875879145439272) (lf 1351717) (lf 1351717)) (node (lf 46734814781461) (lf 1004410480989077554) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 765703201487142950) (lf 141303956283577) (lf 141303956283577)) (lf 119859854393372)) (node (node (lf 7583686673) (lf 136353267253326) (lf 7583686673) (lf 7583686673)) (node (lf 68725718605909) (lf 1099000917913403462) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 990895278289190972) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1008923975214694486)))) (node (node (node (node (lf 1335431) (lf 10200743952) (lf 1335431) (lf 1335431)) (node (lf 31339772796967) (lf 136355548954736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 972892974609006674) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 1098986069003206724) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182981044251920580612) (lf 981902372551442448) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564855) (lf 9298167939321234718810) (lf 1564855) (lf 1564855)) (node (lf 2040049) (lf 882780299124572168) (lf 2040049) (lf 2040049)) (lf 3211591)) (node (node (lf 778273) (lf 16912449564) (lf 778273) (lf 778273)) (node (lf 1810629) (lf 891802892548751396) (lf 1810629) (lf 1810629)) (node (lf 16443662515) (lf 8117540251321749930004) (lf 16443662515) (lf 16443662515)) (lf 3375485)) (node (node (lf 2751782949) (lf 1117024657037197352) (lf 2751782949) (lf 2751782949)) (node (lf 119311441748119) (lf 1098983324787834936) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 7969822195638356869162) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1116999921649516590))) (node (node (node (lf 9597689991) (lf 327696) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136297) (lf 8043708263219759530048) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 1062972122370768988) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 9002956972751445442630) (lf 3326229) (lf 3326229))) (node (node (lf 14429642899) (lf 981868287690604568) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 1004413776705437704) (lf 1614019) (lf 1614019)) (node (lf 68727060930667) (lf 7231871355800711905300) (lf 68727060930667) (lf 68727060930667)) (lf 3293523)) (node (node (lf 1564823) (lf 981902372551442460) (lf 1564823) (lf 1564823)) (node (lf 62128917192721) (lf 1062972118612672548) (lf 62128917192721) (lf 62128917192721)) (node (lf 138555110105330) (lf 7231952429390097743908) (lf 138555110105330) (lf 138555110105330)) (lf 107214597963792)) (node (node (lf 15772115115) (lf 9150593962542034059310) (lf 15772115115) (lf 15772115115)) (node (lf 53332287332377) (lf 107758515519556) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664527037) (lf 7231970454783723536440) (lf 139104664527037) (lf 139104664527037)) (lf 1008913531129298998))) (node (node (node (lf 10201669766) (lf 1135002771930857488) (lf 10201669766) (lf 10201669766)) (node (lf 1116998273120780440) (lf 981897974504915022) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8929278100447367282850) (lf 738665111048454152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 1062970465587003472) (lf 3260709) (lf 3260709))) (node (node (lf 119309428007063) (lf 7600878297068635340824) (lf 119309428007063) (lf 119309428007063)) (node (lf 14430101703) (lf 860285395295158292) (lf 14430101703) (lf 14430101703)) (node (lf 1941733) (lf 828743700665794580) (lf 1941733) (lf 1941733)) (lf 3178845)) (node (node (lf 12953329817) (lf 13825065000) (lf 12953329817) (lf 12953329817)) (node (lf 981902380672499858) (lf 1099000915765919782) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 909817290051633188) (lf 16577650871) (lf 16577650871)) (lf 981891931351760920)) (node (node (lf 61026049810471) (lf 138550948364346) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439179) (lf 1099000917779185732) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 7969939296925250109496) (lf 2105567) (lf 2105567)) (lf 1080977173353726030))) (node (node (node (lf 1204243) (lf 927847081589604368) (lf 1204243) (lf 1204243)) (node (lf 68723839311901) (lf 981902372551442516) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369543845) (lf 7305739390291907379208) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 1269787) (lf 95660598951964) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 990873288258060308) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 7969876226739257507860) (lf 1974385) (lf 1974385)) (lf 3309933)) (node (node (lf 1315106069256880132) (lf 113255335444520) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51133264076821) (lf 122607492530226) (lf 51133264076821) (lf 51133264076821)) (node (lf 17249018041) (lf 7969822193439333613606) (lf 17249018041) (lf 17249018041)) (lf 138551552344092)) (node (node (lf 7583834129) (lf 15033172052) (lf 7583834129) (lf 7583834129)) (node (lf 53332555767837) (lf 972888576562495562) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067521) (lf 9002956967253887303740) (lf 8658067521) (lf 8658067521)) (lf 1135024766928781398)))) (node (node (node (node (lf 106663500726406) (lf 1008889885857349648) (lf 106663500726406) (lf 106663500726406)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 106389051217826615441096736) (lf 1062964968028889170) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3285391) (lf 9002956971651933814852) (lf 3285391) (lf 3285391))) (node (node (lf 10201768082) (lf 1135024762163740688) (lf 10201768082) (lf 10201768082)) (node (lf 96718788228421268288241696) (lf 666607518017028104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 1062924286098538504) (lf 7315742763) (lf 7315742763)) (lf 3162443)) (node (node (lf 778263) (lf 927847081589604380) (lf 778263) (lf 778263)) (node (lf 44535523139655) (lf 90166329475108) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 9003074038853966594068) (lf 16846315699) (lf 16846315699)) (lf 3506557)) (node (node (lf 2751782921) (lf 105564793733166) (lf 2751782921) (lf 2751782921)) (node (lf 8191327264458147414166) (lf 103360469008444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 7969876238833885413418) (lf 68727329366077) (lf 68727329366077)) (lf 13087801408))) (node (node (node (lf 11208351879) (lf 5637472272) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023577) (lf 9298086860234290741312) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 1099008066416705644) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 1098989367538090058) (lf 3375389) (lf 3375389))) (node (node (lf 1253401) (lf 95667712540696) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 1004421473286946824) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868458) (lf 9002758786880050085908) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3408215)) (node (node (lf 8191210140627507527822) (lf 1080987063388209180) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 860285396503117862) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7969822192339821985828) (lf 2023543) (lf 2023543)) (lf 117660831105040)) (node (node (lf 15906201765) (lf 105565330604086) (lf 15906201765) (lf 15906201765)) (node (lf 15101272279) (lf 1004418178778546244) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345000124) (lf 882806687403638840) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 107214866645050))) (node (node (node (lf 1171471) (lf 13825064976) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 8043744299713359953998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 9002749773083725561864) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 8707836095766389784658) (lf 3211559) (lf 3211559))) (node (node (lf 101715094446217) (lf 8265006119719660945432) (lf 101715094446217) (lf 101715094446217)) (node (lf 14430036103) (lf 1004410478975811604) (lf 14430036103) (lf 14430036103)) (node (lf 7584210991) (lf 8707691946493453205524) (lf 7584210991) (lf 7584210991)) (lf 3375457)) (node (node (lf 303139) (lf 15033172008) (lf 303139) (lf 303139)) (node (lf 51133264076883) (lf 93464864358442) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950812216) (lf 990882084149657636) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1135014318682636312)) (node (node (lf 1071961176664260774) (lf 131954281152576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191345281055680184474) (lf 122608834707526) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 9003002001051137835064) (lf 2056415) (lf 2056415)) (lf 119857706909780))) (node (node (node (lf 10134659219) (lf 1080969471201902608) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 1080987063388209236) (lf 12953559227) (lf 12953559227)) (node (lf 1892551) (lf 7969822176946659196936) (lf 1892551) (lf 1892551)) (lf 3408193)) (node (node (lf 6107389979) (lf 138546786926620) (lf 6107389979) (lf 6107389979)) (node (lf 12175328519691862294538) (lf 1099000914557960212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194349) (lf 7748524305053594992660) (lf 16175194349) (lf 16175194349)) (lf 3178869)) (node (node (lf 56628540153895) (lf 1117005965339246632) (lf 56628540153895) (lf 56628540153895)) (node (lf 64327672045637) (lf 990896933328093234) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 7969876236634862157862) (lf 8389615675) (lf 8389615675)) (lf 113262784528424)) (node (node (lf 11289920813158002606098) (lf 119861129461846) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101305051) (lf 1099000918181838922) (lf 15101305051) (lf 15101305051)) (node (lf 8657969249) (lf 891820483728162884) (lf 8657969249) (lf 8657969249)) (lf 1117012567442522202))))) (node (node (node (node (node (lf 90117) (lf 1135030262339436640) (lf 90117) (lf 90117)) (node (lf 133603213598867) (lf 123159932829786) (lf 133603213598867) (lf 133603213598867)) (node (lf 794719) (lf 122610042732624) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 7969903274725300846660) (lf 17249050849) (lf 17249050849))) (node (node (lf 14161207443) (lf 1008919572671741968) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 8265123247394833252438) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 7453331357280361742344) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 33537319477269) (lf 13825064988) (lf 33537319477269) (lf 33537319477269)) (node (lf 129207314800843) (lf 860285396368900132) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 972858889278717972) (lf 7852679219) (lf 7852679219)) (lf 3375481)) (node (node (lf 100617059360903) (lf 138546787287080) (lf 100617059360903) (lf 100617059360903)) (node (lf 102762089264516544363790356) (lf 1004410481391730744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599003) (lf 1062940778772955174) (lf 16980599003) (lf 16980599003)) (lf 13087653934))) (node (node (node (lf 4630683653) (lf 102258473926672) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651826838) (lf 8265006138411358617658) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1013431976714764448) (lf 990910678095855704) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 9003074065242245660740) (lf 3227913) (lf 3227913))) (node (node (lf 5838675991) (lf 1135039055815114768) (lf 5838675991) (lf 5838675991)) (node (lf 9445602264933595545760) (lf 860278797419986952) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943819) (lf 6936714443421567451156) (lf 16040943819) (lf 16040943819)) (lf 3178833)) (node (node (lf 1564833) (lf 963883575726948380) (lf 1564833) (lf 1564833)) (node (lf 999912930287337614) (lf 972882533879054372) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 8117315080136474017828) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506559)) (node (node (lf 3825541129) (lf 138550143057966) (lf 3825541129) (lf 3825541129)) (node (lf 53332287348821) (lf 1098983325056270396) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852675792889672121417788) (lf 1098971775352045610) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 15033983072))) (node (node (node (lf 1122313) (lf 138546786926608) (lf 1122313) (lf 1122313)) (node (lf 136902151184567) (lf 8265123235300205346880) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 666607517010395144) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 9003002010946742485066) (lf 3408159) (lf 3408159))) (node (node (lf 48932092846089) (lf 113259898847256) (lf 48932092846089) (lf 48932092846089)) (node (lf 11953940565910645915652) (lf 1099000913752653832) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177963) (lf 6789203541226405904404) (lf 16175177963) (lf 16175177963)) (lf 3211609)) (node (node (lf 6509830173) (lf 819750793317302312) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020455122562727954) (lf 1004413778718703654) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 8117414159328276348964) (lf 16712130791) (lf 16712130791)) (lf 878297595049787416)) (node (node (lf 15906349221) (lf 136351656640566) (lf 15906349221) (lf 15906349221)) (node (lf 15101272217) (lf 990899676537126980) (lf 15101272217) (lf 15101272217)) (node (lf 1056863) (lf 9002893914660080746552) (lf 1056863) (lf 1056863)) (lf 1135014320964337722))) (node (node (node (lf 13892706439) (lf 16107044880) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029082) (lf 8265123242996786741326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2007269) (lf 8117315064743311228936) (lf 2007269) (lf 2007269)) (node (lf 3162419) (lf 9003074078436385194076) (lf 3162419) (lf 3162419))) (node (node (lf 119309428007049) (lf 9298086838244058185752) (lf 119309428007049) (lf 119309428007049)) (node (lf 13356277897) (lf 81370236452884) (lf 13356277897) (lf 13356277897)) (node (lf 16175194287) (lf 846758099175309332) (lf 16175194287) (lf 16175194287)) (lf 3514795)) (node (node (lf 1368227) (lf 864793387331960872) (lf 1368227) (lf 1368227)) (node (lf 64327672045651) (lf 1098971775352168490) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130745) (lf 9002983975657512042532) (lf 16712130745) (lf 16712130745)) (lf 113262784528412)) (node (node (lf 7583686697) (lf 119860592590926) (lf 7583686697) (lf 7583686697)) (node (lf 53332555817045) (lf 1004423676470984774) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 7969885255928744820796) (lf 1958111) (lf 1958111)) (lf 136352529055828)))) (node (node (node (node (lf 155659) (lf 1135043458626453624) (lf 155659) (lf 155659)) (node (lf 1089973376418857106) (lf 131956428636256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1843423) (lf 134148203995216) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 972885277557784644) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 131948912214032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516143) (lf 9150593984532266614870) (lf 516143) (lf 516143)) (node (lf 16712081637) (lf 8117414143935113560072) (lf 16712081637) (lf 16712081637)) (lf 3293509)) (node (node (lf 85837127663781805736280084) (lf 15033171996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906611403) (lf 860290893927120932) (lf 15906611403) (lf 15906611403)) (node (lf 16577896691) (lf 8117513229723985657876) (lf 16577896691) (lf 16577896691)) (lf 3539321)) (node (node (lf 1035923583015338118) (lf 1080987063388209192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038939215151126) (lf 1004418177973239864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 9002983976757023670310) (lf 16846250203) (lf 16846250203)) (lf 963877534318641198))) (node (node (node (lf 4764803079) (lf 123151744991248) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558553) (lf 9298276008120105762874) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 1062972122102333528) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 1098987168514834502) (lf 3178773) (lf 3178773))) (node (node (lf 12282175639) (lf 864774695634141208) (lf 12282175639) (lf 12282175639)) (node (lf 581699) (lf 882810539452432392) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 9002749779680795328532) (lf 15772246187) (lf 15772246187)) (lf 3162451)) (node (node (lf 1564827) (lf 1135020364117164060) (lf 1564827) (lf 1564827)) (node (lf 62128917192783) (lf 1004423674189283364) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104933028069) (lf 7969759141945038684196) (lf 139104933028069) (lf 139104933028069)) (lf 107214061027344)) (node (node (lf 10994736881380117200906) (lf 8265105211006091182126) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53332287348761) (lf 1004413780731969604) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719069) (lf 972875381953134642) (lf 141304224719069) (lf 141304224719069)) (lf 878304194132918326))) (node (node (node (lf 9740061028098481635332) (lf 95663149137936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 136352328261814) (lf 9298239982621621616704) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925315) (lf 6789140484234552836104) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 990910671452045392) (lf 3178789) (lf 3178789))) (node (node (lf 84628054252200188107194376) (lf 131951596797976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12027664488512300269574) (lf 860278798225293332) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980517101) (lf 7231952420594004721684) (lf 16980517101) (lf 16980517101)) (lf 3440987)) (node (node (lf 4362346513) (lf 12214255656) (lf 4362346513) (lf 4362346513)) (node (lf 133605092909203) (lf 1004421475300212774) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 9002893903664964468772) (lf 16577880247) (lf 16577880247)) (lf 107212584943640)) (node (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 1062972120760156228) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 990893079265935416) (lf 2105595) (lf 2105595)) (lf 963883583041880142))) (node (node (node (lf 2214731785) (lf 1116992771199516688) (lf 2214731785) (lf 2214731785)) (node (lf 35738222026781) (lf 8855446074954330406990) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676901) (lf 801715505831755784) (lf 15906676901) (lf 15906676901)) (lf 3424567)) (node (node (lf 7969822186296669536392) (lf 9150548914451132366872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613961) (lf 972882532805312532) (lf 1613961) (lf 1613961)) (node (lf 16040911023) (lf 7305793440084505690132) (lf 16040911023) (lf 16040911023)) (lf 3178861)) (node (node (lf 1315073083908046852) (lf 1008911876090232872) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 64327135158293) (lf 1004411580500721714) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114393) (lf 6936804525309719674918) (lf 16712114393) (lf 16712114393)) (lf 123158389325852)) (node (node (lf 4362412049) (lf 138552290541646) (lf 4362412049) (lf 4362412049)) (node (lf 51133398294557) (lf 111057050402890) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 1062952873400860732) (lf 2105473) (lf 2105473)) (lf 1008923977362178134)))) (node (node (node (node (lf 1597575) (lf 819738698689216528) (lf 1597575) (lf 1597575)) (node (lf 30239992635415) (lf 138554572243056) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 1004421478253002834) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7969939303522319876164) (lf 3162371) (lf 3162371))) (node (node (lf 10182981046450943836164) (lf 1008923970718318608) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 9150666047623862812768) (lf 1564847) (lf 1564847)) (node (lf 136355549855972) (lf 945830694042075144) (lf 136355549855972) (lf 136355549855972)) (lf 3227975)) (node (node (lf 221207) (lf 102260219002908) (lf 221207) (lf 221207)) (node (lf 1941701) (lf 1004411579561197604) (lf 1941701) (lf 1941701)) (node (lf 16577880275) (lf 8707836061681529323540) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 31338833174565) (lf 1135039055815114792) (lf 31338833174565) (lf 31338833174565)) (node (lf 135804116164807) (lf 1099000916973879352) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 846770193803214890) (lf 2072701) (lf 2072701)) (lf 1135014320159031342))) (node (node (node (lf 10134560903) (lf 100059182333968) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136281) (lf 8265069192104676802624) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 1098999263142838335) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 9002983994349209714758) (lf 3375385) (lf 3375385))) (node (node (lf 12282159239) (lf 1008889885857480728) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 74773166686216) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 747678907372978196) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375445)) (node (node (lf 1826967) (lf 1008923970718318620) (lf 1826967) (lf 1826967)) (node (lf 1513271053890756686) (lf 1098983323445657636) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 136355885498596) (lf 7305739405685070168100) (lf 136355885498596) (lf 136355885498596)) (lf 107214866432016)) (node (node (lf 1053944579064422562) (lf 9150666020136072118318) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 66526426865689) (lf 122608700489796) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104664395965) (lf 846777890384609336) (lf 139104664395965) (lf 139104664395965)) (lf 1080971125167358006))) (node (node (node (lf 2885804043) (lf 12214255632) (lf 2885804043) (lf 2885804043)) (node (lf 136352328261784) (lf 1008919572671791182) (lf 136352328261784) (lf 136352328261784)) (node (lf 1876069) (lf 7969732104954111623176) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1098999263142838352) (lf 3309861) (lf 3309861))) (node (node (lf 88520954912905) (lf 8264961083723387158552) (lf 88520954912905) (lf 88520954912905)) (node (lf 15503843527) (lf 1004403881905946644) (lf 15503843527) (lf 15503843527)) (node (lf 2072813) (lf 7748461254658811691028) (lf 2072813) (lf 2072813)) (lf 3277149)) (node (node (lf 15100813465) (lf 688168) (lf 15100813465) (lf 15100813465)) (node (lf 1089988771729391762) (lf 1004400584847409194) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 7969903257133114802212) (lf 2039929) (lf 2039929)) (lf 1008913529116033048)) (node (node (lf 96218744414351) (lf 113262583201856) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439131) (lf 909835982755938374) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 9002956965054864048184) (lf 2105535) (lf 2105535)) (lf 1117005970372755534))) (node (node (node (lf 3422724115) (lf 105558753935376) (lf 3422724115) (lf 3422724115)) (node (lf 1423205656265465914) (lf 1008923970718318676) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6912794663) (lf 7453313342881852227592) (lf 6912794663) (lf 6912794663)) (lf 3522875)) (node (node (lf 3959660571) (lf 327708) (lf 3959660571) (lf 3959660571)) (node (lf 12175328519692063694914) (lf 1062930883168428052) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946257) (lf 8117450179329202356244) (lf 62129856946257) (lf 62129856946257)) (lf 3342701)) (node (node (lf 15302172834) (lf 981897974504865832) (lf 15302172834) (lf 15302172834)) (node (lf 64327403610181) (lf 1004418177570586674) (lf 64327403610181) (lf 64327403610181)) (node (lf 16711884985) (lf 9002839861568947552294) (lf 16711884985) (lf 16711884985)) (lf 1335336)) (node (node (lf 1369155863667130408) (lf 16107044948) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 68725987057693) (lf 1004421477716131914) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 8117540273311982485564) (lf 8658034801) (lf 8658034801)) (lf 1008926174237950042)))) (node (node (node (node (lf 1409359877) (lf 1080947480969019408) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669479) (lf 9150512902146787754038) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095537184) (lf 1062972121699680338) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 8117540277710028996676) (lf 3318163) (lf 3318163))) (node (node (lf 1220754) (lf 1080987063388209168) (lf 1220754) (lf 1220754)) (node (lf 106115557171361) (lf 1004384089891045384) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181262891) (lf 1098953083654373384) (lf 7181262891) (lf 7181262891)) (lf 3195211)) (node (node (lf 86441664369572614215221262) (lf 105558753935388) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813078204559) (lf 122606553006116) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 6789149506826970382372) (lf 16309182643) (lf 16309182643)) (lf 3539325)) (node (node (lf 31338833174537) (lf 11677630510) (lf 31338833174537) (lf 31338833174537)) (node (lf 9076798002144061571222) (lf 945860937725395004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329235005) (lf 909820588586516522) (lf 68727329235005) (lf 68727329235005)) (lf 13826023502))) (node (node (node (lf 13355835527) (lf 117653515862032) (lf 13355835527) (lf 13355835527)) (node (lf 66524279021593) (lf 1008911876090396736) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 6051198663690790535176) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 7969939306820854759498) (lf 3391773) (lf 3391773))) (node (node (lf 31337759301641) (lf 8264925054926368129048) (lf 31337759301641) (lf 31337759301641)) (node (lf 1459221260487139394) (lf 990866691188293640) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639378441399517284) (lf 6789167512429386874900) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424599)) (node (node (lf 1318945) (lf 1117015860944044060) (lf 1318945) (lf 1318945)) (node (lf 50033618231379) (lf 1004400584578973734) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 8117396144929766834212) (lf 8121147479) (lf 8121147479)) (lf 119859854393360)) (node (node (lf 1548459) (lf 12214501430) (lf 1548459) (lf 1548459)) (node (lf 123709622509721) (lf 972885284470063172) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445872513899808129212) (lf 7748515317645549535288) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 963877535123947578))) (node (node (node (lf 3154255887) (lf 688144) (lf 3154255887) (lf 3154255887)) (node (lf 103916399648923) (lf 8265105228598277226574) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 6789149491433807593480) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 9002984000946279481426) (lf 3309863) (lf 3309863))) (node (node (lf 119307280490633) (lf 7896134288639582126104) (lf 119307280490633) (lf 119307280490633)) (node (lf 127008023109831) (lf 891817739512496148) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 9002839851673342902292) (lf 7449731119) (lf 7449731119)) (lf 3408225)) (node (node (lf 319523) (lf 16107044904) (lf 319523) (lf 319523)) (node (lf 48933972369477) (lf 1004418177033715754) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466033208) (lf 1062939679261327396) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 107214061027356)) (node (node (lf 1071961176664260750) (lf 136352327729216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675162) (lf 945864779774967878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 882808886426894396) (lf 2056383) (lf 2056383)) (lf 119859854393428))) (node (node (node (lf 10403094675) (lf 1116998268757737488) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 1117015860944044116) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892519) (lf 8117396129536604045320) (lf 1892519) (lf 1892519)) (lf 3440961)) (node (node (lf 12550627475) (lf 11677319196) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385788735498) (lf 860278799299035172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952557) (lf 9002902902068126203924) (lf 17248952557) (lf 17248952557)) (lf 3277173)) (node (node (lf 56628540203047) (lf 1135020364117164072) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995510293) (lf 1062972119552196658) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332443) (lf 9002893904764476096550) (lf 8255332443) (lf 8255332443)) (lf 119859854393384)) (node (node (lf 11289920815357025861650) (lf 123159664394326) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103322218715) (lf 115455096930384) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969217) (lf 7969885260326791331908) (lf 8657969217) (lf 8657969217)) (lf 1135026965952036954))))) (node (node (node (node (node (lf 155653) (lf 1135030264486920288) (lf 155653) (lf 155653)) (node (lf 837769598262853778) (lf 131956025983066) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778331) (lf 120952655151184) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 8117477227315245695044) (lf 17249050817) (lf 17249050817))) (node (node (lf 12013756563) (lf 1117005965339246608) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 9150566962934502342742) (lf 532543) (lf 532543)) (node (lf 16712081639) (lf 846751502105542664) (lf 16712081639) (lf 16712081639)) (lf 3195205)) (node (node (lf 51131384569877) (lf 688156) (lf 51131384569877) (lf 51131384569877)) (node (lf 1053962173398212802) (lf 1004400584444756004) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986896947) (lf 1062930883168305172) (lf 7986896947) (lf 7986896947)) (lf 3424633)) (node (node (lf 127005875364007) (lf 981902372551442472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761367) (lf 1004411580903374904) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 1098969576328790054) (lf 16980598971) (lf 16980598971)) (lf 878301994572759086))) (node (node (node (lf 4630814725) (lf 105557411463184) (lf 4630814725) (lf 4630814725)) (node (lf 9076653868811560468630) (lf 9150449853951027707962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9445746397716005191840) (lf 990910671653404760) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293449) (lf 945864778902536262) (lf 3293449) (lf 3293449))) (node (node (lf 5838921751) (lf 83565568294936) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231151776) (lf 1004400582565707784) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943787) (lf 738671708118220820) (lf 16040943787) (lf 16040943787)) (lf 3211601)) (node (node (lf 1826977) (lf 981897974504865820) (lf 1826977) (lf 1826977)) (node (lf 1071978770998050958) (lf 972867685841567780) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724918087124272316500) (lf 6789167521225479897124) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3539327)) (node (node (lf 1400875) (lf 864786791604420654) (lf 1400875) (lf 1400875)) (node (lf 66526426882133) (lf 1004411581708681284) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067245805) (lf 8707836073776157229098) (lf 139105067245805) (lf 139105067245805)) (lf 16107462768))) (node (node (node (lf 22541666230281) (lf 11677319184) (lf 22541666230281) (lf 22541666230281)) (node (lf 136901614297241) (lf 8855446067257749012544) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892547) (lf 7969660047360073564168) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 972892974139195472) (lf 3440927) (lf 3440927))) (node (node (lf 84628054252200188107210772) (lf 10201235480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1876165) (lf 860277698713649172) (lf 1876165) (lf 1876165)) (node (lf 1941739) (lf 7231925398996240449556) (lf 1941739) (lf 1941739)) (lf 3277145)) (node (node (lf 2214797329) (lf 95663149137960) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020456222074355730) (lf 945860936248999974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 882795692287361060) (lf 16712130775) (lf 16712130775)) (lf 13087473688)) (node (node (lf 1941669) (lf 138550679928886) (lf 1941669) (lf 1941669)) (node (lf 136904298930329) (lf 1004423676336767044) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007711) (lf 7969885253729721565240) (lf 1007711) (lf 1007711)) (lf 927848738507571264))) (node (node (node (lf 13892968591) (lf 16643981328) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150619963546) (lf 8855419053356566134862) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876165) (lf 6789167505832317108232) (lf 1876165) (lf 1876165)) (lf 3195187)) (node (node (lf 6789122479188201341064) (lf 8043744270026546003992) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1777863) (lf 122605479264276) (lf 1777863) (lf 1777863)) (node (lf 16040943823) (lf 7969840197942238478356) (lf 16040943823) (lf 16040943823)) (lf 3539297)) (node (node (lf 1400995) (lf 927847081589604392) (lf 1400995) (lf 1400995)) (node (lf 51132995624981) (lf 1004403883919212594) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018101) (lf 9003001990056021557284) (lf 17249018101) (lf 17249018101)) (lf 13086916636)) (node (node (lf 4362461201) (lf 123159127523406) (lf 4362461201) (lf 4362461201)) (node (lf 68725987057755) (lf 1062958370959122502) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 909830484191166524) (lf 1958079) (lf 1958079)) (lf 138551552344148)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83565568262160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929061901273685835922) (lf 136354475212896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 134155384815696) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 990899676335702084) (lf 17248952545) (lf 17248952545))) (node (node (lf 1220629) (lf 136347495596048) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 9298167937122211463254) (lf 1581247) (lf 1581247)) (node (lf 1974501) (lf 8707709954294892953608) (lf 1974501) (lf 1974501)) (lf 3342661)) (node (node (lf 10478164998020239958042) (lf 16107044892) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1810635) (lf 882810541331480612) (lf 1810635) (lf 1810635)) (node (lf 16846332147) (lf 8707809040083765051412) (lf 16846332147) (lf 16846332147)) (lf 3187075)) (node (node (lf 1035927981061849222) (lf 1117015860944044072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215052822) (lf 972882535221231672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 7231952432688632627242) (lf 16846250171) (lf 16846250171)) (lf 1008913530592428078))) (node (node (node (lf 2617368583) (lf 131948911755280) (lf 2617368583) (lf 2617368583)) (node (lf 66524816023607) (lf 927847081992372288) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 1098997069152944216) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 7969939304621831503942) (lf 3277077) (lf 3277077))) (node (node (lf 14429659287) (lf 83568521183256) (lf 14429659287) (lf 14429659287)) (node (lf 614467) (lf 1004410478170505224) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 6789149498030877360148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195219)) (node (node (lf 1826971) (lf 136347495596060) (lf 1826971) (lf 1826971)) (node (lf 53331750412305) (lf 1062954526426628132) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135043461982863588) (lf 801730898994544676) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1335312)) (node (node (lf 12550791339) (lf 8855401021365870575662) (lf 12550791339) (lf 12550791339)) (node (lf 66526426882073) (lf 107757508788287) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719037) (lf 1062947375842721842) (lf 141304224719037) (lf 141304224719037)) (lf 927848737836482614))) (node (node (node (lf 9740061028098951421956) (lf 1008901980485435408) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1116998273120780440) (lf 9298276011418640646208) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990851) (lf 6936714436824497684488) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 1062968266563715152) (lf 3195173) (lf 3195173))) (node (node (lf 84122774184073) (lf 136349643374616) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736546106338197510) (lf 860280997248581652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980517101) (lf 7305739396888977145876) (lf 16980517101) (lf 16980517101)) (lf 3490139)) (node (node (lf 6509830161) (lf 12482723880) (lf 6509830161) (lf 6509830161)) (node (lf 133605361344659) (lf 990896932522786854) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 891802891542118436) (lf 16577781975) (lf 16577781975)) (lf 963859940656201752)) (node (node (lf 3154468903) (lf 131953878499386) (lf 3154468903) (lf 3154468903)) (node (lf 104575551798932480008470554) (lf 1098986074036666436) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105591) (lf 1062950674377605176) (lf 2105591) (lf 2105591)) (lf 981897981551394894))) (node (node (node (lf 5435957257) (lf 864793387331960848) (lf 5435957257) (lf 5435957257)) (node (lf 68723839311931) (lf 9150593980134220103758) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 6936804508817045258248) (lf 16443547845) (lf 16443547845)) (lf 3277113)) (node (node (lf 7969822190145161576584) (lf 9150593950447406153752) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1777801) (lf 1004421474092253204) (lf 1777801) (lf 1777801)) (node (lf 16040714415) (lf 882786896194338836) (lf 16040714415) (lf 16040714415)) (lf 3195245)) (node (node (lf 1315106069458231330) (lf 1116998268757737512) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 51133264076869) (lf 1004413779524010034) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712114361) (lf 7231952430489609371686) (lf 16712114361) (lf 16712114361)) (lf 131954482479132)) (node (node (lf 7583834153) (lf 14362001492) (lf 7583834153) (lf 7583834153)) (node (lf 68725718605853) (lf 1004418179181199434) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 1098981670956695612) (lf 8658067577) (lf 8658067577)) (lf 1080981571400237142)))) (node (node (node (node (lf 1335443) (lf 864774695634010128) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407757334) (lf 138555109113976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555800657) (lf 990907379560972370) (lf 53332555800657) (lf 53332555800657)) (node (lf 3187075) (lf 8117513256112264724548) (lf 3187075) (lf 3187075))) (node (node (lf 10201768082) (lf 1080981565829988368) (lf 10201768082) (lf 10201768082)) (node (lf 1581121) (lf 9298276029010826690656) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 972852292208951304) (lf 1925227) (lf 1925227)) (lf 3260743)) (node (node (lf 778267) (lf 1008908577555300380) (lf 778267) (lf 778267)) (node (lf 1941725) (lf 909817291058266148) (lf 1941725) (lf 1941725)) (node (lf 16577880243) (lf 9002983966861419020308) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 22542605918217) (lf 100067235512366) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211661586583) (lf 882810542942093372) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558125) (lf 7453367404769078444074) (lf 70926889558125) (lf 70926889558125)) (lf 13087719478))) (node (node (node (lf 11208302727) (lf 105557411561488) (lf 11208302727) (lf 11208302727)) (node (lf 35737953443865) (lf 8855365002464456196160) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 1098999268176199772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 9003002008747719229510) (lf 3424537) (lf 3424537))) (node (node (lf 14429642887) (lf 1080947480969150488) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 945830694914506760) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 7748380189865518874644) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424597)) (node (node (lf 1564815) (lf 1008926169741606940) (lf 1564815) (lf 1564815)) (node (lf 1513262256791076880) (lf 1098968476817285156) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 138554908754148) (lf 7453313358275015016484) (lf 138554908754148) (lf 138554908754148)) (lf 113262784528400)) (node (node (lf 12684976293) (lf 9298239972726016966702) (lf 12684976293) (lf 12684976293)) (node (lf 66526963769369) (lf 945863686705791044) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445872513900345131228) (lf 8707709980683172020280) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1135014320695902262))) (node (node (node (lf 2885902347) (lf 12482723856) (lf 2885902347) (lf 2885902347)) (node (lf 1531963) (lf 1080977167783460942) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 8117306057544056471560) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 1099008059235991632) (lf 3326245) (lf 3326245))) (node (node (lf 101715631349909) (lf 7600923333064909127704) (lf 101715631349909) (lf 101715631349909)) (node (lf 13893165191) (lf 860290892853379092) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 7969822183543728963604) (lf 1957999) (lf 1957999)) (lf 3293533)) (node (node (lf 15101075617) (lf 14362001448) (lf 15101075617) (lf 15101075617)) (node (lf 1089990970752647314) (lf 860290894329774122) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305946681) (lf 945846087204864036) (lf 66528305946681) (lf 66528305946681)) (lf 1080971123154092056)) (node (node (lf 131403384971431) (lf 12885590080) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410684874907) (lf 1004413780866187334) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 8707836081472738623544) (lf 2056439) (lf 2056439)) (lf 1135020368882270286))) (node (node (node (lf 5570207763) (lf 963875879145439248) (lf 5570207763) (lf 5570207763)) (node (lf 1423205656064114716) (lf 1008926169741606996) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1958119) (lf 828737103596027912) (lf 1958119) (lf 1958119)) (lf 3277117)) (node (node (lf 6107144219) (lf 105557411561500) (lf 6107144219) (lf 6107144219)) (node (lf 12175256455500754599946) (lf 1062972117538930708) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8657969261) (lf 8707745989688981749780) (lf 8657969261) (lf 8657969261)) (lf 3285391)) (node (node (lf 1368103) (lf 1008919572671741992) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 972882534818578482) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812229816) (lf 882796791798988838) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1597480)) (node (node (lf 1466419) (lf 16643981396) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 1004423676739420234) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 8707836083671761879100) (lf 8658034785) (lf 8658034785)) (lf 1008926176385433690)))) (node (node (node (node (lf 2483101701) (lf 1116976278524854288) (lf 2483101701) (lf 2483101701)) (node (lf 100617327796375) (lf 9150593966940080570422) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095471648) (lf 1098993765584617535) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 8707836088069808390212) (lf 3326211) (lf 3326211))) (node (node (lf 1245333) (lf 1117015860944044048) (lf 1245333) (lf 1245333)) (node (lf 141300197728441) (lf 860277697908342792) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040960235) (lf 8117540244724680163336) (lf 16040960235) (lf 16040960235)) (lf 3244363)) (node (node (lf 1319067) (lf 981890277923356700) (lf 1319067) (lf 1319067)) (node (lf 131405532717199) (lf 945860936114782244) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 7231871364596804927524) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3359103)) (node (node (lf 3825541157) (lf 123156980039726) (lf 3825541157) (lf 3825541157)) (node (lf 9076798002144061472918) (lf 972882535489667132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 972870983906623530) (lf 68726792364093) (lf 68726792364093)) (lf 1597524))) (node (node (node (lf 11208417415) (lf 123151745089552) (lf 11208417415) (lf 11208417415)) (node (lf 11511308765289750265880) (lf 1135012667535818816) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876163) (lf 6124985639985762959368) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 8117513259410799607882) (lf 3490077) (lf 3490077))) (node (node (lf 31337759285257) (lf 8855220865286147522584) (lf 31337759285257) (lf 31337759285257)) (node (lf 1459212463387459588) (lf 1062924286098661384) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639378441600868452) (lf 6936741465019331723284) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490135)) (node (node (lf 2214830105) (lf 1135030259721961500) (lf 2214830105) (lf 2214830105)) (node (lf 102158438020456222141603906) (lf 860288695038050342) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 9002839860469435924516) (lf 8121147447) (lf 8121147447)) (lf 123158389325840)) (node (node (lf 15906349227) (lf 117659958689846) (lf 15906349227) (lf 15906349227)) (node (lf 16711885015) (lf 972885278027612228) (lf 16711885015) (lf 16711885015)) (node (lf 9335178535360133824700) (lf 7969876246530466807864) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 981891933633462330))) (node (node (node (lf 5301739535) (lf 14362001424) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393267) (lf 8855401038958056620110) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564517) (lf 7231871349203642138632) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 9003002015344788996178) (lf 3162411) (lf 3162411))) (node (node (lf 119309428007061) (lf 8043708241229526974488) (lf 119309428007061) (lf 119309428007061)) (node (lf 8486466157489704943750) (lf 891794096455729172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 7231970434992514236436) (lf 16175194347) (lf 16175194347)) (lf 3440993)) (node (node (lf 352291) (lf 16643981352) (lf 352291) (lf 352291)) (node (lf 64327403610195) (lf 972882534281707562) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872528070710259286072) (lf 1098968476817162276) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 1597468)) (node (node (lf 1071961176664227982) (lf 138551351017536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029609626) (lf 1004418178912763974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 7969876248729490063420) (lf 2023663) (lf 2023663)) (lf 123156241842260))) (node (node (node (lf 12013707411) (lf 1135012667535654928) (lf 12013707411) (lf 12013707411)) (node (lf 16980091067) (lf 1135030259721961556) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 8707691939896383438856) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 14698111123) (lf 12214255644) (lf 14698111123) (lf 14698111123)) (node (lf 14698537163) (lf 1004393987374891044) (lf 14698537163) (lf 14698537163)) (node (lf 140753663541484) (lf 7748542319452104507412) (lf 140753663541484) (lf 140753663541484)) (lf 3309941)) (node (node (lf 88858040197222780681601030) (lf 117653516222504) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 64327672045589) (lf 1098983324385181746) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 891803991053746214) (lf 8255135803) (lf 8255135803)) (lf 123158389325864)) (node (node (lf 102816619585683) (lf 131955757547606) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353243) (lf 122609640030288) (lf 16980353243) (lf 16980353243)) (node (lf 8657838145) (lf 8117459212916736180292) (lf 8657838145) (lf 8657838145)) (lf 1080987068958376032))))) (node (node (node (node (node (lf 286725) (lf 1117024662070427760) (lf 286725) (lf 286725)) (node (lf 1089973376620322978) (lf 136354072559706) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778327) (lf 122610311200848) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 9002920942854914785348) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161240211) (lf 117653516222480) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 9298140915524447191126) (lf 516155) (lf 516155)) (node (lf 1974503) (lf 7748479262460251439112) (lf 1974503) (lf 1974503)) (lf 3227973)) (node (node (lf 10478020867438799962132) (lf 14362001436) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15906463941) (lf 860288694903832612) (lf 15906463941) (lf 15906463941)) (node (lf 8255332403) (lf 1098959680724140052) (lf 8255332403) (lf 8255332403)) (lf 3449251)) (node (node (lf 819750800901554310) (lf 1008923970718318632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48934106587207) (lf 1004413779926663224) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 9002956955159259398182) (lf 16846315739) (lf 16846315739)) (lf 927848737299611694))) (node (node (node (lf 1105927) (lf 113254932381712) (lf 1105927) (lf 1105927)) (node (lf 1515577) (lf 1135009369000935482) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 1004423677678944344) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 972886377069412422) (lf 3326217) (lf 3326217))) (node (node (lf 10268893331) (lf 783709901133512728) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231119008) (lf 1004403881100640264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 7969732111551181389844) (lf 16846250187) (lf 16846250187)) (lf 3244369)) (node (node (lf 1269911) (lf 1008919572671741980) (lf 1269911) (lf 1269911)) (node (lf 1071978770998018190) (lf 1004421475165995044) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781798484) (lf 7453250307880231714852) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 107212584452112)) (node (node (lf 10994736881380318601250) (lf 8265006131814288850990) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 48934106603545) (lf 909834889686761540) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067245757) (lf 882803388868755506) (lf 139105067245757) (lf 139105067245757)) (lf 16107724912))) (node (node (node (lf 9739988966106397196292) (lf 819750793317302288) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136902151184537) (lf 9150593972437638709312) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892515) (lf 9002677715489687502856) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 1062964968028782672) (lf 3490079) (lf 3490079))) (node (node (lf 84628054252196339615170568) (lf 117657945423896) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630279) (lf 738671709124853780) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 7748434233061047418900) (lf 139104396091621) (lf 139104396091621)) (lf 3359067)) (node (node (lf 4362346521) (lf 1008901980485435432) (lf 4362346521) (lf 4362346521)) (node (lf 133605361377491) (lf 1004418176765280294) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 7969876235535350530084) (lf 16712130743) (lf 16712130743)) (lf 878304192119652376)) (node (node (lf 1941693) (lf 105565599039546) (lf 1941693) (lf 1941693)) (node (lf 16711884953) (lf 1062957277017636932) (lf 16711884953) (lf 16711884953)) (node (lf 974943) (lf 7969903268128231079992) (lf 974943) (lf 974943)) (lf 113260637093966))) (node (node (node (lf 113261375774854) (lf 16912449552) (lf 113261375774854) (lf 113261375774854)) (node (lf 9224227823600260169882) (lf 9150566958536455831630) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876133) (lf 765686708812726280) (lf 1876133) (lf 1876133)) (lf 3309875)) (node (node (lf 7969714099905612644488) (lf 8265105198911463276568) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630345) (lf 945860935041040404) (lf 1630345) (lf 1630345)) (node (lf 16040943791) (lf 8707709960891962720276) (lf 16040943791) (lf 16040943791)) (lf 3162467)) (node (node (lf 1466531) (lf 105558753935400) (lf 1466531) (lf 1466531)) (node (lf 64327135158341) (lf 882810542271004722) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283609) (lf 9003074047650059616292) (lf 141303956283609) (lf 141303956283609)) (lf 117660831105052)) (node (node (lf 7583834159) (lf 131955220676686) (lf 7583834159) (lf 7583834159)) (node (lf 53332555816989) (lf 1098987168514957382) (lf 53332555816989) (lf 53332555816989)) (node (lf 1827007) (lf 972880879511273532) (lf 1827007) (lf 1827007)) (lf 981902379597906006)))) (node (node (node (node (lf 1204359) (lf 783709901133381648) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 972892981051457618) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 1062957271447371844) (lf 17248952513) (lf 17248952513))) (node (node (lf 46731190542357) (lf 138546787287056) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564859) (lf 9150593986731289870426) (lf 1564859) (lf 1564859)) (node (lf 2040037) (lf 9002857859474782650376) (lf 2040037) (lf 2040037)) (lf 3162439)) (node (node (lf 270359) (lf 16643981340) (lf 270359) (lf 270359)) (node (lf 1941707) (lf 1004410480049553444) (lf 1941707) (lf 1941707)) (node (lf 16443662547) (lf 9002956945263654748180) (lf 16443662547) (lf 16443662547)) (lf 3219847)) (node (node (lf 8486322024707295297670) (lf 1135030259721961512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311441748167) (lf 1004421476508172344) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 828755795293700138) (lf 16846119099) (lf 16846119099)) (lf 1080971124630487086))) (node (node (node (lf 4765048839) (lf 138546786828304) (lf 4765048839) (lf 4765048839)) (node (lf 31339772715033) (lf 7896134310629814681664) (lf 31339772715033) (lf 31339772715033)) (node (lf 942181) (lf 1099000919121363032) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 8117513257211776352326) (lf 3293461) (lf 3293461))) (node (node (lf 12282159251) (lf 963853888912687128) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 909801897895477256) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 6936723450620822208532) (lf 1941613) (lf 1941613)) (lf 3277139)) (node (node (lf 1237135) (lf 138546787287068) (lf 1237135) (lf 1237135)) (node (lf 62127843434513) (lf 1062939679261450276) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863588) (lf 6936804524210208047140) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1597456)) (node (node (lf 15772016811) (lf 8855446057362144362542) (lf 15772016811) (lf 15772016811)) (node (lf 66526963769429) (lf 107764957970500) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104664527069) (lf 9002956961756329164850) (lf 139104664527069) (lf 139104664527069)) (lf 107214598209590))) (node (node (node (lf 10268778631) (lf 1116988373152940048) (lf 10268778631) (lf 10268778631)) (node (lf 136351858475160) (lf 963883575726997582) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990819) (lf 7231862342004387381256) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 1098997064119550032) (lf 3227941) (lf 3227941))) (node (node (lf 101715094462601) (lf 138548666662936) (lf 101715094462601) (lf 101715094462601)) (node (lf 12027736550504384708614) (lf 1004396185324437524) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974509) (lf 7453313349478921994260) (lf 1974509) (lf 1974509)) (lf 3539291)) (node (node (lf 6510092321) (lf 12885426216) (lf 6510092321) (lf 6510092321)) (node (lf 1089990970954113218) (lf 1098983323579875366) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 7969885242734605287460) (lf 16577781943) (lf 16577781943)) (lf 963877532842246168)) (node (node (lf 25841409253391) (lf 136351925076026) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357961242) (lf 1098986069003329604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 1098979471933440056) (lf 2105583) (lf 2105583)) (lf 1008919579315667022))) (node (node (node (lf 10035389081661512728584) (lf 1135009369000722448) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 68723570860061) (lf 9298276019115222040654) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 7231952413996934955016) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 7969822190145161560200) (lf 9150666008041444212760) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 118760544960648) (lf 990896931314827284) (lf 118760544960648) (lf 118760544960648)) (node (lf 8855513644349823500462) (lf 7748515297854340235284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397)) (node (node (lf 10773348921001831055364) (lf 1135012667535654952) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672078421) (lf 97862910869554) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641107641) (lf 828753596270444582) (lf 136905641107641) (lf 136905641107641)) (lf 136352529055772)) (node (node (lf 7583637521) (lf 14630469716) (lf 7583637521) (lf 7583637521)) (node (lf 68725987057749) (lf 972888583004946506) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 7969939299124273365052) (lf 8658067553) (lf 8658067553)) (lf 1117010368419266646)))) (node (node (node (node (lf 1597587) (lf 963853888912556048) (lf 1597587) (lf 1597587)) (node (lf 101717107957927) (lf 7600923349557583544374) (lf 101717107957927) (lf 101717107957927)) (node (lf 106390194929471084095537232) (lf 990907373118521426) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3219847) (lf 8707809066472044118084) (lf 3219847) (lf 3219847))) (node (node (lf 10201768082) (lf 1117010363385823248) (lf 10201768082) (lf 10201768082)) (node (lf 4362575929) (lf 107764958093380) (lf 4362575929) (lf 4362575929)) (node (lf 7315742795) (lf 990866690986868744) (lf 7315742795) (lf 7315742795)) (lf 3293511)) (node (node (lf 188431) (lf 1116994970222805020) (lf 188431) (lf 188431)) (node (lf 129757137682628) (lf 1004413778584485924) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846315731) (lf 9003001981259928535060) (lf 16846315731) (lf 16846315731)) (lf 3441021)) (node (node (lf 3825541159) (lf 102266258800686) (lf 3825541159) (lf 3825541159)) (node (lf 9076798002144061571270) (lf 909832140706365500) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 882798990822244394) (lf 68727329366109) (lf 68727329366109)) (lf 13087752250))) (node (node (node (lf 13355786375) (lf 113254932480016) (lf 13355786375) (lf 13355786375)) (node (lf 66524816023593) (lf 9150512907644345892928) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 1099008059235991647) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 1062960569982255178) (lf 3490073) (lf 3490073))) (node (node (lf 14429905047) (lf 1116976278524985368) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 1004418174752014344) (lf 1728707) (lf 1728707)) (node (lf 1639371844329750628) (lf 7969741118750436147220) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3359063)) (node (node (lf 1826959) (lf 1135026961187029020) (lf 1826959) (lf 1826959)) (node (lf 1513271052884099088) (lf 1099000915631702052) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 138555110105316) (lf 828752496758816804) (lf 138555110105316) (lf 138555110105316)) (lf 13086916624)) (node (node (lf 1400997) (lf 102266795671606) (lf 1400997) (lf 1400997)) (node (lf 12691792317210438565912) (lf 945863680263340100) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445872513900345131196) (lf 7305793459875714990136) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 927848738104918074))) (node (node (node (lf 5033517067) (lf 12885426192) (lf 5033517067) (lf 5033517067)) (node (lf 33539064487979) (lf 1135020364117213262) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 8707601867903835865096) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 8117540285406610391122) (lf 3162407) (lf 3162407))) (node (node (lf 119307817394325) (lf 7896071238244798824472) (lf 119307817394325) (lf 119307817394325)) (node (lf 15503909063) (lf 882810540257738772) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 8117396136133673811988) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 123158188531864) (lf 14630469672) (lf 123158188531864) (lf 123158188531864)) (node (lf 8929206034056095482002) (lf 882810541734133802) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515480) (lf 972867685371740196) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 1116999920173121560)) (node (node (lf 855780147877691534) (lf 123158187999296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675210) (lf 108858027147334) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 9002983986652628320312) (lf 2056431) (lf 2056431)) (lf 117660831105108))) (node (node (node (lf 5570453523) (lf 1008911876090232848) (lf 5570453523) (lf 5570453523)) (node (lf 1423205656265465884) (lf 1135026961187029076) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 2023655) (lf 7748461248061741924360) (lf 2023655) (lf 2023655)) (lf 3350935)) (node (node (lf 3959644179) (lf 5637472284) (lf 3959644179) (lf 3959644179)) (node (lf 12175328513094792527882) (lf 1098983322371915796) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194641) (lf 9002893894868871446548) (lf 7584194641) (lf 7584194641)) (lf 3482023)) (node (node (lf 30239724216359) (lf 1080977167783411752) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327403610133) (lf 1004421476105519154) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615707) (lf 7748515307749944885286) (lf 8389615707) (lf 8389615707)) (lf 107214866432040)) (node (node (lf 11289668611578869858322) (lf 16912449620) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12839492374438441861204) (lf 1098989372571549770) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658034753) (lf 9002983988851651575868) (lf 8658034753) (lf 8658034753)) (lf 1080983770423492698)))) (node (node (node (node (lf 4630585349) (lf 2684583952) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925158) (lf 7600923351756606799930) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471083827036192) (lf 1098993770618060882) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178761) (lf 9002983993249698086980) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 1135030259721961488) (lf 1237015) (lf 1237015)) (node (lf 869299194305118368) (lf 738665112055087112) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846266603) (lf 6125057704176870785044) (lf 16846266603) (lf 16846266603)) (lf 3260747)) (node (node (lf 1319063) (lf 1008911876090232860) (lf 1319063) (lf 1319063)) (node (lf 131405532684431) (lf 945846088077295652) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 747687703466000420) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 2751766537) (lf 131953073193006) (lf 2751766537) (lf 2751766537)) (node (lf 9076798001593970114710) (lf 990896933999181884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 990885382684540970) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 14362894422))) (node (node (node (lf 13356032135) (lf 131948911853584) (lf 13356032135) (lf 13356032135)) (node (lf 94300641436780481776779288) (lf 8043744292016778559552) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1876131) (lf 6789068426640514777096) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 9002956974950468698186) (lf 3522845) (lf 3522845))) (node (node (lf 48929945329673) (lf 100065759117336) (lf 48929945329673) (lf 48929945329673)) (node (lf 1459221259480481796) (lf 1098983321566609416) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091627) (lf 765693305882492948) (lf 139104396091627) (lf 139104396091627)) (lf 3539287)) (node (node (lf 2214830097) (lf 1135043453861691420) (lf 2214830097) (lf 2214830097)) (node (lf 102157552558725185994768402) (lf 860290894061338662) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 846766895268331556) (lf 7986667575) (lf 7986667575)) (lf 138551552344080)) (node (node (lf 1941675) (lf 123157516910646) (lf 1941675) (lf 1941675)) (node (lf 14564384921) (lf 1004421477313478724) (lf 14564384921) (lf 14564384921)) (node (lf 9445872510601273245884) (lf 8117450199120411656248) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 1008913531397734458))) (node (node (node (lf 5301985295) (lf 14630469648) (lf 5301985295) (lf 5301985295)) (node (lf 102816351084699) (lf 9150548944137946316878) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 747672310303211528) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 9003002018643323879512) (lf 3309867) (lf 3309867))) (node (node (lf 101715631349897) (lf 8265069170114444247064) (lf 101715631349897) (lf 101715631349897)) (node (lf 14564253893) (lf 909832138022010900) (lf 14564253893) (lf 14564253893)) (node (lf 16175194343) (lf 7305757411287486660628) (lf 16175194343) (lf 16175194343)) (lf 3473761)) (node (node (lf 417827) (lf 16912449576) (lf 417827) (lf 417827)) (node (lf 48933972369429) (lf 990896932791222314) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710125068344) (lf 8117540260117842952228) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 107214597963804)) (node (node (lf 4362461225) (lf 13825114190) (lf 4362461225) (lf 4362461225)) (node (lf 9224371956382669815962) (lf 1004421477447696454) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 8117450201319434911804) (lf 2023647) (lf 2023647)) (lf 123158389325908))) (node (node (node (lf 14161191059) (lf 963883575726948368) (lf 14161191059) (lf 14161191059)) (node (lf 16980123837) (lf 1117024657037197396) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 9002839845076273135624) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 14698373275) (lf 12482723868) (lf 14698373275) (lf 14698373275)) (node (lf 15772278987) (lf 860280998322323492) (lf 15772278987) (lf 15772278987)) (node (lf 1990771) (lf 9002920916466635718676) (lf 1990771) (lf 1990771)) (lf 3342709)) (node (node (lf 88859811120685952419553314) (lf 123151745450024) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327135043605) (lf 1099000916571226162) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 945847186716491814) (lf 16980599027) (lf 16980599027)) (lf 138551552344104)) (node (node (lf 133603213631667) (lf 136353804124246) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980386013) (lf 118760074313808) (lf 16980386013) (lf 16980386013)) (node (lf 17249050873) (lf 9002902928456405270596) (lf 17249050873) (lf 17249050873)) (lf 1117015863829921888))))))
set_option maxRecDepth 524288 in
private def p22906 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c77543578a360d5a748c2a91d210b3e15582ce9cfb0a4c73e41d985260762194c41106510f5e20683d6860b0ad4182453782ce14da191c41106450c862088320864f1044193421f8522087a111c291044508961488224869f0adc1a74267851e099a0c6c163031906260b18188831f058c0c7420582ce0812104c16704110d4615b8350830f058c0c3439f881e0e7a1cec40f07390e6e207839a84430a44110420d82ce0832103c167040d082e0b3820a836705940d942dd85660b721aac2b706a90e5e20783968733103c1cc42a1851a0a82151c28d05450a7e146829e884b102c21243df881a0f7a1edc40d07b50f6620683d887bb10341ee44238816108a210c40b0841109e20584269e670acc7994efd856e3bf27a8c46f1d9505ce0b081729d17103c7454eb182ce3ac2749c2911d2512f60b184bc9e9f118c2974f4d8072062a7a5c0c51e931b7431ac7070c693d1e698837f1a793d160eb806100a1190e321811a9e8711ec0c54f4188c6124c221852e8d7b1b8c35e466b8e0e19aa79fc9db12ba07ac4324f3d88ce3b2a79dc5251e730b0434586fc9af701cc7704cb1996235ea79bc15105493cd631786fc9e6700fc24182dc9e63018400c42c185520b026bbc4450026062a684c4030bfa106a65accb506ba0ddc1b98cee996b32d41b5836719e132d6684837f1c250d4e15b8352996332c465a837f1aed32c61b5836719613cbe1b58e149e5b17d42038f2b06761b1c364871f0e2a1b6435c8edf021e0e2a31fc6810c7d3cae07c857d06760f3a794c3af074a290220fc403083d3c9e1d783a5130d3c961d983af074a239a791c4df09ba1142790c14307e23c7e20185f51dbe155c78ec6dd0e0b1c1c3824f1b8806050c1f8841a9e3311ec2494f1799ee387c1af8e189e2b345c71083691cb93b86154802301223b8416043538a360d4a789c601099a16da6c3c40f0a9a0b5c1ce4d7b9972361c1b48d7a9be333a46f883691bc13c460a983c301d10d4e04483529e1f03d419d83cc9e1b102c1e181530c061092131c28f04c53c2e1aa834f01620efc1ce4f0980fe0d52783c01300a13c1604b8f03801e0142780c40f08160f2277fc03503193bf6206840f069d3bee240847f0bd107e60af81f89df30adc03f83529def16141314eb38c023aca77ac2b706a5189636b86249bff37fc70383191c213bce0b1847b03110996147826483bb0a4c0ee4ef183b213ae27584e708a10af615482bc8853183421442a78c220a9a4e1cef11de626e411c89c29de708ac11989da9de3233445f822d11813bbe056839a9ddb047409380e69dd7057402b81aa8587115c161468b8dae1a2a238c11d024e03b20b9c47102e53ba603a802106d63a34773ce87012118be36b862e9dcb08ec2924ee38b6614c2770c68d0c6319dc3184e6b890639aa76fc3af08353b76146861102aa0a8a76dc611084d3b6630285ba9daf18440aa82a48be317c414c4ed5880617e4198841c9da70aa422b82be8d5f1154357462b8a060ddc039809103f2198c3154ed18afe17fc2f44d4b8c22352a767c5630ae217a2766c0570351198e38686629d9705840b94d4b881605542144d499a92117422c8e229a93352422a8d4a9a3b067c0cc8d1c81df03bc707845b1ca903be22a84571c2103ae075811f01dd0d5e0448356808f007c15f80471d9318843424ec7803e0afa01dc2b30076019416e4ec5842e39aa761c019015208041104ec1880610740848ebf8db618ee38a863a8aff16042bf84508317058c0c54e6b82c639aa75ec28d0c16090c1534ebb851a0a9a192c41100ca0c9275cc67d0dc31b8c3704eb78c1615fc2948eb584fe16da759c4dd0bd13ac628d808904113a7621a8e9d09753abe1bf807301250b3e239802f059d3ab60ca8eab82de3aa60248ea78c9a188638786209d43138c27e461b88a6119c2328d391b7a056401281710ca6186c34584651b7a119c1548d39004a3a82752c0b900953a8e377864e8c671adc38f86329d43114c15f4e9f8c2a1a0a74ec6eb0e1a1b9a74dc497096d3a6624c84b69d2f0afc25d8e958d0e1bbe38086ee8c33186437d85269d27154405b82208d331a64386864a819b034c06681389d23116c011837f05853a3e1b5807501253a3622e81709d17154405b839a9d13050c08d841b0c821c7c36c4e878ca218b637a862c9d0b15842b285e89d07028c29d80c90aba3a0631b86e30e1139fe27084fc9cfb138c0ee4e7b8512028429e82150cd31574334871f0e0539e62c183da9cef102c21444bd88f6086401e818c897312f421684b89ceb125c25d407980f601e409c432589da0c920edc29303b516fe20884ed065116f62de85cb0b7d39be20883248d2f1b5c34b465d9cde1972347c70d0d31185630a868e9a4f126424b8d269ce71c3432e4d958c2e1a6a003c007000612640d446af8b3212ea348c499092e3652332c6190d5d185e30b86908cb3196438786649ce31a64737c70d0dd5075e14981d68d43186c35046578e1a195a37bc07f013518a637b86289cdb02c405a8018815302cc0578018814f02a40538018854b0a341524e6b807e0632475c40d05fa0c92337c66f0e3e1c4229bc07d041114c629b843b0a6122361d883af074623aa443c88d11120ea4443416f82b205ba734c35b06da342a733c2a906ea0af2732c14f0531) (q (ReplayFast.packedGroup 6 0x29410a4fed87e604327f5c0a30a760e2a7f4c3f313053f9e22f82c08ce303cc13786711f213dc60a180f507ce3dc420d4fdd84663f727f2c233014214f410a4fe3875a0ecc5394fe1816e0e7a7c7c1491f1d03260a480c89fbf14ec2ac4fdd81423f72041c087010604e27eec5f502920ed47c74f8980c613847c44fdb865a28da7ecc4ed00ca0c9a7ebc5110a6519c6338810c9fab01840c181dc9f8b13b47e24fd3825e08927e8c5770b453f3e03e82049f9b02dc1ce4fcb815a0e727abc41b1eae16827e4cf3103b93f1e15b82b507b13f1603281dc9f870f0c6a54fc1801e02527d7c2fd1f5d190632080c89f7f03f409c4faf8b96173c7c9c3dd1ec704a47374a118e360432338c63d0ce1190631a8640941b037404e49ff8e3616824f4c9ff0219276e0568ee892bb04a41ee490f84f23e4a466c0651ec52196432895d1f5e284448788cd0c1e3b5c4f48a0c92bb25744ed4fbd899e1b8a7ddc2d1064d37de168832099cb37dc672837f1bb93cb679680509f733d5c20d4fb788c614ca795c5831e553ed626684fc9f670b541914f4982860ec40478f491e353ec621c84490a653e2616a83269e7f023c0844a158d921b6a4facf890581243e4878f3e92bb07ac4ae49cf8c1a3b324d0c601099a3a82487c865121e27d44668a110c1e3b5c5068fb113423a847c984cd139e3e6c50a4fb183c225727d7c1ef12b93e4e7ca81ad054a04740908f929f5b04841524fab83063ea60fe801884b303cc13782589e933d240654fa78a6214727d2c5490bd1145628a85e89f47183c1524fa18cfa1b8420f4f9f8b060fec2dd4f9d81e609ac0864f9b827e3e647c0c26f1f013e661f985ef08393e5e3028f369f2b06b42e585cf04ca04a47b64f939eda175c1324f9181e609662bc82588cf31bec33c4f8f883e3d240644a0787fe180c5034f8d88be00947c5c2bb02de3e2632a868c9f0f04bc0724f8582a610927c1c58f07bd13262648450871b14fc052838c9f0303cc1f981431ee13dfe05582208407162407d820304cd3db60d681da93ff1b1c31c46438c76190a38dc63f0e3523364ff88cd0c023db2466c8cd1e7d3dae090812f01cd3d860558222919b3dac4668a0d142a17bc487814307e63d8420e4f7d806a062a7bdc4d509f93dae4ff860f119a283443289e9865a3b7c4f448cd93fe18344ae88cd07fe109c7b58864919b3cfc4ff860d04d223344874f738cee1c62795c2fd07b9281e0aa842693ff28444facf7312b9233650a8f5502aa352c46684271e560ee409e83f913ea3dec4ff8a070c721b1c7b34f7b87f2281c4fa80f51ef3023c0854f7785a20c9c7bac5dd07393dce0f788649ee33afc0864f6f9d7210727b6c95d1ede3db42658a109edb3dbc5088ea11342077c7b64f6f83da3db613f89da9ed705540f589da9ed30ffc2134f6781ea15dc19d83ce9ecb138c0ed4f6389da076a77fc47b1dfd3d8636d863b04d209e44e780f302193d7e33286889ebb09e41054f5b8aee0f3a7acc12f01d93d5e37d86da854f0a341534f5587863d4e0a98e769e77192436c4f2d806200cc09c4f2b87c2109a790c46109253c7e0a88eba9e2f046c3734f0f89c20c9a785c45b1e753bc62308f189dd30b441ce4edf899e39fa76dc5ef07e6106a766c4cf1d413b1e27181d89d8719cc3724ec18112146c1054eb389c61b8a757c00f01353ab615b8f0a9d2f0a447614e8988063a22746c2a91d2d3a0e29d8f2c9cf70ebc78f462b85263bc20afc15f0c55399e0a18ec0808f0aa40234e65803a3ab2392c3ad1d051c8e1d78f208e4332d478b471f880a3c3a38ec5f51dbd1c561198e7a8e27101479545818b023aca387c40b1db517c614285f08e1b056477442c385520b0a383c2a91d8d1c0624d8ecc8dc7183c27e46d780423a32366c0231d5d07de0af81f682d705640b541a782ba069a0d5c15d035506a60ae81a885f70ab417d441d88061072164c2ab05910856144821482ff056c0bf418182b606020bec15b02f90bde15682f682db05640b6417182b205c20fdc15f03f51a061428e6485330a1414c42bf85520afa1a0c0231ccd0aee15482ba855f0abc1a042cb85560b2a166c2ab05990cf6157833c868b0abc1a2433f855e0cfa1e6c4050799191634086448cff1a0433f46738d0219ca08dc6e3023518f6371863c8cef1b8c36646378dc618da006c6770019195633b86548c4f19dc31346d58dae1b52354c6d70d511ac636b86b08d6b1c1c35a46bb8e0e1aea37dc7150e251b2638a86c88c931c7c324461d8e3e1872363c71f0d8d1ade38f86b68deb1bd437d46d38dea1b4a362c6f50d8919d637a86748cdb1bd433646a78e021a9a34ec7010d391b0e38786c28d4b1c3c35246618e1e198221ac70d0869184e38686128d571c3435545c98e4a1722374c7210b911b9e39185c88c931c742e444358dce10d2323c6e90869046e323811a8c8b192408d46418c8a046a30ec6410235003630e800c8c27184c0064259850e09621e7c405079d0e2620383888717101c1c5438d880e0e3217ac2ad05e90be615682f885e70ab41794343855e0d0a20dc4030835105e20184168833100c20c4e6986ea39a2684c14f1a1139e62068e788853102c21442a782aa0a9a77fc1631dfd3bbe2078eee9def0a3c77b4f09856e3c22762c4831d893b560a68ed49dd7) (ReplayFast.packedGroup 6 0xa3c14685b30501040e0168103172a009422f8f8b0ca61a2c0e88ba1058607445d0802508be2b547c5864f0dde0da41bf8b9b1746143c0bd8b55200640945cb8439167e39d20bdcad5004a117c7c5864b1ce608a40ad817b172e0734380405f80be1b9a0e8c02508be3e2c325902316aa39cc114815b039a1c041878b9682f70dec1868b9e820700b459c8ad70bc22d9c114828f0526040c54e8b56820701cc0109003204640945d38bc7092a10e422482ad08b23e2c32586550cc605ec2c9810282f708a40ad82930a6a2f3428185990c8e07e40bd89a28207008454b84591f16192c328864f1ce6198c33a86ef02062d5c8169024839f02fc025410380e608a414182570932069c0d581fb04e609d40fb84b503a2073c02a85050a0e17ec08182131e2d2c0e22f8025057d2bfe2b7824a958b126425d470b8ad614c2234c56f0a650936114828f05262a72029c67f0e1500b62f08b03161a40e4583802d049a2b14011805306d20dfc1ba8b1d16662c8c287856f0a6614c4229843908d2164c8128b2d15fe1264746405396162c34114828f0526014c57f8a9d84ae2a72029cb0b00e6014a126c28f005a2c2c2f08b03161a40e4583824d15fe095c1148293153b07344cb424d96160aa48119025165a125421c844908ae2a741268b330ada14ca54ec5090dee2c72126c22902b6176c2e982910526147c2cc85b713463a740bd89c4812710bc1604053a0464094596849508ae024a016c5e1161a2c0c81c8b0700a62c74284824d051e0a3454e8ac50502008c0e38b2d08ae164c5948b33005a149a594cf390d162ca254ec1c7165a115c126809d045202e406c8a9d202a00a40cc902680a740d412680531e731bc4147828d038e06ec5968aff08ae126414085930975014e011868b038e014a594c5b100a70b0c596402d80463ce2006c15b00a600b4006424d849a2c74147828d206e2ca414085b316660dfc81a424d86d20d6c1b38ac5164609345995039960640e4585822904220a441468297137140e6581822904220a4414981bb132a073457f503786f640d637b8ac4a05b125425d48fd851e0a4414689b7137209ac47e502785823b240254bb582fe10c40fc45e1976a1784813409380460a3c14682c10d1a1a1c31886ef012612ec1388a2184de2882813cb4d051e0a447e78207051e112414981b315fe2c745868ac506d208a40e690058526266a60fc65703012ed60fa8bb508be11748024bb5976a409c60f902c9f1740cc0b74c1f969a3e2c1b4837f2052307a819c191045140c61608e95096d40be01481951fe540b65a68ae720522bdc1b38f8b804a08a40c88f8aa0570a4414680e30ae60942814c28f05222d025dad02715ae2ed45ab9023204a2f1c24a8229032240845d7c4f7175d2ed6114819100422d345da816f0ca21bd4329862f0c961aac739807502b607343808ba720520dac2808e8f0a4e0d0c1f6830d178140a60fa9004a04f0a3c1488fcea04b0a3c14981b2a0470a3c14984a1036540860b6901f9d4612da35fc6450d7e3faa80ec0c10121406e6ca82f6845308a414882931de540662878ef4a02f01d40484ee58b3a3b9280ac025003e2a72809c50f08a13f7e0518fdf20233a040624d7b86fe35ea807c02b0095403601080bd03423fca77cc50f1df1402e01580bd009540161478291179a2d045b35003851e0a4c800c4ab03653ffe35e86e69e6b126c17b4695876a2a0a332c6650d2920561d683b51125046e44b881d0756227202fc40900be046a409c813045a2052772c45902e23a8c73a4b3988be009459c4ead8186012a4fac9f502e10be602b849b05f12ce659c81709d0f143c2964b4d851e0a44044851b04192d26116822b1691199e2818073169a07e433386630c5e1be45a7cee501212d3611782311693024479a8524968b27640f2899e9683144410349d184d6274259fc5930a690936148828d01ba15bc1264b3d82de2ce6329868b057d23fe48088ff04da244257dc55304992b2e01080911d0e05ba551c38f1df11bf62848077055d026603f80988bcf05c429286f50ca117861478291040e10ec765422984520a44149828d1372252c0ef899484530a4414690011e7a2bec1148249167a2d2455180d91596178437e845d1ffd17862f385e106ea0dc41af837716822d345a28b4f08da143c29a82e307fa3ab237ec291051a08a41248aa301b22b2c59f8f3d15f6008405c90010aa6024431786fd20062ce48028b4f2013140c2925005845215b48005003851e0a4410384ff0a2214945a74b3f851e0a440388073040a2ce2551cf3d15f62a8c0cf8291051e048c59e828d0452092409880e71f9e2ce48008aa30ada2d3c2818f3d15f6117400e8553129a253c0b786510dea148c2c9826d05022cfa59ec2290ae64002114cb3d1e7a2bec0ce8b3d051a08a409885d30246400c07690051cee2562803c50f1e1140165a481310bc2254c1d1895505ce0e72801c3c7200108a68018229045e2302801c8a90456253a800c291051a21941258b3d045a08c44a74fff8ada2d3a7fec035030d3fae1d68fea9ff70a1c2bc86489ff305940b181d88a330d2c1cf45158a3214522d1c5790b453fde010816a9feb054414f4ff380963a9e753816e9fe303fc2c783da9eaf17bc7ab4fef82a63da63018f688e1f055438742158a7e))) (q (ReplayFast.packedGroup 6 0xadc28d84509e970ec40a4808f1e963c6a2e0ce6d0739157e1e08d4a8ab7157c2e0855aa0d70ee46a5506182a64182834c5210b41419e0338138a0cb050c412506387fa0f72830c3c30851399e1ce8e67072d417e1ef8127073d41760a480a120a51c6e2bb80f50217168438d810aa0b714844a94fb99f72168a82cd0110ab1415e1da85f5083d41560078066a0a73d2c20c5051816e0892827c0a507153afe486808f13e5196e75f841a8c6f196c0c040c9814217cc06486370e123fb2826c3f90841412e19d838a9edf0fcc1388eb89ccf02c41aa46818226399a2fec5fd1ede1a02824c3fb07b9013600e804ca08f021409c504586563f72821c1cd0dad410607f80fb06a940fe05b8222a07b00940b7503b8e0a155a60fcc1f0c9538361868e0ca073125c7f14669893212dc37586f31ce61954003816e830311cc0c042158cd20852330c11f0739096e042825a8b931984326816e8197100c2e48f24818f032c08780c6a06f044c085503586fe07da819cf330076075a000c001057d279e4f3886320630cb4505502d90ca20441198852a05721944e08233119520fe41f8837204f0cac41e5025807a0632811c1a3032e3122810c3fd0b69407607f8266952700fc0c5456f8ade094a10cc03d043129fe62981991a41206e1da881a948b213c40783b5109928d651a832d1489014e14c80530ab923be4778a0b076a232a477ca9311de0ec453f425b84b6082a80ac03500660892805c5f502920ed420f46979d2a0b0a32dc65b0d2e0b3a10cc21903193e860a78fa0a00b01e404a4eb99a123ae43404fa18bfa3e8434050038afa3cea7f6c53d0ab92b7e36e853d15bd3b2600f8ec89fcf3a7c3834ec980923b243834fe59e3a107a32cc0731869083621d8437042e1964007820c9fc7116481042ad8a120ab27efc3ad1fbd3f867fc80189f57059c7d54e97889a3a5a7e6c5491f993a361f18e8c902b17b440a4f2582863fb2741c3a91d051d3e0a1874e911b3c944464f6787d63d9a38fc3eb0e3d1c76201871c9f33183c75d45198a921462795c1431f311c061fe8f2a8daf0574380415982b21b5a340c5fd0d01074622f837b03a13f36227844d1cda006416c839c9f7f01e404d4f9d8aa23f327c8c47508ee17a240ac3af10293e2e2ee85d70a3a3c8a545c4a3060924060a380c48e9f0f9c20d474d8e9a1d3c22848ed9202275404788c0911b2234476888d074e2a2a272c4e508a13ce61fc82fd1f5e109c08e812107ba175c7374efd82aa18442124ea78b9e175c2da4e9d881a3efa54bc60b152d2f061af837706ea2f045e8489590fe0cac44a4e8d87461c4c50a84189ceb05047ce4e65845a08ac4764c358a0607e260ac495092e2d545f94bf7870e1bf25e6c97d075225fa5e0cad117712eee288852e976b02e47804ba18d6e1c0a53cc5f51ee1222e52a8a79065a222a237c001058111a62378468973f0dc41b28c129737006c8054b9780fa026a5c8c07506be40725c0c36b0a492df620889de96f315bc5964b6196c23f8c4644b6187520ed44634b3d804a2cf25afc217040d2d5620684110609172631f85c8967f00a47324b3380fa0252335c3190cd52cb606e8f0096532b345dc4b1d881e10445a58f3317bd2c1e1f78a0894fb01f4105466b805e11cc1664507876a297a006c5030c62116c15486cd00e6149c292813d01ea141c0fd81f907da0f3c13780a10d961b3c33586730c8a3f940068f908d2b102c207840d075a1a52311c23b0e4912ee30f86230c2a1bbc166842b0975186630c868894ef102c206892f14ee0f9c53e4aff88ae3a3257bc40d082212ae255830495df14441054ae78b26100256fc7050ab92b6e207840d06ad2b5e1db8ad58d861a12026cea700992b36207840d15992b462878efc959b01fc1a84357856e0d5a235c46b1d9509962c780ff04c92afe24b8aab88ae40c2283c5070af207ea54bc151048e3aea40ac40307de148438e8f1d0ab1046e40a811a8d6318bc3588091075a0aba0c0c02f030127d623d86588dcf160c1eb40d181c2034409c4659842e0632323c5850b6d17ee10b82088a0b15447f042ad80ee07ec217817084eb06440b7419387a23c220bfc0251fcd05ee1378526820717dc14c80530ab100b601685e10452040c13a8b6715ae06ec010807316ae05ec5dd82ad032607340bf44b588ba140c0b781f9085f198c32541938452064c0ca8b8120562aaa0bfc4b50c9605bc217842b03f219640bf44b58cae198c5da42ad805a12d45dd85e116ce08a4148828d04222e04156850515fe2f32282c22903762d5c0ad837d17821b5c3258e730e020c345d344b5855a40120bdc29302f6266c156c1bb05072d5c0e6822882f72b5c1bb8371179a05ec5e04275820600b42f081f704ea2b441bd837f16f205ec5be427583ee09d41bd837906c20db457b8ae7096a2baa13ac1f704ea0a0c1b4837506fe0ab461a8c15184612d6231850f0ad614ca156c37f06ea01cc13a845f004a0aa4114815b206605bc325817b185a0ab48158abf0052184c02b830d17ed0ab6114829105262e4410881cd13290a0e1148aef02f62bdc0c8837315d608a4141847305ca2b6a141c45f004a0aa4114815b0a0605bc325843509360c3456f427583762b341bd837f16be05ec5b0421388be00940b841f788be074601289f482f7) (q (ReplayFast.packedGroup 6 0xaec7af868897e30dcc1bc8bf09ebf1b4c362840708060edc5f28bf1984a30440c98bf0868b2bcc233840908060d145638e910d0b1a143528c1989ee0cca5f2c40508062f3a1a2caf309ee0d12579c453165e009461b8b030d061a3432a861508c230645f28f5f02b22bca7afc43f087a2d8a5f2c409080e009c01b82cb17c930de1b38c369623119c5884c3785823d7c5f3c405080e140419e4b2f88c2119c59743358812100c19a90f305751a9e202840706ce140435382c295bb0094202840315ba0b0c34186890d1e1b4c3098bd3061a2f845e7c59707ed2b761bf8add1583036c04c46a79ebe0cf2309c409080a125c17940f797ce2b04204840301ee1a4c353806d066903de5f38ac101ee2f3c20484070c252f9e07b82eb179d1b4634786d08c270b843094b6380fe006259ec2b1058a42aa59ac3b914b11bb630684208c272f9c2e4c02b059514262048403160643cc19a40f781ee2cd422f840908062c0c1a286850d4a0cd40f78b3c868b102420185c8835714241a240f78812100c0db81c516c630dc24c84f708ae12dc376833280ab39cc02a81ab01ee184a884c50903f1441e30282a0a20b0f4c1aa83510a923f2a13ac45f04e910762fc841ca2070cc419789e48bfb053c2fe51018a5214ac27244c98522151c2f444c389861322311c145008a188a87fc153084543f62a6839c8bcf11742f350fb8f521e7487cc52110c9144e28b85130bd143de2a485e90a2e0e7a654c37906fe32a22e4cb0321e60cca0f9c5c903e543d623d818c8cdf17b42bc82590cde1682879c6a70d0d3b8e286850b0bd12e3e2b68ee28b3f15dc1f4859e971b103c206841113c2278c19d89de8c672e3c5c68138818b023c1d380c50c660e2a2a1c5430a821142878c2451ec143be2a290ed85a23ba4875c12f064d43a624490e8883f17e420f50e9891e15fa873c2d11fb1107e0a68331083d43962a2839ca1c70d341ef50e18c120f0421043c58c120f1421250df9ff20064798803503b94376243848d0afd122e2eb85cb09f9121624584850afd436e0558252a1b3054c1e28a238c1239da50fc9f313aa07c442d496388c2110424f8ecf092511f6159847c9233246450f826f147123d647a896f04de258a48ac915144524761f883e312393a0e1f18e829afb12bc6be50498b06412281fc551207d2a4e2418a928a3302c428c46b180ea1ac223ec47d08a1435e74a82ba8ddb1a9437649ad917a0eac4d650d585a23e72869c3ad14d943463908cb506ea0d6c68750cf806a42ea866c3d50201432e01180251949432635286ed097111fe23f8188a18f0e9c4c3488d911a22b44c083b512fd421e0a1808f210d43161bc82c09e6b015c79a50c386be0dc472e416b833e05aa860cccb19b60d9c66950bf80ea0da477050bd86ce3c2a85dc47f031542e600f8f0a872b0e541ef50b7a16e0dfc1b48dd2a16f370c1b58dbaa16b140429350b38676023c68048d1845a2342823c167208d42a6011837f1e15148e28085229ccb146c8544d7d88ae352250ec02b005235f250bc233142d234e7328a1d0472234a858cd0b06ce33ca857c2fd064542b629d838894530acc15882ee922b28a41368271122928a6514826b12793b0e03f851c94573cac7618258943b399450e4917945609b41388916945724fc1358a2a9ef3208c43e486d8a420ebc1f78f56904b0fd47bc482390462094137886c8b47168c12c50ab9b0e1142411c26d04e2208a829c27f20a5421626985baa08f411c00c505389a63b6220cc1490832421482949db877e276a854c08906a921ae432885704722042330c6611ced21a622f8b3c8c6f073431b481390d6204c11c823310d121ae43d881d045621aa853c86704e220825a2c11d084d079e5a281e710892d165a281f103d22662852c5d70b9e3ad2851c99d03d2282a0f3c86303ce215a850c1c9054a047484c49ab876a0eb44d5411b8172046a84fcebb023e088a849cc952126372282fc5d70bba417a7dcc3f31f71411e2f285e30102411a84ec025004233c214cc5f70531288e48f8a2304de292284dc5110411014e2fb8052a133175c0dd82632129425e22c8eab80563aa600e8eaa82d70074754816a9b4b34ac0e68d209b1336240e68da4a12b12940d94a4387d6290a849c0bd1a05170683785c0a123009455f508f839a32c24dec53b13793b2622b8ec8a11b099c140508b877e3f2a844c3f11d7126a61d783a9135141fe119907e8be308e42f845a38cde168a2f8c3b30be1421e1d883f120a5400e20190030e9d3fc61f380f51d113c9615b8ff10ff5265611989948cb70fcc32d8f24a10b1b6c089863b02114046808855ca0ff17b409e83b3011e148483f508391e6023c4a94f1d84663c72840cd570322360262fcc5f206f067c68f467d833e3182277c443089213ba31ec3f907b517c6047814704e20fd42f8867b0cfa18d431e9036a0ff028429e9058a0f3047c1cd40b38442087c059818aa0eb14841f79057a0ea1c727f6c5d70bba07fc83c82249e3b052482b8f1d076a17d47f6507d823a0a92085c3f5021541ee0508f4aa0f3049c13348158292205283bc16302ce087a83acf1d0ab540de81b80c4a0e71c442d05071880e3d9c2bb86e98d921ba2740c4750925139627484e49a1b34341ad8cf492033a04480506f856e0acc1cb506d82ce) (ReplayFast.packedGroup 6 0x1a8c28487c68cf3168433c82988f8f101c20289f88a1303dc01b850f0b9e173416885088d4700dc28780f70b9e172c17e831b86420c6c73745098a120c9a1ecc2fd05a225721c7cff7004201cc77340f781ee0e3c20284071e7227e207fc0ff15460d4c1ec442381fe0f662c78262872b091c0a882a2871f03dc1ec431f84e20c0a07bc31f11ca03dc09083b91ced0c7e18f82fd1bed0c7e07b812f0bba0c7c1ce83bd0bba03dc097831f073e00dc28781290e023d3a07bc0f705a242ba181c3f513fe209207bca99006e03dc7dd83030a1e0d1616887d8860717741688e6685b70ad41c740f791d6175c07b812705fa0e5419140f78bba3ba201bc2db068a0c0c82687dd06060d1416d803701ee10242e685cb20de1fa44988423023a047c1ee83db1b0e0e741a387c705c21a8a3e3c7c70fe524c61a283f9060524062e785cd21d91f7618183450812101c3ee89010c123ce452f490185b60c0c82683448fbb0c0c1a282db01ee102420387dd1202148449884211cee0fec09088eb14c124c607b89010a420c0c1a28409080e180c49849018812101c52787e986063ce41a247dd86060d1416d85cf20990f66203840313f50c0e203840314ea0c0c16889fa860729d407b82db068a0f6418186a3080e100c19083230bba04bc77489fa860729d420384030fd20c0c53a82db080e100c480430394ea0d1416d8037080e100c15b830314ea101c20187e8860729cc1a387dd060524063ec8a728fd30b4453943d987b20b6c1a28a7505fa0b8419083230bba04bc0318ee914ea0ac41a28037080e100c3f484e5069a0062448c2d113b6177419043d9868a29d417e831107b1200e07e80188fe70c0422846a38d460dcc1b7835d17860f445db46a3977a0d9c1bc8c1107a23092181c4e506420c9c181812f21fa114218dc12906360f7a1a2c2db0812101420384030fe61a8c5418a63068a1f661cc8397025e177419346a385b622444c287f305b603dc3ec890110060b4435148039446151483c47d98fb20b6c3f9839b023e288c1cb898501ee0b4440147d985b6102420285cd0bba39dc09087d91cde29423ecc2db0fe6173473b811f07320acc2a685450a92261401b80f7080a200c3ec838e930b0b6c54347f385b61fcc55788919a96101c2028a3f112207ac4c24aaf85b61fcc07b8409080a240416889e2950f180c1ff84209203352c2048405150e047c0908153073a43942ee832714a228c453388dd124a023c1d98900950f288c73b85cd0b9e180c1ce90eb1007102420286a314a11fce16d8037080610142048a63068a101c54187f3056e39b487e8ee90bba1524190838f85fe114216dc40508060e3c16d8a028fff0c8419185dd0a1304bc1cf42db8a122a1c16d82e506420c8c2eb812907bd0b6e543850905ca0c842848a8705ca25741fe8a8705b60e3c01b80f7080e100c4fd82b7068e0ef427287ff0a42200a4aec3210646175c4ae43d987ae0f642eb8f62954703fc7c14a87871e29d6201840913c929c61fe83d685b70e3c284803714e21024202840314a61f7453a87df05a20b6c82f834709c929c61c78407080629ca498cf3914c10e3e1e083b9080a101c4fc83b90a1203dc1c78f390812101c551438f8c060e3a351c409080a1a8a1c7c3fb168a412216dc3211cde0e3c16d812907be162e2c3858b08a11b4622e83630b3642d2284c50905fa101c53884090da2100c52d870f145e0e8407b8a8714be0f0c1748a4f11b624c44804a87880e100c20483c114b5240611c890094e3142417e840908060ee44f2493186fe0df45e145098da22a6428449018b8e044408c85c320212396202840314051426203840508062a0c3878a3f074203dc5388a850a12101420184071506171c08c85c30a422a1c7f788e51262023c11c89010ab929c62028403080e0f0454146d181ee101420384030da22abc54183ff14e22a1c29083c115092abe204840708060fe417e8a5a9547293c52f852114c12a7e33282ca8da31b4454cc40508060ee450146d18812100c1fc82fd13c91a9e00a80968d4b11dc2a484508d47299c2908a688a1310142038a7080071024202800288a7182421042fb8812101402b849b05f50d162048405080e100c54182d114c50cd630986d117c9064e352869a806f0b142308193006e10242018bc9066a1a8c60c43358d1e184c1868ba8832700dc07b846117922f0c2cb8409080613dc864833280071a4c30a869d0d060bd400182be806f03dc21d803708c2119c1a286830d1a064c3478655066a2af454f8613004a1a9c5578ab507a23c240ac8a98866b1a0c34783350c26114c1868b1488a71a3432a8212868b114c3838abd153e009476941938d121b4c0c98abd15760de45f241938d06185421d84530812101c00f8c3703260dcc1bc837f184a305c5788aa30b922f820c9c45303250cd6597806d0a11064e0368334806f03dc579843b08a610242038f5f004e00dc56382bb0d061a2430a868f0d561b4c165861317ce2f945ed8bd317c2064c1a24ac79ebe00dc013846715e610ec204840706e60dfc1b38ac70d06185434783450596184c5f88b1115ba2f6a563cb03164a2b1c5608b1e9ebf119c2298f5f0d062c0c15d8e9106e62b1c02880db16493d7e3558f5f06ce2f9a7afcaf30d1e184c21d8453068a014405c80db17e2)))) (q (q (ReplayFast.packedGroup 6 0x127c2f4481f9ede207a534c94f106207944a04a6783d2250252fc8a703d220324eac95310b607ac4ea49ff94be27644ff886294cb07bc4ac4a5f94be17862f0885694bf07b40f88830898b134426284509497228c0f58a4a94bb173475d4a5989d6114425081da949f0ebc5274a559d7e232a528c5cb0a39225644a8ca6949f22b41da89808b4717bc1f985a292ef25dc196898a947f02247454a318242173c0ed465d9d32197436b4a1187fa39e2474c1af039114ae50888e907622a22294c5290a561142511c9fd1423282c1d588ca93ff07ac4ad49f983d6218a4f2cce513ca33741b98ce893cb0dd41bb8de0937725240f4884093730ebc1d189888c8f181432349a59b760d746e1498599ee0dbc679496f92de344c1b98d1892df0dd41bf8e609267164c298493184fe3e5a491c4310a4923f62a2839a9097212c0f081df10e5212e4d281eb1095206e22d8d7a8b7311242dc434b9036226a058c2b305ae02c41cd834b08a11ac61af86b091d72a4c73588cd1d263cca473d0d900a1176e23d85da8d5f186c2494669846226e22f0c1ef129d176e05590248aa3154482845b9835e18aa0cdc029033516ae2f08f328337066c75643d1831a3bcc01c81da867f00ac1c38a9f067d0e562a390f0855b0e942ae4257891a3b2a086c0f304de043209ac60b072904ae095884303e225ba095c1ed03de21f2082c135185204ac5918105173a06ec5ae822917fe093622c8191039a13dc3344135820a071c5ce412b826a05cc1414105826a0a0c0958aeb04ae0414126425791fa08a414988fb02ee23ca095c135050604ac0b98b22825704d4141824d026a0a0c12b846d0bb6174c091812b07c210941e882ad0b3a0c4c61443d184d2176c2e99084855b0f8429a89f7141e143c1f183db1411095e4738c2d052208a42ed85d305260ab412b8c22855b117413483e10b361b442dc89c513461bfc0bb865502d9095e09a8311050509361888c22826b093461481c5164604d45ba824d185208a41478293037e2d740e38a9d173904d65a68c0f205230b42808367004a117c098828f026a048c0958291051a3f3c1028aeb00e226ec4ea8b490b5618ca126c28f05221abc616824d16822dd2126c93116ba095c59181c1049a2e7212bc2571ce6192c109425792622d741568b2311d612641148257039a069a156c93116ba115c01281710c9e1bbc15c8169005a1abc6168ac50b26248c5ce82570b3a0ab47758c23181e2fbc1e8900692630a4c147900117de125c11481b7164606447f184f717fd248e147828d0501239e37b8c0e8d5f1abc1b38c0f06fe1bdc57546af8d5e2d740db88e6920311241aa46af83ee2c8c22b822912020b040e680071ce61bac35749018d0e1bbc357c4990d5e23ae0e08b9c91cf07dc59148e5881e3e9246ec27f1f451f4e30687c5899e13f23bcc7c50ef208dc3e94895912a0df41b88d62912b35941bb8d5e9103094c11147f38c1e0a823f4c32d1e5516162c28ed88fbb09fc88347d9841e093a3e3d0b721811c3682d895e8d93399428246b986763faa351c077221119e603b84b48c7b36f46e8836919a9181e220843909250fee1fd8dfa888f111421e8492887f111c21f84928bc33a2c73545c79f3a2a4c81f45c58526183427185e88b87151c11045ab8e1a0dac05c8afb0bcd0a0e2e185ab05060a4c4a045c38452064479e8b0c8b5708a40db8b0d032216ac5e38293051e40045d38497175e3f8a2d5c5ab037e0a0a2d5c5ab0b8606fc5ab45c3851e0a4c2f08b6704ae265a2d5c1c7172915a630384fc8acf159c6898e1d06d239622b3cd0d06ea0d7c70b450d96aa0c5a285c50b1e7a2caa285cb39178a0b845f18b39178a301c1848bf50a16102c20784110632143452d8a5d06622252286cb39178a0c245fa8c070632142c20584110a1a29ac1748c2707462952286cc070a1a13dc618450d96720c4c5e2450b96722f1418985e30ba213f2284c4910a610fee71983671c590c7e18f8cc906ce331a18fc37f06d236ba08ccc1f02dd04461f981431ead042e2a2839681ef1b2435c4037881200dc07b84050216159c2038b34806f042c2b380f7006e147c2e38409022204642e1840707f21c3c1dc83c10786293c5178a5f11b608e42848922822b143c777410b8ace352c07b80370a3e17142048405022a04442e1840707f62964518850b07c215a4534850d1446299c528892504e20c7c085867911ba023411380ad1e2115a61ff85668a1b054c46e8925063e2942285c40901ee10142b38d4b14621084306888103e229921fdc03708c6159c1fd8d4b01ee00dc2e28409022a04442e184070ad2142c517892314c2293c28f831f11b64364298450b806e142c287850d0ace0e6c093863c8ad3159c2b483fb8c060fec2104569806e159c29686092099159e201840901ee2792284c08f0766416218dca110b4103de2b380f71202159c3e386a30a1203dc2e785cb006e147c2e281150222170c20384030fb23ebc17e85ab1cde0c6c499852d151a29cc090812f1df2182c2b480e914820c7c47347d988c600da2b3c6a301ee00dc2b38faf0b5614c23e3cf390d4710142018a03006e118c07b86030d46154c284852d006d1a8e07b86a3080a101c2018a830c122a12351c6a301ee173c01b840508062a3c2b390ee8d4703dc1dc89008a13) (q (ReplayFast.packedGroup 6 0x1f9c13883f50a42430c38d47918ece005c1f8809b0ede0ac415b8e6919e60d7c70a47578f221dbc226843d05620adc1d2874710023c34296445388a61d9c2258445087a11343a6876f002e0ac415b87d7012e023c7348cf306b233ba229c76f07421d5c2298b948eaf1fe43a583a50ead1fe61d38b148edf2e9c3cf8b5707421dbc8308b548edf1dbc1d090d916a91dbe5d3879f07c20e845d7876f07f2352c1ff87f90f32202c3f180f502823d9c13889e8975f2e9c3cf83a1074a352c3cc87e103e21cda5d4c76b1cea1efa5d3c3a10a8a41bc2ee85cd062a13f422349a5934a0dcc1ad8dd2973b0ec45ce4aaf955e1d2a3c8c3a307521f8a2dfc0590b7d1d0e0f881e9014a1e643a18a970f212e861d98aaf0fbd2e761d7875696eb07c40f48b74972b2e543ef83ab0e952e561d183a70ea52dd6052878a96cf0ca43c44b5d8f3e2d5e3ce83a30f452d5615882b31e0e0bba5a6c285051602943c14b4985660adc5864b15875a1f8a542c0c11dc127463ca85050f3d1fa60ce81971a411e5e22f903c8c3302943c445678c320aea04ac095087a3b2a297ca8513a102562268017087a026c04a85350fd21e7204ac095002e026c3ce8b150b661fa204ac095056214bc6ee8b030d1a195415882131bb914be04a852f089a005c21e82b1056e1e5c53884d30f421e7404d909d0fd2159c29984590a8a05c43cf865306761a2c5818e128f2f1d7415a82b70f5209bc13887970f322a8c595cd4b080114be04a82b1056a0adc3ae8b150f5209bc13887970f322a8c77e82590a5d2c5615882b50d43134c18b465f802e026a297cb391c35025632f8d2b0d4202546a082b51aa60ac46a3844d087a06fc6b0849715fe164c2cc8d630a5e15b45958d38812b35041588d471452005c0118ca7012a03640698d39053e2c52350c65f037634aa32fc2b51aa6015c24d86a10cbe06a40e581cd1aee3482350c2b51aa6126c02b82b31a9e1a8417b83191aad2d0600e8459203e05ba32dc5ef0cb52cbe6a0819f19112cae13482970f322c9630582a0962b0a5c3cc4a7f8c123e1233eca7f032219f2563c2b1056a0adc70183671c75297622b84b71d2a1c1a50ac5d50b9615d23f4c2b1056e32d470f87b59a2a0da472d47778f6a14143f8474787424342339c0ad165519061f981430bde0e8c7b38a150835106615982b515750eee3a285790bda03cc09e87a921f60c0c3ce4259962a2c943b840a58eba1e643bb872f0832243c05282590f2a113400b820b06520acc15b850515322b1c09f879b0f2e1e7c3ba88650812017414380f3014608ec1d6864084b30294487872f06521ea43cb80a1051204fc079826f0f36102402e861d0c7220943ce40a58e5e0ca4052805d0f350296487872f07c202943a2844d002e082c3ca810d82a209040558a5d04410296194810d121e02940798796821b0acc15b8403080e10243e787490f960eec58640a5921e04fc19482590dca1d1408680a516822cbc3cd87e90f450436144861d0c721e5c08687a884b30a24107890f027e1134009843d0896111415982b70ce6191404f80a5031a2d045a287470e9a09641cf81a50bba07625a2caf10f3d2d063ac8af10fe12cbe052809f0f3e2cae15982b707760e623a8c75115461d1a20cc7990efa1e64302827f054a047c3ee82271262243c3bb83ff0e5e04fc1f08329089a10f4225844505660adc1fe864308062d04595805d08321d443aa88c50e8e3a342be85f909ae3b541438b2e883310643ed87e10f722ad455780f50bf20a1c7444419811e0ec420c4643827e1f3c3df87530fbe102402e828701e62d143218f3e968b0acc15b80a101461ec63d885050fd52cbe3a686d9073e14e43244b2b85660adc3db87cf0f9a1d243e48e8d011e0ec43e5905d0a0a1eb2398c7310a0a1ce2403c5f52016105c39383a915e21ce23bbc7770e5d1dfe3bf88010bf2201a3bfc5f30bea1ff23bbc7990652243c3ae870f168a2cac3bb8b2f0efa1dfa597c44d002610f4222860509a6414c3ee827f054a175c2de812103ba06341218532964b2c94402477f8efe07bc4044777962a1df43bb4b2b965606ec597477d8c1e3b323bbc13f0efa04343bb81ef0f811df631d86db1e561df40f787fc968b0ac415a8317099e2d043fe832f0f9d2d0619683310fa12cd63af85050ecd2cbe15a82b71f8e0f5c09485d703b52cae15a82b71f8e0f5c08e85cb0549168e13785a2964b0f9c3fd46238be6188a591cf811e552c7e302827b20fa3bda58acb1507da0fcc3fa4b158ed60f943b44b1196220fd41f987de96231d941f7876a961b02b41cc4afb877a15162a2906e95e721a46ac4af185660adc575c0ad077e0e6256eca29078e111a538c2b5056e160c538432989da0acc15a806506512b1e0228774957b0ac415b8e571c360d9c72f4abb89c20c822dfc2b3056a016c02e85be955f0ed41d58aaf0fc615143eb4ab585660adc05080a3153d2abe1d083ab20de1f5a54fc7af0a0a1f5a2dfc7c90b7e1e2254ecaef1d82021473c4a998486151c110811f1d792a3e2bb8f670bda148436390728a2f145c1a74a8d8a7608e47f58ba10ab12a267358fc4950b09c447f49d193a223fa53ac1510c1e090475d486d84da21b2539c8fd131529ae7058e4f06fe340a47ec83d03d2251a16bc2b305ae404c47e449f893a) (ReplayFast.packedGroup 6 0x10043fd80f5083d151643285210ee20adc15a805d0f862a8c3fd80f504b21004225837f06ce190c226843d0a5a0f1400b82b10566107c18c87910b420fea20fc771006e0acc15a86490faa1fc4194832306421e4c39f80590b9e0a2c09f8f550eb2151435f4259a1f6112c226843d0a5a1a8412c82b7083e397212cc05d056a0adc12c8b110bd5107e2258643089a10f4296864506321a8402e8865002e0ac415a82b706c23c5404b86e90f6e2a8c20f46e985620adc78a83c5157a036c20c8adc8d43113421e852d078a005c15882b70d421ba41b08abd0b423c52374c3c5002e0adc72e8e5b06f6168468746a1889a10f429683c5002e0adc1bc836706fe2af42d08d0a8c8b0acc15b864506f20d9c717464585660adc71883611c69107e20f833b0f99107e3ea87310f961f3c20f8af10e91112e321844d087a14b443282b105660ad415b844b0c8a1a8437485210ee23c941f58e151bfa0cec18c87f10ffe1f52374c2b1056e388470c83cb0ed20fd479246a1889a10f4296805d10ca0ac43e187bd0a420fa47104645889a10f4296805d10ca0ac415982b5056e2a8c4ae87c30f6e14846ff444b889a10f4296805d10ca0f1400b82b1056a0adc2258e191c2614843e18771154610041e180970eb2023c677444b889a10f4296805d05620acc15a82b70c8a37fc225866f88022a8c3db87bf0cbf106439983310f81112e1e282b1089a10f429686451c3e0ad41598dff00ba219400b83f90c92112c19d87690786025c32f875088970f141588e1f089a005c21e844b088a1d9c1e180970e9a197e0478cf68c930acc15a82b7070a1ffc33987310faa1d8c83f87488c8b190c226843d0a5a0174432801705660ad415b852106d61f0c55187fb08020cec3f887ff0ce61f5404b87ac8c87113421e852d05620ad432190fb1c0d107e29e841e8c87113421e852d078a005c15a82b70c8a197c1bc8ac706ce0dfc321864919f9197e322844d087a14b41e28017056a0adc71f8e4106c20da43218cff0c9316842004645889a10f4296805d10ca005c15a82b715461f0c3b0852107ea390c71f83f906d21efc67f8143012e2bc43dd853b1cf5190e15882b5056e381471e83671c85105e2fa84168b430f0c04b45598a7a08b42ac44db85660adc3dd85050f55135e71c85991bc9017602e875c883f08cc40a43d78af2053c4364255878a0ca420c87890e6e1f8420f84d91e75017602e87a9056a0adc12a83e116220fb41fa87db1f8e0f5c08e85cb084d095612a879c87770f1415982b5056e3a243ef8f390ffe0c843a984d51e2d0956137886500ba0eec226843d00ba14b42bc88650bda09bc290866f0b421c5c38283c50222095400982b1088a0adc32f8df105020a5405284d70eee0a9c0c7908f0f19135e1e282270ab50176538805c899714ec374871288a7219415982b708a5017602e846985620ad41ff86a080bb0f1402e8469012a133415982b709961e6446e878b0dc6047c1e485dd073d132e39d81eb0ef511a602e886508d21d5c265857d080a180412a828705620ad418b83e109ae17dc5d486391ef6192226bc79905620ad426583170ed60f8420c878b0c861cf2234c4cb04aa21941e2844d089617d426b87650e9e0f9c36d863b1ee239d41348095014a1e6437190a50fe606cc23481c889af0f8c4328e830bea10642be8405050e0f1415982b70c8a10943b187670a0a1d7c26b80a50eb6136c32486d90e3a0524578874089af17d426b464587c621941e2874f0db618ec3228e75014919164328e8308321e0c43285f5050e0f14322873109b61dbc8014645878a17d4143853d2006136c3cd405d90ca0acc15a82b70efe01743f087fd0fee3a0c1f187ed0a0a1ecc322871b014a1e3c26d87ff0fa11c6e1e2822d1d7209ac3b6464585660adc74187ed0a0a1ecc29e8287078a400c3b6405d8f4201743d140f98676413a02ec77f00ba03e226bc22d15be3422229c53b0a7a2a7a07cc57d080a0a1c43282b3056a0adc39b8e8307c61ce438d853d01f2192436c880706561ffc39a40f989ae136439a83290e55017607c857d080a0a1c43283c5029a0cc420f86d900ba14ec746845280bb017443244538c92135c26c8b670f9101762028b75078a107c37286d9029a0acc15b87870fc6192429c839f013e191402d805d08a51f8e26b84d908a71cc419484528f0f0f1420f86d90a7a192426b84d90f0e07c4052478785660ad415b87ff0f0d1eb618c87ac8faf0ac415b8e0906fe39223d8cd0706ce33b23d6c2b1056633ec1b38cea8f230acc15a82b719fa340418c8cf88f17054446e474f8bea1d3a3c2c227220d1dde2268017021a3d747fa476f85660adc29d853d13a11d5e15982b70a7614f43d84753880e10143f34751856a0adc3a8473185660adc3d685050f951c6e15982b70e6117ae55187c28a8b0acc15b80a301421dda229c2b3056e1e14282878a884b0acc15b853b0a7a2cd202fc4db00bd0f161d083c516921094557842507420f145a48545173910961d082b3056e0f141cc811f0ede41bc2e68425169215143a98ba110010f161d0876f08a60f1453f8b5c878b0f142f583a50f3917ae1e28453002e1f8c04d8756878b1f5c3b384530ede0e84226843d056a0adc3c887eb1dfa054c2128799078a17ac2e5860302821fbc1eb87f10a5a))) (q (q (ReplayFast.packedGroup 6 0x4c7684469802615fa054c0130151029e00980a688a7004c736401980260062228c01308a1113627b8abe889730ac6018bbf17e613dc848444796c22192222c597097110f637a862d169d011e22b80468517050c14544258286196a064c2330191107e14a852e84eb009413a4419877a43ba142c44f0509050607d8140882f160c8314413881617121fdc0fd21c500de01b8ae2878b00dc5d843c1806e2aca1ddc03718090e2e01b8b6e871300dc5c44383806e2d62194c03716310c7e01b8c08856f00dc5f542b5806e2fea159c03718150ac601b8bd6855b00dc60042a38026072c0c78f30801b1014006428b8bde3ee2064c3b501910a162a58e9684ab2334819423588ae12ca117c6031f3d032e2f780ca82c300dc5cc405980b21cb40f4818e80b31e940b0816500b108462e78fac831f1dcc3c0816302ca3b1c3d281ef0e59031e02280c6828307f4133410f908220ec1d4883c820f008c22d866681f33c9c5e640a593e20cc442d409f996a1c843a387b4812b0fac1fa83f11521017e13789dc80bb050c0a0813f10ed014e4bf88f712ce3dbc4c14013878a025402983c10f461e741e2809500a60f1c3a2809f0bf2017c009879f01463d2c3ae4059899e072200bc53f01f1004e029849100a60f1400983c70129004e00980530aa61c9c3a187548027004c1138053089a005c222820b00ba151c02c80a50165027e3d3849100a5017e57d805280bb1dd411787948027004c02cc2350ee9004e0098765044e004c02c805c80b7187431c810680b30adc15a8aa305661414029879900b2182c05287a90f421e0c3cf80a31d762d341e281550f461cbc2f7805b1fe101763d7822f0ee9004e11380590f320adc15a8aa30566004c28287a90eba1e843cf813d01ea3d9c32086cf0f4618fc76e82691049004e226822700b210f429a80170172025c05280130562111415b8209031e32c43ca82110eba0c7c0478cc480b30a2c3cc40538eba219412a85f5021e014c02e83c500b21ee478d8a710dba1ef435d805f1e9608cc35c84da80bf043c02e80a10146136a02cc2b7056a2a8c432810f00b208e402f8865021e0a1412a85f5078a1f6c55a8ff10b7e1cda02cc2b7056a2a8c43282550bea043c1e280a50546017c02c87db156a1e247f8805b0e6d017e43282550bea043c05c805f078a0acc15b8f1b0dba1c147a58f49013e010c51483c9073e14e42ae42a380a61e6413d8784821f014c538805f021e0a8c3ed876507ce1f7a151c2a307c60fc43b442a38ed60fac3fa410f80a629c4432810f054609541e285f50e3a3c6c0a687288547017c43283c50fb61d943a787de821f043c3ce411382a20904151410f855a043c19d81128547181413d82a2855b2d143a2410f821e1d12145c27b220d043e5a2810f04ab017c3d1410f821e044e0298a710f41043e12a828b0dba0f1435d88650a760e2c08986d90d8e0f34194837f0bea043c04f83850db618ec382838907060ab21c4c3c501290e0e02f83c905da089c00b809b05660ad43c880e502420c8c08487628653147c43285f5078a1aec29d838b013e0e241c287050d6a017c15882b3056a0adc7098383079202343eb83190aba089c17680e502420544191877885171b6436383c50dba1aec432853b0716044c1e7857b05620adc39b828b1c120cc419687e108321f22145c0530b26116c2b34255878a1b74432853b0bea40ea02fc46900a70ca4029828b00be2012029c3290ee20a2c40282550f3a014c226843d0a5a005c15886730eb2025c04787b10f210ca63ce88650a42014c226843d0a5a0f14194805f0772393a194c7a305170f1443280530f3a1ea41f784170dba1c1487d85f50aae1dbc432425986760e2c0898f5a84ab09543ce8053089a10f4296805d078a0ac415a82b704b238447248e4f06c20da472987b105161edc551840085170acc15a82b708321ffc1e480db15b909663ce88650a421f5419484190f261cfc0f4880884ab1e74432864900bf10943ce805300ba219400b82b5056e017c29087c30fe21d6455187fb012e42cc3b8405f8f3a014c226843d0a5a005c15882b71c2239241b480970f610166142828b0c31014e02e8865056a0adc01b825908a61ee43f28aa30bda1f6c2bb80530fbe01643e4832d0e6d0166194825505161e22029c2590fca00dc3b282b7056a01743dc8aa30fb603d41f6857710ca17b422983c5084a1d2c55a813d00b21f2402f8789014a09c411c805280bf0a2c02f4059827a2ad415982b506520c8c3c4805905160eea12cc44d087a14b44328643089609642a28413083e0fe41fd83190c921e8419d879e884b418422343fb86d20f1400b82b105660adc1fd85a119f5107e225841306d2151412c8643089a10f4296805d10ca005c15982b5056e100455187610f7e197c3db831919f6025c57887bb0a761c8a209c54504b2190c226843d0a5a017415982b5056e38c418c866f10ca107c22582b30a8a113421e852d056e38c43218319078a396c12c864907860adc00b80971a1e008c20988650bda0acc7188319183a0f8402e83f90bd615dc21283cf0d8e1c442cf86851da517ae3b4808f0ea110962f6803705660ad407a85770ec61d04212876706423fac26a8ffe883f0acc2a2844d087a14b415b8e310c860c6412c805d10ca0ad43e187711546) (ReplayFast.packedGroup 6 0x3b45688ab706b618ca096c12d008e06740b582e9155a21a4096416b808e04b40d088690976007420d8bd108ba05bc329862502d60b945d2900f173602e404e8ad889770ba40b5c047025a068404a850b02d621a41888bbe8837011c09681a108361d8425d8869177d12ee25d80950a1616bc38544bb825a011c0d08761012a142c205840d029210042c9801d0816103c172856b079202e44348bcb17562e945d98497063200ac25d900e88370e840b5c0470186089c099812501da1d5a096c047044e3cf40998125154204b40768759164d04b679e8aa105d22c3c00f80950a16102c206831508022cc42c9873115fd039e57390b4808f039c023812d1e7a05aa1f3c81b160905ae58d80950a160c445d9845f0ae62cb45728bb5217e2ff45688adb181a206c5b84047808e05245588f3d162e0254285831102921ce45d54149812a0c34285404781ce025428583111e7a0b940238aad161e2e94015806d02d5011e79e804716722a82023cf3d025a039c036857305ca0e8404a850b0816103c2088739162600ac18c887f1106221418a853b0bea15745988709008e1b840a4841a81cf039c1f38761177d0f9e55c8f3d164e0ae417782c7163a065443440e7825a0f9c0738ac30ada1db2073cf3d154204cc205840f024a1d4454d80e706ee00845b085e70a0614043a545e79e7a179c55047518a3e2b3455b850106ba1d943b08f3d15422ab401287508ecb2b3455b835d0ec90f9e09683e70edb21943b2876b8816103c3b4c3af074a27ea3b2c40b081e1d8e4f883a913d91c9e177847909251c6621d84928c432c845668ac887cf154c2b684910c4200743b0864d0e4e11741f387190a4a1bfc32a875b833e05ba393c3e717a119365e0864d17a22be41ad8acd184119365e0837306ba2ca456c46338816103c4f889ed07561d5a310cf3d012a142c59b87330c422b245668b2106ba42e41888b0e8c433cf4099840b024a104404680bf01ce230c46488cb06562c6a1f3c19f1f1904b609281330c4202340728f3d161204dc207812d081a19341f3863305d22e0c3938b931e02154c3ad464d8c9a1d845c1464d88be42fc5c58ad115b62e4c40d8b648c433cf45848aa7003a04dc099840b081e04940968ad30ec618cc3b283c901720ba45c182e5170a18840cf900e8c431884326819f0f2d1d9e00e902e8ecb2b4c5668b8b003a154c2b582e917262e0c28090bc8ec72b345c58f3d16121d845c1835b03ed1d8604a83110a151d7e42d89f303de254a3aec0950a16102c20684008eb742a427f8501069e2e2a3acc0c30eaf102c20788c511920e8c4634755846e245a3a9c4c109f91d465568f0b15851d3e24889fe8e9b2b6c5a9474b881e10345528357156d1d2601a89f48e8f2b6c5bf47459032205c1d4881c8e8726e44c643ed87da0fcc1f289088e832c8480b8ac88dfb133c24942dd88f20b72332c3870e6e199437e473f833e2d0239ec35717b91cee12382808e73067c4344737870e0b3a39ac40b081e111a399c5010a06189e3138b208e63125c24c8b1715ee2c02397c40f081a2db41ab8bec8e57103c2068b7b06ae306a313cadb160914360e6865c87cf02fc0608aa6812b0f9c395872f012a0d941ac850d05d20b841758133024a10342088aed17be0274076856d18063edc18c8449060a2fca2eccb6d16e20c645b5450d812a0d841ac8731177e1cac1f084630ad614cc224850c812b176404a85d107c21cc42dd872b15a21ccc5dc837b06da2ba40e086268e670bac3958ad10e5e1cd457482e9013a04cc09280ed0e662b445fe840d08220c645f6856d1f620c1239ac72b0e5e2b445cf8bfd06122fb418c82df17b91cce1708bdc8e63134c04a472b8ba217641f0809509a616d204ac0950e5629da04ac40b081a025439883e307d224f2398c40d0816025449b83ef12691cbe39783eb08161034208892507e2298a397c40b081a104449383e312490f9e205840d13e227bc1f389048e5b0cb4516472b881627c4206872987ca27ba393c133024a15ac78082ed01c91c8e02780188e4315d4223471d87d2280a38dc3191719189e566840b081e2ee46098b2108be009415f8b7905ca15ac176868d17162f741e48ab70c4e00ac05c81a100951c66280850317722b6c5b44717875e3c6a388c245072a11ec7be818b1d5e03aa33bc6011f69096638c86770e2e1aec12c46e98dd2293c4c083b1116d1ba6459898d076625fa367c1e503d6251a35fc3b3076229b2283c6bf0922141c47083a911b5141e1d585068d7f296c46f849121a50abe03a8369055d1ae6231856d17751a96197903087db242c1f68a028d431dcc0c781e10e591a1686d82248ce7160c81042f9958a39c417c466f814e039a333c4630a69197e247848908a1196e03180188c9308b414c464584ce04e40e98f4c8c8716cc28790411ded18fe19790268c7711ec0b184630aca3a14771862d895211420e7c01b039d004e0098a588a53004c29444c580261312315c0131f9116e600985b88c33004c5b1458b8026162a2f7c0130d4917ae00988028b8b004c86f45bf802643a2242c0130909150e00985428b43004c880457f80264372261c013098515ee00990468acf004c7d444e5802613922a2c0131f1514fe0098fe089d7004c275453980263eaa297c0131e45136e009862a8967)) (q (ReplayFast.packedGroup 6 0x5da289c4dd0ea5143669c81911ae1142e69b81911add140e0cb819d1a3d13260fa82088967129c18244a18b3a12e224fcdcb1b6616746e6444b9ab635642ce8d3e842b162c1ee40fb81f600620bbc1770462085221ec1211f0d10d60f5895e878f09142a383c70bfe15d4244848f0a5204e42738710886717bc2e044319fa23dcc7ad441186da0eda073c3f501cd103e01e803902490226044851b0bf50d8620783611a1e0de4677436186c20d8c67b440fa162345a206c0651e1d04462bc826f0221102e1468a99042607d431643e592e60f944bd43e792962194116894e8017002c322435780163cb21a0c00b0c750c6e005906685ef002c24f40d18016034215ec00b21ed0abe00585128553002c77142898016258a109c00b099107ee0058fbe819b002c06641f980163e420fac00b0a29020e005808282f7002c2c0417980163bea0a4c00b1d9d04e600584b2826f002c7424079801601e2096c00b0bd104960058138820f1d0c4c040e78bda41a204ac0f30af20c6a03ac8d90746235a023c04700ea25fc1d5897c80eb0ec48634047915a22bc1d188b28027002c802400d89ee1cfa005c00d025a004c59c814900162b842e8812d159207140db80e715ea2b3c03a845709ee1432009c047013a036c04a8f3d00250256023809d01b6036404a850b081a102c18a84010b262b34096810706b621a40ce8b8a820f04b40128c2b182a2bfa009c00b025a18841ad8b26801b0034096801308ae116c08381c51ea230e2083c0950a160c545984013808e002c09685e300263bfc2ef820f01ce2b2431082bb0d06198c3518b0500fa1712073c0470bbe178c09b81b703b5004e02382e700ea004c79e8b1280eb3cf457e401382923cf42e8812d162e0aec74f866a801b07dc096400b8292003402382e700162fe45f480e703f1002e092812d00160da402382e700460af4341868d0c2a1aac318801317e62f545c8873717ee2e1c5a1874916d9004e0968023001601d41b482bd0d1a18c404880b9008e0b9c0098b9101ce2e142b6873481cf04b4005836900460af434186ab0d1e18542e88387063207d41574013825a002c1b48023057a1a0c3318615024a118c02382e70ba20ae409b8bdf0cd62d2c0b18eff08f6177c10786a316ee14447a8801308962c9a005c00d008e0b9c09680230ba20ae407384571da61a0c30a868f0292041c5688bdd17da0c64335849703ea0bdc5a3817900163bfc1768b73042e10445c58bc11509041e0a4812d0046039c7698683001a2fe461081070e8d039e00680950a1605ec2fe80e715a20c2c60d417b801a04b4023817b18422b6c5bf81070d060d040fcc2ed185d041e03985d1001a011c1738be906321854331868f0cd607d45a8810703f105ee568817b183507d621984310c4d05ee04a850b0b5e1d720bcc073008e0b9c5ee85d10c2a198c33581f9168e041e1078efe81cf17f45688bec801b0034096845b00460dfc31982c0801b05e4096845b00460dfc160868d0caa1a0c3478615008e0b9c2e880950a1607d4006872b16d60c2c230872f055219ac3268b3b02ca128423d845109fe42a42a983e704262c12006c12d08b6008c1bf82c10d121bd434686310d06198c07380470086102c207840d0a06206c0398107186a1b340fd90a90a4e0a240bd813d0bda0034392869505162a0a0fac615008e0b9c07385d1012a142c207840d03ea0d5c3958bdd06161cbc3358b47006a27d45c5819d1e7a2c820bcc12d08b6008c1bf82c10d061a3c02382e7087a16540ae849902f20524154c5d1081e10343978f350bb20c6439e4179825a116c011837f05821a2437a86830cc61a3407382a90a06206c0398c352152149c21a82890bda05e400686950e291656096845b00460dfc16086890dea1a3431886830cc602542ca8503103601cc36681fb0a4e04f4338462785ee00241664595887a04b422d802306fe0b043468655025a084c37081b70c4d10f6096845b00460dfc16086890dea1a3431886830d56039c023804300ea140474790b5217e10f415790a9027a165439246e19e7a2c02326c74d16b517f604a850b18720c2c5fc40e781ce04b401182bd06823a441b48125082330bc5688c1281cf039c20885531e7a17f2208c5d108161044326898d12f20cb442045fd8d1a18c42fe812d004602340238b3715a22c841b4874101721b841768b268dc3102c207888c8c9b039c34686310bfa04b40118f3d166e2b442b5856d16422c9c5c88b0881cf3cf407343e788ce1bf2073c04705da04b42fe87332152154c22d86890dea102c20780e7164e2c844468adb01720f9a2e8c5d1024a300a319c6890dea039a2fec8690259039e096837f012a142c205840d01cd17462fe85d1070e2ff42e8812d15a22b3456d8c0d16e22b94281881b075a42a22fec04705ce2f622efc0351e8517462e885de8bcf09c42fe45df881e21943b589ec8ba3103c42e895503de12444fe44bb876227ea096c7610259106e7518e9a82d70cc44ba412d808e04b41768bbe825b2ecc02382e7025904ce2398434825b04b45d2864d16fa0c640a48baa825b011c5688761177205245d582e7174a1c6c5d9412585da011e04a850b02d6011c1888aac808f05ac0968ab9008e089c099812501da1744205840f0bbe1c840b58047025a2ae41138133024a) (ReplayFast.packedGroup 6 0x124404186770d42268433581b30c421e2c02786011cfe037c12580670f1908963108fcb20c21a84246852f09223d841f3850d020e1f0c285842506e60dd42878cda83671a840418f3d0cee19ac17582e705da12443108051006617040d981c904fe220412989c3150e1ed20d9c6a1091a19dc29784dd13421244310848b037606cc7898511044a426458f8251138604742868429088d020e79e808283fb0db40fe40f181e21c944c240f19c36387c1be8cf0819f1094665835f1b75020e17582e7091a121c248862109161a84078804f0106177c12680d901be033c00c8531095a0c74125822504020974093431d8d42183c3718e7f00ce15ea12ec1c90d4200b400c8085024a0c6c18e86e30496097414044ad8d4206ec7d1824b044a1e342b38067073b42548008320849b03c408d82ed05ce0bac04185df0c4203c47b0849107ce14347e5906107ce177c29881070a1616bc1b987c2824f1a84256411b8c1e3c7a041c62101e2013c24684870922122c35084e31d6614fc08d80830b721144093824a83fb0dcc3b2412784021dea041c0f109161884759811b01be138c027853f091a121c2488eff042e3acc24581270526188424586a1035e074c22880831f4d049e0a081c88237138c027853f091a121c24886a102363bfc2dc8e7d08a21e1403e86191f4d046e054828503fa114414088e881e31244078824f024e1b8c26e860f1cfe0bb46a580f10f5e177c17582e7092218843f98ebb04f2047c1ce81b3049a223408d85070a0607841968770849b1e8c286862d1b1209344348da4849b351c6bc8e0b049a3662093c0f10f5e177c17582e705da124431086a104a2270c028800f0b82143409386ed07f20d443e18531134910961ad837519a5049e17682e705d61ebc2ef80f1092209444e1850d0d42188402885c11f12223408d85070a0607ac0f0832d134d03c63d785df05d60b9c176848d090e124431086a105223e74093860f0dc6352c26e852f213e1f240e48fed04d20a6c1ab805101e204a4009800f202a2bbc8368447013e1f3421247d1832232dc81a8d8a8f9f351c0c88d788f9b266c0f0885a8f9313743e48fa3023a42643e5c1ff03651f2613c81b2824f1ebc2488253024d1f0e42587c2824f0a442ef86210446049c08f83568f5f138c3e4450d8a1a1eba3e4c69500a11f0e3e189668b5f16bc69e47c3907207944a2442592fe260c21288f68f8318347a947ab8a221eaa3dfcd57033e3252054c22120ee02a23a2c3650e8a38623decc75033e34da2d5c2e50b5505060a082808e23234c38847bb9a5e067c63647b99ae2066463c47b7810a04923dac7b5111a1eba3dac4470f451ece1f389591f42253a02fc05f138d15ee2f2857a8737114c1cd44ad8a5e12b2242c059090a15b478940b1802a02c23a1cf150e863cbc1b047b1883e23d23d7cdbd10d234e22a6c54d0259131e1488601098e13f2145c26f05151eb63d38c4b0332346a2ddc6010b75130614884fb0982130c2a781f504491eae287808a8f53138c23f47a78322067c0ce8c5a8a1734c40c88d6c8a07140c28547a5891a11423bac77518c6064462a47a38fd214323d0cc79033e34e23cfd0250c420e723cec2a91f6d1e6e2eb85ba845308a4554819516151e6622b90d7096d1e560ba818902f308a40bc47938aa22a4c28247919fd223da3c7c353013d1e3614880a90032049404282248f130fc41f788f8857b0af487e84508ea3219411d8237118119ae27190ce8af715ec00c80830a890cde147812483270c6419b81931e69015e24d80570632406c3354669814e006403c80e887cf0f9c43282370cd116de30085b6898f12fc26384690ea11e1e2a78f7e8f0b04bc090843d05da03a23c1c47b03763b1a3c0c12f097a07723bfc2e71f3a3bfa3bdcfd31cf91de61a38a8a8eef153c11244ad895a11423bac19f0332348a3b9cfcd016214622c6c58d0b12197a12ecf43003209740a04771917626ac4d8476f8922094a3b6c5f30ab91dae22d845f1afa359a3b2c7251a2d15d62ee85cf0ae91d8630c802d01051d7651f8e928eb3162413347578baa12b42a7458f8b1e40723a9c1a3032e3182083c0f9020d09762ea825d04491d462a7812c8e9b00e40c6474b82f206323a3c37b06fe35923a2c37b06c11d0e1b0837f1e291536472854d08a11d064648233137d1cf6414887311123dbc447407580ea0ec41d38a408e2328643888a4682a302740a881fa8e6f020c77a47358e6a0dec1be8dc28e6b36fc1bf8dd88e670de466b473194f62a041f9892c8e5f24fc1f7893a8e570dfc1be8e1a8e4b0dd41bb83711c41153e2a7854b08a1046e08d874487bb162c2f583dc894f129c096472192de387238dcd311a760dec65047118466236237ec0290dc301b476446cd80b218042bf85b68bff17fc2db4695801e1712346c96d075225a21a4c3490801029605289f28ce3183c79b45438a8604e2326c5a9055119164d783b5117918ee30085308c6701f400c463190b6204404788208c5b21944ca88b88c4f17ac1ed46218b9a177427e45fd83d204622fdc101024917a62dc8450845728dc1158a1a8bc716742cd8e54886b219c21a89dc8bb307840f589988ba321340ef88768b5f06446b945959d4605ba2c0c45908ba3462294c4f72071149e22983988a2b13dc22241778a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0a1d1c50f0b8a1f0a1a7c459203e05c2157c97d115a0eb44c040ed855e0d3a058c3e5016211ec3b180eb1d5e3d0c0c6848d050a03b2064c0c904ce31b40368db284cf221c1d18893074a22720c2c4e307d103b635081851ec902c624880b107ca046c076875681630f9479e874304ce02c417086211f96041a133c3e5023603b63b283e681630f9479e8743091a099c07680eb0c420bbc0bd80b084cf0f9479e82668163041c058809a84cf18843a1848b0236041c7b084711dde3ac437e82630376099a37ec7b105021bf2136c7590376098a064c26d122a0ebc06446678ea631e46b880290ccd1d4e3a987b88dfb36cc6b58c6d1b621bf46da46e192b2257c4798a2b12990f9624883e48ccf36f46ea86e11b91153645581e5114d0f962a687570cba3e6408e87f304d2183c3ee8487091a1a84310848b1d661b8c73f852f0eba2a4c779818b05de02cc7e081730a36061c184831107be25643339093106201b419683e519391d7632e909f04611d5e6ea8c791b9201b43ab8dbd0e723cf469c475785c205cc6e28187212e34e23a2c96d03ca25222c8c19d034631422a6c487088e1ba42a682e102e61d122a6c6e9088e1a8417782d91e7a00643a1875d21e911f627184ac87470ebc1d18896857b21943b4875682630cb44f840c9922e0322080c00f0201048e63a80bf19a104562548590815b02b42a682bd0bba045423e40ed824604c407647658c423d823b1c1211eb11d5e3b18864884b3e0421241878f42061c0d187a08e970c9c0318f428e8b1d0c7ce879e8e871eb43d390228b8b171466583771b851cb60fc84508e33119478c4667916622dc4528a7911610f4623d83d082030404207421f8a9e087a31fc0b31de517de00f8023187d17161b9837519b516e6231849286a30d44240456795260bba1ccc48f07311206735902521c90e662b2856102720aa433343979d1639ac1cb8399090240920c3c19d18a502d62e381871526062405a90fc8a1731ec2cb8c7c89ff0204105435789ca0c82064c0c9144a09bc52641fd83fa03c2136c35704da288451e443386fe35721abc26d04e209ac513435590e61cb451d4351877a3e721a5c3b3115d0b6e1de90e4844b0abc32f40c9922e2482041c0f5079900ce16982da805b3c1401982eb1e7a00b2019c6a10066020c0288035019215942b68719054206ec7a284ee819300cc04184a6806701447e08f3d0066014401a8f0305ce0324176811f21ca04842a9808305d61d7c04f878f1dea0d4427f8541202a42bc1a5855f04490d2e04182ed0bee09242ba40338e8a004c17380c905da014401990e5006a0d5c781874501060bac3af809f06a20f541e98317037e1d0a064c0511f821d5c78180830c560bb4175874b00a200d47818121023e020c315860705ce0bb417580431f3a170429384331eee17342ee835508c2119c2fb85c51a96142c31f80c90f9e0d2c33987d10ace16e46b1852111151d5e3a280130e8a020c31582e705da0bac3ab8737013e020c3af47579f3a17042e6824f1d7627fa3a8c5eb07bd1d16094835687b7162c1ed42338bba1d5a118c865046221944a5823311511d0e0eb84ee810302043db40c98192142a1bec317064e0c121b0c74306c20df43a246379b6e363431b8d6c851725341458958846308ec118474b9dea0eae04f875e866f218440883ab10b9021684d8511010a020419b82068bf70a3414d82790bf51d1e31881ef14a913262b684a68977067443444a78c563eda251c4a3094d082614684c9040a12ec104472b92020c12392c83112b60cc44ac4719810627fa259c4b31516084a145c95f051623ca38bce1110d23572352c9e72206216419588608cd3277c4f8832b13e519763a888a9129e08e4432464584261d2a316c179080113be0f1895b14ce20c20f1c1e303c207bc4cf41e390c6078c42244bb921e13ba112c4bb044a18b40c88b39008e382a25dc16b014a191425d87cf0fa2329c8548d628c8b230c352881089770e9c25d462d994a35748548d44846308c445f42bd9eea0af2064c16b019218b231fc6e911de07bc0f18a448a572a247ec4185835e061203ac075008e07b4295442388464002316c96113163f7445a4423884612aa217c42f0cb118ae22187188bef3c0c2e281e68af703c459c8ca90e8e32aa136c913125e09b448d450b8af6142a064ca5f11fa032441981e9128516e62dc81e303de21422dcc8a303c226d22d7c929105a0cb449c434ba1020d2c2bdc57b03c607bc427457b93660784450434b8696078c0f78849109a211c822880e8acf078c0f78849065621321a5c34b03c219122acce0b1672355a285c9bb132105ae41f8977107e18fc0b5448389ca0c9a1f4cfd50a7d06160c28450878f2a4c24182548523125c3cc425985220f1a09ec3e904b1031609e80c48a0f0ddc39544db88b22b12261c5f70ab10c762fb831c895b3fe43154439887216e224ec6a109b510960a18eda87f717d438b43038d42130a0bcc58707f505d60ba817885af0b5c872415d827a0c0a02ac15d00a9031605180c486bf115c32e431d875a2a32144c3eb151d09760439104849b12741444083899e020a112cd751b0a42a465941b39a722ce46de408385d60b9c17686a10106180433b89a11cfe17943358f3d0366013c3c5824d044a034c0338668849b) (q (ReplayFast.packedGroup 6 0x7d408a812c85f30f2c17c45a38ad6129a2c8c75918bd033e067863c8b1314844af457b8d923a4a2b3c3d3062d15663b58d488a9f058c01f801884bf290c48f408184be02020efcd29039a347a0d8c1b1039106e60ef81b88a97177c2b344e99a3a313c0c88c5c85070a0c51a83310e35134e44c832d14c113464188951065a2562098c9df0262216a0eccf650e9a0762267c92b127a0cb441744c581b200b2260c8d111a90c2e2c887bc855f0c2c15744299efa10a47fe44af8b6e25620e3c865135226720a2c04f0cdd038e0e380e280df051403740e3899e038a0efc5d914d106e6418885703be2112071c31301c612bc0dc8ff513fd12be26784af0626038a257c491164a27fa24ec1d300cd110616e82ee847311042e2871d141d08ae11c822a83fb0e840fe426d8b1209b2031c0631f6511c613d864688731a8421c446182ce18ca00ac0150ec1102e21d8772851f182c205400b851e002a16bc3bd05ad05461468150837300b40dc84d106261c9a220c63713e10b5614f8018847308e450b429f85aa0caa11dc2a114620a7a063c23b018d109e2d78471066216bc34284708697315462c8379189d06e617480e303723b744ff41b9805a038c26884d3095e27fc150829f0b9e04841a581b903b613ba1a5c2050ea9030606080c3188502ce221854b01650a8e15184eb03b5081678c8742829b0534832408181020812185c30b13120e9c45b430b874a0d2a169cf79104621bc135882e849b0c8419185cf0451091e1b1836f1bdd084616984e9064106f61928a930e5104ae2728e6e820b04ac525899281c711843508105005a0b9c07189ff051a09341088931048e18ac7788d4b1e7a036421381bd0615109e7a08ef1095e130427781d7121e3f140d286a50b4611040f78452883f153c125432b8cb60c9a17bc5eb07bd0a2e04c839a85070cac43c42658a7a26f2101c49d04061cc2082c1c7020a3b5c4ff42298242109a108c5ef1f9504160e284d3042204141238f2108f20a2c1774105838e01640df81c509a6118413285730ada15c42b18489020a0bdc2ac84c4820b0a0c20f81050d2208a2132c1bf08c23bc474081d903cd08460e282110ae615b418a809d0af61d7a108c1c7037e3bc4790847904ca0bba0ebc1d7042207622acc75703cd0fb61f6886686171274277426584ca093a145c3a10c563bc4257828b0dfa0c2c2ac877486171a84230830b06ae1a9237ec759206e1bf23acc19903223142195c32b10ed1d4e0f081ef135a1d4a3abc2ef0ee609523aac6e9051517de485882106622432145c4ef121e0a2a2dbc7890b6d15662ac85f68e630a8c0eb472f8e621cbc1f883f51529168e43388611042168c42a475383de07844d747359d5e019c0fd4733807607722a7c54f0aa11ca6191832100c642ea34bc1d9093a075c2ee85d7054601f4761441f851a0a3c02f422984521a5a208cad508210cae195833110e1017e20f805f11fd1c6e1978a328d0b0cac41345518d0a092a132c3c90aa20994282470d9a8a35d40ca8c908dfb317459c8c488d2f0a0c7c68b0a8d230dcc5d141f983f23c822c1ce4b1c9e0de470545178b06145a333cd431672377a31bc72913ed17de4f8890507e6134c4fb45c587c62c1a2dbc79112fd15662ac83f107de134c488455992160fd42698a0e84cb39941328ec089f7021c86644c18e4a041c2ac44718b5e20ac197892688a72434509826f139911064f28ddb03ee34fa21bc471096d10a621b8441088629f43c3434f892e0d3a1efc58b07bd01062488040868f1c3443243039ec20f9a058c5f51fca17d42ab40419e7a1d0c020811b06060f9c26780b107420d1c76389cf134206b40dd80530f621ecc0368c6c868f010408d834686073d842a58477060618821d6c69709710b0e3aa842880af0de42cb80568083133c79e82c30082183475083478e8629a2161c2a70081098677a87c6822b098408a40418922010211ac95f129a256421288f2812f12641a74057846a0b0a020c0570082197424384fb08c213e43508ebb023e1304118405781620104118903f07910106267804080a720d441e881f1085010605882e50c42123404b8041075a1a840e081bb0f5a015c18683c908a6014c1cf86010cee39fc1a34053870a114c029839f01321c6c434863680af1eb402b88691b7231bc6e0869100190b3e8538856812f13c404b8db91ade31d46e6845703321c1c43486871a6e1bbc0db8e991b1d025e1d6866705ca1884350809718de31f462d8c7107920e1422982cf073e185404c86830bee3b4a04bc3ad0cce0b94246848700da0f241d68621091601043508453073e026404b830d0b761cf4743873519961ccc66d43478d421de4297409789161a8418b809708a2049c21c81b70f5a29a204bc50f068e16dc2004041812e183c24686a109fa14bc75d811f02420b9402086a1003214641e4454d89322aaa238ce95057d10a6196891887cb1c0c2ab42359d2a08d202bcd331a4a34dc68d80571a690eb626783a1016108b60f2822d128502c624880b08447153440640b1844602c4306831108410e8e0b98742844702c44e7809701620a9c2149061023e18844e185670445025e24680b10c1a1f4c31087c10a2639fc350852f05de0e8c04b8773001e0b721d1c0b10fa6273c2b386670d4214bc15383a3019e) (ReplayFast.packedGroup 6 0x2e404e409380020b9c158400386de009400182b48013101c2018ad702fd000e203840306b60edc20284070d821b14355868901260cf2000c00305660a8c2048407078a0ab418f8457057e000415b830d07760db415d81c30d0602e430a82cb004e0142001c2b3054610242028407062a0c3c1e282ad07760adc1b68003085a10ac1798d950591000e2048405080e000c14382cb00120bd215fc2a3078a0f0422b8fe70b91065600e819502dd0006204840708ae184c001868f05961a0c00042b385da0a8c1e283c1003e172434986150d3a1a0c2048405057e10b422b82f30c9a0c7a151c2eb0782172418983090d260c7c15982b68357101c20186f70356027415a86ad01720d6415141ab880a101c37b8b9701360ad41c5807103550ace34e8612838710242038403076e1b0436286150d12070a0b0c16105660c7c17d82c107060ad41fb83c506e60dfc156803701322b0406e83c11e7a0c341c48329056e184c34c866087ef0c4417d438386ce0cd2160c2fb05820cd618883c485830bec1598161063e115479e8329004a0b04341868f0c260c3415b42fb8566058418f83bb05f60cd41e28be50da61a240bf836f9e7a0ca219ac3bb05f6058418f82b306120cd415b42fb85660de41b783c505d20ab2092c3d302490a1e20484070d361a3c30b8683038711bc16541bf88ba0a1a0b0c2b3037e1014201830f062a0c4c1c182b7078a0eec17d83790d3e1a3c369868307ee05fc2cd832903860582326c30f056d1916367896b03c2269a2e4c409080e172231fc4630ad6124a210c4210a6117be17282e904ea0bb40204421894e18042f242298452120a05ec3ff0c060ba4210405b817602f402d428d89c20bf47c94013851a004a25fc28d097d13e614684f881030a340404115851a04520fcc28d03f1179e146873481db0a3407645e5851a1e72056c28d01590e66146839889ff0a3427f4101851a0402251c28d094517561468644844b0a341124543851a150a207c28d081d0c6e146831a81a30a3406842a9851a0aa21a0c28d1d39033614680cc83eb0a340fa417b851a05ea0a4c28d029104e61468138826f0a3409b4079851a01e2096c28d02590496146812483ab0a340ea83408ba7100418687508a0f0dec28340c18182424a2c2c2c7215916061f985e68257170c87a4033806604aa2aec37306ea0a4a289c1b9019613ba260c24b0196093a13ac4e11fb21d2a006c27519ba338c0718ce70a26338424b84c119460bac0068c408a2709d41848cdc898309d40b98cdc84eb144c620827505ce337a13ac2c70a26310413a85df1fb209d42898c4108f63bfc02c82ed0aba16043358491098e3b2c6518531098116062898c4119c6038c67384f704ea00b477f8f19048a2c9486c816b13f20a0a2aec46708c613046514275995e3cf4651802504ea194c34580e31da6339a116c745045a1a32289cce301c6339c39c8ca3003e0a7c24c81b71979141e1bc829289830ae44f281f6840706b4101422b84561304470443788b210da26fc4990c6d127623d863e8817058c29784e301661ea21e7c65b06450e5e1cb83c6877b126414f43a98ae60bba1bec0f10a0e07f41bd8e5e86a32fdc1c386ad05471b0c1db429f89ee18da099c2ab02650a3e233872680371604652801b18a10a2e2cc8104800b00140b842878ca21bd432980210a021ac436441d9889207620fdc28d03f509ee22b8e9a8023004414f414f84f6161201cc039093905360a7814c84cf04a41be42658d4e0a2a116c23704590766227840a82cb059414741c78d420a8a0bbc3bd06a1049e44889db05fe12342f740f7879e03dc7f5411b88a20c0409340cb81c6183c35080cb0a2613f431084df091a0efc2058450819729d4338860f02362a5c49882790376071c0718269044e418443285d31ef6219413280cb080e05da0e3c4e30f060762065c9c9120e27ec143857901e6032a0bbc8650bda071c4a689b71396265c1d48176838f21942f682651ff61c0c2ae810704ce07840e345d3941e257c4e28a010bea0ea40bb8ea1134516de310908a8b0300740108c4285270a4c62385811e7a32aa2c0c5810e7233da2c0c0e30b6e0b8467d8d070526311c2c081731955160601585810c9916de1498c4702e6067c655446b805619ba21bc0c30342019a149cd0705d633dc1498cab08d6346422b84f7036e330424c8e99086e1bac7398007039607342ef8cb888d70a4c2358caa85270bac59c8cf6844304bc110874c843f3c64303821e851b0a342f285d30f890a36149828d03cd132e2db88de84370a1c26541a98012009c0d481cb031505d62ea85cd02ea086a364c501170115f614383eb099715f420284ca8d7f41841294691824204bc074468588b21d9a087c841107a043c1da908b101919e610786788cdf067c754466188ba00740d0816e8c9b01b4754441b88b2106c13a464780da3aaa31ec02b00cd18de22b84368bff1734307855089f3103c87a42df864239bc17182df1ed50e4602c85fe824b0e4409244bf8c02118c2d284bf09f2193439645dd8b9e17741dc86608bff16fc2ff452588ba05b432886f50a4a40242808da88c67173c3cd4067803a3fca018c03100cd086e10d81888bb3173452845c586260c442de45b78d7e294a12fc91d04bd16be485808f11910e461c88736822b))) (q (ReplayFast.packedGroup 6 0x2146de8d390086061c4344085808601266e4817318f20b846e2802b1a7200740c3806d0c8e012421584590c3e375430a82c8807b001c7a14013807a43d405780b70bb602a40678085002612f438c862b04c227cc462885b12a627b43118864819f00f425e847b1e86063400380b7139e0f22054c491007a11ec0c6821d04990216097811f0152087404240a9807a11ec0c580cf0bb600f425e847b031a0ba405485b9049b2a644ff40cf807a033c05b90f4819f00f487a80af049a406425e811f043a118c00982850ad6033c2e78ebb0816287a142c21d097a102c78c40138bb604bc08f801284a318c447681f114a9093623d81630732108210cc2fd112106ce0108ee481f7148472f40df9fb20e72064cdeb010f165c6f4402f841e02e4128400b89c61a54005853e802b00bc23981910231002e01680cb000e1244350848d090e002c3a480c90bd1002e071848b09c619dc750802d000e037c243801501961a5406c878109221a842ff80fb010e002c14040fb811603ec1404015805a032c00380df09c61a5417580e309221a8429f848d090e3a8433b8ecb039206bc22880c90a620052064c2010495005676585d9083e074c00a400781523b3430785cd09c6001c0d9847b01923f5410c8f7e81933b34307800709220f9a003c00701523b34300860f0c1a173424884e3049a0a143b18e7d1eda39ac7e5828101910a167668007015218342e6849105ce3f2c15e424d81523b342e684e31faa3dfc7b0847b04330ad43488f65035e138c7ea86a1050a1e920c9c07d07d1001e0548ecd0c02183c30685cb0b9a124427186a10326186c6e4824d04323f547bf8bbb1bae001c63c8f3d00da061c029400785d63cf46de8d390a7e40d403e8006849b07743b182eb04673cf4286421988f60f4477f81af035a03ac2288fcf0a621bdc28e419381523b3430785cd032606ce24883028327064c0548ecd0b9a3bfc7bf81b3172e1a420d9c4e303261a840548eff1d9a17347bf8f3d05d618043078f6d056e017c7608281001a37bc6a08ddd06d207da0c9c0a91d9a180430780e309c61d8c7b28f6d1e7a06ec0c387b1191235046fa8de708b21ce43238ddd05c2378a054c0a9005a3b3430780e30922197463c8dd51b92064c6de801f053e06cc24c81b71b21064e0548ecd0922183c32e8dc9005a0b847ec8dc503260c246e3419398f201b427881930632364441b81b7030d02a6766849101520b8430685cd0d42170422340a9805a3b34307860d0b9a01041778e6b007e08640d681d302ae02a414284fe84333b34016804108f60bbc2e580e30d420e5c475848d0a36046c73241018202063203bccd1000e332c03b8309199d01de0038ccb08ca0bc410c8cd706260bac1748cd9187e03ac66a82e1082a333418c8233049a132c54382a10b2e0a4c5dd8e871986334c03b83cb06b20cfa150ca5711c60ecc537424da1c225d446f8045110508ce0318321049a0c8c350801909ca04a409785190f5615d42234219800e0c446654007843213dc0038cbb036e2ce46504007800e08660718cd8800f001c65081cd804a137a003c219187e038c66c8457093212dc3758e730c6e001c0e581cd0bbe32b210cc01f038a0ef466c419588b206520b0c08f07e20582104c3af20e9078e07d800a838f086430582091d7604840f181c7152e00b41938a931e7a1d0a10cc209038e233430581bb054108260e3860b04863b7c29582431de6078c0a485730d42071c54b802d0abe123c24484190b7e162c79e867d0ea60fb4595877483c7071c27084ed03c5071e17985730922352c54b809d038e2a5c0168f3d0e8e08ca0e3c48f0d420bcc12190f51de6003c104865f035e071a104c2f30c16090c87a800f04123bcc4878a97091212042b68563091e3cf4071802d1d6e0bd410c86a505f5086687a8fc1001e1d3410c86a1005a0a6c2fd84f90b1614741e987470ebe22540cf8c4485f7072459781a508a607bc42a882110c228ac43342f5952e288c0f7833685e72a5c0168f3d054e1244352830a846708cc61d8191187901e603c854e84570cb411542e39ca2166472942cd9c8a393c1b58d028147028c82542cb89c23ef2164c2cd06320c1c6e342c18c8a174441e400588ba140436883cb0df21bfc3558655000a0d0a15fc19d1fed0ade2e785cd005a3d847bf803508520ad603e853e8567420c45442b18d420062156c3d50acd0aa622c80668547116c862425b9cca190a119c19f0332327a109c1ad03cd059e2d8816684170bfc1ab42078ad214ca0b3c27d0a22082c13f81bb040e02bc007825b02ce084c2368309017a08cc11084e5031e0c6c0ab846d031e42ec1ca8532842716cc18b81670a22081c2d98a9d1f6e16b42d382130b4212ca0fcc6a10a5d063e0e5818f09d5016e2d285a9097e07e2000c00100b50a1e000861c844316b42d3812c83fb118405441c3881e0632078c1fd01e20df42838d108357138c059847f008105862fc8681210d024e06a81fa806f085c3ca40098442076c24e400388c60aa4228400180020ab417281c2800305847a8832901260f04001800106ea02fc004400180020ac41e28003080e100c18883bb06e20b8c1e080bf076e1b0418983090d1e0c7c30982b6800700dc001833503560eea0e1c0010561000e00186f7006d000e01b800302ff) (q (ReplayFast.packedGroup 6 0x383c6fc8d4508b20bec0558e110396067c3258657030235d432986250cc605fc0c18573049e083c10b86591b4d060e6fc8c910056073c705417f802a32440718e0f1bf2351422c82fb033e194c312802b003a3a9200acd4501c6383c22c81cb1bf21314676802102fe00546ba417f805a3bfc181824113fd05ee0718e0e828b1a8c704404d833e013433780c30056382c1728df882770b94705413794d60acc708837719d904d6592805981c6123c02c812d9d96072202cc05905420694071813b072212442b98135026e182c0a2809f044a13bc48784ed1dae04b20a2c4910ebd04d609a809c827702ac592413782e6124407183110e1e0b84277890f1fb22c940e4856d0b8a0694096c6a5038e1b82095c6a505ca3f6208fc09d0549037e12c8136819f02ac0018041000e1272056c57f0b7502ae2b684a70ada02ac06780e0815715b429880df015a1804065856d049602ac35085e51f623edc757812a815b118c06f80cb0ada092c05586a10afe1804096826920c2121c11380030a3e17947d88fb709c61ddc056850f023e3df40a28eed142204ec0bd89d70f862194794825f20ad05ee43282990cf61c1415e855a8257138c08f40df81be15b407084c881bf15b406f827f0a61037e2b6825280b740b4815833103fd000e2d180e3090e0ba417686a10ad604ac224851100b606ac31d800280b715ac0bd805a816738041a78d4480b70b94059827502561444174805b062e060c0dd8079084502ce09584490a220b94174805b05da05fc18b80b305fa037c270826704d902ce0dd80b30845060e1e1870f0add05fe2b5817b971e0382095c46303f2081a02dc6a10ad6118c172870b00b604ac1e18a070c060ffc18b817b0c7e3a04315860708ee08840bf417b8d4215ac02d82ed0c4205ec14f84fd0a2215bc0d5412b8d4215ac02d812b08ee188431f412b8d4215ac02d82ed0b4618040bd829f1d42143c288812b09821e4c28983c882ff08bc3018229060904ae22180410356002631080088167010476381bb0259021604282e1038902160718c7d18ea31c41028c6f05d2021412a8c7b082a02cc636859d18ea13dc25c86f10d520ccc18c830918e502ce1028c6f05d2021463a825518f610546388463022231a405980770dee31dc1ac817f06a102ce1028c6f08c60444634825518f60ba40428c7101c631f463a83710166316c3328c770a1e13dc18f89f303f21b8a059c20518de0ba404680eb04aa31ec042837118ea004c174808508c604ac0598ef3000e3f6478c90e10cd102ce0c185c70166170c22380bd0a5904ae23d818d031604ac003821e84ab081410ec31118dd081615c81c5838a31d46378c7301c631f427b821d04f507161878c7d18ea13dc11986a112b6071423181690f4e081423d80130ad615942b082ef0a96128c0ea82d704a905c675181708637071c50f42b38aba29aa152c34705660a4a0e9c1c7049102a62c980a8836313cc8384185813a18c403b415582aa3aea095c013025505d62a0851c824711a43028eb4823b12442f78e7f0c1e094a074c1230dc5038607180e901c201e428940e19e7a072403c86a104a6093c30782a50dc6047484a81b12131020622487ca80f33cf404086a101c607240d78ea11f2a1234243877d09c61e04248803700f20c24188831b0496017c7ea83dd04720af46f9407981021a8407181c9035e0a7c7508f950606121c3be812d09c600dc177807900be27944ea407983b200ec399807901a303540ab40818d42038c0e481af053e3a847ca877d025a138c3c08491006e0ba4172840d02ea074c12980d101c2061425584fb010106160e481d303923a8418b840107a602061a085d9030a02020bac1c9091605d473e80610d4212ac1868627069a11f20bac3170c5a11f2096c509006f1a842668601090e1b3479e81c9006e138c0d78002806f0c8c2668f3d0d4215fc3008175006e04b409181b88647133479e86cd091a121c2428601064619dc3108fd702461542191c6a10872138c00140e99dae1afa027c04f0d42029c30c80e88643428c430431f8f86001c50f431b83b22cf218ac20f1cd500ce019848283ff1d0443241b183fe06c414f430785c22baa181c2ed001503260648dec828b1a840a240a3874e028a0adc4591d3104ce0ad813283b315240ec42fb803a1d6a0b3c1671775020609480808023003c008411b8d42046a10fc43f043d020608e80808457204c1158710837b0bf40de42f582c6110c0c684490a221e1a179c19d18990b2622e84591ca90ade6c18da1208638da15ad0d901390a8625284a902910a7e24387a4850b1c844b78cf506ee388a141c6ef0a29098635083ce84b311b428881f8846731bc0718c7d046606dc126cb39189508ce6328c6f08ae13c474c821d8de21a2c58181c59e7a312a0c3c00b0bbd04be27184e120a9048e2e790a0823f110c21d818b0eed044628881670a6904160c48eb30495033e0b386b88183424c0608122816f2084433885521f20442057c14d00ba247a054c53121f20a4a042c08518f202a41758dbc815302a40718dd48153021463c86a11b9213dc0548eff0bbe00b423d8035000e0b9c3578fd9152e239c213828302d607ac44d8f6f04b20412054c2b9046502160548085038a3752042c0a9010a36f400f81b71b22126414f8dc88153) (ReplayFast.packedGroup 6 0x1ba201ec00105d2007601e802901c600fc02180ab007a000400c802901c600fc026859d1c96010c7a8849f0b3a112c00e82eb192d007622c816d0ca618942ce80c3003a403c1708e28809b164c02690e1095e37a2026c0e3007e24cc021c02f010e37b201fcdeb1c9a00bc72885930dee14c472390e106b227c41f98904807b0c44000403585d20002017c5e305c500a6000801900523abc01782e91e7a355c1758c95003a00d405589f50dee43d47278dab0cf2391201ac2e908ca43d401a854703f900d623d803d092500be04e802f07421bdc1708b0c805f0274232802f0aa60e8478c87c101f100be017809d1d5e219412290f4805f219401782b508da04440b1847b0ac20b841cc8177093a063c0238eaf05e900be1d08575142a11ec17081771d5e175487a85cd0c12011c5cb8f7e805300640008027804e0bac04e8f3d01720c4c01482e905d61d8c37b81fb02a20b8457581530e9e041a014c2e91b020ba46ab8c950d0a3932013c2eb01563cf407186f705d200a42a9849105c2256c0858027005e00d401f8537072a2cca01acd55192635fc71282c9003a287401a403f92aa0e1c6a68e2b06ba149201ac4730bfa11aa017cd571b02389c7278c951c9a391416481950a02192c32881330dea12c4291402785d200a437b82e10216154c232802701563cf42278b970a3a16342df85870e7600bc6ab8e4f1c8a14944aa833b12ad00be17486f702160ad4023402988ca009c05580e30dee0ba4014848b005e2e5c28e402f88ca0ba401480e303f213f45cb85fe8053009c0558e81005209e413f8d4b09de1a5c0d286e08053092c2a8819303cd009e07184770ac618842494019800200640b982eb0052164401386f701561194071816308f612f40178719020a085c2a287c50916131c14e825301aa0a0475781e2805f071c3a74029803200040138029013a00bc1228eaf21e900be07087188053000417581730b21009e1758173061500660008173004e0004014830b0b22006c07180ab05d21efc01a8019033e310c64d815906ee192c32981bf0cc618bc6498a1f0922022463580730cb200bc04840359d66071c38c40198616006c2c882e90f7e329462880ab1aba02fc00c83770496124418d4019841e085c00c402985d60002013c00102e6009c175819f0616164462180ab1de6326c107821702b210bc6354027994a0bac185859118a2006c05582e91de635743df820f042e02fc00cc15f1a5900566ae8c9b0342373a000c001002a0b9400c89cf000e01e40e0800105ca005400c8007015638444d0849105ce32446a2819f068d006600082e51c16038c1738c91002a072c23c8019051e16e46a28e1101de00740cf816f10ca192c2aa86571b72009c6ba80290ece05f405c87d8804f00041728e0b08f200642dc8e1105ce32441478d45033e21942aa8db9003a39ac762820f1b4e12d4038854e8033038c7078015000211e4350848f003214ac7e288cd09da009c0d781d5036a150c0b28e110516376a00cc00105ca0054350801905ba00d479e8026806b10e40ec865e804f154c6a2800105ce32440cf895b004e36e4735802b848627fa013c00105ce32440cf80e31c1e116400e816f0ca219b4329862505ca382c061804d033607c46ba8315047d0066013800105ca382c0718e0f05ce324400c8e1101563d446dc84371a89006600082e7192200fc6ba8199002a003c398848f0406038c28f81bb1bb604d41c887b0802b0054113800105ce2a4c02084ee802b36e407180ab01de384479e8d4500020b9c5498c911aea1c3400e82fb0052194437a8015017200641d080bf19da2cfc01581e712b6352c0f48a73023223c40b083b5124500ae1d080e30c42124413282ae803304ec00040159e7a351407180ab01de00041738c9115261d9c6ba4001800213bc00080150156006401580351922131409b87c2806b010c177402b8032032c01682ee80333cf400c80150ae602ac07186e3214a032c1768c911a8a067c08f4019800206e200ac01505da36e400080150bbe35d40cb80e30c4200b47b080cb1c163f2c3e082c1092208b4087401585de038c6488db909e2383c0018e11002a119c6a2801d0cc2193c37780b2802b038c02080010c421274779847b1b7232440d184f11c1e1a8400a8451092a2d0479e8d44802b038c70780010102365c79e849916823512000cf3d1a8a37e41558bad002a36e40ce8019005a324400e802b01c60bbc707800308b2384417d804d201a019c325865100d201ac05d86f50cea00d413481bb1b2e126402a800111e500d66768d451c1e2eb46ed82970b3209dc13980f301320a1c70486390da2042200cc17b1a8a11640a280151b7206740e58df90d4200641768e0b01a637e40278e090a4e0e1c4aa40198d42029c05c8db9033a33b415f864b0ca2195c33681811aea00d477f82ed1e2200641078e0b0efe01c411e8f271595051600a8db901c6383c05c8df91a8a3244015819d055102ce2228e0d016500566a28df901c6383c22c8015192200740cf802b05f6194c3128ea5002a05141d48252828b05fc67681cb1bf2351400a8c91033e038c707845905f6192c32b81810ca61894331801d052a243c75981f309ea0ea46ba8d45192200746fc88651e320bbc106900f074202646d38715028905fe00a8c9101c6)))) (q (q (ReplayFast.packedGroup 6 0x1ec846405189c2004402880d501af0b841848aba81ab038c270801100823d0c08e800680cb15cc0704009813a0ba417680dd0082035c23d8eaf013607ec5cb818b00ca04bc01c800881a3245416982c30f61033e0f58a48819b052c41540c98d421c8a021c6a10085030e35083da81831a8409140bf8d420a7a05dc6a1041500ce350803281671a842e940ad8d42049a053c6a105a9025e350841e81231a84195408d8d420bda044c6a107bd021e350822481071a841cd40678d42085202bc6a107b9012e350865e807b1a842c540378d4217aa01ac6a10b7d00c635084e4805f1a8409c402982e2136a012c52102b900360068f3d189900366428029190200940718c8d005e31b40558c8f001a322c15182830d0d00360148c81190a038c646802f18da02ac647830d1906009481a800d089a0dcc1b38c89190e037404c402f805212ec64040298626323464284f708b205a464283110612322c6418e9b0de21bcc36a8655005e323c055802918d900be0ac800d05d21bdc6448247190e10541e58bce8053313464282f30a520c246414027804e09fc01b87dc804f26840dc40238a4214ec1d28102803f0ce404140198032283a00dca3910fa0cb4524401993d60cb44334015948221d41968a2e80173cf4011801b003e005400c800b01c613c48658d5d1ab634fc01385990759008e00a8b390031006e00d80151e7a00a200dc257002a002c071848b0c420c2c2c8801b08f6062410b80e90371007e00a80ab003e3cf4185401f8156000c00380150bbe3cf4281401b882601e200ac0150036002c07186cd0622024200dc2eb003e002c055801a802b000443480e3002a095c6ad40158002007c00a84f10046000c0178d59194a355c1868375052200f2017c00b08c606dc071812c8047000400f84f1005e00c40118599075a3cf48654023801613c469f800d036e008c2a68d92806313c46ae8293036e008c2a68da2805f000400f8257004f10cc652401f806a007c0718031000603bc17680011e7a00bc37886f30d1619543cb8026805f002c07184f104f612e4017830d09ad00d6071801f00023cf401a4031803e000479e80e3006200d64348d5a8063007c0008457006a0c3479e84f1007a125c13d86f10de61a2c32a87970062009c00040319aae000427882e7098a2aec003879900620d6c7828d5504ba033201ec8691aa100d600f80011e7a0054579401f9e7a005400580e30d420ae417582e9007a0c4472586ed09220b840568d591ca2325c4c788651c5211641da863c802b002c07186a107c20054000801905d202b437684ae80371fcc1748007010d005600a83e10016038c00d800b002a0f84071800309161bb42dd84ae803700bc2de895e802b0f8400580e309e2095c00d8025003e00d40178015098a067c64c8c9b06f20eb200ac257003e00d400d82b907c207dc1bc836d0b060bb400a4035815600a4185401f803e006c012800b01c613c40068d050b3a0eb41b685070006340a00fc1d10037095c1f0800b01c613c46ad844b003e432c00d8ca4803f13c407182571ab6002c69f84a10de21a2c014830b18a202ac00f82a31ab900a601680d905da061c281401b86f60eb2005c02900360234071800b1ca21ce464c802d017640d41bc8d051f1a03640ce8dcc8017006c01481bb011a13c4005803500961ce4633404b804a13c424c854d0e7e015c1b68c9b0006325201acc97012e367a005c2ed003600a40dd800b0bbe0094278863710d212640c88d688053006c0dd808d0382038c2788d5b1ab234a422b84991d321bc43458029005a029c65280db1aae0db43cc402981c6356c22b80278e0e314200dc1bb011a070407184f10002006401482eb003600d405980671ab631446528d59017e0c246a8804b088a3574055802704b2001c37180868097038c6ad8d2909321bac3788e730c4a1b5c0ef847b0352012a033c0b3011a0704071800105d600a400d84650032122c0dd83090112341464c8e51017e0dc41c78dad00ce0b2406f816680cf038c0448da11c6e126c0b7864b1ce60adc23d81a900cd022627884590b2a0222059c03501c6000417581bb038213c47268d57192a367404bc4990e7d02360dd80b3012e023407184f1018232646218c67039a00a2060c0b3033e0c444348000816702340e08ca50052038c6ad8097037634a424c84f1038229746284097811a038c27882eb038206ec000802d012e356c6528d2901b60c340058d510bbe077c1af409781c600b40dd808d061a025c0598d0501b6002c28940b385d6000401280b2812f038c01682eb000213c46d08cbf1b36036c20d800b0bbe35a2046c4f1011a0bac0e081bb0002029c22f830d206a02ec04480970de6368c32a80ab057e363a05dc0e31caa02ac25d8dcc812f0bac04b40b389e2137a053c2eb1a52038c6ad80978932000401184f10c6d023604680e309e207040dd801b06220c3400080971ab6349c31b409781c613c40538c99012e319a053c739000102464af802f805e0322044ce9b02b6366a043c0eb0182088a013c0ab0616000c00380e30c42033c24e8027018203ac45440818af2039a039c97f12e20cb441c40719f320a0200ec01d0032257a035ceaf1dd901a606885e680ab3d1c03b404d83463cf417940478b5e27c2021c5710542089201fc04705b6) (q (ReplayFast.packedGroup 6 0x3c0098019807a006410483ef1d72008200cc01b2112133a009c227001e004c00c80cf113d006601e89d7002b089c01188648027005400981eb1125004e75c83ef09a5003e039835503d61cf2003c00920c200140038487091a00440058f3d004e0bbc0098eed001e01d42d580730032030c11c877480330c3401a400f800e0bbc0028491091a004400c84411e660d4c0078ef50892025a00cc02700124184003801905de0e4c01540198012004c7b5800705de418405c800501563cf4071855909221234008800b062e03c40398019070a00a45498f65037601e2014c4e90cfa1dd415d8415082100662208f3306a6003c3958301012d004e00382ef001241840028491090e00442608093013601a401d807f1d1500263b78004800f0014248825306120ba43e08487091a009c18880070472015c0358066800f0c4400280ab05d2124412987c105c213047ce80110016009c01f886500320af407d4005892200940028003000d00160128007000a0184014400580c23cf40658025000e0ba402083a1000a138c01380130802002c0de8009087a3d947b681bb01a2013411a40138196009400382e9000a009c0718013033a068c62a8c5718b20d2c3978597046e28f2009c025000e219400480cb004a138c013843d1eda00ca002c257004a001c0048025000e0ba402080130742001406584e3004e10f40728f651eda054c0dd805f00a61eec0274005800a0614036800a805300e41e44021948e3f6c43d400d85da001c0124005801a06ec002400d810231ec03d8c6f01c631f4632807d189611640068077061231cc0258c7f0dee142c17c8c76801b012c03e8c4b0042038c63e845918ca020463f850b0051001679e804b18fe038c63e808318e6020463d800d189606cc03b80050dee31da041c07b061231ba040c07b043901f603d817318dd01ee79e824c80eb02ac04f40718bda14ec05186b707c9017602e85e113b1017602e80618c1a3b34012405d93ae002c42b832d0662276400889d280b327c44df8a03002e27ea02ac26f0101014607184708013038c004404b81560212024c0e30915010e1378094800b0d8c002403f82620044052403d80ba053406680ae806b0224200402f9426243421289cc8003009400081a5035a015400884d10015000601280011eca01840908ec709c6038c79e83d113ea072429c807080030094466801d02d600bc0718035003a14c401288cd02d6000400e8865039603bc01e85891f1a356c694849905761a0c7398049034d00f60b58716806b0c442988347095e394a017c02501c60704096843b13fe243c0eb8b5f047500ae16c808306920ac2012c4ef004a00740dc80e10fe500960158941006a00bc0158025037209fc4af4035805623ca017c02b037209e44a64025805600bc0f4895b03ca0094065803505823e6c196801112c900d6015802f03d2256c830802581e615e4015801d10ca09a4454802512a500be418802b84d200740dc827f04f22194289802f03c22154433882100562042017c1b90a260074432827904fe09a447d8997134622e4015c57901e61f34012c5ed0049007624884ef0e9e00ac00e805109222a5c055802f0bae139c01a83ab166605d4025403580a202ac24881c712b62a5c015801d01c602643af828509ee04da017c60b00a2090c0a480590536243c244848f007a040421c808700a200ac00e80ab152e124404e83aa805715cc028401d80a21244015805100fa074c017849108ca007423a805100fa02ac17080e300f6092448780c1009d00be028807d005d0076028807d003a00be2af8248803b007487a807d1f8211940288563003a11ec017857107a2052401e811509220ba4055804305c21e0403e81730aa6074c03d803f1aae393c1668524803b01442b8843909220ae40b982e105d20bac03e8fd90f0243940ee81211cee012c0fa8087029200d409484ad011600740b58669038e01d433e407d89222a5c4ff407b9fb205aa028c4910e9e1f7448781c7054e01440d280558e4a1b82028c74f054e071c48787dd092223340b5804f929a01264af88f31646256201cc04905d20bb40208487009e014401c80e303123acc3d4801307720b94310839f03121d340ab81c3055a3db4080403985d20bb402083b905ca038c246848700223a4c2bd850520da146c01e84dd09fa183c180811b062e00e40ab812480a708cc036873d00a6067c02a405180920ba4176804107720b94071804f091a121c248801100a23a4c282906d09ba13f4307865c80a3002c07181891d6608aa024c0e3000e02d4028804105c2012430685dd09f9012600385c7009e12441188051000e02d402080490922013c1d186e880a300b4027c3bf000e02d4028804f00821bdc183404f877e0b9c069804f15d501461df80e301d60b9c2db4033929a25644af895307ae253a008c07d00a2004401985ef01d500ce02880ad092200cc13a83c703760382019c07d0066112424682cb0922138403d80a6806712340288011017e00cc05d82e51ed501f6165805100221244270848d05da061c1738f0f157602443c282ff017e01ee1258201012d014624880510596094a008c0d71dbe1834300860f01aa172c2708011056201ec03f807d04c63cf4059805f051a08e433340d583763b7c30786010b96138400884610562) (ReplayFast.packedGroup 5 0x1c7c1e6885d06720b445758505009a012483d8852801b000c430885b075e00cc07185f30aa60bf4006831707fa00e443380b707f62a8c36e86f70e0a02a4318889100ae2172006c03305fa018c1088861075e154c15c82c5006e019c046841700720f8419c886707f643e436e86b50701000e2f98553066200f4019800305fa084403189f1001a0ae4162803700ce023420b83e106721bdc50780a921f2011c44882df13f60af4018838102f21acc13086b70b090036071803313e20bf418b83e107fa00e4507813f21f2010c4e58aa30dee02a4023889101fe0d4c0dd858e800700f4019800321ce0cc4007400383e20174198803d13f6280c07185f30aa60af44f8833b0006147c87c8a0f0c0a11c401c800d07d6086c26a84d909e603b44ce804b1cb1000e01e833113e2154c15e805d13f614ec50185f300720fac02d8a0f00b2000c389903b0d95000e198803d13f6280c4f8833b0aa60af402e80e31396053c028825b0006396202cc03d0662280c4fd8553057a27c401c805b141e0cec29d85f309e6155c2be870913961af47f580590226013202dc3eb0a7617cc2a98593027a14c4200859f186606c201ec1f100b63ce402f804f0aa601746a58fc307420274298803d118a27b43118952807b013c2a9803d00c22824484808f01510186308804f00c22444500853b06760314113815480c3154c05490f9011e01c4483403d809e00f4467405b80be013c19789eb13c2016c1f083f91206278c4ef857701ea0cec14480f704e2230c7e1805c80b71c3c02d405fa0d6016e0f8805c80af14ec87c83a50aad00f604e855301520274017803c80a702742a980a90c62164c029402f809e157c01786310152219a017c04f0abe00bc029c1ef023d013e54383b91fde027405e83ff01c62a1c301804f000616d428b8360809f0ffc071804f03763da40908a87140e000c75381db0f85013e00e83ff0c06038c31985e50b79013646488110662009a008c011003500be01f80a900350016002802e809700140954049800a016a020c00512b500fe0028a54807b0014128403b800a084a01cc0050bed00d6002875e80670014352402d800a2432015c005138100a600289cc804f00144654023800a27f2010c0051415006e0028a12803300145024015800a218a009cf3d039100460f88866801f0014190400d800a273442a83311395002e00289fe801343e421a400793e600162488007001a0012003c005004e038401680cb019206ec024814109810016002877d004900162488011000a009c0049061000e0e8403283bf04d2089c005800f003200f4009898712d600544c74013844e))) (q (q (ReplayFast.packedGroup 4 0xbc400f40058046001c1d783fb0dba1aec00b838d00320b1c17e80ff12ba0ff4002401b800e00540158027014200342a9801d0092003c2fa8f4b005900560068015001e001c1d7801b004e00b401f83fb0dba18d40638040803700740198021003600b2010c3bf21a9006e007800d000e0ebc018801d0066038c011801b00320bf407f800500420ff47d7401b801a001c00783fb0db21b1c1f880e30c821c4c00d80290226004a018c00b001e09e413f80050062219454b80270762001a018c031001d007601b805d001e007400d8025121e00a4591802c8073243c012401d806e017400780150fba0074498822710ca009c2fa83b520161b7c31480391f1e045c0374039802a01140204037852a002a009c27d002500c61d78006802700ec009402185fa1c0433983fd0dce03f41ec9018801f008453288608007000c006c01d10c9000e001800f10ba003402788670be6154c01883a10786216c298881121f201c442f83f901c61c3c02e886b028e0c747ef84f706ca398a018c003001a352c02e81ed1061003e00683b900060034027886710b617cc6a58821059e01741fa85f1102243fc7a983f90b9a217c77780f5067213dc218400d8006216c430800d10be00cc2f9855300720fec36c86c7001e0bc41928024801f03d443083e30066) (ReplayFast.packedGroup 3 0x14c400a80048023001c0028003001e24c400881ef02c222a2008c00f000a000c0b08810800f003c0a1800500060fc420e86e50cfe038c02e8011053207c40034011800a000c00785810021002600980090a7a003c1d78143000a000c1f8841d0dba1c1400b82270ed9005e2a980050006003c3ee8f1d0a62005602988ce8027002449880390aa614f400783af000a000c05b81ef12be0ebc0a185210161002600783af0aa6050c002800307e21074372867f0dba1c14071805d098619240f88009000f004c1358854800b003c00e80330062003400a802b0036001c01683f107f6001436c83bf043222441a286c70032)) (q (ReplayFast.packedGroup 2 0x352c1538a0d009e157c2988003005e00d2001c03700ba3f0c000c0350002001441081ef11e500060068001044e003c1d785530286001400183f1083a1b6c37d800b004a1f7448780b703de257c02a894c8003001c0078143002200041048866800300240078005000607bc0b080131296000408640138aa6) (ReplayFast.packedGroup 0 0x803700ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22906 : (runProg 6 (evenMask 217) (s22906,get4 s22906 0) p22906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h84 h86 h88 h90 h100 h102 h104 h106 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u66 := (R u102 (R u86 (R u70 Z292 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1277,(R (R Z5576 u26 26) u90 90),Z1277,Z1277⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6635 u104 104),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3292 127),(R Z7741 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4878 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5852 u106 106),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2635 113),Z6829,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R (R (R Z5104 u26 26) u78 78) u90 90),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u102 Z1905 102),Z6176,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2920 49),(R Z7152 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩,⟨⟨Z940,(R (R Z5296 u84 84) u106 106),Z940,Z940⟩,⟨Z2157,Z6454,Z2157,Z2157⟩,⟨(R u127 Z3152 127),(R Z7378 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4754 u26 26) u72 72) u78 78) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1390,(R Z5656 u106 106),Z1390,Z1390⟩,⟨(R Z2501 u104 104),Z6672,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3352,Z7765,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z518 15),(R Z4901 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1654 u88 88),Z5964,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2733 113),Z7041,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3668⟩,⟨⟨(R u79 Z744 79),(R Z5146 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2024 u104 104),Z6212,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2977,Z7183,Z2977,Z2977⟩,Z3882⟩,⟨⟨Z984,(R (R Z5429 u26 26) u90 90),Z984,Z984⟩,⟨Z2242,Z6526,Z2242,Z2242⟩,⟨Z3200,(R Z7472 u104 104),Z3200,Z3200⟩,(R (R Z4404 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,(R (R Z4782 u72 72) u84 84),Z139,Z139⟩,⟨Z1426,Z5739,Z1426,Z1426⟩,⟨(R u113 Z2530 113),Z6737,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z7811,Z3460,Z3460⟩⟩,⟨⟨Z581,(R (R Z4968 u26 26) u90 90),Z581,Z581⟩,⟨(R Z1736 u36 36),Z6027,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u102 Z2782 102),Z7081,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3725⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5208 u26 26) u84 84) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2107,Z6254,Z2107,Z2107⟩,⟨(R u127 Z3045 127),Z7243,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4052 u78 78)⟩,⟨⟨(R u86 (R u70 Z1119 70) 86),(R (R Z5518 u26 26) u90 90),(R u86 (R u70 Z1119 70) 86),(R u86 (R u70 Z1119 70) 86)⟩,⟨(R u100 Z2285 100),Z6554,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 Z3233 63),Z7650,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4504⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R (R Z4822 u26 26) u72 72) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1491,Z5827,Z1491,Z1491⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6774,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3546,Z7848,Z3546,Z3546⟩⟩,⟨⟨Z610,Z5034,Z610,Z610⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6140,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u127 Z2840 127),Z7120,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5244 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2141,Z6346,Z2141,Z2141⟩,⟨(R u116 Z3099 116),Z7285,(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R Z4144 u78 78)⟩,⟨⟨(R u24 Z1188 24),(R (R Z5560 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2348,Z6587,Z2348,Z2348⟩,⟨(R u127 Z3259 127),Z7696,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4664 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4728,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1285 u90 90),(R (R Z5580 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6647 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7748 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4885 u72 72) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5857,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6834,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3637⟩,⟨⟨(R Z693 u6 6),(R (R (R Z5110 u26 26) u78 78) u90 90),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6188,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u49 Z2932 49),Z7158,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩,⟨⟨(R Z965 u84 84),(R Z5301 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2210,(R Z6467 u104 104),Z2210,Z2210⟩,⟨(R u127 Z3163 127),Z7390,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1399,Z5704,Z1399,Z1399⟩,⟨(R Z2505 u104 104),Z6682,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3395,(R Z7778 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4923 u26 26) u84 84) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5986,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),Z7049,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3694⟩,⟨⟨(R u79 Z748 79),(R Z5169 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z6218,Z2029,Z2029⟩,⟨Z2992,(R Z7195 u104 104),Z2992,Z2992⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R Z1046 u22 22),(R Z5488 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2248,Z6539,Z2248,Z2248⟩,⟨Z3214,(R Z7612 u104 104),Z3214,Z3214⟩,(R (R Z4420 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4805 u72 72),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5749,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2534 113),Z6748,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R Z7822 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z590,(R (R Z4975 u26 26) u90 90),Z590,Z590⟩,⟨(R Z1786 u36 36),Z6104,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u86 Z2792 86),Z7106,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3735⟩,⟨⟨(R u15 Z765 15),(R Z5220 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2122,Z6274,Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z7255,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4092⟩,⟨⟨(R (R u86 Z1124 86) u88 88),(R (R Z5526 u26 26) u90 90),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R Z2291 u106 106),Z6563,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7668 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u24 Z359 24),(R Z4827 u72 72),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1500,Z5831,Z1500,Z1500⟩,⟨(R u113 Z2572 113),Z6806,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3572⟩,⟨⟨Z614,Z5044,Z614,Z614⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6148,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u127 Z2849 127),Z7127,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3774⟩,⟨⟨Z864,(R Z5262 u84 84),Z864,Z864⟩,⟨Z2145,Z6412,Z2145,Z2145⟩,⟨Z3110,(R Z7300 u104 104),Z3110,Z3110⟩,(R Z4172 u78 78)⟩,⟨⟨(R u24 Z1192 24),(R (R Z5564 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2354,Z6600,Z2354,Z2354⟩,⟨(R u127 Z3263 127),(R Z7714 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4737 u26 26) u72 72) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1343,(R (R Z5584 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6655,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7753 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4889 u72 72),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5865,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z6841 u104 104),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3644⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5114 u26 26) u78 78) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6199,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u113 Z2947 113),Z7163,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩,⟨⟨(R u24 Z971 24),(R Z5310 u84 84),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2219,Z6490,Z2219,Z2219⟩,⟨Z3175,Z7429,Z3175,Z3175⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z4770 u26 26) u72 72) u84 84) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1403,Z5727,Z1403,Z1403⟩,⟨(R u49 Z2515 49),Z6696,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z7786,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z551 79),(R Z4932 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2755,Z7058,Z2755,Z2755⟩,Z3704⟩,⟨⟨(R u79 Z752 79),(R Z5178 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2050,Z6228,Z2050,Z2050⟩,⟨(R (R Z3014 u90 90) u106 106),Z7228,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u86 Z1058 86),Z5504,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2255,(R Z6543 u104 104),Z2255,Z2255⟩,⟨Z3221,Z7633,Z3221,Z3221⟩,Z4456⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),(R Z4812 u72 72),(R (R (R Z188 u66 66) u72 72) u84 84),(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨(R Z1445 u84 84),(R Z5818 u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2540 113),(R Z6757 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z7828 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z601,Z4983,Z601,Z601⟩,⟨(R u100 Z1796 100),Z6118,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7111 u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3742⟩,⟨⟨(R u79 Z790 79),(R (R (R Z5227 u26 26) u84 84) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2131 u106 106),Z6292,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7265 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4104⟩,⟨⟨Z1142,(R (R Z5531 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2326,Z6568,Z2326,Z2326⟩,⟨(R u127 Z3251 127),Z7673,(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4640⟩⟩,⟨⟨⟨Z406,(R Z4851 u72 72),Z406,Z406⟩,⟨Z1516,(R Z5838 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2577 113),Z6820,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3595⟩,⟨⟨Z618,(R (R Z5058 u78 78) u84 84),Z618,Z618⟩,⟨Z1871,Z6155,Z1871,Z1871⟩,⟨Z2859,Z7132,Z2859,Z2859⟩,Z3816⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5285 u84 84) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2149,(R Z6424 u104 104),Z2149,Z2149⟩,⟨(R u116 Z3115 116),Z7338,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4188 u78 78)⟩,⟨⟨(R u24 Z1202 24),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2361,Z6611,Z2361,Z2361⟩,⟨(R u63 Z3268 63),Z7722,(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4692⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4747 u72 72),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1375,Z5604,Z1375,Z1375⟩,⟨Z2476,Z6667,Z2476,Z2476⟩,⟨Z3324,Z7758,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R Z4893 u72 72),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z1629,Z5959,Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z6867 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩,⟨⟨(R u15 Z737 15),(R Z5140 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1978,(R Z6207 u104 104),Z1978,Z1978⟩,⟨(R u113 Z2956 113),Z7172,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩,⟨⟨(R u24 Z976 24),(R (R Z5420 u26 26) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2237,(R Z6507 u104 104),Z2237,Z2237⟩,⟨Z3195,Z7448,Z3195,Z3195⟩,(R (R Z4380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1413,Z5731,Z1413,Z1413⟩,⟨(R u113 Z2526 113),Z6712,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z7802 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z565,(R (R Z4952 u26 26) u90 90),Z565,Z565⟩,⟨Z1712,Z6012,Z1712,Z1712⟩,⟨(R (R Z2777 u22 22) u38 38),Z7067,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3718⟩,⟨⟨(R u79 Z757 79),(R Z5187 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨Z3018,Z7233,Z3018,Z3018⟩,(R Z4028 u72 72)⟩,⟨⟨(R u86 Z1109 86),(R (R Z5510 u26 26) u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u100 Z2273 100),Z6548,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3226,(R Z7645 u104 104),Z3226,Z3226⟩,(R Z4488 u106 106)⟩⟩,⟨⟨⟨Z300,(R (R (R Z4818 u26 26) u72 72) u90 90),Z300,Z300⟩,⟨Z1471,Z5823,Z1471,Z1471⟩,⟨(R u49 Z2548 49),Z6763,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,Z7835,Z3500,Z3500⟩⟩,⟨⟨Z605,Z5008,Z605,Z605⟩,⟨(R u100 Z1800 100),Z6132,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2815 63),Z7116,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5231 u26 26) u84 84) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2137,(R Z6323 u104 104),Z2137,Z2137⟩,⟨Z3094,(R Z7274 u104 104),Z3094,Z3094⟩,Z4120⟩,⟨⟨(R Z1177 u88 88),(R (R Z5539 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2343,(R Z6576 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3255 127),Z7684,(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4856 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1528 86),(R Z5847 u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6824,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3615⟩,⟨⟨(R u15 Z634 15),(R (R Z5072 u78 78) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1896 u38 38),Z6168,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u116 Z2886 116),Z7139,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3842⟩,⟨⟨Z926,(R Z5290 u84 84),Z926,Z926⟩,⟨Z2153,Z6434,Z2153,Z2153⟩,⟨(R u63 Z3128 63),Z7357,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4224 u84 84)⟩,⟨⟨(R Z1259 u26 26),(R (R Z5572 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2376 102),Z6628,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3272 63),(R Z7734 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4718,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1280,(R (R Z5577 u26 26) u90 90),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6636 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),Z7743,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4879 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,Z5853,Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6831,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩,⟨⟨Z683,(R (R (R Z5107 u26 26) u78 78) u90 90),Z683,Z683⟩,⟨Z1911,Z6182,Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z7153 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3858⟩,⟨⟨Z960,(R (R Z5297 u84 84) u106 106),Z960,Z960⟩,⟨Z2158,Z6456,Z2158,Z2158⟩,⟨(R u127 Z3153 127),(R Z7381 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4316 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4756 u72 72) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1392,Z5659,Z1392,Z1392⟩,⟨(R Z2502 u104 104),Z6674,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3353,Z7768,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z519 15),(R Z4902 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1655,Z5966,Z1655,Z1655⟩,⟨(R u113 Z2738 113),Z7042,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3689⟩,⟨⟨(R u79 Z745 79),(R Z5166 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2025 u104 104),Z6214,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2987 u26 26),Z7184,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3885⟩,⟨⟨(R u24 Z987 24),(R (R Z5430 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2243,Z6530,Z2243,Z2243⟩,⟨Z3201,(R Z7473 u104 104),Z3201,Z3201⟩,(R (R Z4408 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4783 u72 72) u84 84),Z141,Z141⟩,⟨Z1427,Z5743,Z1427,Z1427⟩,⟨(R u113 Z2531 113),(R Z6741 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z7814,Z3462,Z3462⟩⟩,⟨⟨Z585,(R (R Z4971 u26 26) u90 90),Z585,Z585⟩,⟨(R Z1737 u38 38),Z6028,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u86 Z2783 86),Z7095,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3726⟩,⟨⟨(R u15 Z762 15),(R Z5209 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2108,Z6264,Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z7244,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4064⟩,⟨⟨(R u86 Z1120 86),(R (R Z5519 u26 26) u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u100 Z2286 100),Z6555,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3235 63),Z7651,(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4512⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1496,Z5828,Z1496,Z1496⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6775,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3553,Z7851,Z3553,Z3553⟩⟩,⟨⟨Z611,Z5035,Z611,Z611⟩,⟨(R u100 Z1848 100),(R Z6143 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2841 127),(R Z7121 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5247 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2142,Z6347,Z2142,Z2142⟩,⟨(R u116 Z3106 116),Z7286,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4160 u78 78)⟩,⟨⟨(R u24 Z1189 24),(R (R Z5561 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2349,Z6588,Z2349,Z2349⟩,⟨(R u127 Z3260 127),Z7700,(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1286 u90 90),(R (R Z5581 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6651 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7749 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z455,(R (R Z4886 u72 72) u106 106),Z455,Z455⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5858,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 Z2684 116),Z6835,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3639⟩,⟨⟨Z694,(R (R (R Z5111 u26 26) u78 78) u90 90),Z694,Z694⟩,⟨(R u102 Z1958 102),Z6190,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2940 113),Z7159,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3864⟩,⟨⟨(R Z966 u84 84),(R Z5307 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2212,Z6472,Z2212,Z2212⟩,⟨(R u127 Z3164 127),Z7391,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4764 u72 72) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1400,Z5707,Z1400,Z1400⟩,⟨(R u49 Z2509 49),Z6684,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,(R Z7781 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z544 79),(R Z4926 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5990,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z7052,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩,⟨⟨(R u79 Z749 79),(R Z5171 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2038,Z6220,Z2038,Z2038⟩,⟨Z3002,Z7197,Z3002,Z3002⟩,(R Z3992 u72 72)⟩,⟨⟨(R Z1048 u22 22),Z5495,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2249,Z6540,Z2249,Z2249⟩,⟨Z3215,(R Z7613 u104 104),Z3215,Z3215⟩,Z4424⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4806 u72 72) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5751,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2535 113),Z6752,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R Z7823 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z591,(R (R Z4976 u26 26) u90 90),Z591,Z591⟩,⟨(R Z1787 u36 36),Z6106,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 Z2793 102),Z7108,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3737⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5222 u26 26) u84 84) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2125,Z6276,Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z7256,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4096 u106 106)⟩,⟨⟨Z1129,(R (R Z5528 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2300,Z6564,Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z7669 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4628⟩⟩,⟨⟨⟨(R u24 Z370 24),(R Z4836 u72 72),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1503,Z5832,Z1503,Z1503⟩,⟨(R u113 Z2574 113),(R Z6811 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3575⟩,⟨⟨Z615,Z5045,Z615,Z615⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6150,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u127 Z2850 127),Z7128,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3810⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5264 u84 84),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2146,Z6416,Z2146,Z2146⟩,⟨(R u116 Z3111 116),Z7332,(R u116 Z3111 116),(R u116 Z3111 116)⟩,(R Z4176 u78 78)⟩,⟨⟨(R u24 Z1199 24),(R (R Z5565 u26 26) u90 90),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2355,(R Z6603 u104 104),Z2355,Z2355⟩,⟨Z3264,(R Z7716 u104 104),Z3264,Z3264⟩,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4738 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1355,(R (R Z5585 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2454,Z6656,Z2454,Z2454⟩,⟨Z3317,Z7754,Z3317,Z3317⟩⟩,⟨⟨(R Z484 u26 26),(R Z4890 u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5869,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z6863 u104 104),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3645⟩,⟨⟨(R u15 Z731 15),(R (R Z5131 u78 78) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z6200,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u113 Z2952 113),Z7165,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩,⟨⟨Z972,(R Z5311 u84 84),Z972,Z972⟩,⟨Z2229,Z6492,Z2229,Z2229⟩,⟨Z3177,(R Z7437 u104 104),Z3177,Z3177⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4771 u72 72) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1404,Z5728,Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z6697,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,Z7790,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z555 79),(R Z4933 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6003 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),(R Z7061 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3707⟩,⟨⟨(R u79 Z753 79),(R Z5179 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6230,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7229,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4004 u72 72)⟩,⟨⟨(R Z1075 u69 69),Z5506,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2258,(R Z6544 u104 104),Z2258,Z2258⟩,⟨Z3222,(R Z7636 u104 104),Z3222,Z3222⟩,Z4460⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5819 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2541,Z6759,Z2541,Z2541⟩,⟨Z3495,(R Z7829 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z602,Z4987,Z602,Z602⟩,⟨(R u100 Z1797 100),Z6124,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7112,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3746⟩,⟨⟨(R u79 Z791 79),(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2133 u106 106),Z6300,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z7267,Z3071,Z3071⟩,Z4108⟩,⟨⟨Z1167,(R (R Z5534 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2328,Z6571,Z2328,Z2328⟩,⟨(R u127 Z3252 127),Z7677,(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z4852 u72 72) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5839 u106 106),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),Z6821,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3596⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5059 u26 26) u78 78) u84 84) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1892 u38 38),Z6163,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2862,Z7133,Z2862,Z2862⟩,Z3817⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5287 u84 84),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z2150,Z6428,Z2150,Z2150⟩,⟨(R u116 Z3117 116),Z7342,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R (R Z4198 u26 26) u84 84) u90 90)⟩,⟨⟨(R u24 (R Z1204 u22 22) 24),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2364,Z6612,Z2364,Z2364⟩,⟨(R u63 Z3269 63),Z7723,(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4748 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1376,Z5630,Z1376,Z1376⟩,⟨Z2477,Z6668,Z2477,Z2477⟩,⟨Z3326,Z7759,Z3326,Z3326⟩⟩,⟨⟨(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106),(R Z4898 u72 72),(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z510 u66 66) u78 78) u90 90) u106 106)⟩,⟨Z1644,Z5960,Z1644,Z1644⟩,⟨(R u49 Z2719 49),(R Z6868 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩,⟨⟨(R u15 Z741 15),(R (R Z5141 u78 78) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2016,(R Z6208 u104 104),Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z7176,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩,⟨⟨Z978,(R (R (R Z5424 u26 26) u90 90) u106 106),Z978,Z978⟩,⟨Z2238,Z6510,Z2238,Z2238⟩,⟨Z3196,(R Z7461 u104 104),Z3196,Z3196⟩,(R (R Z4392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4778 u72 72) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1414,(R Z5734 u106 106),Z1414,Z1414⟩,⟨(R u113 Z2527 113),Z6731,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,Z7803,Z3452,Z3452⟩⟩,⟨⟨Z573,Z4962,Z573,Z573⟩,⟨(R (R Z1733 u36 36) u38 38),Z6015,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7070,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3719⟩,⟨⟨Z758,(R Z5188 u78 78),Z758,Z758⟩,⟨Z2084,Z6244,Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z7234,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u86 (R u70 Z1110 70) 86),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨Z2275,Z6550,Z2275,Z2275⟩,⟨Z3227,Z7646,Z3227,Z3227⟩,Z4492⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1479,Z5824,Z1479,Z1479⟩,⟨(R u49 Z2549 49),Z6767,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3505,Z7836,Z3505,Z3505⟩⟩,⟨⟨Z606,Z5030,Z606,Z606⟩,⟨Z1808,Z6134,Z1808,Z1808⟩,⟨(R u63 Z2826 63),Z7117,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5232 u26 26) u84 84) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2138,Z6328,Z2138,Z2138⟩,⟨(R Z3095 u52 52),(R Z7276 u104 104),(R Z3095 u52 52),(R Z3095 u52 52)⟩,(R Z4132 u78 78)⟩,⟨⟨(R Z1179 u88 88),(R (R Z5540 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2344,Z6579,Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R Z7690 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z4857 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1530,(R Z5848 u106 106),Z1530,Z1530⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6825,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3616⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5088 u26 26) u78 78) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1897,Z6170,Z1897,Z1897⟩,⟨(R u116 Z2896 116),Z7144,(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3847⟩,⟨⟨Z935,(R Z5291 u84 84),Z935,Z935⟩,⟨Z2154,Z6444,Z2154,Z2154⟩,⟨(R u63 Z3136 63),Z7361,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4236 u84 84)⟩,⟨⟨(R Z1260 u26 26),(R (R Z5573 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2377,(R Z6631 u104 104),Z2377,Z2377⟩,⟨(R u63 Z3273 63),Z7736,(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4720,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1282 u90 90),(R (R Z5578 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6639 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),Z7744,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4881 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5855,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 Z2678 116),(R Z6832 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3633⟩,⟨⟨Z690,(R (R (R (R Z5108 u26 26) u78 78) u90 90) u106 106),Z690,Z690⟩,⟨(R Z1923 u69 69),Z6184,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u49 Z2927 49),(R Z7156 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3860⟩,⟨⟨Z961,(R Z5298 u84 84),Z961,Z961⟩,⟨Z2189,Z6460,Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R Z7382 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4757 u72 72) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1393,Z5661,Z1393,Z1393⟩,⟨Z2503,Z6675,Z2503,Z2503⟩,⟨Z3357,(R Z7776 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4904 u78 78) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1656 u88 88),Z5980,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2739 113),(R Z7046 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3690⟩,⟨⟨(R u79 Z746 79),(R Z5167 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2027 u104 104),Z6215,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2989 u26 26),Z7190,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3886⟩,⟨⟨Z1023,(R Z5457 u106 106),Z1023,Z1023⟩,⟨Z2245,Z6536,Z2245,Z2245⟩,⟨Z3208,Z7481,Z3208,Z3208⟩,(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4799 u26 26) u72 72) u90 90),Z158,Z158⟩,⟨Z1430,Z5747,Z1430,Z1430⟩,⟨(R u113 Z2532 113),Z6743,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,(R Z7818 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z588,(R (R (R Z4972 u26 26) u90 90) u106 106),Z588,Z588⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6102,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7097,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3729⟩,⟨⟨(R u15 Z763 15),(R (R Z5215 u84 84) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2109,Z6270,Z2109,Z2109⟩,⟨(R u127 Z3050 127),(R Z7250 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4068 u26 26) u90 90)⟩,⟨⟨(R u86 (R u70 Z1121 70) 86),(R (R Z5520 u26 26) u90 90),(R u86 (R u70 Z1121 70) 86),(R u86 (R u70 Z1121 70) 86)⟩,⟨Z2287,Z6556,Z2287,Z2287⟩,⟨(R u63 Z3239 63),Z7655,(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4524⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1497,Z5829,Z1497,Z1497⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6781,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3555⟩,⟨⟨Z612,Z5042,Z612,Z612⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6144 u104 104),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u127 Z2846 127),Z7123,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5260 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2143,Z6404,Z2143,Z2143⟩,⟨(R u116 Z3108 116),Z7289,(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R (R Z4164 u78 78) u106 106)⟩,⟨⟨(R u24 Z1190 24),(R (R Z5562 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2351,Z6595,Z2351,Z2351⟩,⟨(R u127 Z3261 127),(R Z7705 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4672 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4734 u72 72) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1287,(R (R Z5582 u26 26) u90 90),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6652 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7750 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z459,(R (R Z4887 u72 72) u106 106),Z459,Z459⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5859,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6837,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3641⟩,⟨⟨(R Z695 u6 6),(R (R (R Z5112 u26 26) u78 78) u90 90),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6194,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u113 Z2943 113),Z7161,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩,⟨⟨(R Z967 u84 84),(R Z5308 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2214,Z6474,Z2214,Z2214⟩,⟨(R u127 Z3165 127),Z7424,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4765 u72 72) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1401,(R Z5725 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2510 49),Z6686,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3417,Z7782,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4930 u84 84) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5992,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,Z7056,Z2750,Z2750⟩,Z3699⟩,⟨⟨(R u79 Z750 79),(R (R Z5176 u78 78) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2039,Z6226,Z2039,Z2039⟩,⟨(R Z3012 u106 106),(R Z7220 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R (R Z3994 u26 26) u72 72) u90 90)⟩,⟨⟨(R u86 Z1051 86),Z5496,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2252,(R Z6541 u104 104),Z2252,Z2252⟩,⟨Z3216,(R Z7616 u104 104),Z3216,Z3216⟩,Z4440⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4809 u72 72),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1443 u90 90),Z5752,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2537 113),Z6753,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z7825 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z593,(R (R Z4977 u26 26) u90 90),Z593,Z593⟩,⟨(R Z1788 u36 36),Z6110,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2794 86),Z7109,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3739⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5223 u26 26) u84 84) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2128,Z6278,Z2128,Z2128⟩,⟨(R u127 Z3061 127),(R Z7258 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4098⟩,⟨⟨(R u24 Z1130 24),(R (R Z5529 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2317,Z6566,Z2317,Z2317⟩,⟨(R u127 Z3249 127),(R Z7671 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4632⟩⟩,⟨⟨⟨(R u24 Z372 24),(R Z4838 u72 72),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1504,Z5833,Z1504,Z1504⟩,⟨(R u113 Z2575 113),Z6818,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3585⟩,⟨⟨Z616,Z5052,Z616,Z616⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6152,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u127 Z2852 127),(R Z7130 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3811⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5266 u84 84),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2147,Z6420,Z2147,Z2147⟩,⟨(R u116 Z3112 116),Z7333,(R u116 Z3112 116),(R u116 Z3112 116)⟩,(R Z4180 u78 78)⟩,⟨⟨(R u24 Z1200 24),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2358,Z6608,Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z7717 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4740 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1366,(R (R Z5586 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2465,Z6658,Z2465,Z2465⟩,⟨Z3318,Z7755,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z506 u66 66) u78 78) u90 90),(R Z4891 u72 72),(R (R (R Z506 u66 66) u78 78) u90 90),(R (R (R Z506 u66 66) u78 78) u90 90)⟩,⟨Z1606,Z5871,Z1606,Z1606⟩,⟨Z2700,(R Z6864 u104 104),Z2700,Z2700⟩,Z3647⟩,⟨⟨(R u15 Z734 15),(R Z5134 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 (R u70 Z1970 70) 102),Z6203,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u113 Z2953 113),Z7166,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩,⟨⟨Z973,(R (R Z5418 u26 26) u90 90),Z973,Z973⟩,⟨Z2230,Z6494,Z2230,Z2230⟩,⟨Z3188,Z7445,Z3188,Z3188⟩,(R (R Z4372 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4773 u72 72) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1411,Z5729,Z1411,Z1411⟩,⟨(R u49 Z2524 49),Z6698,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7793,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z556 79),(R Z4934 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6007,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2775 u22 22),Z7062,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3710⟩,⟨⟨(R u79 Z754 79),(R Z5183 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6231,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7230,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4020 u72 72)⟩,⟨⟨(R u86 Z1107 86),Z5507,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2261,Z6546,Z2261,Z2261⟩,⟨Z3224,Z7641,Z3224,Z3224⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1447,(R Z5820 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z6760,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R Z7832 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z603,Z5004,Z603,Z603⟩,⟨(R u100 Z1798 100),Z6126,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,Z7113,Z2806,Z2806⟩,Z3747⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5229 u26 26) u84 84) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2134 u106 106),Z6306,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3087,(R Z7272 u104 104),Z3087,Z3087⟩,Z4112⟩,⟨⟨Z1168,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1168,Z1168⟩,⟨Z2339,Z6572,Z2339,Z2339⟩,⟨(R u127 Z3253 127),Z7680,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4648⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4853 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5843 u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6822 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3602⟩,⟨⟨(R u15 Z622 15),(R (R Z5062 u78 78) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1893 u38 38),Z6164,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2874 24),Z7135,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3823⟩,⟨⟨Z917,(R Z5288 u84 84),Z917,Z917⟩,⟨Z2151,Z6430,Z2151,Z2151⟩,⟨Z3120,(R Z7355 u104 104),Z3120,Z3120⟩,(R (R (R Z4200 u26 26) u84 84) u90 90)⟩,⟨⟨Z1235,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1235,Z1235⟩,⟨Z2367,Z6616,Z2367,Z2367⟩,⟨(R u63 Z3270 63),Z7725,(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4749 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1381,Z5648,Z1381,Z1381⟩,⟨Z2478,Z6669,Z2478,Z2478⟩,⟨Z3327,Z7761,Z3327,Z3327⟩⟩,⟨⟨(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106),(R Z4899 u72 72),(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z511 u66 66) u78 78) u90 90) u106 106)⟩,⟨Z1645,Z5962,Z1645,Z1645⟩,⟨(R u113 Z2727 113),Z6874,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩,⟨⟨(R u79 Z742 79),(R Z5143 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2019,Z6210,Z2019,Z2019⟩,⟨Z2961,Z7178,Z2961,Z2961⟩,Z3880⟩,⟨⟨(R u24 Z981 24),(R (R Z5427 u26 26) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2240,Z6514,Z2240,Z2240⟩,⟨Z3197,(R Z7469 u104 104),Z3197,Z3197⟩,(R (R (R Z4396 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4780 u72 72) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1418 u26 26),(R Z5737 u106 106),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2528 113),Z6732,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z7804,Z3456,Z3456⟩⟩,⟨⟨Z579,Z4963,Z579,Z579⟩,⟨(R (R Z1734 u36 36) u38 38),Z6023,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7071,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3722⟩,⟨⟨(R u15 Z759 15),(R Z5189 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2104,Z6246,Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z7237,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4036 u72 72)⟩,⟨⟨(R u86 Z1111 86),(R (R Z5515 u26 26) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u100 Z2276 100),Z6551,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3228,Z7647,Z3228,Z3228⟩,Z4496⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1480,Z5825,Z1480,Z1480⟩,⟨(R u49 Z2550 49),Z6769,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,Z7839,Z3517,Z3517⟩⟩,⟨⟨Z607,Z5031,Z607,Z607⟩,⟨Z1817,Z6135,Z1817,Z1817⟩,⟨(R u127 Z2834 127),Z7118,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5233 u26 26) u84 84) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2139,Z6330,Z2139,Z2139⟩,⟨(R Z3096 u52 52),(R Z7277 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩,(R (R (R Z4136 u26 26) u78 78) u90 90)⟩,⟨⟨(R Z1180 u88 88),(R (R Z5541 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2345,Z6580,Z2345,Z2345⟩,⟨(R u127 Z3257 127),Z7692,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4658 u106 106)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4858 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u86 Z1535 86),(R Z5849 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2632 113),Z6827,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5102 u26 26) u78 78) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1899 102),Z6172,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7146,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3848⟩,⟨⟨Z938,(R (R Z5292 u84 84) u106 106),Z938,Z938⟩,⟨Z2155,Z6446,Z2155,Z2155⟩,⟨(R u63 Z3140 63),(R Z7363 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4240 u84 84)⟩,⟨⟨Z1273,(R (R Z5574 u26 26) u90 90),Z1273,Z1273⟩,⟨(R u102 Z2382 102),(R Z6632 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3274 63),Z7737,(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4724,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1283 u90 90),(R (R Z5579 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6640 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),Z7747,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4883 u72 72) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5856,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6833,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3635⟩,⟨⟨(R Z692 u6 6),(R (R (R Z5109 u26 26) u78 78) u90 90),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u102 Z1956 102),Z6186,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2930 49),(R Z7157 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3861⟩,⟨⟨(R Z964 u84 84),(R Z5299 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2191,Z6464,Z2191,Z2191⟩,⟨(R u127 Z3162 127),Z7387,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4340⟩⟩,⟨⟨⟨Z88,(R (R Z4760 u72 72) u78 78),Z88,Z88⟩,⟨Z1394,(R Z5692 u106 106),Z1394,Z1394⟩,⟨(R Z2504 u104 104),Z6676,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3359,(R Z7777 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z539 79),(R Z4922 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1657 u88 88),Z5984,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2743 113),Z7048,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3691⟩,⟨⟨(R u79 Z747 79),(R Z5168 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2028 u104 104),Z6216,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2990 u26 26),Z7194,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z3976 u72 72)⟩,⟨⟨(R Z1045 u22 22),Z5460,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2246,Z6538,Z2246,Z2246⟩,⟨Z3210,(R Z7590 u104 104),Z3210,Z3210⟩,(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4800 u72 72),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1439,Z5748,Z1439,Z1439⟩,⟨(R u113 Z2533 113),Z6747,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R Z7821 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z589,(R (R Z4973 u26 26) u90 90),Z589,Z589⟩,⟨Z1765,Z6103,Z1765,Z1765⟩,⟨Z2790,Z7101,Z2790,Z2790⟩,Z3733⟩,⟨⟨(R u15 Z764 15),(R Z5218 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2121,Z6272,Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z7252,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4076⟩,⟨⟨(R u86 (R u70 Z1122 70) 86),(R (R Z5521 u26 26) u90 90),(R u86 (R u70 Z1122 70) 86),(R u86 (R u70 Z1122 70) 86)⟩,⟨(R u100 Z2288 100),Z6562,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3242 63),Z7662,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4622 u106 106)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R (R (R Z4825 u26 26) u72 72) u90 90),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1499,Z5830,Z1499,Z1499⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6786 u104 104),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3560⟩,⟨⟨Z613,Z5043,Z613,Z613⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6146,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u127 Z2847 127),Z7126,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5261 u84 84) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2144,Z6410,Z2144,Z2144⟩,⟨Z3109,Z7292,Z3109,Z3109⟩,(R Z4168 u78 78)⟩,⟨⟨(R u24 Z1191 24),(R (R Z5563 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2352,Z6599,Z2352,Z2352⟩,⟨(R u127 Z3262 127),(R Z7713 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4736 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,(R (R Z5583 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6654,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7752 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z472,(R (R Z4888 u72 72) u106 106),Z472,Z472⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5864,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6838,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3642⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5113 u26 26) u78 78) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z6196,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u113 Z2946 113),Z7162,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩,⟨⟨Z969,(R Z5309 u84 84),Z969,Z969⟩,⟨Z2217,Z6476,Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z7427 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4360⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4767 u72 72) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1402,Z5726,Z1402,Z1402⟩,⟨(R u49 Z2511 49),Z6688,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,Z7783,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z550 79),(R Z4931 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5999,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,Z7057,Z2753,Z2753⟩,Z3703⟩,⟨⟨(R u79 Z751 79),(R (R Z5177 u78 78) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2040,Z6227,Z2040,Z2040⟩,⟨(R Z3013 u90 90),Z7227,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R (R Z3996 u26 26) u72 72) u90 90)⟩,⟨⟨(R u86 Z1053 86),Z5503,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2254,(R Z6542 u104 104),Z2254,Z2254⟩,⟨Z3220,Z7622,Z3220,Z3220⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4811 u72 72),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5817 u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2538 113),Z6754,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R Z7826 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z599,(R (R Z4978 u26 26) u90 90),Z599,Z599⟩,⟨(R Z1789 u36 36),Z6112,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7110,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3741⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5224 u26 26) u84 84) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2130 u106 106),Z6290,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),Z7260,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4100⟩,⟨⟨Z1141,(R (R Z5530 u26 26) u90 90),Z1141,Z1141⟩,⟨Z2318,Z6567,Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R Z7672 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4636⟩⟩,⟨⟨⟨(R Z375 u6 6),(R Z4848 u72 72),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1510,Z5837,Z1510,Z1510⟩,⟨(R u113 Z2576 113),Z6819,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3589⟩,⟨⟨Z617,Z5054,Z617,Z617⟩,⟨(R (R u100 Z1866 100) u104 104),Z6154,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2855,Z7131,Z2855,Z2855⟩,Z3813⟩,⟨⟨(R Z887 u22 22),(R Z5267 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2148,(R Z6423 u104 104),Z2148,Z2148⟩,⟨Z3113,(R Z7336 u104 104),Z3113,Z3113⟩,(R Z4184 u78 78)⟩,⟨⟨(R u24 Z1201 24),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2360,Z6610,Z2360,Z2360⟩,⟨(R u63 Z3267 63),Z7718,(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4745 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1369,Z5600,Z1369,Z1369⟩,⟨Z2475,Z6659,Z2475,Z2475⟩,⟨Z3320,Z7757,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z507 u66 66) u78 78) u106 106),(R Z4892 u72 72),(R (R (R Z507 u66 66) u78 78) u106 106),(R (R (R Z507 u66 66) u78 78) u106 106)⟩,⟨(R u24 Z1617 24),Z5915,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2706 49),(R Z6865 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3649⟩,⟨⟨(R u15 Z735 15),(R Z5136 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6204,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2955 113),Z7169,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3876⟩,⟨⟨(R u24 Z975 24),(R (R Z5419 u26 26) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2236,Z6502,Z2236,Z2236⟩,⟨Z3194,(R Z7446 u104 104),Z3194,Z3194⟩,(R (R Z4376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4776 u72 72) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1412,Z5730,Z1412,Z1412⟩,⟨(R u113 Z2525 113),Z6711,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R Z7801 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z557 79),(R Z4935 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6008,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7063,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3716⟩,⟨⟨(R u79 Z755 79),(R Z5186 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6232,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7231 u104 104),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R u86 (R u70 Z1108 70) 86),(R (R Z5509 u26 26) u90 90),(R u86 (R u70 Z1108 70) 86),(R u86 (R u70 Z1108 70) 86)⟩,⟨(R Z2264 u36 36),Z6547,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3225,Z7643,Z3225,Z3225⟩,Z4484⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4815 u26 26) u72 72) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1452,(R Z5822 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z6762,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,Z7833,Z3498,Z3498⟩⟩,⟨⟨Z604,Z5006,Z604,Z604⟩,⟨(R u100 Z1799 100),Z6130,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),Z7114,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R (R Z5230 u26 26) u84 84) u90 90),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z2135,Z6310,Z2135,Z2135⟩,⟨(R Z3092 u52 52),(R Z7273 u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩,Z4116⟩,⟨⟨(R Z1176 u88 88),(R (R Z5538 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2342,(R Z6575 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3254 127),Z7681,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z4855 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5846 u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6823,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3613⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5066 u78 78) u84 84) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1894 u38 38),Z6166,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2875 24),Z7136,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3830⟩,⟨⟨Z922,(R Z5289 u84 84),Z922,Z922⟩,⟨Z2152,Z6432,Z2152,Z2152⟩,⟨(R u63 Z3127 63),Z7356,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4208 u84 84)⟩,⟨⟨(R Z1256 u26 26),(R (R (R Z5571 u26 26) u90 90) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2369 u38 38),Z6626,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3271 63),Z7726,(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z4751 u72 72) u78 78) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1389,Z5655,Z1389,Z1389⟩,⟨Z2479,Z6670,Z2479,Z2479⟩,⟨Z3351,Z7762,Z3351,Z3351⟩⟩,⟨⟨Z512,(R Z4900 u72 72),Z512,Z512⟩,⟨(R Z1653 u88 88),Z5963,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2731 113),Z7037,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3666⟩,⟨⟨(R u79 Z743 79),(R Z5144 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2022,Z6211,Z2022,Z2022⟩,⟨Z2965,(R Z7181 u104 104),Z2965,Z2965⟩,Z3881⟩,⟨⟨(R u24 Z982 24),(R (R Z5428 u26 26) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2241,Z6518,Z2241,Z2241⟩,⟨Z3198,(R Z7470 u104 104),Z3198,Z3198⟩,(R (R Z4400 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4781 u72 72) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1419,Z5738,Z1419,Z1419⟩,⟨(R u113 Z2529 113),Z6736,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7807,Z3458,Z3458⟩⟩,⟨⟨Z580,(R (R Z4966 u26 26) u90 90),Z580,Z580⟩,⟨(R (R Z1735 u36 36) u38 38),Z6026,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2781,(R Z7075 u104 104),Z2781,Z2781⟩,Z3724⟩,⟨⟨(R u15 Z760 15),(R Z5192 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2105,Z6250,Z2105,Z2105⟩,⟨(R u63 Z3037 63),(R Z7241 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4048 u72 72)⟩,⟨⟨(R u86 (R u70 Z1112 70) 86),(R (R Z5517 u26 26) u90 90),(R u86 (R u70 Z1112 70) 86),(R u86 (R u70 Z1112 70) 86)⟩,⟨(R u100 Z2277 100),Z6552,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3229,Z7648,Z3229,Z3229⟩,Z4500⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1490,Z5826,Z1490,Z1490⟩,⟨(R u49 Z2551 49),(R Z6772 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,Z7845,Z3524,Z3524⟩⟩,⟨⟨Z608,Z5032,Z608,Z608⟩,⟨(R u100 Z1846 100),Z6138,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z2837 127),Z7119,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5234 u26 26) u84 84) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2140,Z6334,Z2140,Z2140⟩,⟨(R Z3097 u52 52),Z7283,(R Z3097 u52 52),(R Z3097 u52 52)⟩,(R Z4140 u78 78)⟩,⟨⟨(R u24 Z1187 24),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2347,Z6584,Z2347,Z2347⟩,⟨(R u127 Z3258 127),Z7693,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4877 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1541 86),(R Z5850 u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2633 113),Z6828,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5103 u26 26) u78 78) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1900 102),Z6174,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2912,Z7151,Z2912,Z2912⟩,Z3849⟩,⟨⟨Z939,(R (R Z5294 u84 84) u106 106),Z939,Z939⟩,⟨Z2156,Z6448,Z2156,Z2156⟩,⟨(R u127 Z3151 127),(R Z7377 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4252 u84 84)⟩,⟨⟨Z1274,(R (R Z5575 u26 26) u90 90),Z1274,Z1274⟩,⟨(R u102 Z2388 102),(R Z6634 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3291 127),Z7740,(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4714⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22906 ok22906)
