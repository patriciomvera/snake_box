import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 6789203551122010554406) (lf 57349)) (node (lf 3825541159) (lf 105565599039546) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434569) (lf 8265105225299742343240) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662547) (lf 1098989367538212938) (lf 16443662547) (lf 16443662547))) (node (node (lf 9740205152083120300038) (lf 14631067738) (lf 828760193340211250) (lf 9740205152083120300038)) (node (lf 101716973740181) (lf 7379508363183486566428) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 1004410478170505224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558125) (lf 8117233999950018412552) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5570453523) (lf 9664364560) (lf 8117513256112264724548) (lf 5570453523)) (node (lf 1581213) (lf 981894675969933352) (lf 1581213) (lf 1581213)) (node (lf 1135030266232520860) (lf 882786897200971796) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260681) (lf 9003001974662858768392) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 8265123208911926280208) (lf 270363) (lf 270363)) (node (lf 8486430125394151096454) (lf 8265105214304626065460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958119) (lf 97862910869554) (lf 1958119) (lf 1958119)) (node (lf 3506497) (lf 7748380189865518874644) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335431) (lf 3539313) (lf 882796793678037030) (lf 1335431)) (node (lf 11142328850567594819598) (lf 138551351017536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033483997203) (lf 1080987069562355808) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936101521842143284) (lf 972892981051457618) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 80396297311661228071944203) (lf 105557613084712) (lf 990889780731052082) (lf 80396297311661228071944203)) (node (lf 65424633258023) (lf 7600959364060951412764) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272265) (lf 74774039224328) (lf 15101272265) (lf 15101272265)) (node (lf 1007711) (lf 74772159741960) (lf 1007711) (lf 1007711))) (node (node (lf 10182981059645083369476) (lf 79170474672144) (lf 9002983994349209714758) (lf 10182981059645083369476)) (node (lf 1441187619047669792) (lf 138546787287080) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 106389051217826615441096736) (lf 105013293449236) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293461) (lf 882796790993436684) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 119857237147676) (lf 1269911) (lf 1269911)) (node (lf 119310502125765) (lf 8265105215404137693238) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 1004418177973239864) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 7305712375291212873748) (lf 3162443) (lf 3162443)))) (node (node (node (lf 172037) (lf 3383707) (lf 1098976173398310954) (lf 172037)) (node (lf 32439150206995) (lf 13825114190) (lf 32439150206995) (lf 32439150206995)) (node (lf 51133264076883) (lf 1008926169741606996) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880247) (lf 1098997069152944216) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 1080969474624847936) (lf 891813888537444408) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 9298140883638609985564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 107758515421196) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 7748461248061741924360) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 918839886764048400) (lf 134148204101712) (lf 12282159239)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 945860936248999974) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 945857082320945164) (lf 3326245) (lf 3326245))) (node (node (lf 6510092321) (lf 16912449576) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 927853686309896256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 972885278027612228) (lf 7584211047) (lf 7584211047)) (node (lf 3342673) (lf 7969876226739257507860) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208302727) (lf 1134996725959720976) (lf 1098987168514752554) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 131956025983066) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045637) (lf 118760074371160) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 74772159496200) (lf 2056315) (lf 2056315))) (node (node (lf 18143082815497) (lf 123156241842260) (lf 972878681830260792) (lf 18143082815497)) (node (lf 1531963) (lf 900819985864507432) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 122610311200780) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 9002902895471056437256) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698373275) (lf 927853683088670736) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 900818887158333492) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 12818448426) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 120952453726220) (lf 3424565) (lf 3424565))) (node (node (lf 56628003282983) (lf 117659824472116) (lf 56628003282983) (lf 56628003282983)) (node (lf 14765629642) (lf 9298239982621621616704) (lf 14765629642) (lf 14765629642)) (node (lf 62129856946257) (lf 1004418178912763974) (lf 62129856946257) (lf 62129856946257)) (node (lf 3490139) (lf 7969939277134040809492) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155655) (lf 3506535) (lf 7231952430489609371686) (lf 155655)) (node (lf 1333096278779019272) (lf 12482936890) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 62127843434513) (lf 113263388557390) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 118760074313808) (lf 16846315731) (lf 16846315731))) (node (node (lf 79174032212100) (lf 16912769148) (lf 9002839868166017318962) (lf 79174032212100)) (node (lf 134702322573461) (lf 9297969746852769595420) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348821) (lf 909801897895477256) (lf 53332287348821) (lf 53332287348821)) (node (lf 139105067245789) (lf 6789149491433807593480) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013707411) (lf 131951059927056) (lf 9002983993249698086980) (lf 12013707411)) (node (lf 2072733) (lf 13690896424) (lf 2072733) (lf 2072733)) (node (lf 1826911) (lf 1004413777510744084) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 801722100888010764) (lf 3178765) (lf 3178765))) (node (node (lf 221207) (lf 9298239956233342550032) (lf 221207) (lf 221207)) (node (lf 44535120453701) (lf 7084387493895012302902) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1004421476105519154) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 9002758786880050085908) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3309941) (lf 972868784883367974) (lf 1597579)) (node (lf 1071961176664227982) (lf 117661166649416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102157552558725185994768402) (lf 1008919572671791182) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549861) (lf 1004423677276291154) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944059559947) (lf 131952334995496) (lf 9002983983354093436978) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 963882480913006620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961290) (lf 1098953083654496264) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 115457138689183988937637950) (lf 6789203534629336137736) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 810733704834072708) (lf 7084333429808762830864) (lf 111057922818122) (lf 810733704834072708)) (node (lf 1581241) (lf 1135030259721961512) (lf 1581241) (lf 1581241)) (node (lf 141302345474265) (lf 1099000914557960212) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473693) (lf 91266713174028) (lf 3473693) (lf 3473693))) (node (node (lf 1237135) (lf 12080021544) (lf 1237135) (lf 1237135)) (node (lf 119310502125705) (lf 8265042167208377647162) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 122607895412792) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 9002812830075578630164) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 945857082320945194) (lf 13221568645)) (node (lf 11289920815357227335731) (lf 131955220676686) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 51132995625029) (lf 1135030259721961556) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023669) (lf 122610311331932) (lf 2023669) (lf 2023669))) (node (node (lf 9731956871) (lf 1008916278633300040) (lf 909828287046959160) (lf 9731956871)) (node (lf 31339772813353) (lf 927837185984806952) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 122608834625548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 9002839845076273135624) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 8043645186436697161744) (lf 1098993765584830546) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 837768492375031860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1004423674323501094) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 891820483057057804) (lf 3326247) (lf 3326247))) (node (node (lf 15101075617) (lf 13691633710) (lf 15101075617) (lf 15101075617)) (node (lf 129207314784459) (lf 1135019269169315904) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449731119) (lf 107764958199876) (lf 7449731119) (lf 7449731119)) (node (lf 3277139) (lf 891794095449096212) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 115454224498730) (lf 11208417415)) (node (lf 3825639475) (lf 138554572243056) (lf 3825639475) (lf 3825639475)) (node (lf 1761367) (lf 122604673400840) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 74774038544392) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389081661512728588) (lf 1008926174237950042) (lf 1098979471933669432) (lf 10035389081661512728588)) (node (lf 11585104751532957843482) (lf 900822184887795752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12839492374438441861148) (lf 134148203995148) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3219847) (lf 945830694042075144) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 1080976070419546128) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 9298059832039456702516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 120959097602090) (lf 7852564549) (lf 7852564549)) (node (lf 3309881) (lf 115455969345548) (lf 3309881) (lf 3309881))) (node (node (lf 56628540137479) (lf 138550545711156) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535523139655) (lf 981896882375311432) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242064) (lf 1004423676470984774) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3244381) (lf 8117540251321749930004) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309933) (lf 7748461264554416341030) (lf 9518817189505810874372)) (node (lf 1342130966965370923) (lf 109964048269376) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 62128917192721) (lf 119860458373204) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 120952655151184) (lf 2007157) (lf 2007157))) (node (node (lf 109960827576454) (lf 864780749122306076) (lf 882803390747803698) (lf 109960827576454)) (node (lf 16443154581) (lf 7379562406379015110684) (lf 16443154581) (lf 16443154581)) (node (lf 12691792317210438565960) (lf 122604673957896) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249050845) (lf 7969741112153366380552) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013756563) (lf 7379400270195359711248) (lf 972886377069412422) (lf 12013756563)) (node (lf 516155) (lf 113255335444520) (lf 516155) (lf 516155)) (node (lf 778319) (lf 945860935041040404) (lf 778319) (lf 778319)) (node (lf 3293453) (lf 909808493555515404) (lf 3293453) (lf 3293453))) (node (node (lf 778263) (lf 100066027552796) (lf 778263) (lf 778263)) (node (lf 44535120453641) (lf 864791189650931766) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 882810542673657912) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 909808493555695636) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 3187075) (lf 9002956955159259398182) (lf 1089541)) (node (lf 12953444497) (lf 138551887888456) (lf 12953444497) (lf 12953444497)) (node (lf 133605361377491) (lf 8265123242996786741326) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 1098993765584724050) (lf 2023543) (lf 2023543))) (node (node (lf 1206973497100812292) (lf 1008905283517022260) (lf 882806687403638840) (lf 1206973497100812292)) (node (lf 101717107859607) (lf 1135019266753396764) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 122605478772748) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 7969795155348894924808) (lf 2105567) (lf 2105567))) (node (node (lf 810733704834072708) (lf 810727103401459728) (lf 990907372917112912) (lf 810733704834072708)) (node (lf 565315) (lf 819750795330633774) (lf 565315) (lf 565315)) (node (lf 9445746397716005191840) (lf 860288695038050342) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473695) (lf 134148203560972) (lf 3473695) (lf 3473695))) (node (node (lf 1826959) (lf 13422362664) (lf 1826959) (lf 1826959)) (node (lf 13490495625) (lf 8265123232001670463546) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 1099000916973879352) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457359) (lf 828743700665794580) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543577607) (lf 810737552788455440) (lf 909834881834975274) (lf 1543577607)) (node (lf 133602945179827) (lf 15033172052) (lf 133602945179827) (lf 133602945179827)) (node (lf 46734814781461) (lf 9298167937122211463254) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248985273) (lf 134148204101727) (lf 17248985273) (lf 17248985273))) (node (node (lf 13892706443) (lf 119860458971226) (lf 990893079265935416) (lf 13892706443)) (node (lf 11511056563710617616424) (lf 819754091852234792) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 53332555817045) (lf 115461539381260) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969217) (lf 7969876220142187741192) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 918844284810625040) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878649893058) (lf 864790090139303988) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925351) (lf 1099000915765919782) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 107759387836428) (lf 3309867) (lf 3309867))) (node (node (lf 6778429481) (lf 131953073193006) (lf 6778429481) (lf 6778429481)) (node (lf 120410416439435) (lf 981890277923520576) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 1098986069003329604) (lf 16175194287) (lf 16175194287)) (node (lf 3424599) (lf 9002902902068126203924) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 12885450816) (lf 134148203872298) (lf 1122313)) (node (lf 7852171315) (lf 112160655343644) (lf 7852171315) (lf 7852171315)) (node (lf 119311441748167) (lf 860278797419986952) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 6567707497755597504520) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805715081) (lf 9664004112) (lf 9002902928456405270596) (lf 10805715081)) (node (lf 138001260109979) (lf 112163071459368) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733389981) (lf 105013292908564) (lf 121510733389981) (lf 121510733389981)) (node (lf 3318163) (lf 1098953083654373384) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 8265069165716397735952) (lf 10537361557) (lf 10537361557)) (node (lf 127007486189767) (lf 1080976072835465268) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876165) (lf 134155384815658) (lf 1876165) (lf 1876165)) (node (lf 3473723) (lf 1098997064119549964) (lf 3473723) (lf 3473723))) (node (node (lf 10847144912192706764806) (lf 13691699254) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 113813078204559) (lf 7896134315027861192776) (lf 113813078204559) (lf 113813078204559)) (node (lf 2105585) (lf 1099000917913403462) (lf 2105585) (lf 2105585)) (node (lf 3375457) (lf 1098959680724369428) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 9002839861568947552294) (lf 1335429)) (node (lf 25841409253391) (lf 117660629778496) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 1008923977966157910) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 7248535632) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2885787659) (lf 981874339434151964) (lf 8117459203021131530290) (lf 2885787659)) (node (lf 31339772796951) (lf 8265006121918684200988) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549291054346960968) (lf 1004421473286946824) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1056879) (lf 801715503818424328) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 864770297587630096) (lf 7969939304621831503942) (lf 1220629)) (node (lf 1564859) (lf 1135020364117164072) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 972858889748545556) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 990873288056143884) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 13691486236) (lf 1319063) (lf 1319063)) (node (lf 48933166948361) (lf 8265042165009354391606) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175112393) (lf 1004411580903374904) (lf 16175112393) (lf 16175112393)) (node (lf 3260743) (lf 81371108556820) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 1098969576329019430) (lf 4630585349)) (node (lf 1974417) (lf 14631403610) (lf 1974417) (lf 1974417)) (node (lf 981902380672499858) (lf 9298239990318203011150) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023655) (lf 1004423677678944344) (lf 2023655) (lf 2023655))) (node (node (lf 1171471) (lf 927847087293972544) (lf 882806689282687032) (lf 1171471)) (node (lf 135801968320663) (lf 1008892084881096732) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 105015306240012) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 7231952413996934955016) (lf 2056415) (lf 2056415))) (node (node (lf 5838659591) (lf 9297969740255699828752) (lf 118754504278096) (lf 5838659591)) (node (lf 1614019) (lf 918844286823890990) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1004410480183771174) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 1098976173398310924) (lf 3195173) (lf 3195173))) (node (node (lf 4362346525) (lf 14362001448) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694914) (lf 8043681241621995257920) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441399517284) (lf 122608700489796) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211601) (lf 828743702544842772) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 927831143100301328) (lf 107759387836458) (lf 4765048839)) (node (lf 133603213631667) (lf 123159664394326) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076821) (lf 9298240000213807661152) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105561) (lf 801715503818178568) (lf 2105561) (lf 2105561))) (node (node (lf 7600842263877932630150) (lf 1008919577168183374) (lf 8117513249515194957880) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 927840484519739432) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294557) (lf 118753631862796) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050849) (lf 7748524298456525225992) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627475) (lf 8043681215233716191248) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878448541828) (lf 8855301945472603127860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 107764957872170) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 111056043720716) (lf 3457327) (lf 3457327))) (node (node (lf 1315106070263562244) (lf 109963242962996) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8634058123378647646346) (lf 8855419045659984740416) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 1004413780866187334) (lf 16040911023) (lf 16040911023)) (node (lf 3359067) (lf 972858889278717972) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061023700435124228) (lf 13825761358) (lf 1098997064119549994) (lf 9740061023700435124228)) (node (lf 64325255864341) (lf 1008892084880736284) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 1004400582565707784) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 7453151213295266594824) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 105562780467216) (lf 990899676335702084) (lf 3422724115)) (node (lf 1532061) (lf 112163608395816) (lf 1532061) (lf 1532061)) (node (lf 139103322218653) (lf 828743699524943892) (lf 139103322218653) (lf 139103322218653)) (node (lf 3457287) (lf 9002956938666584981512) (lf 3457287) (lf 3457287))) (node (node (lf 121506840682645) (lf 1008885487811330064) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 8855364995867386429492) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798663) (lf 882803389875388466) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 6567788569145960087572) (lf 3375425) (lf 3375425))) (node (node (lf 1035927981531652258) (lf 119858981978166) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998050958) (lf 9298086864632337252424) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 972888583004946506) (lf 7986896947) (lf 7986896947)) (node (lf 3490145) (lf 91264834158630) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 801731998506172454) (lf 90117)) (node (lf 2751782921) (lf 109963645616186) (lf 2751782921) (lf 2751782921)) (node (lf 44535523123217) (lf 8265123239698251857992) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 1099000918181838922) (lf 16443662515) (lf 16443662515))) (node (node (lf 9740205152083120300036) (lf 14630469699) (lf 7969822200036403380274) (lf 9740205152083120300036)) (node (lf 134702591025331) (lf 810733700471226396) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061472918) (lf 891787499385962504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 666607518889443336) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82814444134824463330082835) (lf 117657408552976) (lf 9002956971651933814852) (lf 82814444134824463330082835)) (node (lf 2072769) (lf 1008916274136809512) (lf 2072769) (lf 2072769)) (node (lf 9298167940976811278492) (lf 1004410478975811604) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3293449) (lf 1098953083654602760) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 9298140877041540218896) (lf 270359) (lf 270359)) (node (lf 8486466154191170060422) (lf 8265123228703135580212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023655) (lf 122607492530226) (lf 2023655) (lf 2023655)) (node (lf 3522881) (lf 7969741118750436147220) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3178869) (lf 9002893904764476096550) (lf 1597575)) (node (lf 11745419407) (lf 13691846728) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 1135030265090900064) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549875) (lf 972892974609006674) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624270987) (lf 113260637044776) (lf 97863783284786) (lf 13624270987)) (node (lf 65424633258007) (lf 8043681221830785957916) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866687688) (lf 122604674187272) (lf 123159866687688) (lf 123159866687688)) (node (lf 974959) (lf 945830694041763848) (lf 974959) (lf 974959))) (node (node (lf 83418980840616371454885892) (lf 1008885487810969616) (lf 9003002008747719229510) (lf 83418980840616371454885892)) (node (lf 1441222253865320504) (lf 1008923970718318632) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 106390194929471084095537184) (lf 81371108990996) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326229) (lf 91264834125836) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 123155772080156) (lf 1269903) (lf 1269903)) (node (lf 13490512069) (lf 864793388674187322) (lf 13490512069) (lf 13490512069)) (node (lf 7315742795) (lf 972882535221231672) (lf 7315742795) (lf 7315742795)) (node (lf 3195211) (lf 801722102901522452) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 882806686598234154) (lf 4630683653)) (node (lf 63225878454323) (lf 117661569302606) (lf 63225878454323) (lf 63225878454323)) (node (lf 48933972369477) (lf 1080983764853276756) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 1098997064119607384) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239495) (lf 1135012670153392192) (lf 9002902921859335503928) (lf 3154239495)) (node (lf 9076653868811560468630) (lf 9298167905236374257692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 122608700391436) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 7969822176946659196936) (lf 1958111) (lf 1958111))) (node (node (lf 14429642887) (lf 7600923328666862616592) (lf 8117540285406610391122) (lf 14429642887)) (node (lf 11953940565910847266882) (lf 6863008549512073887796) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 942147) (lf 972882534013272102) (lf 942147) (lf 942147)) (node (lf 3162407) (lf 972878680487821324) (lf 3162407) (lf 3162407))) (node (node (lf 10805813393) (lf 98967723868206) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 112163071623232) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 1004421477313478724) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 8117450179329202356244) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 111056043720746) (lf 13355786375)) (node (lf 8929061900174174208146) (lf 138553095848026) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995510293) (lf 122610311200831) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 945830694041518088) (lf 8389615707) (lf 8389615707))) (node (node (lf 44531361882121) (lf 131952334995540) (lf 9002983986652628320312) (lf 44531361882121)) (node (lf 32439015923739) (lf 100061195714600) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556701) (lf 12818677772) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248821441) (lf 909801896888844296) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618171440365453450) (lf 112159850397712) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687883271) (lf 8043681235024925491252) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 6375997482) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 7248412684) (lf 3424567) (lf 3424567))) (node (node (lf 30239724199943) (lf 119858847760436) (lf 30239724199943) (lf 30239724199943)) (node (lf 120960038027460) (lf 927853686846767176) (lf 120960038027460) (lf 120960038027460)) (node (lf 70926084186193) (lf 972886377539240006) (lf 70926084186193) (lf 70926084186193)) (node (lf 3539291) (lf 8117513229723985657876) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548871) (lf 3178861) (lf 7305739406784581795878) (lf 548871)) (node (lf 32438747488267) (lf 117660227125306) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192777) (lf 981897982155374670) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315699) (lf 118753631862864) (lf 16846315699) (lf 16846315699))) (node (node (lf 900799099506311300) (lf 89620666974236) (lf 7305793456577180106802) (lf 900799099506311300)) (node (lf 12416622741) (lf 7084369465202851627036) (lf 12416622741) (lf 12416622741)) (node (lf 48934106603593) (lf 1004413776705437704) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599029) (lf 7231871349203642138632) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161191059) (lf 138548129792016) (lf 9003002007648207601732) (lf 14161191059)) (node (lf 1135012671697354908) (lf 123158993305640) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 794719) (lf 105013293219860) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 828743699054886924) (lf 3195149) (lf 3195149))) (node (node (lf 221199) (lf 10469310492) (lf 221199) (lf 221199)) (node (lf 48933166964805) (lf 7379535399074901999670) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1004423675128807474) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 801722100888190996) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3342709) (lf 990883183661285414) (lf 1335443)) (node (lf 1581231) (lf 119860189937736) (lf 1581231) (lf 1581231)) (node (lf 102158438002440724053245970) (lf 1080977167783460942) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549813) (lf 115461539594322) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944059559941) (lf 138546787147816) (lf 9003001997752602951730) (lf 15944059559941)) (node (lf 101717107957927) (lf 981896879422521372) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 1099000913752653832) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105595) (lf 7231925392399170682888) (lf 2105595) (lf 2105595))) (node (node (lf 85771907383428) (lf 7084360451406527102992) (lf 8117540281008563880010) (lf 85771907383428)) (node (lf 1581217) (lf 6715425586424339398702) (lf 1581217) (lf 1581217)) (node (lf 123709890961569) (lf 105014500868134) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490077) (lf 1098969576328445964) (lf 3490077) (lf 3490077))) (node (node (lf 1564823) (lf 12214255656) (lf 1564823) (lf 1564823)) (node (lf 13490512009) (lf 927843783457488954) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 1098979471933300792) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 7231952420594004721684) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 10939924496) (lf 972878680487821354) (lf 13221666949)) (node (lf 11289920813158069854226) (lf 138552290541646) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327672045651) (lf 8265123247394833252438) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023641) (lf 1098999263142862940) (lf 2023641) (lf 2023641))) (node (node (lf 11745239183) (lf 113263389204558) (lf 9002920936257845018680) (lf 11745239183)) (node (lf 35737953558569) (lf 95663149137960) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 111063492804620) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 7305793433487435923464) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 8265006115321614434320) (lf 990910672525819992) (lf 6107144219)) (node (lf 11953940565910645915652) (lf 8264979113515059462196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990885) (lf 105014501408806) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 107757508788236) (lf 3424553) (lf 3424553))) (node (node (lf 1008911880453062800) (lf 11677630510) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410282221707) (lf 927847081992372288) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194347) (lf 107759388057668) (lf 16175194347) (lf 16175194347)) (node (lf 3293523) (lf 7748524305053594992660) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 118753162035242) (lf 13355901063)) (node (lf 31339638579221) (lf 783712100156768284) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 860268901815189512) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 1098953083653816328) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389081661512728584) (lf 1080987066810892384) (lf 891820483728162884) (lf 10035389081661512728584)) (node (lf 12550824091) (lf 927843783054671912) (lf 12550824091) (lf 12550824091)) (node (lf 123709890977997) (lf 134155384815628) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227907) (lf 972852292208951304) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 927820693713305616) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 927853685504589876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 958565) (lf 122610311200810) (lf 958565) (lf 958565)) (node (lf 3359035) (lf 1098993765584617484) (lf 3359035) (lf 3359035))) (node (node (lf 10846928735012546469894) (lf 102266795671606) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 100949364644900102929465358) (lf 1008918480139583560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657395039200723024) (lf 108858899685446) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3277149) (lf 972858890620960788) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 7969822193439333613606) (lf 1106053)) (node (lf 1342130966160039946) (lf 13691781184) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 12396716473473078771784) (lf 123158993305684) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68727329415221) (lf 122610311200848) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 109960827576452) (lf 864776894858919964) (lf 9002893911361545863218) (lf 109960827576452)) (node (lf 1098979476296319124) (lf 7600923335263932383260) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1549291054346977364) (lf 945830694914506760) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16980549853) (lf 8117315064743311228936) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161240211) (lf 702640712344371216) (lf 990900775847329862) (lf 14161240211)) (node (lf 516151) (lf 981897974504865832) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 945837291984273428) (lf 1843423) (lf 1843423)) (node (lf 3326221) (lf 81369229328396) (lf 3326221) (lf 3326221))) (node (node (lf 778255) (lf 102265050841116) (lf 778255) (lf 778255)) (node (lf 48933166964745) (lf 9298023804341949300790) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974503) (lf 882806688410271800) (lf 1974503) (lf 1974503)) (node (lf 3162439) (lf 81369229508628) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3219847) (lf 8117540261217354580006) (lf 872488965)) (node (lf 16174669969) (lf 13826097230) (lf 16174669969) (lf 16174669969)) (node (lf 120410953375891) (lf 9298140911126400680014) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 1099000918718709842) (lf 7986798647) (lf 7986798647))) (node (node (lf 1206980094371930122) (lf 100066497560630) (lf 7748515317645549535288) (lf 1206980094371930122)) (node (lf 135802102669479) (lf 7896134290838605381660) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 105014500835340) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 8117369107938839773192) (lf 2105535) (lf 2105535))) (node (node (lf 98966516703364) (lf 8043591143241168617488) (lf 115455969345616) (lf 98966516703364)) (node (lf 581699) (lf 7379535394676855488558) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 1004403883113906214) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490079) (lf 828760191729549324) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627507527822) (lf 1671208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14564270217) (lf 918844288031850560) (lf 14564270217) (lf 14564270217)) (node (lf 13429788193594314408036) (lf 891820484734795844) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 7748461254658811691028) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 864780748316999696) (lf 107757508788266) (lf 2617319431)) (node (lf 133603213615283) (lf 16107044948) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135158293) (lf 8855446081551400173658) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007257) (lf 134155384815724) (lf 2007257) (lf 2007257))) (node (node (lf 11745222791) (lf 123158993854560) (lf 101162318168120) (lf 11745222791)) (node (lf 1405158271937331252) (lf 864790088797028392) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 68725987057755) (lf 115455096930316) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 882780301003620360) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361547) (lf 7600959357463881646096) (lf 10537361547) (lf 10537361547)) (node (lf 918844288368394372) (lf 7896071253637961613364) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990887) (lf 105015306240042) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 1098986069003108364) (lf 3359023) (lf 3359023))) (node (node (lf 160532187643908) (lf 138550143057966) (lf 160532187643908) (lf 160532187643908)) (node (lf 8634058124478226456770) (lf 1008911876090396736) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943823) (lf 1099000917779185732) (lf 16040943823) (lf 16040943823)) (node (lf 3178841) (lf 909808493958610964) (lf 3178841) (lf 3178841)))) (node (node (node (lf 22541129293831) (lf 13423108168) (lf 115455969345578) (lf 22541129293831)) (node (lf 64324987412501) (lf 927827290380107804) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 1004393985495842824) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 6789068426640514777096) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970662170760) (lf 95667175669776) (lf 909834882237677636) (lf 87970662170760)) (node (lf 1126004372998078618) (lf 927847081589604392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766813) (lf 81370236141588) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326211) (lf 7969939270536971042824) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230805) (lf 8855364976076177129488) (lf 121506572230805) (lf 121506572230805)) (node (lf 113812943986823) (lf 1135019268364009524) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547845) (lf 860288695843356722) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 1098999263142838284) (lf 3506491) (lf 3506491))) (node (node (lf 100617059360903) (lf 113261912113206) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 8043708267617806041160) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 111063492853834) (lf 1990771) (lf 1990771)) (node (lf 3408225) (lf 828753594659717158) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 882796791798988838) (lf 1597573)) (node (lf 61026049810471) (lf 119859653066816) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618231379) (lf 1008926176989413466) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936101522781667380) (lf 134153237332048) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5033271307) (lf 1008895937198424092) (lf 9002902918560800620594) (lf 5033271307)) (node (lf 65424767508531) (lf 8855301932278463594524) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709622509769) (lf 990866691188293640) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056863) (lf 828737101985300488) (lf 1056863) (lf 1056863))) (node (node (lf 29139004465171) (lf 900799095143464976) (lf 9002956972751445442630) (lf 29139004465171)) (node (lf 1564855) (lf 117653516222504) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 1004421474092253204) (lf 1843297) (lf 1843297)) (node (lf 3424531) (lf 81371108376588) (lf 3424531) (lf 3424531))) (node (node (lf 1319055) (lf 113260167282716) (lf 1319055) (lf 1319055)) (node (lf 48933703852041) (lf 112162400534582) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876169) (lf 1004413779926663224) (lf 1876169) (lf 1876169)) (node (lf 3293511) (lf 1098959680723828756) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 828760191729549354) (lf 1409392645)) (node (lf 131954281660560) (lf 15034056800) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089988771729391762) (lf 981902372551442516) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023639) (lf 118760074477656) (lf 2023639) (lf 2023639))) (node (node (lf 1140973579) (lf 105564055699520) (lf 9002893914660080746552) (lf 1140973579)) (node (lf 7010591510958326464662) (lf 1134992876326518812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 105015708942348) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056383) (lf 7305739390291907379208) (lf 2056383) (lf 2056383))) (node (node (lf 5838921751) (lf 7084387473004291375120) (lf 1098997064119550032) (lf 5838921751)) (node (lf 1630403) (lf 900815588623450158) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 891817740720455718) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 882806686598234124) (lf 3227941) (lf 3227941))) (node (node (lf 6509830173) (lf 14630469672) (lf 6509830173) (lf 6509830173)) (node (lf 12175256455500754599946) (lf 8265042170506912530496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868452) (lf 945863686705791044) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244369) (lf 9002839851673342902292) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79187223900077411688054791) (lf 89619862028304) (lf 1098986069003108394) (lf 79187223900077411688054791)) (node (lf 133602945163411) (lf 131955757547606) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327403610181) (lf 12818571276) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105529) (lf 828737101985054728) (lf 2105529) (lf 2105529))) (node (node (lf 1187857) (lf 1080977171206242382) (lf 945857084065988664) (lf 1187857)) (node (lf 12953526455) (lf 98961684070440) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 122610042732556) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105585) (lf 7969885227341442498568) (lf 2105585) (lf 2105585))) (node (node (lf 14698111123) (lf 8265042144118633463824) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 9298023803242437673012) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 107758515421226) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 1098989367538040844) (lf 3506479) (lf 3506479))) (node (node (lf 160535408967684) (lf 13691682868) (lf 160535408967684) (lf 160535408967684)) (node (lf 8634058124478159274122) (lf 9298140903429819285568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 108858027147334) (lf 16040714415) (lf 16040714415)) (node (lf 3391835) (lf 990873288056635412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 1335380) (lf 134148204101674) (lf 9740205138888510980100)) (node (lf 7852171285) (lf 1134992876326158364) (lf 7852171285) (lf 7852171285)) (node (lf 135804116164759) (lf 860288693024784392) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298289549712696230074) (lf 666607517010395144) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 109960827043856) (lf 107759387934788) (lf 5570207763)) (node (lf 2072763) (lf 927851479636181032) (lf 2072763) (lf 2072763)) (node (lf 139103053652125) (lf 860288693830090772) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178761) (lf 8117540244724680163336) (lf 3178761) (lf 3178761))) (node (node (lf 14832378013) (lf 1080943082922999824) (lf 14832378013) (lf 14832378013)) (node (lf 118211393151111) (lf 963869282075836468) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 1004410480989077554) (lf 7986798631) (lf 7986798631)) (node (lf 3408193) (lf 6789149498030877360148) (lf 3408193) (lf 3408193))) (node (node (lf 1035923583015338118) (lf 123157516910646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998018190) (lf 963880277192114248) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 972888576562495562) (lf 7718199347) (lf 7718199347)) (node (lf 3514795) (lf 945847186716180518) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 8117369124431514189862) (lf 155653)) (node (lf 31338833174537) (lf 13691732026) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 8855446071655795523656) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 115455096930384) (lf 16577880275) (lf 16577880275))) (node (node (lf 110510650499207) (lf 15033720928) (lf 8117396152626348228658) (lf 110510650499207)) (node (lf 12148170901) (lf 8043591149838238384156) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 1004411577682149384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619420) (lf 9002677715489687502856) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10134659219) (lf 119856431841296) (lf 8117540277710028996676) (lf 10134659219)) (node (lf 1482909) (lf 1080973869248479272) (lf 1482909) (lf 1482909)) (node (lf 1135028616763637916) (lf 891794096455729172) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326217) (lf 747678904554258444) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 8855446040869469945872) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 8855446060660679245876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892551) (lf 1004418177570586674) (lf 1892551) (lf 1892551)) (node (lf 3547567) (lf 8117315071340380995604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3228021) (lf 891803991053746214) (lf 1204363)) (node (lf 16040452263) (lf 113263120072776) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 1135039061183922288) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662517) (lf 1004421478253002834) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624369291) (lf 10939433000) (lf 1098976173398556722) (lf 13624369291)) (node (lf 65424633159703) (lf 8265042150715703230492) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1098953083654234120) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 972852292208640008) (lf 974943) (lf 974943))) (node (node (lf 99516339626131) (lf 1080943082922639376) (lf 1098987168515063878) (lf 99516339626131)) (node (lf 11806492703664705568800) (lf 1008926169741606952) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106390194929471084095471648) (lf 122605479493652) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375389) (lf 945847186716147724) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 131951865233436) (lf 1564827) (lf 1564827)) (node (lf 110514274869385) (lf 8043645209526441345082) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 1004421476508172344) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 7969795161945964691476) (lf 3244363) (lf 3244363)))) (node (node (node (lf 565253) (lf 3473791) (lf 909828284765110314) (lf 565253)) (node (lf 32439284424723) (lf 119860592590926) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610195) (lf 1135026961187029076) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781943) (lf 1099000919121363032) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 112163609141320) (lf 909828285167910968) (lf 5301985295)) (node (lf 1515577) (lf 810743593928343592) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 108864469516300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 8117396129536604045320) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 864770298930003984) (lf 9002984000946279481426) (lf 14429905047)) (node (lf 11953868501719538221060) (lf 819754093865517108) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13060808272824844976194) (lf 1004421475300212774) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3211559) (lf 101162317971468) (lf 3211559) (lf 3211559))) (node (node (lf 15100813469) (lf 102266258800686) (lf 15100813469) (lf 15100813469)) (node (lf 129206509478091) (lf 1008918479602712640) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 990899676537126980) (lf 7584210991) (lf 7584210991)) (node (lf 3195219) (lf 882786898073387028) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208351879) (lf 1335336) (lf 972888576092618794) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 131956428636256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 120959097626716) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 972852292208394248) (lf 8389615675) (lf 8389615675))) (node (node (lf 44532435656717) (lf 1008923975214694486) (lf 990893080339775544) (lf 44532435656717)) (node (lf 67623924949035) (lf 1008906378532012072) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861204) (lf 7248535564) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3162371) (lf 7748542312855034740744) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 981896878617214992) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 8265042163909842763828) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 115461539381290) (lf 7315693637) (lf 7315693637)) (node (lf 3211577) (lf 134148203872268) (lf 3211577) (lf 3211577))) (node (node (lf 56628540203047) (lf 123157382692916) (lf 56628540203047) (lf 56628540203047)) (node (lf 14765629636) (lf 112163608494152) (lf 14765629636) (lf 14765629636)) (node (lf 1657395039200723052) (lf 1004421477447696454) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178845) (lf 945837292856688660) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155659) (lf 3244397) (lf 7453313359374526644262) (lf 155659)) (node (lf 58827831894059) (lf 119859250413626) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750363153) (lf 1008919579919646798) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 122610042732624) (lf 16309182643) (lf 16309182643))) (node (node (lf 900799099506311300) (lf 85766403588124) (lf 882803388868755506) (lf 900799099506311300)) (node (lf 16443187381) (lf 819740899725983772) (lf 16443187381) (lf 16443187381)) (node (lf 53332287348809) (lf 105012487913480) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599005) (lf 7305658325498614562824) (lf 16980599005) (lf 16980599005))) (node (node (lf 12013723795) (lf 6641530507245635469328) (lf 1098986069003436100) (lf 12013723795)) (node (lf 1564735) (lf 131955086458920) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 81370236452884) (lf 778331) (lf 778331)) (node (lf 3244301) (lf 882786895388639244) (lf 3244301) (lf 3244301))) (node (node (lf 778267) (lf 95667980976156) (lf 778267) (lf 778267)) (node (lf 40136939708425) (lf 837769591886659638) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1098983324385181746) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 828743699055067156) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3252619) (lf 91266713518118) (lf 1597587)) (node (lf 1433745) (lf 123158724870216) (lf 1433745) (lf 1433745)) (node (lf 102158438020455122562727954) (lf 1135020364117213262) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443547829) (lf 115455969452114) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887580933094851559428) (lf 864790095440904244) (lf 1098976173398786098) (lf 9887580933094851559428)) (node (lf 101717107957911) (lf 1008918477186793500) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 105013292728332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 7305712368694143107080) (lf 2105591) (lf 2105591))) (node (node (lf 98966516703378) (lf 7379508356586416799760) (lf 1098989367538319434) (lf 98966516703378)) (node (lf 2105537) (lf 810743596075876398) (lf 2105537) (lf 2105537)) (node (lf 1153045214564942040) (lf 860285396503117862) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 111055640805388) (lf 3522845) (lf 3522845))) (node (node (lf 1826967) (lf 12482723880) (lf 1826967) (lf 1826967)) (node (lf 14564270277) (lf 1008908577555513402) (lf 14564270277) (lf 14564270277)) (node (lf 137454927306954) (lf 1098983324787834936) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359055) (lf 7305739396888977145876) (lf 3359055) (lf 3359055)))) (node (node (node (lf 107762072748165) (lf 734172510832263184) (lf 101162317971498) (lf 107762072748165)) (node (lf 102816619602099) (lf 14362001492) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 9298140915524447191126) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023609) (lf 1099000919389798492) (lf 2023609) (lf 2023609))) (node (node (lf 13892722831) (lf 13691543636) (lf 945857082321141816) (lf 13892722831)) (node (lf 35737953542185) (lf 981880382318559272) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956382669815962) (lf 12818448396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 882780299124572168) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644179) (lf 8855301925681393827856) (lf 9003002018643323879512) (lf 3959644179)) (node (lf 125907840344261) (lf 7379562419573154644020) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 122606687453222) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 945863679390810124) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 117659421818926) (lf 1368227) (lf 1368227)) (node (lf 129206375243915) (lf 8265069192104676802624) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194343) (lf 122608700719172) (lf 16175194343) (lf 16175194343)) (node (lf 3342675) (lf 7969885233938512265236) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13356032135) (lf 12483584058) (lf 120952453726250) (lf 13356032135)) (node (lf 64325255864371) (lf 864776894657396764) (lf 64325255864371) (lf 64325255864371)) (node (lf 103366625961301253300994070) (lf 666607518017028104) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599003) (lf 6124985639985762959368) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389081661512712200) (lf 1135039058432458864) (lf 7748524331441874059332) (lf 10035389081661512712200)) (node (lf 16845856947) (lf 1008908577555300392) (lf 16845856947) (lf 16845856947)) (node (lf 139103322218715) (lf 860278798225293332) (lf 139103322218715) (lf 139103322218715)) (node (lf 3285391) (lf 990866690986868744) (lf 3285391) (lf 3285391))) (node (node (lf 10478164982626875818004) (lf 7896134284241535614992) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768159698950) (lf 981896881033134132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827461) (lf 12818677802) (lf 827461) (lf 827461)) (node (lf 3391803) (lf 990910671452045324) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912193109426215) (lf 105565330604086) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100949364644900102929432590) (lf 1080976074177642568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200706640) (lf 122608834936902) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3293533) (lf 9002983966861419020308) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 8117396146029278461990) (lf 1138821)) (node (lf 1342130966965346314) (lf 113262583201856) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12396644407632502259728) (lf 131955086458964) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68727329169461) (lf 7248412735) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1138699) (lf 927831143905607708) (lf 891810588123512882) (lf 1138699)) (node (lf 1499191) (lf 864776895999770652) (lf 1499191) (lf 1499191)) (node (lf 1549287205854937160) (lf 1004418174752014344) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1153060609606975708) (lf 747672312182259720) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161436819) (lf 8043483056850111528976) (lf 108858899562566) (lf 14161436819)) (node (lf 516143) (lf 1008919572671741992) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 1004418175557320724) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 945837291111350284) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 105563585773596) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933703852101) (lf 918844287360761910) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892553) (lf 1004410481391730744) (lf 1892553) (lf 1892553)) (node (lf 3211591) (lf 945837291111530516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 972868786225610790) (lf 1409359877)) (node (lf 1581201) (lf 1671252) (lf 1581201) (lf 1581201)) (node (lf 133605361344659) (lf 8855446074954330406990) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 990910678095855704) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206980094170578948) (lf 1080966176089964602) (lf 7969876246530466807864) (lf 1206980094170578948)) (node (lf 100617327796375) (lf 8265069172313467502620) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 122606686879756) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 801715507710803976) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 8264952072126085890064) (lf 1098993765584617552) (lf 1237015)) (node (lf 614467) (lf 7379562416274619760686) (lf 614467) (lf 614467)) (node (lf 1153045214564909216) (lf 882810541465698342) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522847) (lf 882803388063301644) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 13825065000) (lf 1318945) (lf 1318945)) (node (lf 972888033719779464) (lf 7600959383852160712768) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1639371844329750628) (lf 1004411581708681284) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3539279) (lf 7969822183543728963604) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764803079) (lf 864770297789153296) (lf 945863679390810154) (lf 4764803079)) (node (lf 133602810945683) (lf 16912449620) (lf 133602810945683) (lf 133602810945683)) (node (lf 51133264076869) (lf 9298167939321234718810) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007225) (lf 666607512983797768) (lf 2007225) (lf 2007225))) (node (node (lf 13892706439) (lf 131955086876784) (lf 1098979471933440056) (lf 13892706439)) (node (lf 1405154423445291048) (lf 900818886352863272) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 53332555816989) (lf 122609640030220) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105597) (lf 9002893888271801679880) (lf 2105597) (lf 2105597))) (node (node (lf 12550643867) (lf 900799095949033488) (lf 12550643867) (lf 12550643867)) (node (lf 8412634141899923931268) (lf 8043645206227906461748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 105015708942378) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 108857020432396) (lf 3408175) (lf 3408175))) (node (node (lf 160535408967720) (lf 100067638165556) (lf 160535408967720) (lf 160535408967720)) (node (lf 8043708269824413548682) (lf 1135012667535818816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 909835989198389318) (lf 16040943791) (lf 16040943791)) (node (lf 3211609) (lf 909808495837659156) (lf 3211609) (lf 3211609)))) (node (node (node (lf 22541129293829) (lf 1671331) (lf 1098993765584617514) (lf 22541129293829)) (node (lf 3825639445) (lf 85767544438812) (lf 3825639445) (lf 3825639445)) (node (lf 119311441649815) (lf 105012487602184) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 7231790284410349322248) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 98965710602256) (lf 945863679390908484) (lf 1204243)) (node (lf 1581243) (lf 105558753935400) (lf 1581243) (lf 1581243)) (node (lf 139103322218701) (lf 801722103908155412) (lf 139103322218701) (lf 139103322218701)) (node (lf 3350935) (lf 8117513223126915891208) (lf 3350935) (lf 3350935))) (node (node (lf 14832345243) (lf 9298086833846011674640) (lf 14832345243) (lf 14832345243)) (node (lf 127008023060679) (lf 927840484922605620) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1004403883919212594) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 134148204101644) (lf 3522875) (lf 3522875))) (node (node (lf 127005875364007) (lf 12214501430) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 8265069196502723313736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 111057050402890) (lf 7852679251) (lf 7852679251)) (node (lf 3440993) (lf 882796790993469478) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 7748515307749944885286) (lf 1138823)) (node (lf 11142328850567594852390) (lf 123158187999296) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 47834460741651) (lf 1080983771027472474) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724904574675183108148) (lf 134148203995216) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2885902347) (lf 1080953531236483100) (lf 9002920932959310135346) (lf 2885902347)) (node (lf 65424767508503) (lf 9298023790048298139676) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272279) (lf 1004423672310235144) (lf 15101272279) (lf 15101272279)) (node (lf 1007735) (lf 882780298319052808) (lf 1007735) (lf 1007735))) (node (node (lf 46732801187861) (lf 112159850037264) (lf 8117540278809540624454) (lf 46732801187861)) (node (lf 1564847) (lf 123151745450024) (lf 1564847) (lf 1564847)) (node (lf 53332555800657) (lf 990873288258060308) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490067) (lf 1098959680723648524) (lf 3490067) (lf 3490067))) (node (node (lf 1564833) (lf 10469670940) (lf 1564833) (lf 1564833)) (node (lf 12101460473106039095304) (lf 1008906378532257846) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1974473) (lf 105015709139000) (lf 1974473) (lf 1974473)) (node (lf 3342663) (lf 6789203541226405904404) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106501) (lf 3539325) (lf 909824986230177834) (lf 106501)) (node (lf 1466419) (lf 16107798640) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 1008923970718318676) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023607) (lf 118754504335448) (lf 2023607) (lf 2023607))) (node (node (lf 1140973575) (lf 981890277923381312) (lf 891813886658396216) (lf 1140973575)) (node (lf 9076653869361651925158) (lf 8265105201110486532124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 122607894986764) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 7453313342881852227592) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 7379535378184181071888) (lf 120953527566416) (lf 12282159251)) (node (lf 1663171) (lf 8265042160611307880494) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 909832139229970470) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 891813885987192844) (lf 3260709) (lf 3260709))) (node (node (lf 4362346513) (lf 15033172008) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 8855337980866691924032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 945863680263340100) (lf 1957999) (lf 1957999)) (node (lf 3260753) (lf 882786896194338836) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9597689991) (lf 1008895936393117712) (lf 909835981346619434) (lf 9597689991)) (node (lf 6863008549520194945170) (lf 138552827412566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 107764958093380) (lf 48933972254741) (lf 48933972254741)) (node (lf 1777849) (lf 882780298318807048) (lf 1777849) (lf 1777849))) (node (node (lf 9346855575561) (lf 1135020366734786638) (lf 9002956965054864048184) (lf 9346855575561)) (node (lf 12953526453) (lf 1008905279020367912) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 120959097602060) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105569) (lf 8117459179931387346952) (lf 2105569) (lf 2105569))) (node (node (lf 12550627467) (lf 8855337954478412857360) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 918844287226544180) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 122608700391466) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 115454224498700) (lf 3162419) (lf 3162419))) (node (node (lf 1368103) (lf 113261777895476) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 8855446067257749012544) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855513644349823500462) (lf 122608834707526) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440987) (lf 81371108868116) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605864921497911300) (lf 14362632278) (lf 7231952437086679138354) (lf 79791760605864921497911300)) (node (lf 11363716797751741530132) (lf 6641611578635998052380) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798002144061571270) (lf 1004403881100640264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 7748299118475156291592) (lf 2072701) (lf 2072701))) (node (node (lf 3422740499) (lf 13691387920) (lf 1098986069003206724) (lf 3422740499)) (node (lf 16980074653) (lf 109956800512040) (lf 16980074653) (lf 16980074653)) (node (lf 1135030266232520908) (lf 1004403881905946644) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211529) (lf 972852293551194120) (lf 3211529) (lf 3211529))) (node (node (lf 14832345237) (lf 1134986279256752144) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489772093634) (lf 1008905279020630068) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 1004411580500721714) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 7231871355800711905300) (lf 3440961) (lf 3440961))) (node (node (lf 1035927981061849222) (lf 131953610063926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 1008916274136907848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 1004421477716131914) (lf 16577896691) (lf 16577896691)) (node (lf 3539297) (lf 972868784883056678) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 9002812839971183280166) (lf 90119)) (node (lf 3825541129) (lf 113262180548666) (lf 3825541129) (lf 3825541129)) (node (lf 53331750412305) (lf 9298167929425630068808) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 122609640030288) (lf 16577880243) (lf 16577880243))) (node (node (lf 110510650499205) (lf 16107462768) (lf 828760195219259442) (lf 110510650499205)) (node (lf 16443154611) (lf 8264952078723155656732) (lf 16443154611) (lf 16443154611)) (node (lf 1777753) (lf 909832137216704520) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227553884) (lf 747672307753074696) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10403094675) (lf 123154966773776) (lf 972885278900027460) (lf 10403094675)) (node (lf 2072757) (lf 113263388508200) (lf 2072757) (lf 2072757)) (node (lf 1135030266232406172) (lf 1004411578487455764) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3440907) (lf 81366679191564) (lf 3440907) (lf 3440907))) (node (node (lf 778273) (lf 9298167898639304491024) (lf 778273) (lf 778273)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 1892519) (lf 972882534818578482) (lf 1892519) (lf 1892519)) (node (lf 3178821) (lf 747678909252026388) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3277173) (lf 7748542329347709157414) (lf 1335435)) (node (lf 16040452239) (lf 13422461000) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020456222141603906) (lf 981897974504915022) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664576181) (lf 990907373118521426) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 111061010333835) (lf 123156241842216) (lf 9002956961756329164850) (lf 111061010333835)) (node (lf 93696104730989123407855638) (lf 112160655704092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1098983321566609416) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 1098953083654062088) (lf 909407) (lf 909407))) (node (node (lf 99516339626117) (lf 1134986279256391696) (lf 990902974870585418) (lf 99516339626117)) (node (lf 1441222253865320480) (lf 1080987063388209192) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106390194929471083827036192) (lf 1098959680724262932) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3391773) (lf 972868784883023884) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 138548935098396) (lf 1826971) (lf 1826971)) (node (lf 14564270279) (lf 7600959380553625829434) (lf 14564270279) (lf 14564270279)) (node (lf 7181262891) (lf 105015709368376) (lf 7181262891) (lf 7181262891)) (node (lf 3260747) (lf 801722104780570644) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 101160438923306) (lf 10000343173)) (node (lf 11289668611578937106450) (lf 123159127523406) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 48933972369429) (lf 1080987063388209236) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 120959097733212) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 981894680869027912) (lf 7969903268128231079992) (lf 9731956875)) (node (lf 35737953558581) (lf 864786790262095912) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 108858027065356) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 828737105475076104) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 963870385950048390) (lf 7896071233846752313360) (lf 9003002015344788996178) (lf 963870385950048390)) (node (lf 11953940559313576148996) (lf 7084387492795500675124) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892581) (lf 990896932522786854) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1098979471933243404) (lf 3309863) (lf 3309863))) (node (node (lf 15100813457) (lf 105564793733166) (lf 15100813457) (lf 15100813457)) (node (lf 113813212455051) (lf 1080976073640771648) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449927727) (lf 1004423676336767044) (lf 7449927727) (lf 7449927727)) (node (lf 3227987) (lf 9002893894868871446548) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355835527) (lf 11678277678) (lf 1098989367538040874) (lf 13355835527)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 105012487356424) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 990866690986311688) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389073414974177288) (lf 1008923977362178134) (lf 9003002001051137835064) (lf 10035389073414974177288)) (node (lf 11585104751532957909018) (lf 864793387331960872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839366271999406669852) (lf 134153237331980) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3187075) (lf 9002920909869565952008) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1008918476381487120) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 8855337974269622157364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893029) (lf 118760074313770) (lf 893029) (lf 893029)) (node (lf 3277113) (lf 972892974139195404) (lf 3277113) (lf 3277113))) (node (node (lf 56628003266567) (lf 131953475846196) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695823) (lf 963882483865796680) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171728) (lf 990900776048754758) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3195229) (lf 9002956945263654748180) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 548883) (lf 3260781) (lf 828753596270444582) (lf 548883)) (node (lf 1342104577880973322) (lf 123157785346106) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 62127843385361) (lf 1080977173957705806) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 120959097602128) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 109960357789828) (lf 810737553593761820) (lf 7969876243231931924530) (lf 109960357789828)) (node (lf 134702591025301) (lf 7084387479601361141788) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 74773166686216) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249050869) (lf 747672310303211528) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161207443) (lf 7084252365015470014480) (lf 945864778902536262) (lf 14161207443)) (node (lf 532543) (lf 138552156323880) (lf 532543) (lf 532543)) (node (lf 778327) (lf 122605479264276) (lf 778327) (lf 778327)) (node (lf 3260685) (lf 891794094777597964) (lf 3260685) (lf 3260685))) (node (node (lf 188431) (lf 98966515908636) (lf 188431) (lf 188431)) (node (lf 48933703852103) (lf 7379562420672666271798) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 1099000916571226162) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 891794094777778196) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 1098969576328790054) (lf 7158066364012550996100)) (node (lf 1974447) (lf 131954818023496) (lf 1974447) (lf 1974447)) (node (lf 102158438020456222074355730) (lf 8265105228598277226574) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135041812513980596) (lf 122609640243282) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9887580933094851559428) (lf 864790088998453300) (lf 7305793459875714990136) (lf 9887580933094851559428)) (node (lf 135802102669491) (lf 1080976071224852508) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 81370235961356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 801715505831755784) (lf 2105583) (lf 2105583))) (node (node (lf 98966046916740) (lf 7600869285471334072336) (lf 972892974139195472) (lf 98966046916740)) (node (lf 12953526433) (lf 8264952088618760306734) (lf 12953526433) (lf 12953526433)) (node (lf 1013431976714764448) (lf 1004400584578973734) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359007) (lf 115454224187404) (lf 3359007) (lf 3359007))) (node (node (lf 1564815) (lf 12885426216) (lf 1564815) (lf 1564815)) (node (lf 119310502109321) (lf 8265105217603160948794) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930667) (lf 1098979471933562936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440975) (lf 7453313349478921994260) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1105927) (lf 89619861667856) (lf 1098979471933243434) (lf 1105927)) (node (lf 100617462112403) (lf 14630469716) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158341) (lf 8855446079352376918102) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105589) (lf 134153237332076) (lf 2105589) (lf 2105589))) (node (node (lf 11745222795) (lf 13691805780) (lf 972878680488017976) (lf 11745222795)) (node (lf 11511056563710617616424) (lf 1008901980485435432) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810525) (lf 6375997452) (lf 1810525) (lf 1810525)) (node (lf 8657969249) (lf 7748515291257270468616) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107389979) (lf 9298023783451228373008) (lf 1098997064119713880) (lf 6107389979)) (node (lf 112713432342661) (lf 918839889179967540) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 1098983323579875366) (lf 1876131) (lf 1876131)) (node (lf 3195179) (lf 972885277557686284) (lf 3195179) (lf 3195179))) (node (node (lf 1466531) (lf 123156980039726) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 8855365002464456196160) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 1098986074036666436) (lf 16175194319) (lf 16175194319)) (node (lf 3408215) (lf 891794097328144404) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7248412714) (lf 7305658333200028598407)) (node (lf 3557187605) (lf 900805692213231644) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151126) (lf 1004384089891045384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 666607514460258312) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956873) (lf 85771570872336) (lf 7969885260326791331908) (lf 9731956873)) (node (lf 16845856923) (lf 900825483422728232) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766861) (lf 1004393986301149204) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293443) (lf 74774039101448) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875817996) (lf 8043708236831480463376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 118211393167559) (lf 1008918478797406260) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007269) (lf 134153237332010) (lf 2007269) (lf 2007269)) (node (lf 3440955) (lf 118754504278028) (lf 3440955) (lf 3440955))) (node (node (lf 10847144907794660253702) (lf 109963377180726) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 131405532717255) (lf 927851480038883400) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974511) (lf 1098987168514957382) (lf 1974511) (lf 1974511)) (node (lf 3318163) (lf 9003001981259928535060) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 828753598149492774) (lf 1204357)) (node (lf 1433647) (lf 12885590080) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771728) (lf 138552156323924) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13724936101522781798484) (lf 12818677840) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1812045835) (lf 89620667334684) (lf 7969885250431186681906) (lf 1812045835)) (node (lf 31339772796967) (lf 8043645193033766928412) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054346977352) (lf 972852292678778888) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1056891) (lf 9002758780282980319240) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 8264843985735028801552) (lf 1098987168514834502) (lf 7748434236364146507923)) (node (lf 1581247) (lf 1080977167783411752) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 972882532805312532) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 972858889278226444) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 109961632350236) (lf 1319067) (lf 1319067)) (node (lf 44535120437257) (lf 900819986669961270) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974501) (lf 891817741928415288) (lf 1974501) (lf 1974501)) (node (lf 3227975) (lf 990873288056324116) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73733) (lf 3391869) (lf 9002983976757023670310) (lf 73733)) (node (lf 1974465) (lf 14362968150) (lf 1974465) (lf 1974465)) (node (lf 1089990970954113218) (lf 9298167932724164952142) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023667) (lf 990910671653404760) (lf 2023667) (lf 2023667))) (node (node (lf 1206980094371930116) (lf 112163072270400) (lf 8117450199120411656248) (lf 1206980094371930116)) (node (lf 135801968418983) (lf 981870486714220572) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 12818137100) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 9002812823478508863496) (lf 2056431) (lf 2056431))) (node (node (lf 5838659603) (lf 8855247882485865283600) (lf 990910671452045392) (lf 5838659603)) (node (lf 680003) (lf 8855301942174068244526) (lf 680003) (lf 680003)) (node (lf 843877) (lf 882796792805621798) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 97861903990796) (lf 3178789) (lf 3178789))) (node (node (lf 2214830097) (lf 688168) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 900825484228100160) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868458) (lf 107758515519556) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3178833) (lf 8117396136133673811988) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617434119) (lf 112161125957648) (lf 972885277557686314) (lf 2617434119)) (node (lf 102816619585683) (lf 119861129461846) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672078421) (lf 9298239996915272777818) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443449529) (lf 747672307484426248) (lf 16443449529) (lf 16443449529))) (node (node (lf 13892968591) (lf 113260637093966) (lf 7969939296925250109496) (lf 13892968591)) (node (lf 1405158271937314856) (lf 112162266054696) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 68725718605909) (lf 118760074313740) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050865) (lf 891787498379329544) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 7896107262643771342864) (lf 14698127515) (lf 14698127515)) (node (lf 1026930679425286276) (lf 8265006135112823734324) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 122607894986794) (lf 1990891) (lf 1990891)) (node (lf 3440943) (lf 1098987168514752524) (lf 3440943) (lf 3440943))) (node (node (lf 160535408869380) (lf 105565196386356) (lf 160535408869380) (lf 160535408869380)) (node (lf 8634004080183119200394) (lf 8265123235300205346880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 909835982755938374) (lf 16040911055) (lf 16040911055)) (node (lf 3277145) (lf 945837291111841812) (lf 3277145) (lf 3277145)))) (node (node (node (lf 40134926016521) (lf 1671363) (lf 990910671452045354) (lf 40134926016521)) (node (lf 7852204085) (lf 981870486713860124) (lf 7852204085) (lf 7852204085)) (node (lf 135804116164807) (lf 860285394489851912) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 7305577260705321746440) (lf 16846250171) (lf 16846250171))) (node (node (lf 1543675923) (lf 102264245534736) (lf 972885277557784644) (lf 1543675923)) (node (lf 1532085) (lf 1008911876090232872) (lf 1532085) (lf 1532085)) (node (lf 123709890863261) (lf 1004400583371014164) (lf 123709890863261) (lf 123709890863261)) (node (lf 3408135) (lf 945830695786921992) (lf 3408135) (lf 3408135))) (node (node (lf 10805813397) (lf 981863889644453904) (lf 10805813397) (lf 10805813397)) (node (lf 118210990497927) (lf 8265069185507607035956) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 882810542271004722) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 747678904822841364) (lf 3350935) (lf 3350935))) (node (node (lf 819750800901554310) (lf 117659958689846) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 999912930287337614) (lf 8855365006862502707272) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 1004418179181199434) (lf 7852679219) (lf 7852679219)) (node (lf 3473761) (lf 909818389160345638) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 7969876236634862157862) (lf 1204359)) (node (lf 11142328850567594852366) (lf 131954281152576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026200147) (lf 1135026966556016730) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676543674628493180980) (lf 134155384815696) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5033517067) (lf 105564055535656) (lf 972875381953134642) (lf 5033517067)) (node (lf 30239992635415) (lf 918844285615931420) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 105012488142856) (lf 14564384969) (lf 14564384969)) (node (lf 1007727) (lf 909801896485928968) (lf 1007727) (lf 1007727))) (node (node (lf 10182836931262867980292) (lf 927820693310341136) (lf 972886378411655238) (lf 10182836931262867980292)) (node (lf 1581121) (lf 131948912214056) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537232) (lf 1004423673115541524) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3277077) (lf 828753594659684364) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 117658213859356) (lf 1826977) (lf 1826977)) (node (lf 12101460473106039078920) (lf 1135007169977679926) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131956832239816) (lf 122607895183416) (lf 131956832239816) (lf 131956832239816)) (node (lf 3424585) (lf 7231925398996240449556) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 97861903990826) (lf 4630618117)) (node (lf 32439284441139) (lf 16913105020) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 1135024762163740756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 122610042896472) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 1008911880586788928) (lf 7969885253729721565240) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 8265123215508996046876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 107764957872140) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023647) (lf 828737103596027912) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 7379562399781945344016) (lf 1098999263142838352) (lf 14429642899)) (node (lf 1728707) (lf 1008901980485746734) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 105014501179430) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 101160438923276) (lf 3309861) (lf 3309861))) (node (node (lf 6509830161) (lf 16107044904) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 9298059838636526469184) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211051) (lf 1004418178778546244) (lf 7584211051) (lf 7584211051)) (node (lf 3293521) (lf 7748515297854340235284) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134560903) (lf 1080953530431176720) (lf 108857020432426) (lf 10134560903)) (node (lf 8929061901273753084066) (lf 123159932829786) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610133) (lf 115461539487826) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153056760913395896) (lf 891787497707765768) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 44531361898509) (lf 119857706909780) (lf 8117540271112959230008) (lf 44531361898509)) (node (lf 105565532897460) (lf 1135006070465789992) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332555767837) (lf 120952655151116) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105537) (lf 891787500258377736) (lf 2105537) (lf 2105537))) (node (node (lf 14698111115) (lf 9298059812248247402512) (lf 14698111115) (lf 14698111115)) (node (lf 56630687948871) (lf 7600959377255090946100) (lf 56630687948871) (lf 56630687948871)) (node (lf 8929278100447367282850) (lf 111063492804650) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326259) (lf 118753162035212) (lf 3326259) (lf 3326259))) (node (node (lf 30239724216359) (lf 12080283700) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758972100) (lf 9298167925027583557696) (lf 13758972100) (lf 13758972100)) (node (lf 1974385) (lf 945864779774967878) (lf 1974385) (lf 1974385)) (node (lf 3473755) (lf 1098959680724140052) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205152082650513412) (lf 14362894422) (lf 7305739413381651562546) (lf 9740205152082650513412)) (node (lf 12416622771) (lf 7084360458003596869660) (lf 12416622771) (lf 12416622771)) (node (lf 8191327264458147414166) (lf 882780300131205128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084845) (lf 7969660047360073564168) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3422773267) (lf 113259361976336) (lf 7969939303522319876164) (lf 3422773267)) (node (lf 1581237) (lf 963880277192015912) (lf 1581237) (lf 1581237)) (node (lf 1008927827197264028) (lf 882810540257738772) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3227913) (lf 9002983960264349253640) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489084564) (lf 8265105194513416765456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7896134315035445444742) (lf 1080962874132299828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13208400242012120989734) (lf 105015306485810) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473729) (lf 747678907372978196) (lf 3473729) (lf 3473729))) (node (node (lf 8486322024707295297670) (lf 138550679928886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 8043744296414825070664) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 111063493083210) (lf 16846332147) (lf 16846332147)) (node (lf 3162467) (lf 1098969576328478758) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p34517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133628a84cc8993145426444c78a2a131a265c5150995457619e915c8a5f144c297452d8a2614b2299c5130a654a1619d9284a4bf0cfc92f51a78a2e469a8e7c1cf239d46d618d91b4856307341585291809645c2947c04724c604a2946c8230c394a2e0be809283f716440fd50379f063e2481b845d20451d2e417874a8ec720bc3b152898c3a20a61a4878f105140c607c92329f033e0481852878e4220a2942c06d0b220e12067c0d3019e00ba1a4c33106914a0e28586d30a45495e92b844508be116c7df5257a4ae114c2278fc0a4af3f8423390fea03b495c4d8443b867e10ea7c1d01d203e119c7c1501d88be116c7be4f81a5063e04233901ca507114c2278f7ca503137c934527f837249f60a4816ca4f7114c880527982be031c0d9527783761ff40b6872d8f0a1cb2934c1c124d149d60a78667083612b2293c50b0a4d0d5e02483568b9b17342e5855ea4e7142c0dd84df0a4549c60238088a4df3f1c8848447220549b67f7910b08a2451a919c3310086048491983488877183421d526b8a2e190c1ba8482a0633e248188451204510ee08a843aa4d3142c369852323ae0c9a1acc3dd06b1499e085843ca4cb011c0959263803e0222930c06103f9497e28a8517086d49762c7858b0d8d496e19f810b08753bee92d8ef5088e3bea92dc459089a3bca92cc33f0875495e4f782cb14211c0e3f78702a4ab011c0474817839a161c0fc47538bd6205c3a95253817e0882928c57b0bf20a842a281f10dea2012927d247249917662ec85d50abd12562358494868b0cc41a2524d8132085229ac6e10a69492e04c9178a493169404c921f042a491e8c18708a48b1b243425243863217fc30182f2a2f30cd42d39179247d490601f923ca47f027c10a523d8aca0d2a91dc5650b4a0cc404c803f042a1bc41a5478f8fde1e3a91cc0fb008209ec22991a9246f468c09047218fde1c8291ac5f10bde1b1a919c7910e471ddc3915231a46211942268ef8a4633bd42298f00a45f15442a9867aa2c316448b0522d823a05b2915c6bb0d6e1ad40fa82c3035208a2914c6e30a65206641b88391031489e3668324a44b142c36784110a49488e1988565068d48860718966a43f02648df521d8ace169404c91b70426486e8c18736a433479c36a86c6a42f0cec28c85170709483e371920ea42b193432d86c6a427117c0905211813e084a3aec8310eb9483e28981c90a69483606680f2a417081c1019008a41315ac2b3910ca40f481c87d85692281481e2b1856521f9481608a843e854f0c4c15352038dfa1e22900c489146945461879150a3ff00e41a351fd8676019c06b838483f70734036822503f547ee1559160a3f3122452a425b805e459412d82bea3ef055c0a983d4a3eb10cc61351f3882210144b051d5861e1b3c8ea91db23e31de48f7c8410ea547b60ce81af01e547ae3f991e990721c9a3d6c5eb102e1eb28f3c66b0cd2157a8f2c5a90bb9478e0e681faa2c307348b051e18b560f5c1e980270ce2157a8efc18b01d147762e285eaa3b717140ef822087f3146406b83f8a3b3142c0e091510a4a475e3c087f98ff61fe28eac313059645420c7c31303be1714110818f0551474e333814f05cd474618c86770b961b1a8e7c60d022a09828ddc545237616e21b5c57d00b20daa8e6c2032397075c8e4c07d238f1ce437ec8330df91b9e2b890b50ade43843738f42a38b1b5c34a51c38e9a1cea8e0c6830b7146fe01980e3016146f63c98786a377202c41887fea3731a0c232861ea36f00f40ed51b18b4616d2863c5a50b6920361a385b90f431e2c3a6c82d10191bc68d8874c8ddb1bb4413861e8dcf00f487185610a9e152c19886f1236e46a40ed90831f6a099c084826305c2412c04c85a5042a1d34373878710160d2c30a85b88de30cc42b0854d0a961cdc39f86e70de21e843c7834b235a11842278fb521be435c085843d094a12c4863809b0b460efa8dbc5610ade438c13881daa36b191c0a282bea3671e848d8c8310f0d46be00e8015011946b62b4804308ce0d2a8d5c45301f6048a8d4c56b04f6076a8d3c647028a12028d2c12323471cf438fc8150e3d46863d088310e11467e324864f0d8d04ce0b580b6825b0ecc04840938266005c09640918126004c048519d8a2614d28cdc64b0b77196436342b18b0e0ac403481fc8b6f16ec29c85b6a333464c09451978b4616e28cac339075a0d5a8c9c107020a06ca1fcc5db07f1464628c85db07f90d4e19c8352a2bf073c144915ea31f17dc12547498a320fe237ac6f50e911e6e3f7879aa31b16d48c5c5df0b3d45d68ba874c902f210440b518990621e828c3c33906b11e4e3738792a30b04240975171867245c28c1c8310e99460637487a2a2f716948bd517f80061f262d282128f2b1bb43e446e98dd21e528bec33906ad45ee40585b8a2f30ef43d4c7a90ea145de2dc87a122eb20c440551738d9217aa3a2c8330e8945c62b98358a2df042409847a98de21ea23a7c74510661d3a3a1c8310e8545b60858130a2d71fdc38ac81d0e2945a60e1817ea2cf04fc0a1802ea2cb050409e802ea2c702fc075516180da07f2193c30f064d457e084860304c145760a9815707b1456e230844921b945665f5841112a1455e205840118194556198845d0689454e01b8041007a39528a8c1c10649) (ReplayFast.packedGroup 6 0x12b299bc1a309954cd63a58208a66702c4998c7130f214cbe3d286eaa5f3071497c532d80c64952995c047025d4ca602391e1005d4c9e8f0808886a701241a952bd8cda4af2992d193025d4c8e3ed87f2a643071427b92f8a63f0c9c0b7931d8e561e0298dc0c101d14c662ef823aa62f4b9c1a444f98db213e20a9c3b707f105460a88153005d4c56300925aa62706cc15a8228a62301dc38c530f8b724c363898812a617477491253098b920faa303c6070d8d4c1e2e4821ea60b1e043fc8526a60700fc05a530180c6022a97fc79f07394bf627086cb0a4947763fb880923b94bee0a4866505d14be63708532a5ef15cc8be52f58d9a4bce19392f18d0e4bbe403877aa5db1c4c39752a983824aa294fd29f0bd14bae1db83eaa5d31b6427a92a0a5cf1d043c852e5a2d6149a971d16505810fb606283eca5c306e427092dca5bf19e426646338cca052418884e10d9606ec28587f10fe61dac8f4880705d20b9c0b6816f0d0e1a1442480990b4a17dc07c85b51016460c3ae87310426092c31985c70e694b7620892a8a54f170c95352db8e5a20f296cc14f0cce0ba296bc14f095d4b562c392d380c2478a8efd1df02dd4b462c391e2a59f1b3419352cd82ae132a965c5c307d54b2603b80eaa58f0d041f252c58b220e0a961c1a301e54b060a584db257f198c25752bd8786132a95dc567257346dc95bd1c30b714ad61e183f8a5670d6c1da52b1838a13dc299469986de0fda2f6c36f07f61af424145e78bda1a642f352af83724ab63688326a53b1c5c3c044f989f24a72955c6d3064d4aa6369832723ae1492953c0c107d54a9640485eaa5471e0c41052a1838e14ca94fd28d0a4d4a760e28532a537052c3319299883612b294bc5c30bd54a363fc881ea51308d404852798b92088293ac58724c11c6607587190bd549be38a8728a4a71e543c6523d8f864a32914c6630959489e40387f2a42745ac0755211838a467238ec78f0e3947fe1f283df078614028f0c05d00be06ca8ecc6ef0e3947360ca87fe8e331c6441051c18b9e0fea8dcc569251146a61b78482a2f303040755163822a183413151558026007c09848498d0a158c343425b8636096a406c3311019211e01b91cc908b495c9374843806a484a099c03b026521062b191b8907f158c8e04839861e476241bc51524f120ce28692749063027c8bc4359867a0d62417c31524a520b62899228904f0c3c913481d866248f240dc33123fd20562d392108ff701048d447ef867a478210fc315043d0f0619a83c08fc306f48b145258a1614921b2c33306c90aa618982a884430c5411043bd866a0ef210ec31504390c96187832486470c3c1914321861e0c821a3c331068d1e16021915486870cc41a1434b86620d2a215c33708550d9e199836686d30ccc1b4436d86660db2213c337084d10be19b842e88530cdc21444ab8a1a12aa257c50d095d0fae28883ea8953143425447078f0a1c1a3c1c7850f051dd63c287748e331e1438c41958ff60652081c7fb02051cae3fd872a8f671fec3d947778ff61f8238bc7fb0e2d00463bb80108e831ddc3a047138eee1c4a382c7770e091d7e3bb875e8ddf1fbc37747ed8fde1fb23dfc7ef0f7d1c463f787108f971fbc3e546f3903a1bca404c81d10351ec640e87b08eb320743ac457f905e15fa37bc82f0ded1d8641787608fa320bc3e8479f905e1e7a403c839106d1f6e41c87da8edb20e43b6473590821cd237cc8410df11f6642087d88ed721043b54805902a209a3f5c8150fd51f5e40a87d68ecf20543b347e9905a1fa23ddc82d0f751e9641687a48e1b20b438647d590661f523dcc8330f711d9641987648e6320c439846e590621b923e1c8310f851aa642286a890072124354480190861aa23ffc8470d511cd641f86a88aff201c2bf4733901215fa2a2c8010a891cc63ff85448e5f20142a2471d900615120cac73303291c6e39881948e0f1cd40ca46f98e5e0652081c71d02051bde38d810281431c1c050405b8dee016a379c6f900b5004637980108ddf1bbc00846eb8dd60042372c6e500211c9e0dd850b0a4a1fcc41c8727029205b441b86650d0a1fc4420876b04e60b9a94ac04b230d0b9e18882e685d30c4417444ad8a1a12b2237c50f08dd11b6287846c87db14441f643bb866a0eea1dfc335077d0ee619a83b8885b0cdc21645238a16148a28fc50b0a3d14862858520a5070704941435786720d5a29ac5130a6949860e69260a4cf0cfc93351fb8b2247ea912c1bf244945463699150a47f169c91f51f7867a47da902c60d240946b619891aca36f159c8db51d38622474a1b5c33306d54a4e2b8919484530c7411443fd8a320ff21aac33906a9131628a84c486a30ce41a843db867a0f6a1eac33d07a90f4e19e83d287ef14641fb43f58a320fd21fdc51907f50af618d82bc85830c6c16042c386360b0a21bc33f086d0bce18c82f283fb07340fe41f9839a07e20ffc1cd03fd09760e7825c84c3073c130443f867e10fa21cc33f087107de0e681f687070cec1c144858a2e1212241c5170905120628b848085770c6c15d42bf86360afa132c1cf04c9097e0e7825e84c7073c131438586760e121c0c33b07010df619d837c86ff0cec1bf43d7867a0f5a1ecc33d07b110f619f843c88fb145c23e447f8a2e11fa298c5130a61)) (q (ReplayFast.packedGroup 6 0x11c41bf843707ce129425883c119954c7e0dc931ea7b315b402293d90ff534f6105856d008a0cc40ef81e31a7950a60809428a8571a4c18554298bf610b2a13c29705a950961338d358ada011469a54238b4a16e237ac6f50f2150863a181ee85070a0c2b685671b91507e1c38090a83b0d2c3d085b48507505c6568283197e0834022820104ea076439f8721279a334407d845102410a0e65f9417195a01149e68cd119760a0c673941b84f6506c3fd428386320c6c301828304bd506e22980fb246d50660298078a82f0c6418d82852689505611c859ea827113c30e541183ae4f669ec873ea81f0c7418b823aa81b169441f4d3b9a764ef2a05c1d52813470c2da540781360ef23a9c0990e6e1cfc39d91830e221d3410980b1237e16d42dc85c50d921d4c4175405a80a20428cbd30d232d50163888e0ea30346041de5403802645f2a00c31d062e47b411d53ff818a47529fec26f1ae54fee3009258a7f303ec09053f781323562378c6f1068d4fd608086e4a7e712c421b5397a72e2b42818c46720614fc6020820726f54fae02293eaa7df004c00f812ea7db4c5c0ec53eb83b24fa639f878f068d4f9e02a807ea7cb097c12e8553003e07fa9eec3190636373c9df8d76a73f04c49c6c3090c5d383e04c80b09a9f4e341a34d4b8e7e1e3c9114d478e7e1c0c03f420d98e2083269fc5a7077934f6372873703b134ee707816b1a1534b63ca87989a5715ac13881d899db471c0eb47cb8f961cfa659c6ef0e7d25b623583e912d931c618d831d102d08366a58cb31a5631c46a38d2d19da083413391b70e761d3441f8d3c9a6b0d2c9cf879098e334b4676820d04ce34fc69d8c711a6934f61488d4e9a7734b46768d431a7e08341338d3b1a6a0f746a58d3d1966159c695803d236e026c9edc7370e7e1cec8c487110e9a0ef405884090b6934ee69f8d2d19da08341338c718ada01140ed873f0f1e0d1c1c38389072e34ec9968c70a74f4c740b64d438ae24a526a0c09b1a631cfc38880b49a5b4f746968d4f08ce34d42328d47274e1cfc3888d409a5b4f746968041041a099c6988d4708c6116469a8d430ae62d0c9ed873f0e42047c0b58cb29a6308342b7828d1a614ede238939b80c60e0a698cd3127ba4edc9cd8d34a7c3027c2d383bea76f4f849d3873f0e221c0c0208b43276e32ca9f0c20d00824e9c39f87110e064f746a1845d1a6a15cc659828d1a624f849dbcc71040e4edc1a883dd1a7a34fc9f1c09b237d4f861d88356a7bf026c05a53dd9a5a01041068267246e4e9e020820d04ce4e9c0ed53db98e208341339385040e195469853d98f1e0d2a9ebc73d100a18629e9c3ad06a14e6e22e86531a85350622f93d31a860f7465983ad1a7e34f49cd809b237e31c2696c0fb01f235049e68d2ca7ab010409053d388be119c6a18d3527a30eb49e7c57106a14f3618c831b27970454306826486ab0ec40248354a527012c9494d2b8b4a34aa9e4c74d0b654f1e0e993c58e7e1c4405853c38bee03e494353c18e420482943c121250e18729dfc60304bd4ef604c80b4a777169492653b98e1a1cea9dbc3870106038c69f53b58ae60d5a9d9c0410242468c0ec53b188e2496a9d7c471074e4eb62c28382a75717ec080842aa753011c9c9c10b025d4e462b98b43875e0d5a106c31906360834696825f239e4d143018d4119da48e46a74b2b8c3a201439e420d86360c5c9c9831b27220c74595831916864e9c6598d4b1a5600f48db820d04161cfc39d87110e9a0c6418b85b9016a19f40b2830aa74f159c6a553a587624e6a9c8c31b062e0b7c9c853a38bee18729d0c61d10564e7e3a081daa633036c98c5391a7220c5c9cb8d30a73b2b6c1658b50a73715c41ab53998c02499a9cbc9a90596275a9cac31b062e0b7a9c8d3911a5a0c6c18b939384d20b7c698539186320c6c12f93450c0633b413d8d4e97ef0c6c18e895d80c207da39ac3110cca1cd24a9c95d12a62fd4204895a92a71044202895292bb25745fb840718094e3e0228343271b4b9c0eb538ba71610341ff896ca71725fc2018c2e8c0f182c30353898cca1a1a9c3cfb104f643529c2c04103a54e0e2e2840f0bd514d60e38534a70306842665309818a4c229bfc18b01d5028e05183de87d706fc06083eb0a4d4df601b82070ad609dc9bdc07f238e07629bcc1610cf21322913c6cb244d4dde36e865ea6eb031c064802ea6df1b749b7529da53a0c929b9c1490cca0b9a416c1c910594dc636584d30a494dbe0e28530a6db071c8ce536b8da64daa98dc1bf080e4c6a9b5c1bf081a149a154c63502760aa29b4c7630edd4d9e2708b20849f4594017824f057d4d964048728a6c7136c26c8c48a6c3051424249a789a6269a9afc113021e06ca9aeca3f09c22662922c66309ae49129adc5db01ae0fea153c13b054d4d660bb9192a6af012c097535585d24d4e3b6877aa557070495552d78cce4b5a9a8c14b09b248b29a7c6c90822137498551df836e1c5c39591dea6934d240ad825ca69b014c0f85349a39e4d2412f534b8cc61a1a99ed33d02d94d2630584c887d70fac3d8c7b10fed4d1e11f91d2a68b042412e5343828a120a913c523244e1a12153c635054d4d061e186ab0d5e132c99fc1a30e9149be075926f02d94cf639587728e4f1384393533b895e1ddc3b953398296) (q (ReplayFast.packedGroup 6 0x30ee2208c3aa97f11ac9d554bd81f209bc919539da49636fa58fcb11163a101458f4c2b84ea07624bdcc2b188e101c4bd4b45a73a2d12a5dc01722f9486e3fd921b102952e622c844d1c4952de01a93e6a8eb145c28c9474a96b0e84a3c54b3937a26e424489b6a9630e1c8be54af81f6111c09054ad88a61872a55c3ff162d52a61558261003e4f62a53c01f03f9529628b8519190a4a1463954a38556528619482de9a67145c28c8d99250a34ca65ac5170a3232d2a4fc281230933b6676807ea7db01149f6549d8e0a1e72a4dcc2709ba30ca9bdc05326f5526626d84e11881525e1708262a92b0cc4230940d0f424902a49c5f50c39211e0298846a9231e443898e0ea91f0ca411d548d87d2518aa45c34b29134cc405a526f836e49baa43c46b1b3152160239263025d520e0be94818516024aa2dc16528b537b698691be9a9b145c28c805500a637b49428d4ca8ff05f4289851528b951f60e086d3064a475c941547b8a26145434984fca8f3144c28b84a2a893145c28c9448a8ef101c06081bf25ca03aaa3acd39250a36d2a39c2f9025151c69798dbea8df145c28c8d45250a3792a36c061011d51ae0848262a8d335249428de8a8cf180c084828904c551969de933110394fa69f481daa8c701642be8368a42f145c28a843924be007c2a99216a8c31e94a154c43880a310a91bc557087d311691b87909577144c28a8abb188a1354624545f8c06098a1e9c3dd07a551763498500a8b719f4280545981c60fa447f43d38a2a14641ea83d3002a15248c35457880a28f2a2ac5130a32514e5288a41080a294aa28c5130a2a5142a08c5170a2a48129b1c3090125298e0229410934f269c9b18a5f09c2298a9b1c4d526c551465278a5109aa2672a1ec1092879513e301862ea89b067c0d3817ea60f0314983544b8582097aa24c3a92349511e0dd938ba87e14925f8c4910faa1e224abc5130a32145c9c589571802101c5f846ff8e1a1bfaa22c6d10b8606f42049443a54a0c92a20c6cf08224894a1fd28d0bd550e638686eaa86f1b4419152a5a54a1dfa977d2ef0d0950766768082a837110c9798cd4a7b70aac16f52f38a2e145491852c5889e3352961cceb19aa492e300925ea463042c21c5205867e4812664c27b03b132d6664928519694696031837e956f134c55b4ee78d9a198c9794e718aca5072652c06d2589269e4d089a7134510b60cb92c288571b74950436380b207ba09cc59f0b9e4852061c58727b1016e39880992306493410983370f861b94216842b0272030c0f3836323a61db402d483f90021db417346f384e209ec7384545809200c420c94390a8a20fc379844724623bfc1ee8ef11e063b9c2b3871b236e09d432e8ec88e37026c2d193da8de7012441f854501f650e401880170de617cc2fd8eb70e363b9c1ee8f031e0205aca0d91a50e12099c8c1826305c2329238dc09b107e012401886f30a7617ec75b85f30a8250e41a7801700263bc47818ea70e36099c13182e124960f9c1f48ee126c316141c04ca5a7763a9a379c049107e1bcc753471ba7b646da379c049107e50dc7738ca51952151407d9439069e00c400b8013066e3c0c379826f26c23ada379c5670b4e026c07d8337236e469490e873702d2059c3e186e50e6250fc215813901860d8c379871aa6c309d47648ef11e064d842b385a7013650fc384880b016216d42078a26a87f169c8c186e50e62079c40a5437809220fc2a294390062004c19b83dd1e063c042b3941b0e121c448c1873f03ae3a9c2d2809904261cc410b81e10aea50daa0dc16b277a3a9a8d2d1a5236d20fe2a2803128351516a1c834f0ae201240258013066e3a142b585f5107e0f7473d8e831cf2168c2a2918d28560f9c1f483811ced46368c4880b231915162d185750b0a151473b87a507d250aa41fc04b00923a142fa8e8108963a0ca2086830ad620fc40788050c2d50e6024804b287250fc74254418b4a39baa1fc04b009215c41a883ad1cfe111451a543d85f2098aa1dc66d09894d8674b82ab26c2154c0fe54398ae20d4402483ad28723bfc2238a34a873114c51a5437a3c63a5aa1ac0e3016d50ce04d80b0a85f50bc36d86c6a863055c266542f8c76128aa16c2711f4550ae04d85a307794f6615581fca6c3099c13a826105563b2291bc723024145de91b91b68f971f2c3fd4d3d8c8e4d82656c09b0b4645dc1de4c5b807a00dc72e47458e7a074a122ccb9048a099c1349395197509165cf8cdd052215b4022820d196e316c6688601048a115466b8657276232ec6628297040215f402c81d903e2091e3a28738848b0c6418d8b45169209141234c5b889204041234b9f85220c6418b817d28552e363008b318962499a596c73f0f1e2a3602286f98ada0d2a1e0c56d008a076a0f6c1ed197d082e2b585f703b2092c3ae873683db0a0c65c8cad196e03e41378c5b0ada011419881ed048e082c65d828d27b2339a105c20d06320c3418d831d062e0a5c1008b8d16622e440ec82e30432082c18283070e7e1bbc5468b9f00ae06e496786f90ef1091e106831906360c745a28b491a7a2cb20f6c0f904de15b4022845108c611742338cd119ba335c673860103da195c65d41ed841a0a5c10081d90e6e1d0c3ae91890496091c2a0853f03da07c4105804f00a601646338cc50752) (ReplayFast.packedGroup 6 0x568c50e46c38d8a1b0cafdd35f087157e62b38846abef070451655f583822212af9c1b9132d57c67f1844f1f85530e0a584d5298557be2b68d4eabdb10145f145e98da217a294fc6cf253d57ae0e086d30a4e475e8eb92aaabd31f4423655e78da21792af2c62b0cbd578e1e183f6abc31b442f295dfa5464ab2aeec199035203caaedd5a30372268a343c66502921a1a96dc6630296136c2564687a5b61a1aaecc92f07fe24b2aebc4f507c957562038bb4aba71db49b955d1a2c634f2ae7c05903e149ae935855eab9b134c54b55b3ab6600baae5c115087957262768694ab8f3b241c690baab8b09dcae1d0fd222e0e3477855c192c22542aa9c2f72aa554cea99919cab7f10445e355bd871a4482addc3ff12e92f365e6894aab73066416055b78b4a45daaaec6b70d7a5572ac5d5b72b1628b2adbc40b0802291aadac6c50d861af416181b32a2256ce36286c3021a550aad8c6d1064956be085812aab5b180c13055ab819a0fda064c2711f4d01be064806eab53537c09455a780aa472e01b91caa7e3159c9f855a5806e47240e955a3838206ec4ca4b6996d22d942698b62ab43261477590f7071a44425ebc4d917ad567e2c4837cab3b071c29855978a8e565aacdca9d09aa2f6aab1d5712ac556662b3941cab2f15242ee55958b520f5aac9c0130261564649183ff123d551e0338380a51b4a34aa3558f934604744f2558d804a04aa5d8c66317612db62698b6c96d710045b5558b880a2892ac3c3ff06ba561c29355898b02167aac3c7b107d956162a985570bb9560e0cc8480ab031cd43bc557f857e0af40a091e2aaf31adc35e82592af20b0aabec77305cd556e271955aa45b0524916557b89424db2abcc1a105e555de1b7847caaeb07340e782bcaae7138c99ed37302924cf2a67c5d7299d050e240847d02860e02ab8c33f067611f2ab7c1cf067e18342af556d86820f7aab5c251057d55a68d382deaacb1abc35e9564aacf01ac16155658c4a0b6432f414f8cce053c2565563a2ce120aab0c23d0c1d557e0ef8f80a9835304290554d8906553423e555d899a0684242555b8d0a4b6e96d816ca59b13cc9665439a87202d2aacc24d2369555e0a282c2827704ec237555584e23c2293bd2770a4953068f594c0aaa70994149479b8f360d8aaa8c1970991553e270947caa9b04fc21e554b899613140ad9258aa931b3c29355478d9e147a88ad1151ddd55168c98146a83b00dca0e5543822206caaa0c0f9196554fe0b08159087954f6022803d1ea154ee0a282c0aa7301140ec5421a8421cdaa9bc01f011554d62018b789a9f01146a753c9a7921cea8bfc80b1026460c3a0917f03ad445687d838d22290d8e2be8362aa6706642415531a1623afc1c690bca0bf414c82f838d1d4154be7bc82711f1154b60889510904f06e4413552b8fb61deaa94c03d2a4a383aa93c03d000654969dc81d68de71bcc742826f1d6d548e1d9808eaa4301040eb551f84f6119c69a47278d961c9aa74d51300da176ca74551d96f224dc2038b84aa3701a40fe5519a2c60b0aa8bc4ef0d2954560b082f2aa2701b48f1550780a6541a23ac06b08ea0e0aa88c2eb04c5543e27a8694aa1b005400e808ea60b018402f82c28e9f45841da41ef8e9e07ba3cdc7470f360daa97fc1c126091ebe97f87aeaa17042413053058da602de982915081674d7c21f4003816e000c05955078072541aa84c3ab00c64d82a83c07d2a0b480c40d550380c60e0237ac6f5068d048e091800d0169502e07c918ea787103ca6851778ace502a2adc03d22ed09e613c93c284b7156c12d480d8aca2032a78c63f29e147c60de91f0848b0a0c12254c589a25312a0cc2052831082e138820aa86b00cca1a55018522024a1f5c40707d54fc613a93f0a9eb116ca7a54ff807a075a615c041185553f61479394a9f700fc1a552dd837e4b7294dc4d92535476e18a91daa9f315b4a7c4c5b808a316a967c1b9259d4bf60dd92fca57b13bc95e524186624902a7cc045068d53de04c87c8a9eb15a41cc8348a9e712c41ec54f18aba156c8b3802f06ee120aa77c3c701a20fdaa76c063075249529a1c6472685509e2c085830d8d43be1008269284d0d562b8835492df25bc6018959080e2fca4a9c97112a525be4b7840d080630c24b7c98107fe25ba61ac06b06fd26164c28397072243ba4c2cedb07123b424b9c1a1033205fa4b8c97312e2100c2078c3492e325cc4b88401130953ae2d483da92e7103420583ff12e553a62c48380a9cf019c0d9496192c2259c2018c0c92c310341ff8960a9cb5394206840b12d153964b3840f18412f365e684031775538e47d848f120147c619091f1105d5386097817ea9bf070c06481b28ea716943a954dd9d42398490e8eeea85b50b4137827b214950b6a168fde9f433e84138826f1fa13e867d0827b2135536e8788271211509161228cbea9b3181c131487f8a3203340d9487d90fa21fc2af54d7837206f447747c78fd21f1aa6ac995142e04744eb54d3883613647f154d18b864a92a67c5d30abd533627583c3268214cc0cb819b09961adc3a448398da620e2a65c6af0d6e1a52a64c1c32419531e2e19440a73b111c22f845d273a374a961ccb1088e117c96154c5891220cc9918520a98706ec0b65371837e101c9b854c1837605ba962d2c51985)))) (q (q (ReplayFast.packedGroup 6 0x494c21444178dd2349c1c384171ba2010c1cb8395071232a47218def0b0a4e6c2388e3108a210a43ca878d0df1105e1c386e91a4e14449d28ca907220e6c01a8def1c8615c42c2917d00260e0c674847101c638c420b8429089a4f3c72583dd1ca25adc70044178ae2144428587c50f72462c20b44298a1a143c07d84288dd33944b718dd10ae230ec700804b0a22143428785a307721e8c374926b274a5bd48be54b187465bc2935d6e31ba215c402594b098775b8c6e88c3b07ba350a61dd6e31ba2012c61d8c4b8ae2461a61dce4b2dc6374402583390a22143c2858c3b07960f241e18c4b11b230a4617916729e2390c2208e3108625aac19c834d24d5312eb718dd100964a4c296936f0a5e1aacad795509877392cb718dd1009614342878c4b29e2390c296936f0a5e1ab4ad781991c62120461d54f1adc64a4c6e84c4b9c965b8c6e885110a1a143c2858c4b186231041e392930096390c2208e310216499c2a594f122f95bde370852cadeb0e8cb79cca92de337bcb75c05506cd5b9e288850b2dd55b8eb738ca92dc6144428594f90f121ee4b77c4152ddb038c67456e7adce011c288850b29f21e1c3c487930f72105406d80890a22143c027806306ce37bab75d4f92dd35b0c20a56e7872a0e2472194ed1bdd5b9610195eeadc70e5c1cd8dd12526390a04ed183013a08540a686e4adc317ec12556df8b460efab6ec03300f95b6e1d183dd2b554c263678524818b031498455c1882210245bb4be3ab822fac2038be2adb30c6c31e86c6adaf1b44b5656d380da5b4ab6ac5970b26157a7cfc27b04e23e7ab69c59107015b4603b88f4ad9f190c24156cd87263e82b65c60704bd4e862b593a09d633ac4756838b1d555b2630486050d8d5b1e2c381fcad8b06dc47e56c38f761e2a964c5ff0bfa1b1a93cc1bd08064b226d2c0c524f1368e6d28da303655b068f4877b064102de36881c1081602dab5fc6390c6e157a94ec1bd25395af686b90e3089e42d238cc1bd01821b442e184090e315aee31d96b986de46a40d483faad6f50cc8d0942aa53b4a7407556b58b2a5ad2293c6cf0a4d5ad62cd91e6ad671b5434a56b186de4d6a293c1bf0822149a841d08304e2438a23cc47900d60e0a041c63b09050206041800101015abe36e84a10a595ab62e280bf26215aae2b8917cad5315442ab843d003e0e02b53c58d0d8d56f688495bd1dfd571eae390c2ad4b073411456a38032008404656a1881e10245af569f89ee4dbab4ec06706fd5a6e0de8326a7734ee49de568f837a1b449e18326a6131724984968f0441468e02081d92346047ab4cc601086d5a5e046805d00c60feab4ac38300ce1d22b49c5c3080217aaa8cc1452686469ca899518ad23165c2c991e6a60f4c1c984968f8f661d6ab46c6dd23395a2e2b6845101f64ecab44c5850756167ab43c20300a632ce65981d2a88f1b3ca23567b867659eab42c2cb13f55a0e36786cb17c12a5e26f84d1152d5a065928b2909b629e253bc4df14ed59fe2339316a83300d4a0c556b8c8255aa1f6c5c907d953d601c94f4ac07159ca7f557b8dba55ea966c66d259954ee323953aaa271644a89518d8ace46329e0c0fb278104e628c8138a73f0a449cf5311881e4c42989c31d262553a6b0195488b17162ca74567d8402407ab3dc5890abd59e63d08342a92352441a35677802e007c04756758b0215c42cf566b84121d2e3a5877ca2af59ac8ab83ff181d59ce00c8021011d59c62c085dcacdf211492b845d08863f9ab2bd657188d59b65e98a9509aa2f42b35d157184159a62c483ef2a05599e030962eaccb13943f4878aacc7029425f8162a7d715b49f5566188a63d32b2fc3d109fd59761ca839b1d71596e0e3920cacb3162c0fc565794a659562448a5a960f2c1c58656538b461694822565195de20e4581564fac9e081c1008e94ac9f3b1c1019016ac9b4874752502da05a080c77750359dfa080c81a564b88be3952583cb0b080a2c1ab24d21f248e53dab23cafb160610145825645819603cab1ed63d2559590e0e081bb14d95906200840b162958feac58a2eabdb57b45f6563da54617a269fc09f1a7d58ee2238459228d3f8e22f8457088a3f8ab1cc45f1ce929de2688a76a033081c1019018ac6f3054609840518114c5e1e0856d008a4c5ab1acfab1f76113c7d9523381f6114491952e787824b9ca7c5633889e46e2b18c03700f6471c0ed562f8b16478ab16c58b044a478ab15c039237158a623c84ccac4f589c233845121b9589e85d845321655896b128e751cfa113c7425625ac4a119c2288ef8ac4b3b542298ecea393080c8e45623801201eab10c8050bea187ab07c2032c1d53060dd94c0ac3f3b0c1019012ac3b100458a561b91a6102c46a5619914a229c44f928111154e2e367938a980b20e460256179dd6080c8145615ac2a584e1039612ac2b403c1018ebeac2708047475611961a1004583555f972a2f94aaf8b38a393014c8e4560f80a6159c8e4c03723920762b06c3ef23c9582e221845b1df156ce0e795b2ac13010c23391b8ab971834ae553c781324f1ab03c0411ce958162b69528a61f169404c930f0161576e02a80532049568eaed95a2ac071b3ca1f4bc5978e2f142058bb2a54b1b4495292ae8f631ec498456018b024792affc4d5182157f60a4931eab47) (ReplayFast.packedGroup 6 0xf241e787898a22142c24e8c0c8eaf14342858c1a8e671444286850b093a30c41e28c1a8df308b4a8946e98d0616da352c7eb09cd1a8636e852c8c2f347422f8e368b5f115c2328d188aff00fc08191b3068d15361d493b6814315c405044798db214b220ac37d2a06325c2388c9280c7018c37c4413803e04aa1d2c049074a4c021ddc3f12a8d0636025916e814302846e5818d0102330423c85470a22143c28583bb1a021fec13d87370e7e1e4c3df84150826036c07185df18fe356c90e821725a608ec69b82ff06520dac6c98db304020eac56a43bb88f20eec06d80e318fe125e0be9264877700f4288850b082a1f04389854c86cb00540444343995a18548db418d81420204286850b1b8a372c3418cc1031a204440987ed0e8213a48db87fb02ca099c0498d00831b372c23c868309ca36f42b085110a1e142c2dc853d042210543db87bd0f261fac1b28ca91b66115c0c68dc08423144428780db01c631fc04883b3075637046d9845706ca32a43f487968323169495b418d874e125a08ac4f91835040e288850d0775028604084790a9604543e287870f221ba48c48741014232843d180450922322464984b124ce1fec63640a18f121ee4288850b0686105420980e30ac202840398d4e81431e443a087fb0f0e00e43c688050f221c142bf807f04061d040508271078102863ab81930d4e08843b7850f0f2614441b3874123121e8c2b087c723060cc4350818d03220b9c2d78103002202842d282108b5f1a9c35287330b5d15fe28787930a220d9c01c87410e0a1a9c352807f040615fc2d7d1890f4615843e383310a960f0461d8be70e6216bc30b8caf19a64ec46634be78a82184c40642498bee09c412447c58ac2206c650804524451ba63c687eb0dd2328464d846119511ba63c387930a961584288850f00721f1c374845b08c2119c71b8e271a3a4ec4b758de68dd31e343f58561068632a437480e319bd0d0eb7380e319c90456040847917e2152c2b085110a1e2f9c02780630f8a0d0c3c3878d0f2646243e187eb06ce1e8c2138ca91bbe375c6f38b3102291f165f38063009e2fc4288850f089e53e43c3879306ce1f146ef4be797e22f9c6748787244600c40444ce98f8633a4227842699d32f9c9388114995f116c2308e371c462cc46fd4ca98a1a142c3dd411597e22f9c2a594f90f221d046548115187532a63fd8d12987753e43c887410ff632ba08ad1b70ff6099c1388cf5025a04541318d1905c2116c91d8cf297e32f9ca7c87870f221d043c98bf124e21fec6914bf18a22143c027806306ce37aa3e3c44f0f8d2f9e06d85610a22142c02296e9068d1f1e1a49253084f143428785f5084d1ba6288850b082a5b0c1a1447988f2372c1c385610dd236cc1c783911b8231fc3e3873f0e761c443a68cc1007a153420790c71ab51f1e6e58c5d0a96142466087fb236e34041338271008e49546bc9677025a017ca9695a889cb143428785f5089613943e384268f9759dc09544e58a1a142c341844b09c91ba623c86e91b7a2f9c68084530f9610a25f3c4790dd236f46e58387265a31fc66080370bea143428780e317ce1cdc39f87c30e2210bc00680b097cf46dcb01827704e2080c6c98d7923f634da374c479070e125c6e0839b18fe018c37492551a011ba63fd8479008209ec1c38dcb092e370422f839b18fe1cfc3888cc10ab6003405880db012115367078d5a892f152c2a38be688f30e1c2a7854d0a9615842a38509072e0e541c484970dd2325c6f18c612a12018c02284911c4611e45f8834b235a118468c92671c6e011c08584b5005e03440d981792b5d2fc62a3847900c631842a7854d0a1a142428587870f2246243a087a31bf60fc43fd8d19008e042c01780a5078e0f440d98c1b038e022a374c54b0a8e1ba464180450922324c5f3c47107061f4e00f92588923143428784908dd3143428786e9008a1f146ef8491889e17d4248881c8f8b01142a58561198e1f141e08d350e3611842338dd71bce2cc468247c584ce09ec9d48d048f771a0c27246e98a8e4e6c23886e90f76119ca768d128f7701142a3939b08e2018c40e87910e821fec92a8d128dd31584286850f089e17d421387950f1a01141a544978ac2151c286850f1bd6328471e939b008a11c4716844f0bea0d2c248d253084d105e287850b088e124421487c30fa502063748dd101024e946544081882e144428596ef092e36bc10387c10e0a105cb7680808f47144428685a30771125e3d18ca9082e144428584970f2e1eecb7744978f4632a43748dd1082e144428794b10dd237442b884170a22142c3e285df08261ef43eb850f0a16197424b8e428f8b2f9c2cf85851bdd1e8e37493a51ba11be61d2808e8dd3105c3748d270a1e142c37c87a31c851be620b94f90df2105c288850f0f0e1e4c1d383b32de51be63748d270086105c3e28e430df215841a387910e8219746d7827507811f1620b86e91a4e143c28587a388ba2fc43c246f98dd2349c20b80430a1a142c37c8e4b08c60d143c687eb09ce05ac67446f98dd2349c20b86f91c621444286850f0a161e8c3c387890f261ee420985df0f8a2f9c6f78471180213ac5ff4be78a22143c1b285750b3d1f16287850b17d612745f343bb81360eea3d1c6e91a4e105c02192231ca11be60218451068a)) (q (ReplayFast.packedGroup 6 0x1054600835711920e3c1cd8c829193378c1c88c96882b1614285851107722fd42878c2f042210543dfc63b028510561c080132a060844050841922fa31fc20a83971b810ee63c482110142142c473833f0f7e10c41dc88c9299e30741bc86710abe0f3c2d64c1da99e0fd41fd83cf03525b3c2af43b991ce1e243df8431067e084405083b918020d448be83c30032533c1fa4c01980237041c48de298030e3c1ca8db28773239c3c487bf08620cfc050850b06f20ee41e183cf11a6157a1dcc7bf06f2239c3c48431067e084405085110a1a30041ab917d0032157c2d08c1d073637ec1dc8e3c983b14442868c8919420ee68c683b898031efc1bc88e708ee1e2419f80a1183a0e5463f8ce90e9203342cf8c5d0a12300260ec7bf06f2239c23b8789067e0844050850918c237041cb8c9719d21d24066859f18031b6c36396a30ce11efe3c482110a1e142c60087bf0786313c60e8585273633ca60ec50f0a1630043c487bf07863074627c50f0a16313a60ec0a10b0a500c1c148e78f12143c2858c1d11ce0f0c60c4cf398fe37041cb8c9698ff0e6c1ca8c7e91cf1e2405088e7099a068c3a48ce98b9e5622473c7890a1e142c60e88e511ce028435b86710b0a0fd260ec78904221ee460e86bd19cb1adc1f793810901307660e878903521d241e18cdf8a1628ea60ec21111a1302e0d183f109991ee623f847d03521af41fd47898f121ee43de4a61ad1a18ecac147b98c761ee2522d2f106491ee610887b909020664b464965a63a0c92468c63b09011ee63de82110f121ee4288850d11a20dbc52248d18a221434b4681990336120c35e83fb14891ee63c4821114c21b7490887b90a0a14b23dcc50d14c208443c48cdf17fe259436e919d033a02843dc85110a1a302a3dcc33f0a1a14242e796c907f610dc23b837911a21ee24b2cbe912ca103c60e4a618f1208445308bff8dba4db2530c78919be084405085110a1a1424672919d033a298452285cf19d129863c4821119ca337c050850d17fe33cc5304bffa33a06740cc85110a1a14242878bff17e618ec0418ce926ee0de435b813899e71434207890499d30cfcb6483fb0e9210dc21e8379078a00ac2af4ce58dba1e2266fc21103365a32663c1df1f0530ee1e2855e97cf2f9c6de84671a252f9e2278c3a842308445f3878899830fd41fb86bd195f06a42424cad87ea0fdc35b81a309991b5e287850b0dae3192108c21117ce127c64dc50b18db143c52c4c3b88a63402399cc510daf13bc60c421197ce128c1088c6d01422f9c61d850b0dae0cec64d88850e65326e5f3850b145a02845f38c3b042231b436b86b7195a13342e7840f1936065cb44920c995b173c2858a649937142c4834c6d814208445f38c3b0a160cfc251847108620fd4ad585cf299e232442e840f11d5313e1fa95ab0b9e25fc2078c4e98cb0fd41fb86b7266d131626284c70d6e4cfa62fc71b236d05860b092de98772f9c5f8c50b0a22291a5f3cbe7093a0844288850f17e2065c0cd852b09961adc3a48a4297e32f9c36e849d0a1e14cc2758a3697cf12743de4b438a221fa62868a448f73479c363473387ea1d242388379034619c426646d7aaba0fd2338c6710cea157a2ddc5cf0e9108463dc849d0e6602849e987330a1616ec04082110dae14442858733181a143460d83d111a61ee42dd833d014202042848471086612fc2188c13299e1fa423083fb1a3a319466f819b019a48849948c9a8daf304c22784611c4d0846660808101420cf42dd87330f7214442858c0d0a1a306c1e78dc511a6372c34184e5184636f433694cb0d2a11c421886d707f6157c066857529ca08444b347b98f461cce39983c30f721f16287851114851ee624e873307860f242dd80a101021444284850b11b2196461487c518ca1ee4713844f08a637149498d1c8f730cf43dc47c58a22142c39983c31852127c5fa865911b20f2419e80a101021424230844b08ca1f1462e8dbd0f7312f421887b88fd3119c2328dc48f8f03341fd47338e661ef23e2cb43252631b4689839108e234123e0c04b22f91ef6286850f14ad16ee286850f0b761ef452b85110a1e142c27583c3185d1efe287850b18311ef62dd87a38a1e28da3c4c50d0a16297a2ddc5bb0e671434285849d14bd16ee24e878907a2020405087330b761f0425b84b10f46119c2278d13067a142c46987b718be142491a8cd3067a142c46987b70f8a1efc1b783b30f791efe28588d318be14243df8beb008e0e5c64947c58a1653949108beb0766324a3d1c08101421ccc2dd87c10f451e2604080a10e6616ec3c487c1896e12c419e85110a12142c27584ef078623646148c3708ce113c30a8c5f1a262ddc3db87c08b7712dc2588733067a028404085110a12142c2dd83dd09d613bc1e18c5d1b7a23646148c3708a61edc30a8d0116ee1f0614286590c1e1ee6a13855e8b7712742dd4643802a56322ddc7890c86020405084b10f724f4c6de84531a02317425b8733067a142428583d1093e1f043db87bf008e31fc5f583910b7636ca3e0d61b11911efe19e87b722ce12142ddc3ef0b751ef6aee84848c871ccc05087bd0f1212c419e850b06de47040d484850c7e190c442855e8f7b12dc05083510f12317428485cf285d1ee624e87a28f6f160c31f855e8f47142c60947338e66) (q (ReplayFast.packedGroup 6 0xc6418d8d7727ba4f2c141934504be36ec01e8cff0be6114c13d93a08f7b03d418c831b279609741428dbb01f633fa3d1c5f923991e262b394092c051d5e0de89068ea72a9c60b84e118251bde98693bc8dd7026437245098a2e14641d1843485fb0fa457d409d99c200f4284809d1b8e15b417e838706921e4438986eb0f161d3437b8d6a86cb00741b246f781b6384c28985191c920f9486391f308123032284cce1007a02746e382fd0a12036c6708e4924821e4438986eb9c1e35aa284cdc70a26146470987bd07ca2f8a04ec09d193a0d541f0809d193a338401e83b100921464a848de90666144c28a83b71ad6392470980990ace169428491b70dd6177c863880b1022460c3888215016202d406d814912ae02344b7804f0cce1b942578757048204dc21286f70fb91bae04e8c9d0ae20ec428c85150b3e1544a8683da8a13026428985190e7e1cec388874d0162431c06d85df12a50bf617e8e4d249638a422186531c710bf6233844f0f46347a04ecce105fa39342b5809d1ad61f3ca94409d9ad602643c4856b0f8a00f463185170a1214641018d49250a37a419987cf0dd602c47248e130e12169498787532492592404e87310d0219fc8db82410b8e15e441f47dba666206a17ec2fd0f8b145c28c805300aa51a217ecce11ad602643e28dc70ae6492c71483370dd603d43ab81011a3e362c02594670c060a2409882fd0c5d1bae01e86eb0e1a1f6a3e2c03d0ada1f1440d87910e261f6e05887cf81c6384a3e2c3870a2e14641c684351bd11ef628c8e1307120e5c6f4950919391e8e9798e288eaf03ec07c87568f1317dc2fa87579b16504471445398ada0e646a741ef81321d5c29c853703de084a3abc1d70dae1cdc29e8733a306084a36bd42103ad17f6a8980d72da516be26b88328a6b136499c44318c7611f220ac7db0f9d020620a8431093a02043e244358b0a0df2218c415086a10c435044358a2202043f44431810216ba0afc15f119110560408bf08117071c29740818116020435986af0d5614248cf43f3995e0fea050c36f0f71022e050850b011631b21e7c83d07731e0c19340a18142533404587a2867716149cd40a18f7a022e045819b035206bc06680a10676020428685090a1626041bc8c03081e314c2e792c90ca60de431d8081090210f400b92f70b9e5a5c67943798c76127c8d440a18116066c050833b893a4672050c0a119bd084640590c6814308441e183f5011606bc2848081259218ec363867506f20cec1b780a107860f7a108c08b0352020435e83f30ca6120a045c08b0ca602020b0c57306a102862b9917d0032157a045c0810a1a142c05081610d7a022c30084810332467452f408b8d7a55c42e980812a9a0dbc1bd808b0ae645f400c967a81170204045856f299d058605080810a121d241fd833f06de0de41bd8161011615bc040833d0a12157c2d583c50eae46740ce919e811714342858019118e23a4679936d0115058619e857322fa0d4400c8c3a814305843a483fb07860dbc108835101410cfe9648601077102861fd837b06f20dbc3a483cf07860cf404085090a160cfc050855f0e660ee62fe81ab0901028628580190142234c4628535011633ca19fc33d0c0212c42af852d11a508462b7808082c302042b780810422180435e95710ba6175c0b0855e84231af467287b882c31adc2858161034206648ce88d3078658a41fb41618b9e1af428591a90142142ca6688848143234c46a88c526da103c42b408181020284108878902c20ee421a919d03361b5c20a833f0e920fdc1b78ce8882b1b5c0b08211086a46740ce819b03321e2429684eb0772028428488cf119a105439986bd299e10c424047338ce21b1c3a4863f079e157a36bc161042210d43c4852d0b5f13ac2d7461787460d422d7c5111465131635786ad2d7110d636e8160882b154c2aa837918390ee60b086dd02c208443c4852d09d61e8a19fc5af082905861dc8bf102c20dbc64d416182c20cfc5f8808104221e2430b88e7082a0fe41dc80a10a12143c28583b518ca0fd41fb84b50d7a1b140cd81a901a246a436b88e516823144a678615086a2e049949565164649d46638ba082c3020410887890c2e239c20a8bf1195a020410887890c2e239c20a8bf1098a133c5f3811907720284287850b06760dbc1b888e50ce2302ca188abd02c21cca473cbf10772143c28588e712fd0586287850b11ca061c0b08749175e1af4a679561267925fe5fa8bf10422143c285897e97eb2fc43c482110142143c285833f18022fc41dc850f0a16239a30bcbf107721e2410880a10a1e142c30b8bf511ce0ce4287850b180330f421888e118392fd6287850b04222fc41dc8617074625fe3dc8c3c91cf0dbc61e46178772239c1d8861691cf020405082110f122fc42d783b907460fd41fb86bd0352034406a91a917e20ce41dc87890142143c28588e5299e10d4017834f1831185e04080a104221e245f885af0772143c2858bf5098a4a54473897f088a185c649497f97e20ee4108850f0a16325c30bc3a32db6038c3dc897e8b5f0f0c8c3804b0b5e185c2588bf597ea117c2298e2297eb34642228d1291cf334c2228cd89193056c0174415882a116c22b84451b8a12c46de44159b82113c2308e23096238da1dcc2110142144428583b917ea) (ReplayFast.packedGroup 6 0x50240eb4d37807e1bc4a7b4d278d2618ba691c2712371347e2b285b50f42206a68ed50500fd346635a86ab0cbd345e36a95e49a2715f4ae74d059fda11448a24d01890e59ba19ec1bf01d10ce619c833d07bd33fe15981fc88df170c94f441d823a1854aad4137826e10742374cf5a2864414227914c99e7173c1fa4ce581ae4642670c24d00ad337e31e82bd0b0e55fa66cc609086d2c3e5878b0a99af4dcc0a48665267518ce3198a6c99a742ec13a8fc6998f005c00a817502c529de53b9680897b1b1c25e8242961f29c4aa78b0e8f5f1ebc1f64cbf82ba029a657c40515f532b687b913b08ce3f62650c1bb09aa49da64ecfdf08a244d264bc3ff1709324e2b6938e991318043174c839fda09c47d24c7f934a04744f34c6d8d56183a631c4b10a01313e62789fc98c304fc4684c5f8c4618a42af4c5d88221c9a627c9e7058e287a61dd0b3088a42ea617cfc708ae3f0a60ecc1d1fd6116c7f84c1d88ba119c8a74c19859e3d9c2278f70982f00fc1a34c0ba48200fc99948299052187a601c63d05853006258850297eb1b6427a852c942f223450b4bf1888e4f025f3c56d27d92ebe2038a489743458c8da4b93aaf6022240cc40b2a921fd43cf881896831b7424e936c9033102c1ce45e590321792568c6472aad15de25895ca861b08fc9a39369054d0b96029820500fd09262cb96be84875b2421e421b84f6156a10cc5730c5d079e30081e5896210f20ead5d12369002e66b8d670132002c01e8d311c7608340d581af033a06940ea96031c82080432a8da2801738ec66b85670d76079c00583170632059418586b30d2a086471a867d035606bc0ce81a5063605ac95c8d17268a07946c341d583aa46da10cc5a51acd079e0b28cd700160c5c18c830b0d26390471d85630cfa359c0ea85a525710756005831906362b42005c1a503aa361c9e6800b1c6a06747108267041a06ac0d78287050a09fc7208d171b4615ac22580fb04024eca005c1d51b0e1acc360800b04fe197a005c1d51b0e099c005800f06320c6c2b9860319ae099400b83591c7637e40f88e0883ab08340ce81a5035606bc0f3828b1b46080414b82911c8215ac005800f0096099c18281d50e6e1d748c781012b5e38820f3ccd71a2e0104133831d062e38ec8db85670e7e1cec388874d1ace026486393190161002e0058e3a81ff1184a7d400b86320c6c07f8e410016361c9e694670c06388468b825f08a250920f2c26929fa368a005cd670b4a1594198820d19ae00fc04c800b02ca4ef4384871123061cfc9dd94f703ce076a005cd6719ae026401f85a501fe39042b2833118c208340d58319035e0c340ce81a5062e07948c193bb29ee0b8c17282190436079c8db92b90e7e1cec33e87110f1e1d3418580b501620d1c2da828d036e1b249888da3052e002a0f3c24304821cc40f386e483cb0c6418b87371016076ca1181e184ce19f418540ff9ace01145a0844f1c424f346c382710bee1594198820d18c20c342d281db0e6e1cfc39d91830eba1cc4388874d0aee07948c78249001a03fc172821303c2335c9de800b0b71079610681e529ee335a0f4c75d0bee03e439886e503d2463a5a0c319063634d41338ad184f609c468b93451b0d2a2e3c087b30812170c06092eb07c125fe303826492af17d407d928691cf088c8f1418585d60992076c0cd2bba17b2073c0e7030a03b2472ca3b119f515c51948c98d9a052c26d931e918f149499184ae91574abc0a49354911b22ac4db888d046a24044648a51060226740db830314aa1b24b5688c6919b128490748c9846a24042088301133a0c0c17f82f514aa277c3938a08918f483c2508a26918b0f24aa548ab846e294a450c5470aa618ba446c22b139521de2e286cf0a4e1044a1f4857896610da0f8c56703e120feb1396348fff557c57c47e98aa2155c131957e8f9f572c69e47c590ee21d401747bd82025b82105c10104151e8e35e9667058117e6aa281b2815f4cc405745b39f3e424c1378fc68a8700fc91142cf8886116c7b542a1a16a435c2288fb485071c4439f91b683e300f462f41e3838a5a3207ed3432a2654ea02dc31b027a550c02bc63d057d002e01e81d30e6e460ca7b82190b4a159c39d874d0eba1d0c3a09529218e06dc364805b03e2002c02b87a30e5d016e29f857b04961ffc07e8194801f0c5c18d830d041a31741418267060a0c1c6ac8cbf1b924fdc01e85a5236e487439b873f0436460c3ae82150a86373c02d800f1b220a2c67f80f9231e0a840f181df0dde223445088ab02d20c843409580801f16948db87372306085439d874d0e7a1d9c39f87110eba487410c821b0ace00f4100800e80b7150c6e78cbf0506099c6e491b70e6e159c6ac85a5007a4fdc1068319063635dc9e582850f7a36ec67f83370bea114cb43805a801f169417182e50bee0a5c125800f001203f492885b30bf206e416745f9815a06f454545439ab237242d28cbf27ee0a0c13391b70e6e460c10a873b0e9a1cf43b3875d041a487410c821b0ace00f41838c5d061a0c6c18b828705220a346bb8cff1b220b8c17280f904020a5c12585430bf21b9402b85b302d2468a2d9c1950f021ffc3e28b93255a16ca3e2c6cd05a10a0e14187c504de09c41348cff1b9e53f46c847c58506083418d93951b22080414b8ad08507))))) (q (q (q (ReplayFast.packedGroup 6 0x840e6801920023fcc78f9017007a159c44b808d070e23a41d88347201123a63c3879123061d0411fd3bb047e46da44bc7af039a3c7c74480e3201d221e1e1885e90e700ecb5b47af84221ebc0ef885990d6212e0e781cd05b235623d7c211042e34341948d9310961ebc11d86e11806066432e919c8f5f212c6c98c032af659ccaee435d86ba1eba425cd0d065221bc686888710b2212c1948211042e08ec442840d0b3a21ca42ccd0d0652221c162821110b20c843c087171096080c3f048879b26343419482c510b2300c19087810ff236bc44395eb1109221e0cc81a10472221c4428405250621e4267887507c223a41e188969b5f364c0e681cf15a215742a785590aaa21f4442848910f5364ea508d0c9b03185426e86849ac71384a204d0d8422077c43581cf039a3562670c0210032548a445c88b07bd333e01f83449807073c0e68c02991f06ec6e84be388ae37e2530c5c51b250cfe28b833e92c325845f148ed837a5b5a475c0c124f1238e24f96ba84b7157412d425782b2095a46fc2d919c12376148928a90af182442b41858222061207fc56901fd1d5e0e087568c2f15c430b48db893a298246cc6d32d05235e0408d0c91ab02046db48d38102323a465c0811c21230e0408cce9183020470c48bf810237d245cc0811c0922de0408e1c916302046ed48a98102382a067c01b042e084406748a7837649da451c03d278d227e2468dae913b159c8bf425b8c82096a44ac45f2c7522460dc935091170f9427883da90cf3fe41018ea090c30e8c8be485f819a1d223adc0811ac51aa60408d8085471d6c3ac819505461aa242ec0372d0d2166afa886e8bcb1b242f2484f807e4ef22f2c5e5269521360a4841c84671ecc1f6421190ce2134108885d04662164203884e846738c411988a3080a22a242ec85d109a219c115889e90bb084442688671c621b4c42e92ab29a2228a42ec22f1151216671888a28423213410888a6909b219c117884d10b208444338e3111a6232c20288d490b3219c1168021039a006442c80892c29216e060929c90b30b14433884d0456221c10888671c62234c4658d05116d2136433822b1c8608444338e3110c2213442f88db11d6230444e84072552137c471484d90c2390c10888671c62222c42e8853109a216426f885a9117218410888671c62222c45c8891117e101c2e1944709be22ea445c86110ce38c4368969b1116225446f84cf1515222e721821110ce38c444588d910b2137c46b488b8da25a6c3bf880908124a5a430ce430422219c718855d0a9e009c2ac8309060a21841ed83e1099e05f4317888b10be236c47588c1080e4aa2445c8671c62073c445885910a622b4208942c911708444338e31039e2364458888b10b921867218305061208444338e3109e223b443088bf11b221743688a8b2d3521862a7855d0c5e392c72688611186392446e4e4d89ba216442988ad0822185489f4e4b9176216c46b8e4995164aaa42cd2dd2552101442c48ed8422219c718885f11b623ac46088ed080e4aa426e88e29c8708b44334de389c24aa25c9d5e7254650da474c02b0032538246fc21110ce38c444a889b113a10149544899912e23a45c9889a912f237c44c84d1112d237e26a84df11bd2e4e26c88e08423219c1168210916b06f43688de284231b74108488b881250b2108c7c510ce390c9588e31039e2e4c9d283ad17ea483c296919d099e06d40cb819b2d4a16f435b82f3042221e4425840911160b146f3886e8423219c11788c1113a23b410888b4911707342049615113e4a944454b939c8638c42ae802b0042155400c84a1172614b41da84eb070a10f45304e43845e39062a785550b3d38f627583da9c773c7c1018e5a9c731b742994e37835208a271ac02100320222718c0d70bb65a923e2c0270056008400c87c4882b10544194dc18c6a37022f4c5c3080a17a2108c66502921b340dc92cf2bfa4bd43bc877b0ed6201c1748849042253da716c5d5045138a600d96912469095e12b82f29c4f176caca46f5871a15a401c82970dea344a13cc0430ad209e2682c1c1080a170c6f3493196fa10444984845a4ae21146808d049c471b3497783229c0356846fdce011bf60e541c58ed69c43006c33986772da9384e13893a09c1338241c9839b22253826776838f1db938066fd8ecb071e3b326fdc39307360e648754df988b611148804def88ae115422091029bd7136427184df18a937a626684c70cda141a590cb1d14ea2bd4aa78b209bcf1b44a214de3a78656c26efc3891f4104ee31a813a9baf3b842278ed89ba3137c9164dcf9a7a128a6e5d5dd0671372616887658eca1ce26e3d1d726d534762fa844f27410ce631e82c0805b1b2c29140298c2a106c7f340238072347200dc02d004600a400d83390f89371637f807a9b8304ec20a85ae884b3d2c2128f5c8277106c09d4425889e3d921afc35f084a4762237c40508dd36f62e294469b773e2c1388f9a9b6706fc9094daf8b92561a61dcc3b08b6110c86e4d938da217aa6c8d3a72d35362e31e865e9b0f06e40a5816c9af3198c36686849aef06dc99e4d6ba6a64dca6b3cc191e9d356e2b695388ebf15a42fb87bd0ebe20aca094d598c7a0af26a7d621101d08468c18210885f143c286842e94c715b453141ef807a07ba6a4c0370ace) (ReplayFast.packedGroup 6 0x33de13a8cee956f099c35c809d156e35c4349827504d233dc2b7944e9ae309d413b8d28956f0b1435f81ad03ba0b0413386b9013a144c28a92f31ca209a472b8abb252609dc7198d8f1be2374c19b81090afa15b40be82610a02394c2f98d710cfa2ada72bc2c50d7e3944358865e9ca31ae4a3f809c9c9b09cc81847bd8eba1ef248bc0f9122d392e14b87bc9c93145c28c8e258b0a0e12696c46b183e34b49d54deb945628b42698a309a8b26c41668a10989b313464c838d1b8531ce13a8d1a98af311464c83911c193156023812898a30bcc1854c4d87260e2c6404c478b0e167a622c393071e3242621d23707b530ce28b8519086930b664c8c73192a307e235836a97bf370c6a296e519312e1e01e93a09587038c3ed4ac18a2a145c71a92051c86345255dc5170a320e9c21a4ab78b4a46ea48bd1ad00863112437cb2d1ab51ae635c886f28a124566238c288d731ae44378915089a110432995011a35245635c924b10de24546df8463122d245635c924b10de245448bd5011a29245635c886f249652e49c88c951c0e33540d88513033e14540b580e301e6245c26889148d731ac435c84cf0d2a21bc5608ab715752b0628985151bd62b0426884d715852b0628a85131bd62b0426e8abe96e738cc90b8df0956f21bc289851516e62adc55c4b738a261454a4c4a5f8be617d42fb925f1b0921be52f830510dd297e267944c90df0c249798c3314be135c4378513185a2e1c1808b731b422f7c32e8e2497bf115c32a8e3296e7144c5ef82cd1651297e43785150a26297a437cc330a2a13742688b7310de0c241808bda96e7145c28a8309189921be1848c3309a221bc60f823916e530ce28a8a4f18660c2452a4c3389a6144c5284c2d8a26145c28a8c5118aa106c6244c1f8a32307c26884d3185a101c4be4c1f8a2a14644c184072935260e4bb84dd13052dce28a851916e6137462b840518652dce28a85191886309a558d201146d2aae5558c231836136c5564aab96e62ac42698aaa96e713542708c1e96db2db45b94e4384f638ca71ace351a5209c467b4e3584f609bc6c74e319c62137caff4e31955613445534d7b8bea17dc6df94111af513b627692a09c3b1af435785d70ba63866316865e9c27123c51d40c984f6032252dc4871c261014529848911a2296a709c487148212244688a42988f101c2048c468c5b18b431280e49c23544c9a14e0b84da48f49d548298ada011422788288243048409f847e96db2db45b74e059e8e09c47994df984f63e726fac66d2a2d377e38493bc9bb718ec32f41918322580a6e8c6dd256136de36785ea904f136c4134daf8dba1d241fa819b233a128424e83829b27377c2d94d4b81022292686d3e1231245ea62fc08110c923a62e28de6915b13c40ab9168913315bc317489780d6539a447c59b0b2a0392444c15102fd22161db92d691030354017484d8cca2132413c14b245254ac413487daa260fe4b69463f829606ec463412188fa4d0c31f826080030004004812090f73bf48838397227121e62cb8e210ce2058a437c4892bd521b6025939290d700d403f44158b125a9a09dc4150275006e00d8c5e8493006c1244671803619c23dbc01b0f6d057e00d815e82a3006c0a8486980365ad2431c01b2d21216600d96be90a7006c971485180365b523d7c01b2b651d5600d94ce8caf006c9ba424f8036093a2ecc01b0bb1194600d93288b9b006c2e6455f803648622aec01b23cd155600d91648547006c8b3402f803600ba072c01b0abd020604080e5052a0a8c2a7c28d294114c602083c08547039414a80810f5e14c415194a106520b1418382f710de218c08c82110aba153c2ac81cd0aaa00640dc83210efa1e043bc87630eee47bc1548da510fa21ec436888910f219942718e2308be114ca3e8535110a220424e94cd230e3e0a151c53101020ca416287af039e0734151865105163e1c7c48f791e0a3ddc8db85630bee1cdc39e873b230620143a693bb0c325034340886f01020b1419187810e5649fc4314651854600ac0e68019026222b44478f871f123c147bb81b9236e0c8439b873b0f02460c3a6872b2776503493f42a3805600641338131054514c604080e5052a0c14a5043c18bee384a072c0810f5e2164a50855d0a9e03941e086510cae08fc9c6855d0a9e18bc6018199034207340e78ad10aba00ac345869324b213242988899200a09bc7c243c18f5e00ac00c83c1025e0a8a1e0c1cf039a09ec13790068547073c0e6952e847f00ac00c812e81cb2164434408da43e4c342da4081839e07346ac886b0f5e073c0e68081011a40047f98f1f202e00f470787090e22460c39f823e811b020416482cb011a08d4437408d90a20bfc429408181b6225c04081cd1c6a584a040c2c901b61ebc01081cd0032020479482071cae02341d883871e4201146a583c0810302041648211017e036c3d780e301ca1d544748565007e1ebc1088021039a00648db82a30e7e3a1c3c7808d070e0d1a474c021039a006474a856d0782023439f83870f1e305a3aac2c90f5e00840e680191a1a1d5474a88e92041343601081cd00323a1c7fa88e9876202323aac08104220a8e2d28315007a159c8db92bb0e6e1cfc39d91830e221d349dd93bd0b6a19940a485c50d92476c3aa82a32ba5225e06d87af039e)) (q (ReplayFast.packedGroup 6 0x1cf4402856d0a2a144c0d686b9013a13f433e83d30a2e14641b384a30b3a186458385f324be381a1eac5150a2606b435c809d09fa19f4141819f040e00dc1188dd31af615ac9eb81d8835b067c103823127d60f5401b82831ba615ac0ec873f0e2206b466143d587a60a0c11886b9013a0f74a5a8c55033e081c01b82310ad6076439f870326fa2fec9f38d4d196a37740f88dd887a71afc0cf82c50d620a0c32f43678bea20a2141c28304621ae404e836707a651ec1ee86531c7e37f466d81f11c190d9e2898517070e128c1b343d3833e081c11893eb0506194c6e14283890e067c16286b9013a144c35f8515156e345c0d8c3050a0106b66ae921f1b71069e1e98c8b194607c4648419f833e19740d3419f834e06b40cf81b11b86383464c803704621ae404e85150a32336c071882b1bfa0f741ea8e3f012a0a0c058482b846207c471f41b186ce32641188341076a0d6ca37820327d5067e118819f0e7e336c8db8e3e833f383464c8367006e06c40cf878f0caa39142b580f304621ae404e85130a3225841a38e3f1b860f7466d81f11bf90d9e1c38c3318ae37920d6c1a7035a0d9c32a8caa86cf20ac637845f00822dcc2fb85f506cd2dce11893a095770e1c55d482b8ad608c49798c950bea111430e882b0e8208c463491b71945142664080450a112aee6198c4519090a3e0a58ca0835b069c55d81ad04622adc16c828f185a14ec2f985f70bea16545fd8b7304fe36125b9c5170a2a504421f94a71a5d0a3e14786550b3a515470f428f956e08c435c809d16e60a3c62683d318ab387c7018ceb03e2394a5b9cc55088e4e7496186b9013a0f4c0d8819f0a3219545b98e031c3e03cca2c4c558caa34a2616c2310d72027462a8c73088a117c1e98c2d1962343c68481f11a4930b61188c2c98e708c401b93a098ab18440d68231189a58ac01b856b0c3a20ac3a081d904064acca3a4c4da73a31346e98d2908864bcc7194c4da73a116c22294711a0530b69798e071c5e37dc0f88cd4957706b451385130a2e28b44e6c489145106b61c38393073630cc6ee41a7836206b40cf81a718fa27341c394791b460e4c6198d98939b067c0d681b10a2e069c4e694791b46349c9258a291b4230cca4349cd939a31f401b8231036206b40cf81a71576365461687010e3e0eb46d18c4d295e3682626c6b10d7e492c32f4c2d806e31cc699805500f6367c0718cbc957708c42b692331b42492ca088db117be35d24e6cc7d036206b40cf81a719fa273455d8da297f700dc101937a957733f49798da1006e08c43298abb252636c46cc8d950bea0e34b1949cda5e636842438bfb1b2a110c4e68231262d2fee11886b9013a0f4c6cd8da9197a07c46cf4bdf8ad23932560ccab192a113c6404ab78462144c28b89df13ca290e24489e0939b0e1c6198c4d1b123792284c231190246e4655449586620ccc6da43678a2e145463c9205192908c61b3865d04610d9e5218367139a355c24a8c330a123544422859d28a912566ab8edd1a0d0d9e6ab82670d7202741b3928b15810d9e5ef8c55188a099c35c809d251612545ef8c1f139a31545fd846b1aae08c471a8d8f1aa22adc1f48367009e01546164ab784621ae404e85150a322adc13d8cef1a1239240614ab79aae1ae404e85150a322adc7018e49803a0f741ea4d8f9aae374c13d8d029aa3395c6874bfb88d60d6c28b83410716110c1da8bfa985b030c6164ab79aae08c455b8d8f0186354224ac2670d72027494587990fae2f7c62a8d571c6a39246948cab088e0e4c24a4e498462099c13d856b18de3924a518cee9c9300dc3ce87411c87080c0eb4d89870e30cc64283991b69346ea4e8c1e97bf31541188ab704ce1ae404e8d891d0e346c0be81090262004c0258e49018637946268bde9ae300dc6b8834498ab2adc13386b9013a390c74a8d891a3604240be8c549d2b3b2c7218d5714862b0469484451d293b2e13386b9013a4a2c7218d1b1aae1464560846b2a12341a721c9cd1aae14647218e872a123b2c2358edd84f637c2765cd57139a390c2238e958a2e293272bcd571cad3a1e6ab827b1c89395e13d8e1e9ae3480c6394d578caa08c267bc399192531ce01b8053040601fa4e6c41924964bcc5604231846231cc6d8827b19fa099c35f86b1156e35d40d68cf705824d1417089cd0cbd33de1188d570d7202746398db104f633f40be8ab71aea04242b585150a2e48146d0826703ba161c6998cf7042e32f46d4803d29ee1d443c78d2725264cac6ca8c7d089e0e341a44d278d621afc32f49cd8462355c55b8d7518e636c413d8cfd0a2a145c9028da1252636546d489cd197933deac991e298e708c455b8d750ade180c13386b91a4e027255bc26f047a08c45218cfd0caa38d2521c6b9013a27de133928a939b113c91d42319ae2395c3298c731ae239446b8924b04622adc10082750a2e146467b92851a2a11ac6834231956e0b2416281ad0a2e1afc11881dd058227da118cd710c222adc16686b9013a144c28b85150a321a4c52c8a571486286452e86630d961a1441d88350ff247bc9b88da5120608c44e64e579ca235c61338d711cae04249958ab704ee081c6554ab784ce1ae404e8ab7251635c272bc26904ee363a55bc653156e492c28b85191ca233dc94282751a363454683846b1371) (q (ReplayFast.packedGroup 6 0x381e2318c4c9c073134233926c9bfb19cc0724df788ce3dc26f8c3d3142d37a6489894512f2553c4be4de589a213745ed498393061344269897c9bc319dc0724ddd863a10548fe496b92d610144bc4dd988a2119c7b54dd38e4649626e6cf0d1e3a113c78a46918d2214526e1c50718c60f7a6dfcdbf08c6119485d4dbfa16e119c8734db988c23eda6dac46708ca44126d8c45d08be11648854381882a0e02322c6450c8203926d4c67102be132a6d1c5ab0a29368613790869b3f30748834d9b8bee382a6ccc025028d36561388f369b1f208c0bb81711ae93626305867a9b0b42e41cb90d29b07396c79d838d1e7935fe74d9047072e410a67fc58f19fd35f66f484fe9af72f341ff8942886710cc28047058e0a21aa498c93116fd35d60a381b29abb04246484d5b90b2157a256c40d16ad05460a881b288db042401741898cc600b43fa87f10fa21f642368189095932262b98c889aaf240447a811d11dd35469278e0e9a9f068c0d481169a9b517c12f8d39827a0ce2699c6d50abb157434a4d318d7616b2697c671174d34a6091873e9a4f0a8c242412380761c8438881229a4b34c40e94cc98ad601046644d1582d6159ca9346e98e9a1ba2687d1c30dd134262b3856b1fe1341e01e952519f9340e151847e99fb00f4a194cef8d821acc32f4ceb891a26c266dce0f0dd61c22651d5d91269325e89d8fd9225e3d7c65191389923181c13048799c3635fc2988d0a8043007c010801d0b2621e25bccc9116f2100464b4b7999222de42058b768987130c5d34ba98bde56225d3c5ab07b524f649e8ba7080e2ea266ad66b06492bee48d840715f5082616581df0411330eaea893e997b32f461b8403130d32f620695ba996b19c42654cb18ac61a0c6a786e8816719c40594caf8632388428a4cab81361872651c0fb0435328628a869506320c2a641cc8304f609bc8544c99993209d41348fa299333ec41379080992b3c8c1008f3e99232d9c5af840516c9322e391802e962f5644201840d16291ec63d892fc8caf195c079474b872e482a104c2090e964542491cb171246246c58187c7195d248e205840112461f1c58a4b17960a2c9c49283ff0f8e2c5a642c0cf045109b61368e4a990301a403281b298fb068c8fb915d0ba60fea63cc405120d2b0e01c8ac298e700ec0b591aa98df15b4a5e4c69aa7610ea62bc27328153156012812e922f011c48b44fd863a0c6c27e820c989b313462a8fe708c23efa62ac44908963f1a626d5f11fdd3116142928a986703042e19310912f09ecb3f409d813a225a616c09d264d105604e841497bf02747144b99813a5b2a25ec09d0979090e04e82428bf302742fc4b73813a4c92560c09d233525fe04e897e80b7027402d4abb813a57ea55bc09d29b1297e04e96c892cb02749644961813a5b6248bc09d2331224604e94de90570274a134829813a48d2303c09d0c0d208e04e93588e4702749af4651813a1942363c09d26251afe04e91e08d73027492e46b1813a48522afc09d0abd181604e919e8a3302748e84517813a464a28ac09d0d8d06ce04e81b28a2706e44b2927e892b06e4b60889081670274b6480b287a728742448a188463216432f4005801a001405841ad8aa6181496982c2833f16142a6409d835a15b41e9803f046212549f48519033e542404e81ad07120e546f24495833e144c28b851487a70f4c0d68341092a32c4979941b258a336c3298cea8a2b0ecc25143d3835a08c41e984511a690f4e0d6804307a61ac491187910e82145411886b9236e33aa35cc1ad00860f4c35892230f221d04118924b236e3352358c5151ca6492c7174515835a15a41e9804308ce0d243c887410ff512560d682311a690f4e0d68043013a067c11885170a2a14641c38389072a46946f286531be2119c8d689170f2235f4391920527f2378204ec09d1c1a0f4c1d9819e87a70274a3c8e0c813b0f4c04e846b1c0e0f4c0d6838b24964bcca088e1f1b062f7c68743d3833e1464a848ddc8507077c062409d8a2e29340d683410d7202746268443273a492ca3f8d14835b06b4141436784722582141c19f07a6370c1d98db91b9a0d9c6e985631aba144c28c828301b6254c2ef90c7092a202a141ccc305063734118861c892b35746e685a506ce374c2b18cc3033e0f4c6e194491b6a12546bd91830e6253dc2ba857d042e4b4c69c461da36e00f49e24619847224b2284c5530a96167a27ecb9903be2cf21e9c519033e54246da849506ce31346e98d7b046235746e685a50ac60f4c55b82d90c3a49d44118d3907ab15f439843d386ce121c6934367835a0d9c7288d0286cf06b43298dc3249636fc0cf85170a324e74a848db508d62932141c0991ab906b69d2819e834f52341f494610f2d067e0d6819f1902069c634419f86ce067c16286b10d7e197c02281ad033e0f4c10094a506ce326414182312496325422183450f0e1e443e18723297e52bc63c8c6f05122ada1e9c1ad050608c463481a727d632020d3c1ad04621ae40d3809c86cf194ca3c8283035a08c465583ad19020d9c979941118de297cb044367835a32ac1418c95158217d42844283870e51e40d68abb193106b60d6838728f20f4a0d6c3d3035a4f440d683d30506067c10383d506ce144c28b8519094616745838e1e86cf08c40cf82071ab6) (ReplayFast.packedGroup 6 0xf6242dc963182a2f0c60486d110b54e0616682c913d94dee2d485ab0d614dd613b8d34885713ac2155371942a287c2028a1ca6d7006c28053698a0e10ec26453279d964c9a9b3c2cd14254d7e8de94f8a6b318bc6d1d58512c92c362d48da292d34664641496792d2259a57ccaf9161a102c58547efab2a1fba524cba729d625821ffd63f2b1629241ff8a64a6ab1d543e3530596fa51f45a851f3896210e26a8c5a51aa1303eb088af892d347cc4b48407181d2dc68ab930496d72d745b58b70a6a75474ae0892f080a24d26a2cbe518262f0c05b8c1496ff35144ec4b1fa6762c7a5bacb7516fa10145bf534ba34a4e6c2eb885ea47b258470f4beba47a2faa9a3c6290abd4cfe21c884498f3242463c88fea6770b3450b533991fa28f42088a3a981b011460653378d3e4bd2999c2cb13fd1fbe3f78514a6634964422424f8c7a093a996c5510a92167a4e6ca2d139a289a994c62d1d954c9e1d587c6a64b5954532509197fe4c4a610d10d212254f41e04c0d807a0104786496792ce30342048c20904b20944d7532388be14c298ec3fb26331af435b860f0ea94c4e6e183e4a37b46f4a315305abda2faa97ece3d07c94bde2249144904b4bfc4de470d8e1a20924fac9b713ea285a979c33924db49b44d95105a5ce4412978d2e721ed30963aa83fa923b2c3448e841116152f1e01f9490955f2abc5e38c212a9e3092931c01724c54bbe9738c2ea5d720543d493e0995f1b6c6574ac3872e2b0a6c0c39327cd18fe26a863e8d971b2c6c05233875648ca6dac45f1b6906b630681aca5c7159ca1140f3818e03ca13cc46704f14b7e3689692a59300fca3252178c16485a276c6d909d94a9e0228344a2571024953433b87560cea88ec4b107ba15241ec80250a9610f235cc1dd0d7143b62c785149b2306dc6c847db80721f6a68fc5a51a3d255e22989568c8f191ca8c424faaea093a819d077223a40cc89b90ed22553f068da81f52add3b7622a8edc9b63370c283860f1c920392617cfc11b6230ba7e0d105221211947e052c5a58a3eac22390b29c7b38f41ef525798be495a76ec45b1db94b16221845d1f653f9e7f39386a58742c47d8846721a9459e8b383de830b061414952b98cba0b02959c6710a094a7e9829192a207440c50e5297891e2732881c9e5059a26f27d2c2bf2aea155215dcfa5039a0aea703c44d1c0e440a943cc932161214eaba8852a5070e4c857527f94be120293dc9d9058e27ba93cc111036549de007838b1b2d38662c986db04923862936ca13059627c2935ce13146927d616589f4a3a34744858838b2179497e0dc8a458d9a291227ec4fd160549761518480a4af17347c15251891e285a927caef166a077c5c74e03a4da380c93d8c4ca4971c8c121523d9446123451b5237847a4dca91ac391215d48ce96a953b067548b643186b0a4431744b2c52199f420e2c2d9521785da097a90ac2ed04fe2ada0a8c1c301de02140438150824b0494093802ea427070c0795203a80a431a900c0990c394766106820123b147de1008e8aa3cf1594b3c85b4a3c334d485c51db90221e3ca7c51d9841a080c63d51d7a4163ae23e5c0470f9547461ca838f215d3a4610382011d2146ee0ee81f90d73083435c51b9a74a0f928d6d5130b0a559c1c148799c36342c22f8878a3571b6c2f7864d195d38467088ad0a34719c4414519f814a00ba129c25304b20b7a6d4c1c701e50dd61ba83771b51466e54b966c94eb4d9c53a4ccf8342029c2aa40af807e02bc667519988762112122c24503d9464e18d8555005e06cc08882c28cf712dc33d5191885a45a28c6ca4f14a2134c52a518b963a51f457a4e3198262f0c558947c9aeb145c0954c1b8d7e35d253dc4df09ba29ea556ce311836304c26c8aac972b13545f54b3995f22e5459c40638092018a587cb0f15e1460642c8caea2ff14041f2517b863206ca8b3c3db22cb12e41f25107872e441a8aec27717cd447e88f83970736415a88fce9d072a3a92746ce91071e3a32883c56d0406541a880d01721824324876c5a7013e0fa48c0948c972b077c5ca4edfa8064d82743ce87223e0e6c76f4e87871e3a1a322c31b01ca1914303957e96df2dbca3e8b4ea1d7080c79150d7840e3bba5a6cb6524d22d32818cb4f2bd62dba5d9cbeb25522eca0c4c4d3031140165188a11132e23245154fef97664bfc5f54fe784ea09dc7ef4fc387320e4ca6d4fbf990616cc1cc86f29f6f06a43a44fa58c8a0afa7cfc45321d93e2e6ce839718f533ae4de8ceb13713e1632282c29f0716b40724f7980264d8279ec3c50b5919ce33b8673111d3ca657686651651378617986731bc13b766d88fee974b052c5d240b381661452765c6bd0d5e197a6c2cd851d8d37f62c296ce8a330c6428a85191bf93a5636081ab09053a1e1c88efc90f721ec7438ed3072a3bba743c399073643ea72bc67305e5394e7288eb9072a3afa728c399073642c2725c6b51c95331e85c8ec7071a4302177c2ef0976331a726c4e12b99392e2d686448cf319e4a8a4e4987be0f941e485009b3300746cc4e4594be496271fc3c70e911ec63d88a4898ff31fc5294ba19742469a71ac09d070538ce64081f68d231a343484e2f8d6a0bb415f4e2980ca07f26d0cda11f71388636a89609c3f1ae40fe4e0d85661452705d1cf0241)))) (q (q (ReplayFast.packedGroup 6 0x32b4294c40b14750a0e9778be480c7033c048865d17fe0b6418287cb045a08e4a869673058a14a42eb806307ca0f7c84884cf0a020edc1e1884507fe0a0c41c8a168baf18ec218956300924242294c09101e203bcb3b950d18360bdc0b1852900c645949a54529812203bca8695e3274a39248b344bba8fa2eda25acc4d1a890ebe20d882685d72da45a641f591164c4a0a8c3e10a02189c3448f82819f19542ce815124c6033c16f823b05d61b74250968d0332166c1d8948507564d6c263836518be01c40fa84a10d420b1425a937b1c7a0eba25ac3df10b507d631e9199108a0b0c0fa843885d74e940678151290a0bac1d5823b26b60b7c263836518be0b14038859b0b2a196c25a937b075e2924697888f07ca222c27781f512c255e418544b587be30fc4b38cad10b50bae0a8812c83eb018411281f50ce248f20bdc17b143908262948e030a09033e2ce80cf07560544175823b0dba19342ca935b06ca166c3f783b1042e12840f18267070e0b149328a3d041212d44a08409178112d647e944514650bae2ce93a5075605441b280cf04764d6c1d78217070e0a2c13382ea875f4dec1eb42eb92ce0822067c2d902a20d941d580cf09425a34350819b0b3a08ec9ad939b274a38f2067c30704fe033a104d2e7175d033e06791b882bf26240af8987081230da0afc405082225d20acc48914b9033e2ce83ab02a20a2c16c8c5f04760bdc182935b0396033c02483df22fe166c2ca864d096e36c2067d26306ca02240678c2d00c24e6c0b1822922ce12d425d86bd075e183c3a941518756057c16f84c707660bac116823901de03c4042808702b2057c16f957b18be18f40a883090b36165443492d50abe5acc8c9965f23c9054607780f1010a021c0ac815f05be0b14abd8c5f04120bac18593910bae05444448c83099e2dba0a8c15f05be317c07780f1010a021c0ac82090616054409e812e8baf55ec61f82eb87660baa261c2ad271a06ca175c23901de03c4042808702b2057c16f957b18be18f41d5820905d61b546fa8b0d0b361654434888f0abe58b436191930c1e08b401294ef18710bae07780f1010e2dcc04282c50616130c9c881511112320c09e84cf07ba4c148f9884484130bac10444c381de03c40438b73076e021411c830b02a22224278813d0aaa133c1ee932523e637c468094370f021ddc1e894ef1756101441c43d1975a4b5c62042098ce60bcc12b919e82bf55ec145827f04ce0564043823901b60eac18383050412057c24f863b0862317cab185d71802130c4ae88e507a2269a4aecfd92276427c23285308baf057c1d5849f010e08240418431060a0c1cabd826702b2036c63184c3134e0f2c15180812c31057e18282f705b20a2c13f815901e203bc1d585d702be1f1c2e986bd0d6e183c32e87538762223c4228d4a8baf1c8cb318c1a89873db483b920122950826abd8305060e0b64145826702b2021c1d5838700e2121c261843101062cfc3e385d30bae0ec42cd895d1802121c977820901ca17cc3a99317181a4e84885495da9de257259fc3ab090e130c2188305060e08b416c957b051609fc0ac83b7191636646008c27167e4d741414d99aaf632fe11c88e49917056424383ab098610c4abd8305060e318c8dc4b3f88b2115c7ef4283963a2e7459f82831851309e89f8fdb264642825d5cbab25ae309a261c487060a0c1c16c957b051609fc043808501e203bc1d582c518be057c3e385d30d7a1adc44783b10c1e4cfc645415f85b208b40ac82392c02317c0ac80f101de057c6cc859b0b2a34bc358415f8366029426186b082b303bc1d583f702be0b7c62f8158898f127c9a14159810e03c40778239045a333c0ac92d510d21ac4ac295b482b3021c04280f101de333c0a881b30616056465f802e82bf0c14077808702be068405384c712bb317c15144c782be0684abd82d9051603bc1d580f118361c8c41b895d098e021c1c38a35189a0ebc8c390330a8e49824aed57b060e141a41bd3a507bd057e1d5815f09ff127c041415f85b2057c116895c82bf0eac0778085010e55ec07881b3274e0a2c41b83870f8a057c0178723146a13fc81983af189920de07780f1036620dc0778085010e55ec9d3828b01e24ea41d78a3509fe2aec62653a987560214043957b274e0e1c183850320672ab461f9032a74f0f84183850118be057a9cec9e5080a27729cdc55124c238b2975d0fd04e24232893d06d25d6449a9c9c11d13314e460e782ad02a10bae15682eb03654cfe0128d99183620dc05283df267e38c28fcc4451e9930fe5588a3a92c731248fc8c3e90b7216c604896308123052882cc0d03b510569178414975f43f4879905324363ef2255c14b095523861b883c501c905ee47c8407142905d60bd8175036522ee10095ee9167141c3a99104914b31e42088bae8413084445d88a511c208244595279858a0ce44fa51938c7a464a264c671099138c63a98e309c9726f44df84051369316635e8e4a9873098cac28ab69313262462c84071871381e08692789c0719c428a4c4d9c0631342328e06a70f4e1c4de538f93560b1c4d7538d85d605d41855387a70e262a90cd21919054e1e4d489ad0e4e2702992d3252cad4d9e9b389da9fdf53cc2ab81e497d72fac7f7517bab5a180c088c111021a45ec12f43d9961a) (ReplayFast.packedGroup 6 0x34c418d863d0c8a2cfc1608b0d1f6d3a4e2ce808d0b2e0d447298a229d1b3b0c87090cf217e404c7a1839101c657e223bd0b51d86433c1cb8a22811b16742f785f1046e08bc04686210b2611dc6ee8e8d1c0240745bf863d2afe0a2432f4e8d8016164c2cb862118be177ca8985b7195e197ca3389650d86322c6ac885104ce40742d0917710f5377600585ef18be177c85a8ec321c2433c2b28039072e488c3c5874d0b6a16846ee4477845e08dc2f8859d011a18842f78c5f1a02544c2db8477195e197ca338d591a6340744fa848f1a1f26f4b428a1c9a0338044e68083035632d62c985970bde17c462f8cb51d2511de2f7859d045e023431085b72a2611dc4d8965d1ed916de2c98c5f0c7630dc12444778bbe58548eb83950b6e19f48ec85ef0be2197c4b28899067f099c97341518ace343c0eb408d8b3a17bc2f88237045e317c19f85710b2645f4009801708ee0234680859d067e15c48be8013002e11dc046822f25a2164c2f785f1046e317c6988cb519d6002c0a886c31b163fca0a8c5570b2617bc2f88c5f1d1a197c4148671060a2c340a84e8d8c9218f4aa94cb5810606ac65a4d31a3b2322cb0a8cb5139a0e6c1008e8c996b155c2c985f118be18ec041954d21222c340d08cb488ef164c2f785f118be0e0c840936108ee18ec3a488510cbe06bc4b2408d9a6217c42f7859d067e08bc2b8917d00264b44850859318be177c04694b30c76020c32f81ab0d8534c662f8e190b42099c2f885ef0b3a0cfc117857122fa004c96890a1002e177c4d8847722ee3a1c86944778b2617bc83b8d3108ed42862b8917d002e164c11c8c5f23b2322cb0a964f1c76428486086c30cbe151431d8e451d8143062b38c5f0bbe099c70c85a1281246da850c39b01c6538c4ad50918c7610c4aa684b3105111de2c985ef20ee30dc9b084770e9206a44684c37870610d403383c50e910cfe2ce85ef0be208dc1178c5f0b2e164c1ef833f186e340670c8645206530de2d5907712c230da19fc5f10bde16741ef85930b2e317c68089b11c0241dc1248e1910a2197c361833f19d6002a83bc3c507920df4b5487be9a0341dc68050818b26317c1c193610c760f1432f833f10a134062c985970bde17c41178c5f0bbe47643618d190cbe258412481f90b42340283bc5df045e17c42f783df0b26317c70c85a10b5625840fc8d019a02476464591d70c0a2ff2819c9d51fe74e3c9cb4f83ad2a10d2680cc8b23ae58541ca8d009edb3afc29c90b092db434c7638f4521b6432486080e312d932c62258cb0811b3b0c87090cf1e86412c2b385a501193b762b390c69d2703943db8a5f08f93a469e481d69c9357bc85a45b7ac9e475c8ed85b69a3f3fcc1018e9a8ecb003c6aa8da71a3e31ea0b1c01f02c50b5e16b876503b138f614885ff0c0938d65109333138138c651e88fd081228ca23dc47b1ba530d60e39644967f5b4c61a4ae3967e420256dcae315ea0b1c56d4afb95f62c0a701c6b50c6e495a6eece190db6165c2c982490d86197a6ddc5851c6936c61ef8b3107c9177628a882b0bb936669428ddd1c5935761fd80d525a1352e823921d1e7d35165fe8fab08be42ea680d64f23ce475a645ce912c3d30d6a9d837d186a16341604c638bb6318a634c63b0705318e06b822888ef17bc2f88c5f048611dc8d14163803a058c64044138026104a61bce012039309eabf88169803081c1008e9297fb116c22e8fba978331a49e54bbf898e22225d7d5130769188602596aa8c370d3c026448b8916294229dc6210a76186a5b7d0e904f609c47dc950b210d2da626e89b6967f09c486a49d5a702275c16589d494933b24138827b1d52357473949f3a0323b224c4c75510bd25d61008e6c92d3320496847e9a5a2007c3f4495d880a27ca444d1612a36020a361c64f0c921b0a43cc40b288d17fe2ff8689113111fe23f8ca490b727644d882c913dd11fe8d3916108fa11fc2c7951a8fdf3b1410190148ea70e641c58eba8d87157c4b288988c4f3b143418ec68baf16142cf44c39c0e098a25dc75507e912d625d8bfc882b4d6c11d406380c60c6c16f828d00c60c6c16f828b04fe018c18d82df04ce19740058879274a003c1ca92e7001d0d5e6dd826f04f641021a9cedd185d055e1f283df096e2e9a031c65500c5033e20a838280c7033c04880f101de59dca86967300c6055c48b81710ca10a0e5f084d317b106b65df8bbb09a62ee20abc06305be18f40678091045a08e4b3b835302ae0bec32e86470a120cec92c8263108a175a0abc06305be033c048822d01e203bc32e8157234e051432381ad2a7e06ca0abc0cf012219745ff806305be18f41a98283058a055c61f8e3112d2276a0abc0cf012219745ff806305be18f41a9828301e203bc11c82c506ae45a40ab8c3f157612d21abc2df019e024407880ef098630fc64189da86a7024407880ef2cee5434b39804906ae00bca36929f0a96544435f428380c60b7c067809101e203bc11c967707ca0f7c141865d06a613bc284843d234e211419d82fb04c6175e513921913bd0d4e5ff83e5212214048d3884509720f0c51381b3234a277c156921885070f9427b84fb115a130c0ba814509462aec4228a2713be0cec90c4063860e033c32e83050f9602445ff826704720b1403183530a0e0a0c9358d45155e)) (q (ReplayFast.packedGroup 6 0x29ec53a497992f2261c26b89809dd310dc4224ee582e6104a746c2ab27c939de1fb83f501aa58ba63ccc55025e155408482c2960b0e641c9908a846708cc40f491b92362c142088b02924b10342058924948f31e4523840914c9217607d833710b922064e089bb09a626f2068c0d111012fb67788203205d2b26a72915917d924b62e285c3159105e6496841116c905ce0bc81730365315600a8c5490bb026442e4e53a036080c7664e03a772076a151c0a7054537de1018e9c9bdf3b9410190269bb315ac6ebd3d703b5373689b913b08c243da178c1b305e2130a67ac66d19b10dfe250849d06fd2f8e52f925a973b2f8c6f78cf508c22e7267acdef25ee442253aca7516392f8e67a8be32216110c8a34dc1a26244fc22790f89aff0a049ed4c699daa080c8114c3d9da2080c80f4c238226598a603d28900c504460888260975b4d6c8b08c62973b112c87f430d973a30f45d6830d18811226208848912052f2620889e48f431e842da44cd8ce2133258bc5ef195d2c3e6e68b099bb259847a94aff954a101c5504a71a162113c86649ab89c629e23b2caf1161629c49408b088a57253c270890e87070e0c64f447782122ada09dc6031ab100b671b8338804304ec0168477046e0084295831b24d914ae370852b0b26192c2f787650b2e0c1c62f8305041114ae299819925e50086016823708ee04ec1f284eb0c96317c2f78caf0eca0c1c24e848700420c6c8ec89ab13e90e0e6ee8c74804300b423b823702760f9429584eb0c96317c2f78caf07be4c842c9859d0ca61d942cb8307045e127424386e110522c34749864513ea40740108383135525b64b6844f1dd20e2476c496d9b7e3bc21c1d6150e9625b41c48dd6804316742c98383004236ea3b2d0330636356419c813d011904ee23b864b18be17bc657802d093a164c2ce86530b2e08dc09d876515fe19c466c8a35107e024c0be92f895ff2b045118f8b001d1d9699095d7061504ee11784770c96317c2f78caf005a12742c9859d0ca6165c37085df04ce1d94414867119b204ec51a883f060a190c1ec8a231b0a594c587413b98be19c42f78477090e1b842ef83df07ca16ac2678645162e2bfc848813b15d12c5e8f08bc91afe2c5cadb4bc9a1222bf2587cc5b1fe52c069738f5295ff36146bf8c5b1bb912f623984bc95c30e2473b413b95c22bfc09d8b00935727044d589ad137637044dc44ad895a24aa06cc01f01b2381a31cc63918d1292693d8a109403496441f495597924bfc61146e997f2257c2038c068c67280416589ea89fb18e4701408d8db6317c6578ab6805b16740468df7045e08dc04686530b3a25542ef802d206618cc106800f1b3a369c63d8dad0aca0e5c40d84fd249e1e2c374947c8c6708dc01690330db6167404686530bde177c3198a23136636146bf8e3b2c2a475c3a585a5007e29247f946338bde317c046864b046e00b44aa865320661b6c2ce83e507be133c9458b0d10a2297c41f918b162e12d2016c2370bde317c046864b195e25542ef8307161e1d9471a82370bbe099c3b2800f066247644de83052b4600b426783e524d900b62ef92690c6600b23b2c00f1b3a31ec1cb87649b7f0e247704b0f8bde02341838267046e25542ef83051b7e49b4587964f1c76475c68f803f1bb937dea9d84a29bbb16947f94dbf8b2e317c2c986db0c961454338855f22fd36e673f84671dfd333e6fb8f16998736fc7d58db91f7532d601f8e70987716947384b17a3ae4764b0a874b162e34d261bccc317752c5e329826714912bee58b8afa8f431e841a34befa4d226ba573c1a9199d18ce3198ae6972f06dc4834b3b837e06ec477496da41647da4aac48708ed18ae117951288ef16742cb85930b6e45f4009895508ed17266ac903288ef16dc046859d0b2e45f40258031002e11dc3708c5f0bbe08dc2f7919d0a5a06d40cc819d099e0ce481982671c3216842ab95530c0a18ac3308e351fe6593c97a89ae8b6f16dc23b85930b3a023411782372a26205c700863d2afe2dfc14393768b6f11dc2ce808d0dc208dc8ce81990672407470085b724d911de2c985970b3a11dc8be80130b92255611791e28b9311dc04686e1233a06740cd852d0bde16742c98597047218848be93cf22a6005c1ee84eb0b6e090c3a48cb51d1a25b42e48e0326ed17262c9859718be177c361965304ce3fca23bc593011a1b8462f822f0bde46740cc847723c6205c00f863d12c2015c9bb8caf0c160a1c13144778b3a172423b8a228b930234370919d03320ce4296819d033617bc11b822f0b3a08e462f84eb1bba394c65a8e930b6e0fec2e489650c0a21442d583de8b9330ec5f78afd172e2cec4aa8bb70b9242022dbc6e10a5a13ac65a919d033a17bc2c985970b3a317c61b85b71c321b0c9bb4cb58dc246740ce819b033217bc2cb859d18be18ec46d8cb520ee2c343a496a8a1234b9c8eb508183be47c261dcc3b2d7941de6fe80e50f6e49fa7f9c5672812076a7dbcec904f639ca7b6c83f14693a4e52f843688ef0e1c72984769a6309dc1348eb69a0341f413890ba967f005caa947538ea64a0c75c408d8b3a08dc117808d0b2e164c1a88b3f08ee34046988e012a260e0c03592f29a6316740468a229a0303f49364b3f845e08dc2ce808d0b2e0d442c985ef0be2317c68095131d26) (q (ReplayFast.packedGroup 6 0x43a4870845b015d06169d280f101de061412689170f5f05f41f2424d862e0c6c18c9395001e40cc9a28dad1b3a365c6b9827107124b9a0c2d3a5028f23741f24029a74a03c407783e726b60fecaf194ef25aa1af436285810ba600a41c383b3010e02140a38853030a1ebc126891727321ee46c747af98be18b2126c7af049a0d1662f802e849b1af442986c500561c8cab1924704370a8410d87a3068a093401d80431e750d168059011068a40023d1cf9d1f663eb47d594bf24a62a32126c24d215e42cc83e834588d609bc5bd424d868a1e1c3c9946318de41fa10dcf43216a3ed480990bf007646f41a2418587664c9a0a3c23500c500a66038185008e00c49d280ef07f608e4ac4856f0ac21424b3b95ab0d8a1abc2de86bd26b64b54af180f10cbe051c14a953b1ab2093426187a305f2086c014485ba412277a2f2d26913c9086e17083e5099e10fc11c8dc91ad60b3441f885b14aa26745278a53023617943318e23043623226b5c9b7138226ec4c586cd0cc606e46b54dc981b630644ef47a3a5d2128a014d5e3046a10fca6a87a31432286c50b8029144135ae0a5841c8f471e8c5a8485b907e3e347dc8f0b24763eaa126cd59047a54ec21f829507ca133c1db80db04ce0c1c1268235060a3064504885a9a4f268c5338bd5141d335e5948aed17aa29e260cca01161e3e040ed82010e6e228c3a18d131f1e30648304a0994aa26745048bd59ad64b3a42dc43f0f462e8c5ea8a9519ae2f423d1ca011f02076c1008dc8828f061402380ef07f608e4ac4856f0a1259dcaa980ef07f608e4ac4856f030a011c00993a50a1259dc078811107ca56ac0f281471b26216c41f8a26828f0f94ad581e502220fec35786bd0cbe121c26787a3028e2d046939247846a40ca693c83f046a4c123d1c3e52b56079435e8485248d06169d280ef07f60f9411c95890ade1424b3b8e410d8a4d6ca7795ab01e2023c02f86bf03ca3b946938c070f4606140889247846a40cc50089df144e364e6c98fe6a3f3577c53051eb94c24a8c95541c19476070450951c9801e32ecb028d549a4f18ec6934d9ba1c642d4a8f8fb494eb11ac6cd435d946e288c4e4835d146526064c08a749deb118c4374ced806e33b2068c1a301a1399e77a85451ccd2c7615981f8859f0b3c58e8f5298db1ab46364fc3a3d64d425ebc0532db92a5e54b8bd68b131624b064f279e4e47247324f9f9bea2e9c34a4ecf9132193c6d14c1988ce3e7a5f4d19905250a8696282a09723159c95b9602963b30648fc468991321a243024b1b888a3b3a57ecfc317d12b2e67d8d971b5a0e2444b489f963a2c4457a8acb16362bf4b2186d3113d2d16869861d1e7d0b265a282cd05922e4291ac09b2dbd486604c827b0c393ab690c8ead04ee34c4134839721253ab6ae38ead04e20e2483f5219ab8a2b8a90ac83f241308047c047cf8f9e46d2064c0c9215a09bc7f84aa78ada482243ccaa7182621e460a520b95a649a456e51f78ae61f028f3d5972b11478626f88a69c1b08947064bd797ae2a625accb5924d22e12891c38d1f9142669d68e009d5b48d475c4eab9de209c47574c77801e002c022839918ed2fa67588eab1d5a09c41c595bc972b0c2c1308678953f2ecc54f8b9517d131de63b83c1194d310e652822918c6567a089c113097f029425f8c429dc315ac8e54eb59d6a09c47814ead9d5a09c47704b4fa13209c489147578eae4bfc5a74757965e2d5c5c28757150d42060fe8c848eaf171495241178eae4202068c1a9022e03425d7d2d5175d476e3ab9081143943ae4a4894b09a6253a726ce4d2b3538ce8758e60898346ec2608e32a34b1c4490f4e0ba686382a8d1c36f0975467e2698de517a1464e7b2827b1e25462e0de8900a10306fc47c4c91a1023242094c17102514606a6b89948243458c0904eb38a8a3bca4d5cf0104e23aca4c0c98113562ca2688c45d08863442151c2a3010545fe312888e976319945d85109a2122d5a876c1f92cb248bc8765177a6ba28ea712ce250769442e8858c1689971adc2654d4f8452353c642437189424dda03fc37118490026381800900fd3f061d08ede9a9b165c7e04353890e0d4a127c2d9049d25ee355897a88db073c236435f866e0d7a139c6031a9907a613981e88323159c0c84fc18db6460271fcfc12a7525ee35b921492d716fc2e08730922b25ec48a896a86e738fc1b9908e854706840d482a2a2d302649de92470425245620889149a4b00f46925165a8fa27928acd15b2175452e97390b0a28f2b9c15f46418aa61904abf4a71a50e29c486a5143abde42ea885c03f291144260df892a8deb081437a4f7192ce3f9a7b3cec91d72113c7604f179e2e3dc42298f66a1ff12840f1508b9de615147324b67a3fa4a141144941ab7e25020bcd08b02f22d9a864c6f32d9a320a860ce5504f639aa73bc3f92a2639da497c92f2d4254d249bc7550e9124be4978401126d260e7f4914d08a6450a4bcc98312f1340e0858d02a14318ecab1509782ee05c435f5091802e54da847c0d107f5422e8458937081a2e12845c40f081624d2840c31904b938fe01780d11c7d41de0cd919c86ff3ac4847838d212d027604e837e94ef29dc53a5027806e01e280fc0e32a513aae76a82711d553e2e0cd853294f73aac1e08ed4930f3bfc2278ef29303) (ReplayFast.packedGroup 6 0x542419d837b0a1259dc04780472aa640cc04285850a9a3db209fcbfd24d62f92042c029004e0eaca84833b06f6023c023803104725a242b785610a1259dc9d280f101de036c09f80851bb61b7caa9903302221b9c0e08bfd06961e443898d3506ae383c785827b1e8d070685d907d1f5606ae22f83c0827f0c5c00795532066021e6d6951f19f5021601383ab0b0a11d49d283df2cd20f94a84833b06f6023c0788ac105de21fa014c027045a48ca013c02701e200a4b4681c1187e016c0e0808504ce009c3e280f100525a3407782391d2a020c09f8e0b034206ac2b7821b184a021ca868b710ca23262043c64f0c7600a474a80270f8a021a0d5c029010a099c70581ab00b6009c078968d04723b2c57187c711c907060d58029274a036c02d90e1219e3d0c85a90bf0aca00fc1c481c0810b009c4ed805b004e1f1407880292d1a06ac9d280ef04ca08e406d82a322ae0212151d0cf23a2452a132ce1d07f5070660b87910e26383c82541ab8382009c01480f12d1a06ac61f82c52686376c36f926c8357009c132863d0355099611692d5058a00a40e08ecb0f8e03c4b4680270f8a4e9403882390cbe1b5436f926d015e03f415e826704a20c141428be904ca223c5b8835c84cb4cb41c388b2838308b40e0421b8c0210c461f40878052021c4478b0d05450706324802725aa0b1411a926d015e0a1c15e41ab846a49b20c2d575057a180c072412b961a1772014c2390766009c0148653274a2a9c11692d5046a192c32e85092a1a59dc670812b04ce0c1417b818524da0a54a9d83390aaa0af40188047047a036c92c8c1914122f0a0c2c23907664cb4013802902560c1413382350ca61974284950d2cee121c9d280ef03561f2c0c241ab81b6086c11c81c1155e06ac1fd85bd178a5784464852925cd086e8238f3f01322d120d5c23901b60f5c5b890d3218a32ac79f412b84720ecc99680270052194c9d28aa7045a4b5411a86590cba1424a869677090e036c057812b0f8e0f5c0d58b7112aa434c80790c5217a3cfc86a9653066a32ac67e857d0c264bb20d5d2a125160612095c027046a02bc078822d25aa00a411c83b30cb2192c329865d0a125434b3b8ce1274a1b148f395ab07b2288c09581a1035619440c241ab847228ec50989c9147a102c8f541859682280451a412bab5608d443f92b918fa2e52057d367136500a611c83b30cb2192c329865d2a1a59dc01393a501de00a49ad83fb2b564b542de86c529960c1c1ec84b1099e4cac27684f3094634f411a9033107e21e43ff402984720ecc32c864b0ca6197499685092cee121c01380f1046a08b496a967100522b0433786910a660c1c5b88263061217245718756805308b411a93a504720ecc01386530cba1424b3b831b06320834132926d060e2ce46ce932b1b262daa013c029004e0ecc3298659015e4e941ef8df507a102be01382390766192c996950d00524e940ab92fd03ea128c24281ab158208b48f34027a74a009c1ef4085a5ce0c3202dc32900c5009e23d80290436009c1e891b9015e061407880ef2d1a166c2ca805b004a0f34052888f10b24dac0d98c1b0a022aec34888690c1e0ab4765405b81e25a34014821b07a202140138087070e46e4057818502564e9407794eb07b62e9c01786b10c0a16842ab805b0e46381c93a85010cfa211414980db0f7216cc48b8b6f181a203223dc21b237202bc0c280f12d1a11ea013c559004e0f6a23dc0830862043c0f3863b26861404348830729423b2a1e8c23910a50c3646490b8843746e410d8837096210c210dd3a507be08d41e4821b030a00a411c822d2ce2181418680f1045a4b54031818501de46e425c81b309620f2c10d84ef09d602bc0958029274a366c422824d13ea245c0e78555010e227c69a967c861b08e401483c901e208b4b3891b909d602bcad18063030a12e435f84b10796086c277812b274a03bc99294b31be218149568081108a1dfc404824d1c0e00bc04389cd25be2902126c29318a1086e8dc93a5096e0f7a090d2e7216d02be11a81e30256061401493a501e203bc0318305015e08b496a40af915a059411c822d06120be41f284cf02ea3b3c05784c30b92366c26191d1024211ec42287a314ea29543c28fa106ae36843c392c90f263c7c60f8f408243474426182392a9a0af455d8df1264a086c4228d05061a29d2057caa707be0edc45681650472036c2a985570a1218dc4458387012a2b2c42d80af024209342d988c8849b0934885951f1e15048611c8121233237c499294370f021ddc5d58d0507a1216e819953b2afe2aec8cc94b3122e216a565c2391b3640cca9d957f2332245c5ba92f0922f08e458f8fe6830b04ac9d280f101de0c5c3598bf70016018c9b68917060a061248bc31700c64e94007831b206633ec6ce927715964b9c8bd93fc830b099c005800f03561b046778d17050e0f946e18d1124f229d2095d3a5030a245c18b80630256051c677412b808e0eccb3b812a94eb34d452ad0b520fa402485790b323a234b248bc0f101de145c0c2804702570c140954853aa1a4cb41ed47b9954e1ee498b88c910a62c04811905b040254a2464cf3b2402410a429c85320ae59f4a948f4e90a7214c7a68f4914ea3cd2429c61d170e02642fa90548f734c5c610424da2163d1a057d0b91e8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a464cd0b2a3e386a043c087001d22ce6518403081a2dda44fc1a9057e38a244ecca518c65a74621487fa50a0af243cd0d322024132432c86522b2439a432c86521b2113c85b4865a2b6112c859454d8baa153242dc6db0cbd214e22d8ca6906f08340ee866b25261ffe32e80208f971f2c5ad830914fd1f2e183830505fe2a723e2c03f29151ee625295ca8f47382c21d479d9762388a094c64b162d041e08381288e733b241388ea8828f0a140a347059bee3fd2380c03d1c1d1bfe1c395ee8d73042414294732689195e14282bc8ca308e49b846178bca2d42128c2510c811776003804f0426085c8f1457d8d6a1ab435c8b1c855f1ab41578c90877f080c81c43a58dbe0b6c6c5420b8bea52b205ad1b70e7e1c4439b9189007a168c04d83bf257602d4252945a828f04240e7865702ee45ba03ec295041500160a3807d000a3fda0a3c14720a2036c82283a51f2209d40138e9f040e15f41c383a320ba0154ad2457d80fa3fdc0a3905104720f5a1d2d045028e414403e8ff70472009c2b892930b0e3a7c6239065040e0e8c5ff8bbf2965051e03e8ff70472357c1a0856d1e5a418c1d28c170f221d040138e9f000a39dc2ee9045040e30ac25f8b071f22051c83343a5872e009c74f412d840e09d4b45407d804e3a7c101805303ba418c096807d074a195483343a581b63b8203ed06303ba15f4833856f208a00dc02980db040604b403e87010ece08e43298bff10ca26fc87789bd207a10143018989136904b61cd90650ca619742be9066800b1954833822d102e0a54155903d004e3a7c79685f701b604b41d287370e7e1d74388800504951776013842d186a071c4b4457da08a081c06d84bf0e7e1c0c7fb8053204d12fe2b5803704ee081c0ec412d84f604b21d2c56b006e076c3fd812d84e23e4481e83291afd008e096802321350dae0719106825b1bfc803812d1d6e014c1018037214a0e441b5807d0dfa1ce485696031e710dae0968eb70f464292011c6ff200e04b475b8203214a008c84983972bdd008e01183498ae20cee1d187c0825b15f40118047004e429437f90071b1a04b4a7c87870f260d24100866b06764224854909b24e25234a31836b183e018c931805d00be42741f38469214e0cbc25f81b28693008c013812d2bdd0cee01383ab260104b602390a5070e0e242ee40239f520cec0118eb7004e4e94849845d025a42a2011d0a50dfe401c10180530c2e008c37f900700a6080c7d490a5074a0d2484e43a58dfe401c10187b92149008e19d8fa9074a427401190930ae24f3c8c383ad002a005c8548459088e42ac7f790a680471bfc80380530406008c85243a58dfe401c0298203214a0e9430bd09300470e5c2b68022874b1bfc803805304063ea485293cf0c2e0e1c84d948d0e0a1e7219dcfa90ca20cec1d28eb686930d2479c43a5a13a3ce437f900700a6080c852834981c601e219dc6510692009c19d83a507bd19461a486511d6e009c3c2c3ab012119463c28fa9214a1bfc80382030ca2424c3dcc3dd1e7242b485580e31a291e1685286ff200e0cec75b820300a619448498f3901c642b42b391cb07361e12328c6ff200e42941cb8d7086770d2485286ff200e009c1aa83ab0676424c568812d215242b41ca8651045e2ce203cc04119fa1c2c37e807886931bfc803909b00b23ea402090a506923adc10183910f8a1cfc381807d0f47038c79c43499f521e8c856909b0ace177c02090a5274a424c1c483490f161d3486390408f47426c3d190930f72426c9d28eb7214a0e4437f900700b23ea443586fd0e721f163e2856721591f16a908fa88f731bfc8038203274a3ada3d1cfa9214a1bfc80383890f46080c75b80270ca242b23d1c0410ada0d243c887412a4119467d480410ada0d243c391830dfe401c649820121120ca479c865104751e169e890a88e1f0e5c60b46ff8e1e3adc37f8f388e1f42b4387822d00c2410410b8785211202240238f391f5209d490e47858e1e08ac031475780aa33b2387cf3925aa3adc37fd0ad0ace1c3c96895130dfe013c84d9089040e4294071839123951c3e85682172082592485246ff8dfe42b42b3870f065208ec82085df218e37b485247238e2246fa37fc22d25a2544c32e909b21520e4c37f870f8132410237fc04f01b600dc6e280b08d7f038c90f86ff2db919ae013812c8ca3085ca7b9040806b00d407194350e1e1c2c38f86fd2c46047a2eed301213515f69d290928ab33204b6341d5aa76544c0ea454d8cd616b2294c565221503a68ed80e885930b2456d44f396ae2d1c8848b55298a2d4a276c22f25a11316aa68ee886db1e4c1b644b9ac4a080c7c0448580a6080c676447b8ace3a421ebc571188d0f46606834a86f74c34427435d807a3504a7f430d913a4b8a0b7d3bd261a508a06fc18b01be05ba167c2cf1acd0bbe92c8b9c824f049c02642a38a96151ca5440efa39e4de49a44085810a03ba0e0cbad047504fe0a592988223077410681cd268d03c6259924a81df126c1b784c520ee0fea047cef108ce39ea042c36f0d5e1af424d95328053055c1ef91e50a29009e01383ab180e021401480270756542419d837b011e011c01882392d1215bc5a085092cee4e9407880ef046a554c819811105461b9c09f81c0854708e401383ab274a08d401496890ade) (ReplayFast.packedGroup 6 0xc2c133862d0706074c126873f279a1c84381853d1bba393c7158e4719c631cc690453d841a32dc6788d5501c6506218dc31d0bbe06741bd81a502fe1acc299833f22a6083435d86c506361b0418b854f238a328413383830406074c4c0873f19ba46946b4431d863a0c5c70b823b0bbe0dec106833f191a080c66696030e761d3401b85670496003c29e93cf001e0f748d88df28a7b3334b01873f0e2234ec6b0437b84961884007436b87ba4f3a19fd3a5001d09b6635827504f631ec32a8ca68497092c2ce940084970ec400741b983724602122c3dd16ed07ae2b2837b218d06462b6803f03ae1cfc3c792412bde1cec3a687110e6e460ca94824b109d021e11c80210b3a0242007c00f0ada01140438837067e2d148ec81d70e761d3439e88050e7e1e3c38887370eba460c437941702320914af79241032207ac63a884f1c1e092e0db8b7a83d7003c2b6804503ae1cfc3c792412bde1cec3a687110e6e1d743a19183041a0dac0f58d55239203845bd41918ada01140eb873f0e22354c0c8884f036e383a0f5c20d00a60c6c18b8269052e4d340f5853d0a7e171c3c4824b001a349495289ec848b505c007820d048a339c6338cb9197653d413885f704da1bd4005861f19a2331466e8bc3a75e05f42094b7ba18e53dc9dd884f2846138c364927d26ca4e0a0c8c56d008a075c39f878f24821c4439b91831aa606449dd9573109d2d1618e8317004e08ea19fc31b067d21be007820d19c6327c1b58e16906f003c2b68087041a08e441b800b10de338c70b8d6d01320dac1ca910b193e4b9c0b28267251d21be04388370016505c007820d063621bc2d28d611aa60e54af792e7040209c46aa854f1add21be00785df008a21bc3d088c9870e0d82437c087041a077418d8021067f0a2ca5041ed8b4a1e82043c00f041a077418d81ed168a021c2a78bc5281e177c01088c9067e35846788d55040209d49f5886f1dea07c41c384511ad2357c84881e71ac92326007820d1a42369c100827510de194c5bd433f8ada08342d290c70f123fcc738881104021c4467d811d109d021e19f8027281e177c04348538b4a119c7384087801e2d140f6820d1192214c5e185a50f421e241ca8201001619740434bc399e2547c6b748539c9e547c690433f90a64764007865d067d214e4298be4867f002c9ca8bc3067d2f9610681dd00425002429c00f0636528413f865d2bde002c0078c770732214a5e2c02723d92f0e1ca8399191925a66388968977f161c6134641839a17342e8864124412eee133827b04e23c2ca858f3297630a14a96406180c22eae0139270973f288c03b88fc972f14041f04b9590ae211244aca531482285c6828a508bbb177444a8465089a45125c3cc2f1b6a0d4c231914c96f7003c22e800a96f315943e24089804e0222570cae1072e448a570cae11cf50f5619983d48c3f158c23086830c3d08862e28220903f48ec9648d771c1d203604c856515860cc42d2816902ce00cc40687a110361f6c364878701ba460ca7b85c50bd6207c0ca80f700a21baa5bbd11d230e005400b8fee86d301541c9836896df0a1ca2f4009808233249d980090e7d2dae5af87fa80030004b184b5f8e7e010413d8bf096b70cdc9fa413f89b204fa178c6bb05e12d4e5cf8e3c96a315c47e040ed804e03b253ac6d914e90abe35e82ae91cf01944734b458682303208bc51b022d2ce60dd8b96964f009c909497b8d7625ea079c02701e50d86013809084130824283435f86c20d7a0fad2fd03e92c7e1338b6e8d8715bc36147e98fd2205a58ed575228d2c5e11f8c78897b12f472247a18aca1e82497c387125d261eb05898685e3182c1784b018b0a3e0a56dc49f177d05ee328817a9597198c26984a8955f57bc79d4aab80365aca53fc0e50792495a53ac66d2b9118665b28b5f16f2101c30c4a09809645b20dcc1b7037223e24dcc9b92c3a08e459349b98472102ca554979899e0f8455543af937226dc4dd89c113160ebc4d74955806e010473d42dd85ba08ea492ca2d11f6104451741c185ba0702074c1bf25ca03a248dcbbb08222ef23c2c9bd124a246a0afc91502be137426b89791862102462945dd912a260a102cfdf0f0a3a141028fc714121774af746bf894a5b7a102ca750f0a3a1410283a31fa201541d68fed1fbe34244aa8f1c840b1e147428fdf040a3fb41cd8aaf136108167ef857114fe081435f4a9d9a7e468438046bf8bae3f42102c65d1f761afc3c28e850ae229fc1028a9c8d7f1e147428f1d0722015435f8f9a955f1e14742857114fe080c54ecc471f1129fe7cd8ff10b4a29d43c28e850bbe352253ac7851d0a17762ee82071f75177653f8ff10f0a3a1478e8f9b0ace29d47ef80e3243e54a42ee870894ff3e6c7f882170f0a3a1478e96491fbd29d63c28a751d0917768c182e101321e1474280330b4a080c30e8f8904ce161c74680232a2617741208fd106661baa53ad2491fbd28261cb8e850f0b009c3c28a0907ce4e947e3856d008a3f7c7e8935b07124b541a391bd1f1128267ef93a51f8e54247e883890ada01141a387870f221e2c3c987130e9a3fc45048f8928c63fc47e3856d1fbe3c747cd8a55a18e10243804a09a74a3f1c022856d068e1e1c8c192d5042e3e6ca7b8f1c931309a4011495581c60e6c8e54917893a)) (q (ReplayFast.packedGroup 6 0x50ac8c4880b0f561d0438986a7030e064c34d85672c0633f498891b0820746849ef40ff81fe230c00788d511ae045408188cb02d6046c0b088c3119605ac08d85110a1e0d0c1a58ab309361a821a5c8c3119605ac287808515510d0e0b5850b1345046e00785730a221434287850b02360d3cb578ab511362afc55e83c306ea319208dc5110a1a142c5508aa5299a2a8a081c8d70076003c288834307ba22fc46083350136040c3d587130e820d2c9da88d3236e580c9ef96b7023601cc008434b87ba22fc08187ab0e82230446b85110a160d2c20b8ab5185204748db441787ba003c2b98c9b06de0fd46608c5f0c021d521a5c50d0a1e13ac5a1808514ad0d0e007857311ae14448b893d102c2005c00c88a9082e22e4300824527f6468c5194115860a04544548653001d045646b800f0a1a142c1a188cb082e22e41228c89259a13ec08a4343890e133c9b788d708b2142c52840ff9186003c07f88d5074647da07fc8b111aa003c948804b0a1a4a4c9d288a911a603fc3cc87970f2a1fac3d28103117e0f7446582910686059450486c511721aa422094288687003c286850b09ce13a4220867d191222e2080c5fb020210ba07fc5110a1e5baa007c8c3116e23041a188cb001e235c232816b0ff609ec694400f892222a434180ff11aa109c45c834b11620e84007449188ae32a43f5880f281a1d6a1a5c68301fe2354288850f252622a422b8ca90fca18849d28793070e5bac4694343916e230421388b9069622a424888d509ca235c0858343117e15dc8f986a908e209c445892e7070e30b21a1c5630a220d0c61344e5884e22e4286834108ce30ac2588a4e8697124446a845b007e158c1a587910e82121c2b488bf084e22e48db82711841124621388b9048a22fc288942b0f561d043898427117200f43fd91b727be30c446b4427892223543d388bf09ca232c61a88a9088a109c3e687410ff646dc4fb88d6986b0f749e847a78a2250ac3d387950686109a248c03f092130c6133816514110d0ea1587ab0e82158c1a14c2d871a0d84469456991862354454856908b6309a352c78d02d61a92615c8c3117e23542b48467184d03fe286850b01fe1184b324c27820646cca7d4c218aee1aa260fc49d0dba376a178c6b505e20afa053c42d014d306e02b9032982f0c0411d4b27804e2c9c11a830513a92c9e60b858711ce2c9a60cc0990136001260bc2c51b9529362468a4c97fb08e450f8239059627f25fbc2250d612fd6af78eb89397142431b885a930708b44e546d9804e186a2aecbf50ca613d436c8bfd0ae245f400a8c5f0d2a1574334858517ee3e7c1f045dd930617747f1820497fb0eb42964bf79f1630925f4cbe9040a2fc6137802297d309c46fc4be584b237825f1c14905cd2eee5dd8f4697bf05ac4c549838bba260c102844b1fc12f361559216978b5a3c56c400b801635d25ccc00b212d03c600580f0813b002c04e4029801600a22acc00b0ab104ae005812a8d13002c3444b7b80163832260c00b09812dde00590ec96e7002c5f14b7180163b920b9c00b02e512f600584bc88ef002c23b4b4580163a4a067c00b019d1b0e00586c2961b002c72244c38016130a577c00b1b75058e00581628413002c10443d980160f620bac00b02e92b06005937a9577002c6e94ab780162c32555c00b1b452a76005923c94bf002c916469180161a42059c00b01650e06005838094b3002c70f49f18016356a4f6c00b185925fe0058bde92cb002c5cc42438016090a2fcc00b0bf125460058b72926f002c56048e1801625fa448c00b157521be0058ab6909f002c52f483780162592415c00b112120a6005882a9047002c4144139801604e2303c00b0c0d205600588228d63002c358455f8016157a302c00b0c09145e00585168a2b002c28a41b3801606ca38dc2252ccd122e4e6848b14b11bd620895ea88072464577840315e51bc63788d7b186d1bc661b840d17991b16144916e862f118c18b46c1a4b2002cac28a5e8d7709dc10240d9801630e401280d88d67011c8b74687aa2658bc3e3462d80161964095436786ce2dc230fce6b04063caa046c00b0bde02322a7c8cd2af606e2163c9db058e27c229fcfe7277e326229ec165146a4e4c4ed45338dd6377a1c1c00b26b10dee4708936867f116c22e8204863b173c9ad8d5c8637159437888148633159469b431788c2081217ec38d2b4d09b62b885850746167a126c3e91539092e33286cd04960b14522424ba7121a1c41a81190ed648dc149420d8b9e2c0467941af86523cfa0d2c03d0ace05ba0cec0272bb901e608e89a8801f1f042a593b080170cfc8f6800a801315ac13d800880170cfc007831d06f606740058c67193e01e41ee8c8704da07c203cc00f04964f3a005c19d0496003c1b5800b001e15c412586c5035e1d2403c8edf198901e60d786c5063a1d240058ccb041a080c125839105f9002e03c8567041a080c029819d067e0dec8a9831d001e15c412586c5035e038cb01800b23961c6c1ee839122fa1d247bc8dd480f3338c106820300a606741bd831d001e038c00583dd1a4201e46ff400b863a092c00793d112a20e6c005419d801e092c9e7940f06320c741f085df033a0dec0d2817f0d6614cc19f915318be092c35d86c5035e0c5c18d91d915f60fec1e285851556) (q (ReplayFast.packedGroup 6 0x161c0cc81a9056207f415a82b9079a197c6368799009621b4182800a8f3301a4968822f079a14241c382b1042e08fc3a9d2e7208642e490e8f3a879b01a42c392d1045e0ac40fe82b5028a0a54030823f079a2a9c62d875324b61e5a3a9c58700d207f40a2806105620e1c3a986e7188d1d4e1c393ad0ea50f362c3806925a2089408282b1039a15c402580e5005e34642d683cd25291e5e0ed92e70e6e41f43de90b28aab54c45384475874e11d211fc58700d207f415a813d028a4b4413382b103520664112879517d24a2c4a881870096340411f84550aaa420a3cac587039a1b0a2aac6530aaa184c43245558cb22c3211fc2670b0e4fbcb63809311ce1d6c945823f18aa155402583e514691d6e0b8817703651cd65cf89b28927124cae147238b3e1c7e91788288e3730043f7448d94ba12345334707ada226a237bc23904d9047e01d86f7023e02a465946f78e3e1cf49c2417f80b20e4c68d886a824b04940bf46ed8a2a0bb4437467b850a542a309c277131114a680a90e52c1e3b1218dc2ed0cf50c4e189830f06222e22173d343111109e6100900320363dfc13c902e84833cfc82390d321620264294414d8dee431a01ccfb11e1605347398039274a3eaa0a6cfb90ace038c01980711f1a354404c96492a520b8430e821704063dec9688817003e01a402b8b6f029900e67dc8341048200e4739424191924b9c18d8f7b1f1a53e43c387930482009c62f85650bbe0d042d282e70ade5a247d686490c9e52341ea8faf0be62adc447809086374b9c0228c5f06821c6c2c392d5042e3e3418d82e71f5e15e632786a884833c2c1208e731f1a0aee04c856d158509067dc834104820aec9738d3507120e5441f8fad033e3ed215dc2e71f1909067dc803f04821e842d28f8c84830e543298fb4832355bc15d40399f5600e40c88f8d0af23ee20c8cfab072e3ec201ccfab007201c40c885df004217c42f78c5f1f72161c7d8810f072e16843d041918ade3eac2b6803906623c2c7c68fb9013206441018f7b188e0e1c91192e70fb61e1c03991830dd64eec07a82e104822dbc7ce4579a5ce0b9e102856b17d215e441f8cc305ce15dc7d74579840a3eac0228be9047a2a343c8878b0e261d349718683103e3c2a173c615107e1ee4686414d840a15ac11e8e73203e0264102856b1ce62b0c7d580e3007a33e41018f7b0dda3eb419980551f7216948df9249261e336c38487130c2619fc340814d10261cc417390c70b8215e43b681e68ddb18ac13646c58bee011469146bb803e098a354c649156e043a352c4911f6d15fe2bf89968927124c1cb8dbe800f038c2b394ff23961cfc00387228b1b46d41c2858d10fd1a6e897913b08a63f62286c5ef0be2317c16285930b2e1a6c6578305045e1a9428686a78bde317c65785f112ca34e404646a5858a08dc117957f20651a6e11c859d0122165c2f882c50d6a18f431b8649046e08bc81991bb004245f43108b3e8d1f137451a464589c628d230ccca5063917fe3a480d51b5d17ee43189368bb317bc52f45cda2ca275a2ddc45908ca438a2c7c43b2a76473a2bfc11d13b1017e21c9205168a007c09e962f0585017602e805f16e10ba63f887f70ed61c549bf82e88ad34a346db4541938627944f391eb13ad144655d88448163036c60c80b08a1f10c4300954c80f3262c03c89b68a1b07e43f486448a1718ac01044fb89f639841c78e5e89f70e6c1c98f5489d30fec0d48482878f43dc6568a628287317c0a1925d078e139e0a18481035216ea1bfceb1160a0dfa272c73d0a821bb224dc0372c0d124e87e90f107223b52226cef10d063bba225c44b089a0812248c2750d7511b6459861888c7004c2b8886084bf180c14382fb04c6043400f825f08c61af4b1686550581118e301828705f6097c347868b12c1114657f8910888718f44bf442f8ade20a42cf412da266434c7ee90fb025a3bba214c2b70b1e07f4213c01f11c1105e8b5852686eb317c2e64353842e08442ec400f801e20321a8c00f23990d2e0078734832b003c0ca4343801e1c1a144c00f1005079e0078800839f1a3c3458514832711b47d24187a1ce09c4842411b86a630bc5c383171fd1045615591ba821f15bc41b80e4820305ac29940ff8b0a1efc21a402b84ea03ec22693b2803700dc721400f9186003c01588d7023623040c380ff0d52073c8af8603051218f408a864f156e006a07fc1871186230408a88c1001e00ac46b811b01fe230c5c688b902021e543c692410886043a0c3c0ff1182159408d802b11ae230c01f800f244615fc3c388bf0f86064c3548101030d006e32788990bfe20a400d41939182230c07f803f24461e1c8c1802b11ae003ca3382e127761d6a0c3cb8d1171046e46088cb01fe003c08d8455021d046e07f88cb0056235c461800f0a1a142c920878d0fd6139c0b295008057230c07f803f0a1a142c460802b1196118c352881c8057003c07f802b08ba043e32988a88057003c2b7811b1172230c07f88c10aca1804288850d184e22fc0f393f3096200ac08791f518220f143db80e50ca61614241411b918603fc22884290f2a1e3492088c081ff003c46a857301fe0e1c461811b06a2003c8fb83dd11ae232c0b5800f0a1a143c28586531152116427384930faa1f9a08dc0ff1186230408ac8bf0a22) (ReplayFast.packedGroup 6 0x6dc09c8a3d04a628fc364822b13665ab44e4425386060c1c057825306120b1e4cc80930829094e32a8303060e02bc09c8a3d14261b4418482fb1332281412994cb099e14f428942538606284c05782df13b61b544b0866d1472125451a421b84a6395a09cc2370b3a08e45118a1311fa28d409c8a3b1c26371a09cca1310ea165c2c981390c96086c51c8671104504e69e782390e6a024443a81390bb207b418380ae8273164c2cb86e1146a4f3c11c8735144626cc47e8a13037a21d451f86cd058e0c9466a878103ba1c5c04388eb146604e4350921125650b1e36686e1058a1434057926d1332386431e92cf09c6172c9bb877b0a2a184440386610d09086e11c859d0e6a02444d988fd037a21d424e865d146e4f3c51a802103ba086c51f86cd0cc633542868999027e08fea9592ce8437192c4bf41e183ba318a082c05526f900669e7810506aa0e8c1d6859d0b2a0c1c0f08c4b0026006411f8a3b147e28d44d984dd2c2a4b44173822d26b630fc10d9136847f16542ce823f2bba08d4116830509fe4b442839177187e1c6c3b2423f92ce24741328e1d11ce238c61f8c8a8437133c51e8a3b1466531c47e41e1a79e04141838595075a0e8cb5786dd2d1a43fc62f81970332245c6a185711896141400b867104361af476593fb03c24ca210dc60512c2145431b955283c3154455b84cc820b04149e7857106aa0e8c1d6859d047e0b1c5ff80af03c2239443a87c7019a309410d8eca858f08fc9e7859d075a0e8c08282c703c6350c4cc80af082b14f401c42c7882a259a11fd3cf0b3a04144668235267104169e78105119a0e8c1d6859d0456350c4078e0b046a28f451d88fd139230fc43b4105820a4a449e7835507460eb440780af1366382c0f590bd2c2a28dc11f846b27f64332082c81d00964d5c8c2810500ae0b1c57189da903b3f9c4ed436786ce1f1c564480f9932276a406c56b0ace450222ec1eb08ba00e2401ced116363b52400cbbd081a2f72163c2c714251fbe2ed8e271bea53aa3f5cad323d62b123f3d26d0c7a0dc2319c63313590dfe57e837f04e256f235ac6b51c5e0afc14284768fcb1ddc96d47db9a8a07aa3eacd9f183a3f1422f910c8f5353dc3d4942a8f9b184c57147bd808a00f47a540ff874603fa3dcc04100711ede60693a522a51e9e013920c830f184c0c347a5a14227323ccc26f04be3aa20f6ce5b00423ae42ef862b1d7e3aec1c48e9b007e07b47634797ab96236a3afc1bd079d1b9e00b8242879f1b341e78d788ceb544cb2c83fa8c13220403b8dea8baf110469644bb98b22c72068c4bb07ee180430180d08b9b0f1425d405d80ba022212fc2870c06097c31745bb8ad609dc59584be8aff161423883a7275e0df400f92590a961824674893688eb161423a454d808a3472285c5df1fe513b63e7887d2a750f8e1f18a65081a24221f1c40f0816241a1e6c33920650aee04980390afe289a15cc09329aa00e212dc093007107ae12d8ec303d64e9485a41eb8572177c870825b1d863d0c01f904b1bba169461d81eb04ce04743d0816500720e1c8aa92548573433c12d8ec30dce5a2485f838921c21594a7c87870f221e2c3c987130e9a0ae411592d52026518c7a18a5520950ae612d8ec30dce5a24013823b042e433c85f838921c23d0c18c904a84b701c40f08f43216a433c15d904a83c3433c76182b904da42fc02a83331e86038c0f090e104b6099c1e6425b9d8600dc12d80071916192482580e32c92492466d821705c203d4a2f8bbe83c33b0c7a180e303c20ae476590e321c20f34133908304f600e482581092c92492410b82e104760cb443743cd8c3a026482542b99e86433c8708ec301c600cc2ef85672406412a12dcec304b63d0c867839101c642fc13690e1045e544c64585672a52412a12dc3871d8642d41c6825b0a1642fa0f0c1e1219d096e373838d0bae42fa0f0cec304b642d41cb81e11c91096e76186e704b608e406d8c4704da56246458bff1245096e7a1838703c2001c87041e1804e08b42168c8b12d2070c8708027046a3b0c7a190cf01b6412c2b3803301324924987861d05c2078211fc017004a007c088825b039a161c2b780e50c9e19241278ab725a215343174121914a291a088c01f2d8d02ce4808a53142e5114520400b80d213b411f812113be01a4b6382b101660ae460f8111027a02cc00582b10a120f5c50042b9822202cc00581a903320ae40a284a307ae14442a58c46857301a4b6341218166002c03482b105260ad4b6341118166002c03482b10b0e4b440fe82b9056a0dc411582930b0e01a40fe814501660ac4005823f0072277c4f28a430b9a133c2dd83ad198502ce059856f00d20ac40cc8587039a58b496881fd0ca6193c324810f0c0a1e542af86a9045e19d41eb968d028a0c144bc8ae728ba0d3c61f90de816715bc11f806905624b4410b822f188e0e1c3a9400b8b0e01a40fe82b925a2089411f82b103320734117800b0ade193c3028111188e19c4354838715ce012c3298b5305220f8c090852f16d9002e2c3806925a208bc0fe82b5028a0a5410b8061047e0ac4005847525262a9c62d80b324b61e5cae38d83198e4874821903b0ebe4122059c58700d207f415a82b9028a0a549688225047e0ac40d48199039a152c2848659070e02cc3cb400b80d2)))) (q (q (ReplayFast.packedGroup 6 0x7f46068225026209ac15b869104f643a47a3904f21ce05ac0b7413183aa085c09883870bfa07b20f9c1d502620c1c0f982fb003e097413583870bfa085c0f6c5710ea507562fe8039026216642a5838706060c1c17d857106124b54a8992d1102e075400f806509f2098c15f826b0d7a08ec3e384c31b522dd2098c5fd060e0bec2b8854b0b0e0c240988239045e4b4c96881ed003e098c8aa826b038113e600f9155140104c62b88131061b0f9409c4131860e0c3436a868d09f208b409844f9a2c2162c4b04131899e13e4183830d06060bec2a482f126b6254c0988bb289f30c1c18685fd060615c42a5830914ea0d8460f822d09f21fbc21b928b0d4a20fc46047ef861215c418383030bfa0c3411684f90d1a307c53a86d50016161c4738225153a2d141788b71107e2d8227ccc1f14ea5acc66c82b9012620fc27c45fd8a9615240e6888f05e20c0c1838b7e857f152c2a481cd057e002c4478b7e861b152c968881719be007c17d826285e30e1c22183d7070e0d841c386d506120c3465291612a2617f4036858b10fa18ec54e866f06061a4445f822d060e05140e581b305e2308c32e88d0861b1fbc00f838708863804183864b0cba142417d886304c62efc116935b042e110c700865d0cfa24bca98911520be5374103830c8fdf0e1c2218e01060e192c32e850925a2085c9ad82fb10c608b449787ef2a6253741f2820715ad218e2498ead04ee09eca3580388887218c117881718be110a47ed2d1115200740ab48d78a1a002a431cc5f0bde235c47e89230b2e164c431868f10a234cc01085ad07ba0062491cc5f10c6181248ed1c303b523f62f788eb98be297a471c00b057d235e2a985570a9627c2432c46715c113e6b59866109f20c1c17d867d2316294c44692ad0ef21dac46080910126235c74082051d0608ec10b8e5510ca39ba46bc8d71e063c047538e6b02d6069246bc53104f62a0c5f18b4891ab13d409c48d3901e3122467c4a303d513c6278869e9043024c63f80388d3f0dbc1e18c648d2f1a5c34f85ea814f031c05347ef90424b42175cc8305d5129e40792db094e3b9a246c48d146113465438a8309a22a1229fcd951ec90f6e19f8cac870328445ea8a0283cb046c4c141318a121b5462f868d105203942b884f5099e1b546fa830907be0f6c76585db044a1fbc2438953002a007401291af0702079409896151b9e14fc90543db9c422eb41ed8015003a009484048cb8126355c01c48c9982a304c8a887810f663024b1b93ff07da4bfc5cd835b090e4d0c55848c38bc219fc144444d889a3bb2460ca27136e01dc48048bf893a1a8245cc64f021d19d640b86db04a20dd44b041f783ee019433a48b79c7e469a45ac6df046122ce1ef8138916312cc41144718c1a11c23e9c1a3033627b2307c6370c1d11c623887d3275d22a6a89831c914b317c3268cae913713ac2964089808e02245cc915486a30524332835091330d8444c805b21d1226644c8491070e0ec488683b30faa4c5a44cc38700c240e410093a52bde4432440cc472c2921fe57c965b181d21de3ad915490eb04249ab486b8cca388a1bdc37b18492196a7b917528192186155921717ed20861128690903f3f6c7ee940d1f2509ae5f4827704d52076250852e901f4b3ca9592c081db08e44df84cf0816101440789b1046a067440e848701da26d240ec37914e62c449408af2901f52cc11a8bee900727044dd83cf135d1f9e185964f1a3e0b846a847658446544a3b0c98710051cd60128d028483259c120471b8c26420a383cdd1012519de33b85ac88531ab421440f18d5603c203fc54700fd1a3e2ce83608937011424d46458d36325a2eccc5f14fd0f461a083d08b97012473345c98c263402078c6b701e1154616285c881bf06dc06f453d870e426203fc55300fd141619f8cce899b2e64209426b840a008c1358be889874354a8f90b0892b06640d484c28847184c70242e7a66e58f2129c55d2bad0786180938683831c1c4ec4139838228ec12982e726ba07845098a3f133249a409c8a3d25c223f495488cf090e102c51180ed187d0b9e17381e11426070451d8139147a4b7495488fd119e10560e187a685cf094c51f81c10d1e28ea0f0c23504a628fc0e08a3b027223f451e822b13924d3c51a41c183c2288c4668253147e0b9c4cc8a13259e1dec403842303820b140f08a23027228f436487e7015e184420a86848847094c51f82e70c8a26620e0c1c1146909f605589568383094c51f82e71332138c13e842314260784511957b11fa128409c8a3d0d920bdc50286650a26388c22f81eb288a0b640e08a3284fb094c51f82e71332108c50992cf0f021cac3be876103c2288cabd96c513b60c2c51a853d26a2185413e8a39047a19e2211c1e1119a288a20ac66505ee28121afc42306bd0b9e0f090ff1445078609c8a3d03c226cc11689c90b8a0b9c5098387082a28cc1b0965a882b100496f92a5104226643c18b27286d0d5632e8bfe83c30b9c5098387027228f41298a3f0d9223f420781bd03c226cc39a823b015e49b44768c33059a1b7431e8a330bb61454330969b0f021dfc38b880901ce179c09c8a3d060a0bdc4cc8a05243a22aa0f0c2e711fa04e451e8a13116a28cc0de838704a628fc36489b30e6a08ec0f08cd485cf08d418088fd1332) (ReplayFast.packedGroup 6 0x164c28c810f050e1fa435340878c9201342ce836118be15bc32785ef0b26146432a822f021e021c17782870fd1034e8fb946705dd034694b848a809b1954026815d060208d406988170c92193c329856f06060bfc450862f0706024c446859f0c022334abb80d103d6232c01c82a12966111c1d88e3b2c2a038c76040d18ade18bc30088a10b3e024c62f86550ca604e48ff83a307620d3c06883dd0786269c0aa8207027626fc4de841111e10576026864f0ade08ec0ae8309060a070c3d3838282bb065c069865502ba0e8c0c283070d2640cc1f282c6830b013411d8027032e0574aee83a32af6034c32486550ca618440c281eb039e0de48ff8c3e839f01340cb83a30c92193c5558c5f0272223c0cecab707bd0616ad190331c6a27d468782f711b21374319866503e61a148d484811076370c3fc83e511ca14920aec04d0476065cabd95a301a61924329861102ba0c1c17b81850c6638d433281f3033a120a0c2c15d0522189402682670476065cabd8387004e036c06988170c92193c32a86530ade07ac008803918be223c9aa8ab7112a1164294819d09fe21e415f94b32c1e347c71d900d049a402a0aec1850b7a013411d81972af6568c06986490c9e19542b7903302ba1a4c31188210572379c62f888f26aa2adc1f088e482bb061435b804d0476193c2b7830b04be0e0c0ae82f2830b1814026823b032e1f1c32481cf2af61654069864f0ade061462f86a90ce22e5a0f9ce3513ea343c46c84dd0d0a489c41e83b91be1061611d8027102e19544729615030907b63f38e3a832f013411d856f1752167c2c287c70ca62ffc32481cf004e034c32a88a1060a0ffc4408185ab4626fc49689812716343c6f38af682ff07ac0b1c393073642f20aec1970f4d034e32a8649009a034c2ca856f04be55fa0aacefb1d0104ee8689137040e52ca069c6550ade311c6ac82870caa15bc623859f1ab2193c21782730cde2282026c6490caa15bc026813b01a6311c71b82c082770d4c112813a81af035c3a440d3809a04e42ca80d30c9219542b78155069e097c58e41558b2a0f7c069c2170422192432786550ade1aa455b82250309013610b82110ade0c64116804d0ce618141138353044a17542ed80d30c02490c0aa815d012608ac81982f1274a459c09c404d863208b4324864f0ade01341b293a52d1204e493a935b0456055c1ef8605156e089c445916703e501362b78649042e084418c859503da08b4327822b009a239c1128605106e1aa433887490f2a099cb63801f0b2a194c444843f009e004c1c3856f273e0c148a982f10372058c4fa81cb02fe09041038d4703a5090677e964d1cc905fe0bf94dd0482111c7318ef7243a3a8a120ce551cf207c4741417f8ca6184435084cf040e200a069c217042238b48bf404d86321954329822b0ade192410b82110b2a07b4116838718c6097c02682291c5a0d4c8bf8601061615440b282f1251620549b7935707ca0902026c56f04be194c63183190c92085c1088595045a193c0cd80d3044e181435486c30ce20a44182804d0a1e0e8c459404d842e08442ca856f0c0a19c432786a90c9207b432983852d320bc46a7804d069e5a344bc89670a0605fc1038eec8633193c32a86530ade18441b08ba9188e167c2178509045a1984115868b0452318c0cd81a91bfa18bc18281b92d1a254cb0a8ceb1302270491389bc85e31954329803903d6004405984471e82433486d964920910bbe32a8021045e2efa15fd0c51e7e02d486941f38c9216742ca8c5f0ade08ec0f682290ade1adc1a986030c4a31420f6c62306a6157a0bfcaad12ce444c8988fdb20563bb40bf9136834f03042e187ad259503a6060840701d104069648e9a802304e4008810123ee00e40f28ec51d7e194c0f5851d08b21a845284101802207b41f24011870e3b1c008858507463ae41ef8e5b0a861e2c3a6856517ea3a6c0408319218e085c2ef85890af100460f98eb9075a07ac75f80111d8a3aec1c3856f04be3aa40808039052221b476084410bae069c74441018ade097c75480111d8a3aec19980f9057e3a2402c81191cb61ee40808e9a857f07cc75c83ad00223b140f584591d7e069e0058057102e085c117935b13065abc48a401183e63ae41a78ebb06663b1c1c38ebf0ade0f7475e8e5b01360fa40d3942b1d121eac0e685870016097c75482bf007200ec07c8011009e12ec0fe42bf8ade097c5a9817d0522193c02b86b722aa29620f9c3410ca60ed20f6ceb91d7e07b42b792e704ce2ea432788370d1107b61ca865303d5079675f8e5b0ae207948fb8ec7279e00e41ee8ebd0f3207c20f2c5711d7e396c9e783dd1d8e3af43e086a503e107562a2917c82df3b1c4239016826304c40b792d1003e007400988172a260b14181830705f615c42a581cd0612455436a85970cba166c11d864726620754a65936d099e0bc43d284b483ab152c0988307060619740b792d10612455400f8571102e0bec32393310b2e08ec2cd86d500ca15f4a8982c50d2256740f282f107f60f944d888c9176d05be2a58549039a223c0b7410b85de2e74085811a82df04c40b7822d045e089432e86b105e219b409886d505661a441818571061214b41f28ac9153d05be183813106060b7a098c30726c617f42b885610b0e19f401c81d503e6)) (q (ReplayFast.packedGroup 6 0x22c81481eb1dd644ec84f84bf052e1cdc3a18d1306764442045d3a501160d240698ebf1d1e3abc76b8e61052e00f468982471a55034e01b856b03b21cfc38180d31b024092069c56b03b21cf43b3873f0e06034c6c090ef2129034e0b1856b17f5022e9d2857121aa3bc48178023006e43bc3b487030f820e1c172408981124a4c945804b009a022c117822b18c626fc76580d3045232140d48109079a1f344d78ad91a0a2b72045c04d25264e94945804b021e08e411a8147011626fc3e687eb15b9043e436928b0126013460b82f90bbe17c42f7850d08ee434c86690d521a21f3465840d3820e034c296936f08f21ae43558c5081131934087404f8036022402741ab85be577416140f58c9a0ca48d5897f0615022604480f50c9a0a2c087c04b162e528207ac0890562161c14588e7018b1d6c0494089a74a58542c388e70112013402580c5042e043c00580f50eb6099c8b787cc821f081c13b94dc818b4e94b0a92d1102e01a402b92d100d2161c473875b0319013e00d93a5009e085c062804d1fce03d60f794dd040e352a062c04f042e006c02680c503f240b443380f504063bc413d94dc81eb40bc13d921d1e45031632e8587044a15c410b8211045e311c136865b0d622b6c33980f5009a50b410885710b0e1ac4338865b12aa043c0628eaf1de206ac77540c5a85a043c406895503b61cfc390873723060314011909f214640fc42185a5001a084a062d42d021e20344aa81db0e7e1c8406280f90782210c5a2869a821f3e4c7ee921d1e2503d6155842727b100063fd873f0e4209ec22f8000816b428c76e903e809f006c9d2801b12aa03d4a89804f1cf63e4c7e4820700aa00e4131804d0ae24b4440b865d1fba3c4c7d18e11285a0814009801f236e026439b873b16b61d347eb881f230e0d6421c84eb016a3f4a027c04f0112098c0874089809a0222087c04f2a260134062c95522823bc483891171eca008ca16809906660154aa091b6809f2554308827b009e03143fd87370e7e1cec3ae87110e9a043c62b8295102d043e851903f1e6e3b7470785df04290316a8981dd01022efc149857125a2205c35e8c590026007c84783b7138603144ee404f8ad609ec308951312aa020413185710b0e4b4440b81ef11ce004c00f82b7050209440728c250ff616848ca873d0ece0bfc18283070a16205c14a92d1009e311c765823b06e234641c385ad01b6568c1db9631021e3afca6e91f905a50a0615b8571011a311c1b883ad074a1502131c32904fe4f6a07ac0f503f107fe32e961683f307e473d40f5809a03d413d8bec81eb585432e9617205a01344aa80f503fd085606d948e81eb203410181db1ff240bc79187370b4a026422f85312742460c2ad90030be603d20ffcea11de239842d28099236e117c29893a10e6e156c75785f3230603d607a827f292e08520fcc2031efd07be86b90d281133bc410390d480c70c7c16b401ba0a643ec00d8ecd03de018c7a593bb23061cdc8db82670111006e7a5803703de018c2b393bb23061cdc00d81d7236e406c103804d0b0e42c49758109055625ec5fb81f883df3ef4031804d21fa1fec39b918327763d2a0f4c2952aa6473a031cf4b00c6013487e406385c2159c0f48fbd03fe423408482bf05020abc13193450c160aac80d832900c63b34729805303de085c411948f0a12036c1c391ca857f07fc84681e91f7a00f42b390b104ee076c39d874d281a311487c41ff84e207a401e856703b61cec3a6940d03fe1cfc38882e3057e05b40db8700857f00f42b3827103b61cec3a6921d0bee16943948809057e16d42e29172857f159c6eb41ff807a159c70141e98b4a026413d921d057e0bc410b87fb0e761d34a0690f905c20bbc13d803d0ace4aec0b287fb0e7a1d9c3a0873f0e6e09ec170867d06160bcc0f4833510e243cc40784b1110507a613d875d01f2463c14a85f70dde1cbc0f4804f0aea07fc80d42f385c242345ea93cb04fe0a5416990b085df1fec39b875d06520cb4195830305fe42c417782f1a47243d2177c27b22c6423407c918f052a0a5c80d84c116ed0afe3fd803d27710af62058a6e85430e8c13684630c72216a143c8e3057909ce9e58c6104b909a613a82691f4d0636142818c848321149d28845070e0e8c34d8f17050e09048a782731dfd09063fd91c704810a1e73f8feb04e7081c003424188a644647798207296d064688183d329660b34521413d83d600e4223845f21b9035e2cd85951d96211406b8191239d035e3ed80d71bb646d436f903281af046c42287db0b36346476580d720661b7c32f8b4518be216425885ac81af046c42285951d9618f402b957f028204f48f980d71c49064608d8845233205145d081910aee19da10cc9df267626da0f9c6df0cbe18dc6ed80270fa622341958510839f32b41ed90fd08be3ef20cbc5b3067e320a0c2c49b03b5058669a8a7a82ab141c28083df23fe0f2442c802882770e04518410f934a29a453287b113a1034e296852f0d5a56e2043c2910111013632a856f0c22193c324804d0bbe08e42ce85ef0b26248c4118c5f06c21aa408785190ce208bc11b85a101a6021c09d8bbf02aa099c0b087b707c20c1426781b9100605767f9964e82ab0134043864f0bde20dc491821882771954026822f18be15bc32786490bde) (q (ReplayFast.packedGroup 6 0x9400a8c8482eb554c648412f82920652047c08f01e23f2c22f911a81e3111c2228204811f3f34890845322310226233844f1fad01b62488281107d017e34881750a01011602d8045206e01b42c388e7108a046c047865b01e20acc9a18089044a58b402f801f09620fdc36040f18cb6211440b96c7044a007c044863b1619023e2f885ef0c9a0222036c62b0cb6164447381fb00da33fc8b091fb2a26035c0e688450236145425980f10486005c012824f065e065c097808f039d04be11681c081af064c76a8e7508be3b42047c8450236215c434836f0ce60c2c0e181c526a50226422811b109e145425984c4808b011404481dd0406197402d808e813b0edc1ef408f9da258e46344089808a077441f87db19860164044812f23ae17bc2f8909101ad011610181dd011e01141c4809d007220fc3ed84670afe430a04ec387013a0d840c9409d80b612e42bf88650925011604e865d008a0cfc08d88450faa488c09c87910e820f7c2828577190646da04ec08f03ba00e441f87db00b20224233857f004217bc2f8809d2186424425e935f07d2432a047c203011e4b0a0c9c33f1b71023e02d808e81af2c3412184731161016690a80fd01ae016410383610326080474584671cd9064e103813384023a5a02cd21501fa035c01c80890122016206bc0d700720274233812e81fb54ec21d8d5881af485407e9215052609ac4ea80d7094227944f38279082208d447a40d78dbe3b2c06b8ddb161a005c0f940fd81fa163a097c7db0766475a07ec2f7178102763ed901907663b22044c039004e01668eb846713e500ee9e8855d09d6051a01bc03b025e00dc2678059045a08d40998089003602740c981b5073233acb2880fd203906d602682391d96027400d89bf099e142489d81eb03f209dc42f854d225e2cc41e34193826601640388235045a00dc097803b0112027400d8239137e133caee848703f24834a6481b503261f1c42f89370df20edc33084b7067207fc5638a6d1b7a2bda0ffc6d103fe17145358acf0c7e2b320ffc5691a1e379a0c9c239025e26fc11682350b7a53a40c941f9925a15a45818acf162a2bdc1c6823314c1027600d823900e20134aee842d038e596cb468b4112d202748f3893710ae0ce42aa901d13ea0e340fc4089807604bc099805900e208e4284804d2bba0d041eb806506723f9cb5580172aa626a201dc05900e208e409789bf0266013411682352bba036c32e8bff01120d0413683d70ae259d403295db010650543e38ceb0aea24b489d90291ebe00ec7ec4089847204cc02c8037099e04bc11a82c50cba2ffcb2889bf0a12013400d83992276022453183c707be113c598912e825f00dc267813300b201c41168235085a07fcb0a86f912d2071c1698207025d0b4e027834100e2081ca9841ff809e0d0401b84cf02660164038822d046a0b1432e8bff025e0e6470086f92c2d04be09781ff0b8a2cd441c8b3c825f08e4602812e83ff2844afb8de6806f00dc0278341061900de06d813300b201c411a804d047226fc0ff826d07ae15c4b3a87c7045a24b4a0a8575068201948c895db05a600dc7b28bdf040900de06d8059047204cc0ff83d704da576c01b856b03ae1cfc381902685a73d8489f902b00763f6a0ffc059047204cc284804d003601c42b695ef14c614e46e682d303fe15fc6e042d3803611242308317226a4ec4249405985a6013c11c8027137e398409980651cf608b411a801b01b60f5c026826d0ae25054b3a8e8f1de23b5c2ba87c700b224b401dc03b0ad61b5c68395292a4e4c1c9528af285a7009c026856d008a036c7788e611dde0b4c7508099261e185460542d39dde398406d861d01323a820ffc0db05fa444a0fcd10f089e445a099c027070e036c11682d303f20d0402781331fba39ec2b3884723963dfc02a95131f9104ce0fc8341009e009c169895501b607fc7778e612c061cfc388943302663b8c77683dd136507fe1c380db009a2034a0e41f9804e08b4169801b070e57bc0ff951303f2225c0268bec83ff006c013838725ce099caf783b5090e07fa169c2d704ce0b4c00d838725cd0b5e01382d300fa1ef400d822d046a5774216838704720b5c96883470f221c4c37f96150cba196c32683b5035604243768589016238ca16bc82b22a90b4e1a08064857f0d040269206856f01347b241ff804e013c1a0822d2bba07fca8983b5009a161c96888e710ee19747f341ff83fe5852155cd0107321ce214bc5530b0e512a148d53b0262311a140c65d1089091e0498039042b563c52842138a86206c72d41efabbe179a080cec71d72040472d4193959e47e457b415994ce57ac51041478ae21964391412f8472287a061c96302b2299a05bc4ff2965022658580b715e101f60268aa680d318f4026937680cb006c310801b009e0224032806925260ec47758037025e0a2c32a80c310da5b1c89d909f00fa44ba097c06925260ec4775803700965b1c968863d042e44e40c98567012a075c83587370b4a1cca087c285230901a6034804b0516121c0e69481025e043c40a8765090e1cd4a59410f82fa4dba034c04d090e012c7658d190b0e5aac1d18adb021e019603480650eb6104a087ca9d0dba52ca044c04f0112006a069c3dd0271022e2d29046811315c4949808904ce0a2c1488285274a) (ReplayFast.packedGroup 6 0x84a01dc03b004e071c116842d12d1018603080dd806e009c5fa8007155d00ee01d823501ba55ec5a0812301ee4ba42158dd1075d037631e8268818f009c06d8d8502dd01860138d8501b900ee01382392af614245ff81c71c720134aee80612d56188401d964f002e0b840638339046a554c1e640c7804e00dc71d81e52492347a030c239004e55ec996965b1b52031c0304269804e5774160412f862204ba099c04d203204cc764424f9d823ae476487390a9908ce0268c1e842309a46d0411584fe2f3408a4201877e3c0a0f7c3310e3a150a0f4d0e904e2421a0ebc419095506be1e184cb110d067e72d8f1f2c1e3d1209dc643027500a68ff802882a3159c793413b8c42055a096c2391c9600da091c239137e00dc013901d0802102c4da965b1a1d041601381eb1ca23ae207bc037004e08e443f40e58ca200da06ed0b9004e036c7639507202d034654b966c816b465ca1940ad804e1be46e5409583620f92048c13b132d0236325823907be055c316400f81321594007910a811706f40f740898916034452689cc80c34bf409c405181123272023c04d001a018401e880d009e53fc39f8711008e01440b593bd20e209ec2328122808f0034030804f009a2034a7f873b0e9a011c2ef913d218e41b2028c01b274a01944aa804f008e177c7ed8fdd02a20812023c04700a2133c11c85df001a0134030803d101a006c027806503ae3f7473d82050e6e1cfc39d91830e221d348d88fd307ba09149e88fd71fb20cdc22285f50b763e4c11b85a5013253dc9dd873108f61a040458af50b8e5a6c8f887790af60d2a045c9190a2602b2028c047099e003402680410272023470a8eef2282018440687fb0036013c39b873f07ba460c8c487c30e2244a467e833506ba026c07080dd02ce01441a1819520de1f8c3da8773243648fc9f08d3f0b4e022c0a7408d827200342ef80610036013c1ee87890b461694831408b87da474c229835f2755014602880f70dc901861a0859d00c1011e11c941f008e4e94973801a808f4e9400d804d240e1ef41a3878b0e9a177c0239141218e41c2023d3a50036013490387bd068e1e2c3a6808b0bbe09ec13880b5011a011ca4f408d8bbe3f748638f9281174e943de801b0bbe0234869808b0f4102369d2801b011a09dc973408da74a006c11792d5009a22ec8174061845e22cc3478061102e008432e83290b2e08e462f85930c9a208c33891ab12fe1ef402685ab1b120b7c133828b039e23040b040618b2e1b6c2c9868f009a481c62f863d00c20b1432e82db05b217bc4bf8823235619c432380f502ca078c046820d115216ac4288d89109e46b47c281a92639023600d8c5f001a0df4700808d1a5e0254885408d87be2faa030c63d0d1e008404892d1003e02343478021009a165c04882b52a261b6c2c987bd0036317c2ef82510cea0dd407286710b421f3c90286b5025a01843d040918042018e66f881680c3006c2498ae110a6417a006c2b700c21844006826704ee464c29f8f3f02120abc046400d801a018c596800d0ada0d043de81da80c702447308611001a0d0422d846708c210947af8f131ec2520c79f810517863d52030c19f1eca0184006856d06821ef40488e6103d206bc0828207097e3d5439f95130e063c8c029902701b6018c11d41af80c200dc0d741e9806e067c7b2827700c206be0d7823a8123067c7b2809104ee0802048c027012207a40cf8f65001a0e1c013931708c2125c7b041e9833e3d940068f132326119c1b08387262d067e01b819f00c200340f4941f2bdd07a632a92d51929067e329819f001a39847af839900c215b424295131e45067e0068e611ebe0e640f4856d0eae3d52030c04d001a067c7af82111eaa0e2c0308f13112e3d92030c19f1ebe00341088f550716085c1198061009a3d9422d915d17ce3cfc131853e80c3013403041e9840e195479f4061833e3d7c00682111eaa0e2c7b2845b00c239840f4827480c3067c1088f55042e0184119cf5f1e4608cc101824f192908ce006838b06c61e6c3a3846908d61e3c7ae92a7262a116c7b24211833e3d7c0068233042209d422d82b684eb3cfc0068f5f1cc2081c67b421184663cfc0cf8f5f042e084400685852a1204e41fc85db078a22e47b2845b26e908ce0cf86551ebe3d94119824f80b63982119c00d08b60e646b886c51e4647ec79b419f8cba093c0cf8e61001a15b479f86531eca09dc25f873d100a15fc119419f875253b47898c071e7e194c13a800d0ada0d043de8f6512ae067c7ae424f9eaa0034329865d1eca3cfc082866b1cc104161c6810480bb011c02e42339eca00341a08f5d084a524a0f4c00d0d8a080c79b82631e4500367b180651e2601347b2804f19921cfc390919303d23d7c22f93d501f23cdc006873d100a1cdc8c48b5f1eba3d2c29d86831ec209147ac86bf2b9507a63298f65009e3d2c2b581e91eba4a4c789919319921cf4402820a83d33d2c94983ad1eca013c7898cc90e6e5aac00b91930e7a2014119860d0ece197479f81e905a908ce1d696ab00264ebc7aa875d25263c4c2b58f370bee315c7b18841052a3d841228f590b460f54b638f228403016c79f41ffac4a038c58741fb87c624920fcccbd0dd107ce6e88b5c839b116c24c41b5922224fc4af880f12b1064e9ad81f6802b))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4432e8191000a01540b7819e80ab06440148027006e08e406d928b2cea0e8c2b8838703be01547cc8fcf1d06342412688471faa3e1c0958245016901562c08037004e08e406d80b1022a41ec7819125229e14dc02a824d225a01ec09586fb07ce1e4c1b441158052009c06d80b11e0644944238055207258c408a80c8816308e413d87fb1bb21cfc2f987110eaa479405841df804e036c7b78f1b1eea39a42b58000832300a4013948322a500161838029294200140c8819f804e0bec11680290cba191c31e95dd0472142405781e50a7a1aec1614191804e0bec1838029294208b432e863d0d2210b4aee8123047205be5d7816f076902d608a9318800b048c33e8027045a1b5418395dd0052528460186930c7a1a442b382392cea0e8c2b883872516001405a8029004e036c1028e551e1e211c02a8f052c620454aaa40b58052009c06d80b51cd63d5cacc80550c3e58c408a8bf0816b09ec6ec80ad0be64d52002c0db261e02d409c83dd000903b6091803701da26f20b7c58905860f7c8b18d7c8263195401440af847202bc517412386aa00a2057c123015e28c2063d481005102be09c80c700520b145a0842b1ba202bcaf995b10f021ddc4cb8a2b144e4a6c5144123818e4ba409c40c7806e08e41ff8a2d046a284401394c9018e265a06ec3b71595031e11a80272992568c06380dd07ce288c082867d00520b148a887810eee1cac11a80db1456401440794c310e6129a082c2390786221cb3a83de81bb037451882fb140503764ec8029058a45443c0872b191e289a063c027045a5324014826705160bdc183915305b202bc518899700520b148a8877b100e1de43b591ef0efa1d8c36780db2a9e138405b8b3315d22e2c2e281df23aa063c10e818b0d3a4c7c6a8925e816f00a416280db2bfa144c5ea866510d64bec424845f27461c3470740af846a2842056c037047202369ce89e680ff081c4ba4061806e08e4030964680770af453c4029805208e4136803a80c326e401b403b805208d40308387007600dc11c85711c82142403cd35507fd00a601395dd046a018401d807900fe0ce42c3802880ff0e1c03f8122805304e41ef83b7046a009c0308387007601e4aee8037047201342cf8029137e048cb20840b067210541e18af714f22c94098880f165100a609c8027047208d403083870b3e013401d8079045a5774593807f0c7a0ce4056813125a2380400e8659005101fe01b8d0f08162ff203cc13907ca08d40308037007601fc03c874b072e0e4437c90ae80f308e411a8061070e00dc013804d0a1201e475c8ec90712547c75d803927623114127407f806e08e44df807d881626f203cc03703d60e54082406181ba02bc05b80272bba10b4116806100f200ec01b8239058e53244724079807600dc8198cbf18360f341bc863d015a105473b86870f8e007435786b726d20f62030c027045a577405b80af01ba00ec03e80612066306c1e680ad0432131c0c8843b00f24b4404683b480f308641a68875289e0eb4120406180fa009c21695dd016e02bc06e803b006e08e406d8061069a01fc1858093048e454c01c8079010207b437c83ad0b0e07ac6f087a314b501fe013807d045a10b4aee816510564b44013803b0472036c03f80030e161c4c38886fd10261cfc0638d1f2c9e04cc2d285630b72094430a8894818f009c06d96031d8e2f5c80b407f804e036c72d8f452bf23c7a030c027045a10b4aee806110564b440638e3b155d018606e83e5099e009c05b803b00c21be41da8487057251f4123407d816e02bc03f80dc80c3009c05b80af01b601f462d81ed00c1039613d90ba80ff10540668027045a10b4aee803b23fe024c1a69153061601fc8198c1b180609641bd407f882a0c2c04980cd004e036c01c8079010207b403f837b17ca07da05bc23902de00ec01b88e501ba02dc116816f01ca099c0cf92d1175e023600e808c816f037402680e5045a05bc13383050076009caee83a3075a07ac05b8037047213fc12892d100c6104c21d8a5b027a2942128c02701b6347c71d92012c9d05be057816f01b9067e01380db018e067a0b7c13918be05ba0eecc5f06f5039605780dd0076009c2ca95dd045a0994128833911be015c0ee88e7047a484c07282691a4e00dc11c92ab0ef247bc2028da513a109a64cd8a4b17aa281a132c265007600dc11c8d0f18be05bc0728e4b059625745fe416f804e00ec06694c902de47fa132c03b006e32fc9368251909609442cd80ad26a90946116825082df0eb41d18264815f03740b78307061200ec0138269093e02bcaee91030432306c21d8027012600dc1d6804d07ca589410380ec84d31b5481982138c7a013432f416f861203740b7830705721b541348213009a376a134c3090076091c243947d099e0eb41f24213812600e411c8821006e00ec123840503d652cc040821313ba266c08e8a4084271b5406682130c4618a41bd42138cbe166c31b837a82df0c2418382c681bb08e401d8a2f006e009c0b794c92b15031e01380db00fa031c06e8d1f178e475a0e3c089119d05be0e3816f004e08b406d82bb04ce26c440b819f2c9e480468f41c782de009caee81c7060e0aea0f2cc47009a04c20e3c057047a024446f82ba82df009caee901d16fe015c46f823d060a0c1c04840f78aca) (ReplayFast.packedGroup 6 0x103c2058034862f106c01b4313865605dc0c742ab8c260aac38d42fd975a0ffa122c4111b66149a116c91b0195064e8b08192816b0ddc1228433068901be4df832725521e043bf87170f66202417e822d00de137405a42fd96321374588422da5524c6c89585e90066270404d84d302065b7a104c04d00b619ac9d2801b1fce0f6c69a41b59002029a05bc9a7045a12d42068c4117a6234c55c40b1a3fe04e2057c0b7016202b440780ae82e719742cb86590c9619ac94980210b0e05cc1ef8ab7039606d449b822f11f906d691085d10c820ad4ab593ef23c505ce0da8c450b2e192c33592930042161c320889f05ae082446b8172836b4a4c186404180820012000c00103690bce000845085e3000449e41fb800207ea0fcc00103f103a600080e885df317c26440f598be03d20e0c00103810b9662f88b485c70004a4742dd98be1732118cc5f04610b6e00083e2824b317c09240b3800202ca16bcc5f0bf50b4e000846c858f000460b42bd800238c215dc00111810ae6000840281b3000406c41b9800206e215bc0010de104a662f812882bf00040af42b380020b72157c00109e509e662f8d3284ef00048ed4275800243aa08bc001022d09a60008b3884cb317c1b94263800225020bcc00102f109660008f7082430004090425780021222128c0010f09093e0008b3a849b0004256424b800214aa124c00115f5082662f8208848f0004931424598be4972120cc5f1a9908ee62f91aa84730004498423598be19ca116c0011bd1087662f8cae8437317c12441f798be19c20f6cc5f10d1077e62f88588397317c42841c38002538a0d7c00112dd06ae0008970833f317c2af4191800208ea0c7c00103950636000890082df00044844155800221520a8c001127104c6000892a825b000449a412b800223d2091c0011275045600088f6820b000449440f38002247a076c00111fd036e0008942819b000448540cb800224fa063c00111f5030e000895a816f000448940b580022482058c00112f902be0008976815b00044a240a780022532041c00111e1020600088f280fb0004486407b8002241a03cc001120501be000892680c300044874055800223ba01dc00111f100de0008946806b00044a5402f8002253a014c0011265009e0008904804b2524000c123004a009c0008037047253241ff40258272000401394c9038603cc014802511162b041ef402582720d3c0148001004a009c90980cb085a53240e182c504720c2419482f9294218f44b481ab162e458c44a8139000200dc0128027299202b43288001004e464426788ad2bba532401482c5005e299c30a879c805f00a416280370472296ca3e4025860a0002002c91d25c50006002800113650016014802505b200140008054800b00bc01a8027000210b4aee80cd0bda001407681ae800b000411a89af02460004014800514ee08d401282f70626568c11c89bf058a0c8436887810ff2018401d8b2880c3048c00082352b4652cc291403b80520b141908783047226fc368803715ca3ca4591879d148a18d4461402f804a0bdc01380290516454c0918001046a568c11c89bf000a0b1401b80db015e2be401d8061081610040828af716523ca45768b2514ee1b44afe8a452d6e203a012c239000226fc11a8005024600dc1858025004e10b40148001046a086caee82df180619740918037047200bc339888f0d62174c2d483df160d000600080358cba00a2000c027046a00040148655006a099c13f828b05b208b440b806f00f23994b25861e80f3009c03d915301b6076c39f871100f2383c7534079804e036c7078ea508be39ba037c02700f6454c037807880f7009c2b3856b1e0501e630f8e550a623962037c02701b6076c39f87111c1e3a9c73785311d3100d603c8081046a00bc03d400180f2020403d8001005f009c014822d0caa0b7c37b95dd0ae2020c2ca865b000a10b4091803704720c2c339821b1bc21ac412b875504c606348f2806f014e00bc36c96370a0e1b042ee4001804e020403d857100520a2c3db82d904fe099c32a86f72bba020c03c85950246568c1c38005085a036c6f0822d102e01f4058800102a2036c101861d01323ff2000c387004e036c01a861f0ac6000201ac38700520b1401b8239006a05ac0618df1264a1b24190877d0ef21dec3b191ef0ed6201c05b89c513d6282c31a818e816300a4145826701b602c490082031e0902c61018f7680fb00a4013808100f615c416c842d00f208b440b859504fe378437b95dd0106048c81a80b100fa048cad180290caa001401b89d3139e271c4c689c50a3a092a058c239264901f60918029058a17145c98df080f7009c1168079076a1614040859b0052196c0028123047204e41ef83e50a020f2c0aa4079804e00dc05780791c0201ec1cd83970df230f203dc0c7015e01e403e8029004e195470086f900f501f601b80271cea0e5473f407b806e009c88f887b01b601ec1ca8ed52432397203dceff2a3e30f203cc2390a12020409180370dee15c403c4055824604b2012c07d015d00160918029060e52840028055004e577409896b30cda532c31e8c030daa0bec01b823910d21bdc0f287c706ce0b0c1f0886f004a2e9a02ac30d000b009c0148307294218f4aee8c030daa0bec116867d085a048c11c86930d1a)) (q (ReplayFast.packedGroup 6 0x90428a8607046e023c68c817305260c2a047c1390dc200742e785930bfe0f140e5884f11b6186411b860704361a3c02693210cba5bdc8ce83dd0332066c16191c105be4eb4133841322a60a0415d816080631b9cb55401d811e0074009803102721b8432596ab07be2adc97e408f806204e404786530cba05cc32582930f6e099c99082370372165c2c98361008e094c3708129104619840fb8d89045e168455b92d107c2133c07882b91382177c7f992f481e3177c0ae408f806208dc09c932104a604a4185403181e204e40238031002604ec1c882bb002e5bdc275836103ca4d8429e84390c420134047403181e20d84018804703ca10d4b558984827704e41b080311cca03c4b7b84eb0dc207942f7804d0a7a2d1419d96aa8093013402440f182725bdc275920f06c200c4023932104a6079421a8997018e28945088a311456401440780e307d23b6a018c03103de26c2018c1ef0272121cb7b84eb06c2483c023932104a61b840f285ef168a013409d85a1144e00c41ef8761059e0edc07180008063121c310804d241e00c4034901d027900c609c8621009a03c4b55803106c24c842ef80f504ce0b641178ff3102e080422f8fe48277121c0f78139009a0794990821b104604ec5138331090e07bc09c96ab00265bdc1ee93210dc217bc10d88230276165c0268231058a483c12984eb03ca2d1421a859306c2011c078808f01ea0b640fe8def07d22fe45f98bb5104e2a820f7c139008e0e3c1cd84872dee13ac1b086e103ca10d46fd84fb0bde0134b558b450a8a3b620f2c1390dc246740cc96f709d6245c46d93612d52004c00e96ab25f9073e0a48ba4838f117407e40bd817a03aa0d2c6db045e084c40b416b866a10f207ec0d301fa05ac026868f0cd607ac00d90bb02720f9402e80390fb603945b5823921660c140bcc3071b8505ae07e80d3009a1a3c09c8f3b06c20ecc85c920f2d3e064410b9043243a099c68080e50d6600e2080c27b007103f69d280d39d7e004672d8ec71d36034c7628011007205ac0d286270201004607e8eb91d8e159c74d85a501a63b14949801103d63b2428e862708ae503495d8b9110162044133827123061fb443682a1249a1eec7608ebb23a617d41ea93350edd034e07e8eb901a603f475c81790ae6097c75481c70072396c763826f03e1071e46e8179838e03f475c804b02f2099c8c2833282f3396c07e8eb902f23b1a0e3ce5b01fa3ae476386a502f307c4069c0d31d7903f607e8ec682630a1404940fd868203f4080c0111d9103f672d8e9b01323ae401f861102023d9c07e812d0042085c0c882f517820ccc9738ddd0c3a103c75f410182623a6c75c8e5b292a02642d28565248232d491d810118161e1c3c581b70292460c3a6816d29ee508c39280bf0b8a1b2499e91ef069649bc2fb82210af6103c0f74131aa3e3ae207eceb91cb603f42ef804d0016161c76488e72a3e00e474d812d042e064496882ff10ed04b6a7b921d0ea2460c3c7880b151a185497140fd9cb63ae474d803f0aca053461d8ddd02ca099c08e825a81a30c0417f80928157018454c840d08222a442ce8a9a8153013436a9516811b0c1c09c830901260344055804d0daa37d40468443015203e64ce8a51149e285c52984d525b902a61c3844303f602a2046c6d5009a37d41c380d101560234221864d0ae207ec07c80fd2cea1a4207ec04d0daa1a5413c86690b0a553207cd6ab002e0c24049804d011210e432240d186aa02ae32e808d8272110c1c38309009a02340fd840f09ea15740558820811b094c04640ab8126294c6278c4d03ca03f2046c08d090e0e1c25183090126013414880d1206600e2046c04d0daa197c31b863d088634646ed83870612024c0468138815301340e7408d9bea023421b81fb038e022434d82c8811b013436a950e811737d409c4029860e0234184804d0daa00a454380a90116133c34a866d170613645be40a9888605e2045c3070052121c181804d0daa022c5c18df52061022e183802915ba0bec5a5830316ae04b40468309150e121c10a866701524b5c045968f08862e12045cb57025a110c5ac88ed0da2022c45587a92bf902a609680770fbe1f8c38a87830fc24abc597822f170900a6243808d060e0c0c10a83092b460bec026867d055e00a4b5984cf24d209345a3852102921fcc8f480d102d900a6ad186610cda00a426a814b241649a44578131049a2d1c03b852129820ba43f887f30fee02a4055876b0fb247a438a8be3095e05b4075917901f2169c1de80bd265d0abe3e58dc700f900a60148dc716a90856184804d0daa2d345408b65099e135434a866d16c5023618383030119034610a95eb29a9023617d80d103da1a3449b859d0322176c04641ed809a1b540f6869481a30c24049849f090e013436a83591bea0abc26780d109a21a54af58cf516fa08545c194d317010abe30b85e5055d0d662439030862f0c5c012435591aa11e21a6c63b118a077a1a4c25302710126024908a81ff2d4407f431b8c160c6a106c59d04190d160de8a108687011c0c840118caa004216ec54905b90cfe35e8428867b2264781433b80923aca19ac1f70bb10c6e2d5831a866734c439c402b840e00aa198cb9502350b762ab82dc865f159c8db84e525750c861f782648633104420b833c806b) (q (ReplayFast.packedGroup 6 0x6ec0f7830100f907be04789e50d9e051c98541bb83762794047814709be36f20ddc9c303de08ac4eb89e50376023c0a384df26121ff43c192dd13ae4b3c0a841ef860627940dd808f028e137c98487fd0f064aac4eb40bd80e602f20ebc3b703ad056e1e192bd1bea13bca1d815b0d3e4fea0e4c66502920c440e4829d05360654abe41c98cca0c4414481c90eea0a649b941c9836e0d420a3c147179204aa0a3c12b01a2051c4eb41c186f206a434c40dd893e0de4050836f0352106406e83f6828f04e44ef8147038207240de8409069227a44c789dd13c64ab404286630f0227843bb813e8393103c87f81f28383103c4ec4147a99a13acb5796a081a32334446920f01a204a43298147105a0ca40e486e30466070442b843b086e2aec41481ef052613ac473805915ad07060a383610ca60ca441f962509220bfc0e04147a41e20b41a482f5027213ac0a3420d8352239c160420198c6007a07ec229003d021e08e91e080e317146b1404380860e1c04381fd1e8a00e403880fd254e1e443a0878723061fec98b904d067a099c108809904020b8417a81f1041d0806123945e80870e1c043807101fa4c5c0fe8039254e1e443a087fb0f161d343c687d70e2615b402183b303d601347a3904f25c6431c91d92c91c1e317424c41c7a9ee0bfc0f8405d827201741f2408780e203f41d981eb038e116c22a808700ba439a043c0710766021c0e341fd899a2eaa0fdd35b068507e61fc80308223044413041f1842e00c2023c047019a102452541ef8ca6197413540f9a6b600c2008c01101f10796008822c80df004403741cb80220bf20dac011145d0166008805883630044b3a41af802207ea0a3c011028d06ae0088a52834b00444df419d802206d20c9c01105b502ce00880b283230044163417380220af20b7c01104d9036600880d882bf00440af416b80220aca0b0c01107ad05760088262829b004412c4121802204820a1c011188d04f6008825082770044141412980221422093c0112659049600888e481ff0044a2940f580222362078c0110355038600883fe81ab00442cf40cf802205ba061c011166d02de0088bce814f0044053409580222a6a047c01113cd018e00889fc80af00445ec40498022287a023c01114d100f60088be0806300440c840238b7a1a42010c0e12679007e00882e2803b0f9c69f4013817e02ec3e440118b3a08dc2f7801d0042004400f80130b26165c00f86b103ee23ac04a8138803f1a3c2db4013809a0044018808f0b2600843df801f0d1e165c00e86b111d607dc0448031003a04e40ab83df07ca380462a831b05d5004600e8031003e008402382b70022004c2c985970d6207dc47582c5009a023c3df813905160c1401183e10bba0edc05b4023803a1402009c22f00464b4400996aa804700c400e8047056e007c010801111d607e436682c505a60c8c3c087770b26165c35881f7035e1984452804d0492023c3df868f0272177c07a816504ee01241f083b71582362402b8e230046080430f8567007a053483c90751d4e41847ff839b0bad015e00e81f900ae3ad434189aa80af00740d781f900ae182434184d31d0e030a02bcb4f25ae0e441784049803a133c1e796ab0112185415d80488023013400e804704921a3c2cb86db0bbe069411889cb0cbe04ccb2785a10c7a158c2da88110e22015c16982cd1776004490f8d1e80af007402382490d1e0694b27813319161b6c026865f1396165c2c98139060e07e4341830509fa0cd41db83dd035e203c70482f2804300c416b864b126e0874031801d0cba1a3c01080470492165c3e0859303ee192c32987b700ae1a9c6c482670b4203c2031c59700c608bca0192d080c7164c2cb893703ee192c10e865d05ae033c6c4822f00c5033e32586db033a04e2047c6db0272213c0e5808f019e192c0ce40cf811e1b6c42781cb0d1e04e406a80cf0041035636d884f039604e40d280cf8c9a0672047c6db109e165c2c981392d56005c0b54057852609ac169401f8b2e164c01886db26c210d400f863b0a2a07dc12196d3086a1a3c2c987bf01fe1ffa018c6db0b9e164c2cb80570d6207dc047803101aa015c047865d0c9a164c2e780cf09ce2c02067c1390b26165c2e786b103ee23ac32e823b009a0f7436d801d0c425aac2ee8013019e234415d8973134e172a06ac057011e1b6c09c85930b2e173c35881f711d6197411d864d058a0134023801d19e613a41fd82dd29de0c741db83dd0346066c0d480d50396362416182df024a213c14585dd016f022405b408f8272164c2cb85cf00ae1ac40fb88eb0476193400e83df07ca0f146c4808f07f60c740d482c303620b7a047c5cf0db604e41ef83c50396213c02b88eb0476164c2cb86b103ee36241f2865d0c9a1a3c00e847f0776318c047812902860b7c09391fe825300749d6806b00bd023e8d391ac80af04e434785970b26173c09d82d7126e04a40fb808f07be00841e2831d0326362423a8056811f1b6c2c985970b9e04ec49b81f70062023a09dc6db027201342cb8ddb04620f14106408f8db604e4b5580170b26165c2e7893703ee04a4325817305ae01343478047003a128c1f98475011e015c27683c51b11023e470829304d640cc0e08010803b04e43708253264200742e7804d0b2617fc1e2821b0396) (ReplayFast.packedGroup 6 0xe51080331436000c4ca8a17014203d404280032b4600cc72685230fe21f6496083b7004e00bc94d804923ba531c50c8a15138e33941ad836f142200ec40c402f814203d404280032b4600cc72685230fe21f640bd80ab006e1044017809d004900de042817b000602ac05080f52b4600cc72685230fe21f6401e809d00ad000e01980a1010a000c01f817b006e025e2088048806f0f9c07a80a7005e009413a8663015a025c08285c504ee148c3f891ef0fb2037401b83170b5e12a491488310316087a04bc0250cc60fe49ad96b1076e0d6c01b8317031212a40c181ba807f000c0b28033014203d404289af007e00bc01282750a3e1fc43ec8139012e0edcab6804e81370fe41a140978cc60e1c95f8181012d00fe51080330142467c0198a1b014203d400180a1135e198c0df838702ca025a001c0c7010a00d40b28033014226bc001813b04ea379429380770fea1fdc122879f0e2a202405d839f01862de42f34003818e021401a81650066028407a89af0a3e1fd43fb879f0fa21c54404800300ae2f6c01288bd013606fc03b8c33017a030ca74824510320e7c35185c1017600fc3e2930328721c2409b836c8007028408b8085006a031c0b28003010a00d400640c380ee039a001c0a101ea147c3fb87150fea1e7c4d78003014e00f403b866322f203ac05b80b9031602fc46380c3076e176c1fe835b0739000e05080f50a3e1fdc40487f10fb226bc2f394e90b86032c0aa802f0006026c384918912d650ac565841f0159032ea7485bf0b86147c3fb88090d2e1fd43cf8077048a0e7c0c580bb118e4c0c8d09406818f021401a81650066028407a89af01960d1451881ad1772198c04b409b8b62179a04bc04f001a0afc88580970136231a019c0a1010a00cc0678030806700c4050803301ea021407480c6806700c40a38033014203344ca8a210092285427094c6819b02140bd80a1014e018412580db0b86511a019c0cd0142021401980cf84ee029c09c92b502f6036c2e194e88067059401984a501ea012406381bf0b860fac2378103246903360508027019a00c2063c0c70271033607a813928ee031e95a8a1481530e9c07c40a1810a287201ac1e5006a0672042c0a1010a284401dc9af00ee00ea050c0a902724b1c05040a9810a0d8409c84f709d604a40548437009a00c40428361018e02841a089af019a197406980cf2c4a25b420993ac819f4cec69a40cd913a3802054c04d027213ac06380a10092021405480ad081e1e5c7558d34818f021450840a9893a0d0406b89870252499a050c085142226bc0278049081e009a042c0850091027696083b703f10216050809d010a04e4a668a170152286c33184d70dba12846e896af0a9e26540a5813f0fc61f643968835018e00c42ed83f9168a0f74422811902d9031e3089244815302740428a18813b285405089af0d9204e40138409009e069c1a0809c81430d24510408f86de07ea041c0f11fcd020630981e880f7124408090e880f30a4c135807c80ab0a2c32b402780f201ec1a480cd015200ec04780830102009c02a814b047e48a203cc07b031a020401384190836236c03c407b80f602a401d8083255201ec0c680a90076020c0408027011e01540678121035e4aac9348781090e095c3bb81c103ae0282054c0a901a201ea054c081004e063418180cd0cc6023c02a814b019e1b24127841d03dd020e0408027011e015426a84db00f60d240664081811e015406780a9019a1b2404080c700fa020c03d8269024206bc09c83c3031a213408a81c105ea095c940803a818f0bfc04080a9019a023c02a80cf0076020c03d8121035e13849348139078606340e082568107020409c80cf09d65334b5780ed0802031a040c0cf02560204047808300fa0bfc01d81b923f1020e047815b00f6033c09580810106034401d81b9059a23a20adc0a9019a023c02a815b03e20bd408a41f18e4e07be17f807c82b7023c02a8de3007502a6054813882a713bc9a0815a825704e409580cd015319b4054412b819e04ac03d8139299a03b42e18153011e015406892a50075054e0678153018e100409c92b501d9054e09c812b00f613acb57412b8a3604ac0908147a56a04e2095c08f00aa378c115803a811f0c2406683010256023c0c6412b9ba204e2047c0cf007601ec26e92a9255649a409081af0f0204e412b84f10eee0374013407d80fa023c06889d6811f01f41a489e9011e051c0a9807d09421b740f7812b037a263c967878102721cac3bb96af1136133c4ef89e305ce477c331875f1b0e14d42d8827c83df054c87f807c82a7083c03e8dd103e207bc0958153178a07cc10781ef0da204ac03e94cd13be263c4f184e3259e052c3af8d910f02114c3f2420f82a62b5a0f9c15300fa0d2456f41f182a62b520f7c1a502a704e409581bd063e01f41a486dd011e1b440f78147299a4ac44f489e30686263c0a9880e83df023c09589d9186627720ddd5e90fb901f603e89de82a3013468c407d82a2275c03e808f028e4aa44f2415183de06ec180822b14f901f60dd89e509ba01f4181820e80fb07cc4f284dd0376023c4eb81510dea01f20a8c9e5011e275c18486f502a107be0f8830303e227940f784dd0376083e1808a8883e7279424784dd099e06ec4f4830903da2a020f7c2170062)))) (q (q (ReplayFast.packedGroup 6 0x4600e80610c42014c03c80170682018c03e819305ee004435693cb0c8a02240b7847c80cf0a5416a87670e89018e0d780328023004400e80611d9634642b8823106d616b200bc01d00c23b2c68c862100f21b74b55860712c2005c0ba4011803a1a84310801d274a01840089153060e099c029857100c645f400b89cb2aa5018e00e8ecb274a058414a83392a7606a40a093ad07f603840318eeb089a1232031c03b03a61cf43b382d502fd004600e80611d96188403c805302c215c403e8011067254ec31e81a902824eb49bb83fb0105004676591cf01de17748be80171922097436e82f90022009a030c053003a18849d2806100fa018c0b790c880c7196c2b880d5105245f400b897a80c3196c1628021003a18842b88341060e03540b781b110520bdc182871f00c212dc25983f508624f3c27580e10112013c34d8b2080c300841628571003a0b640d880d502c20d04039801f039608a40d4804f1bfa33ac41240538ae2014c031865b00ce018406a816f036220a417b871f00d615c406a801d02c201cc0448dfd035203f2039c01d0d4101ae00e84b308624f3c275808880c301ac031864d0cb615c40d8806080d7018c32d80210ae2007c06a882924560b7a033c06300a600740b0862106920c1c17d807d00ce0804070942c80cf0d248b18067234e0222033c34904e60222031c01d0c4201e468c8ecb00c628c436a830705f638844b24063836a0084310801d14221b440138345064e1dfc404877b100e1df43b18079047a19f4020807d00c606bc51686970d96289a031c23300d228a44f78a49054d010603c823d0081014e9d28161003a0084029800302de0b140da801f004e51149ad8a2480c352ec3764053991626c2020c30505ee0242015c49103d5008600e8571009a018200ec6210cba194c031826700f205849d2915305ee2f0400e8133040a00840208f311e8e3cac7358f6b0ace00ac029833701f63dcc65993d107ba027c7ad404182c2194c03182670c42197403c82f71782007410293a50266454c2b881d30e7e1c440208ef920ea487c89a404183a61cfc38887030e6e07540208fff243e40ba020c0fb066e014c375904f023e5062010c33d1eea41ec8a4885d207100760318267274a18848a981610cba194c03c82f7178215ac0ed873d100a1cfc38182ff047a15c48be93cf00ce0074010820b008241247fd8ea32832038c83440418ad6076c39f87110e6e460c0208ddd243a4eec9de87010cfe1a0418a85c517aa4dcc0b38169017e1dcc3b8876d032a1d6440481e7026a20bc9c1863105820a945c74021a2a600e403f806b1cfa00847ca406b8ad6076c39f87110a8a00840358f970d06112c197406b87ba3e4c9f18f90804315ac0ed873b0e9a1cfc38887372306001445193bb277a5034010401d80ce4f3c0318267274a18848a981610cba194c03c82f7178215ac0ed8737231201ac7828f071e2a00142d285f50d060f5478c8f0f07ba2d4400e8f1080d715ac0ed873d100a1cfc381820b1e4a3d047318f2f00a650646ee93f1081e0032033c06304ce4e94310915302c21974329807905ee2f042b581db0e7a20140338f1b04163da2033c65d274a18840b0964f0ad6019c7418f99203e3f72033c65d274a194c31081612c9e018c133915300f20bdc5e0856b03b61cf4402820b1dee41cc80f913280c715c406a865d0c42194c03c85530b02018c176893680c7160c24a829680c30ca409382e4802b00540184057804e27fc4fd806325c22642025d28b061a015c9e883a10f82151c945804b01264d5c1f081c50776145a025d28b00ae0e843e0854727a2012c1f083bb0626254202bc05725160eb4186405781264a4c32e804d25160d8403e812900ae50f475640578c9604a41848aa702ca01f4518805705f251ac2e48187050e108c8858b1f01321a0c827405786022dfa024d57906a500feae39142807b12849d6841300d6019c3ad403b80ee009a01bd5eb000500d619e827b1d0500ce0328fe6805f07fc01340258356070c2088003090e146c369808906c20aec01284cf027200bc069929d017200cc18282de80670c248d3814505b201f417c875b22c60f9464486f2805f0c1410c4025a5ba000e02480251442000c050802f24a22842017c0a1142e13740508027082202140018df1011e531c50a4025804e0c2405080250092265420886cf0272013436a8df5060e0bec5e8807d039e021a012c3090142021404b8307094a568c8cd8025152a06ac0a586cf29aa229a012c30700fa012491287f323d24d444ca40038142021400183092b4600bc01a817b02ba02ac0a98097014e009405686cf060e49cc7e1807c805f021400183092b46028401780a700c2552418382fb0fe601f409191e9191e02b2017c08500060c24ad180a1005e26bc019803b09aa14843f991e9060e01f49a882fb0fe21f6401b81ab298e2f2a01dc4a5012a224c293824506320bec3f8807500e62a3c8cd8a950ed61f640a792d9084214ca019c0a100060c2401780330316129404295a305f600ec04a8a8f0d9e026c333919b076e231a01dc00301420c240178033010a568c26a85210fe21fcc3ec91e90142135404283092b460c1c17d807d26a200de04d8885174500ce06080b715261b3c183828f00fa04745e5402f8006013436a808b1435) (q (ReplayFast.packedGroup 6 0x85c00b401b800a0ca4004827f00fa0b1432e80310022085c022803b002f005401a90c124821e1c8c194f71cde09ec7534009800a0044194827f00fa0024101803110c2408c13d8f7c8013005473a827b1da900160048005070e4b9c00a86a5092201ec01c827b1e8e36ac00b4009801201f40088aa7220a1cdc8c18006801312440808cd2800b005400286a5092200e403d827b01ca3d1c6d5800900560e6400bc00f209d00266d580390012413c01d800e80130054531803f08e220fa002c07d000a2a9c00882ff220a00c439b873f042e460c3c78009002e081c01d87db254d005e00a80d71a69002600a801300760022009ce5d1da653dc74e400985fe0c1c0204005800a01f455391050e6e1cfc8c1878f000e04e41f28a8d154e00540104007800e081c79d90b9038e410a003c0151cba3b4c0e38e9c800b005c9f58015002e001473a8f0d1f8a001c00d4005802e06d400a849b154e076439f8703047a006c0028013000e3d4ca5b8f49001211c458440139ea2407c82c4005954e076439e87670e7e1c4439b9183002a034c72e8ed31d3a178c2f0800511464eec9de8013036e2f540e482d0802f04e41f2801509362a9c0ec873f0f1e005c546802187be15dc02896250e1e2c3a00bc01b07be0edc09e84eb09ee572c00a802f0692223400b401984f62fc200bc1ab081e02ba00ac00d00ba016c00c83608023005401089b10006005c4de8027034a02344e092e11316004437a4021800606940138017137a104495484cf03da005c4de81a5004e104400192a916d2270200bc015034a0d244e086c9004e000c0de81392d3637444c580211376005c4db4021834a009c27594cd151626d200ec003059a064c03e80371a1e55648da8a0f047a2f5418289a2802b0c0c0d2802701a226f420882f505fe0782008c48f0049002e006859b0b2a01340088019002a0c240c8817702fa2074180830505f2000c03e804b02a23b2c00e86ad00424fbc0058c6304523894092820d04e61f32005c17102ee064402682230ab21d6c0a2800a8043003400c87af0029002e363800b0e360b34a59401d80963b2c03e800d0cbe376c23b86370e36061c0858c3f069a463200ac019002a012c17f80150942006402582670052190c3258413050a0c4c24f804d0b36003401880a9042e007435b82250baa0d4c11380550c1e17e44488dc303ea044c252812522ee449a00ec00d126e055c09c40158022013476581510032166c006801500620bfc36f82e51bb600848aa8e24802b003400883b5003a013476580190b2a0e1c11580331bb618ecb5883770daa00542ab80430b1a08340a28bb1031e06ca021c22b02a2222433d8229034606a462888d104ce370c1f2812524da452a00ac04d0066376c36a96b10456007476585950b36003445b8889045200540d488d11b8607d48bb812524da4342019c011001a0ed400e804d1d9605442ca8b67175a388405840219e7a04e200ec01102a201342cd800d01a21b740348233006208c41da8bad1b31006609c804d0032004401082ff0062186c18283071d9601e42ca859b001a0ed41f283df003a08cc31d8377016a063c05180a5002a1b1cb634021809a01e411e8019001a121c250830705fe000c018830507ca0bdc1ef84cf063649a449b8a5119ae089402c401da3fa2d9c0ee825504c90066026800d00fa006424383a70942127c00e807908760f9403684cf14a222349348002803b01f4026800d029a01e49ad843b006201b4446401982720044026859b001a0ed403c8ecb02a201f4352861b1fce0f941ef802701c6006409083211e7a0f0c1f8810d03be017a00ccecb00fa034436e80690c0e40cc5dd4011827200341ef81fd0b3601341d5813907660064021800d0412004403c401985ba4d6c17280308023004408d85771089004607f806913e900360068011075a0e8c2b8804d02a23b2c00c82f705fe0c1c1828031003a5a3435086dd26ee066c11882290b5a0cfc1ee8d4300f10076018935b0372000c1a08121009e007200cc00d00320134008800d0b2a0eb41d18571069e00840198349241e43fc1854033868201f40198047021e024c436928b020e0c240c882ef030e4d6c0af404780f2011c172822b06560cb416e80d8808f00c49ad812080430d040268011001a01f401983a305ea0be4018809326b601e40908031001a00441d6804d1d965a3436e80690336181c0888228803b06943688027136a26f44e0871925c201ba006c3290022000c1a0801d009e069436883a306864d6c10b864d0b2a0b142b893a500ca50dc4aa800d0ef21dfc3b588090bd616f42e185bf0d62067c0798b19046a07dc0de8aeb16264b648b4801716210076194801107460eb4018935b003a0b7c01080470616078c090404786920482010c65b002215c411a86b116f6012200ec01d00220e8c1d682d9060e00c49ad82c505ee0c1409086a1008e000c0dc86cd064a1e043bb84cf016605cc27580211326267c41989a08043009c36683250f021cac3be8763002e037c50689f914ae2f54097829f0551007600883a3075a00c49ad84ff03325a340904017a59e1e043bb872b09c6198c1e78d8708a614d2008c04d004200740b08621274a0d04029806122a6005c031807d060a063c0c9804f00220ce4a9d8067034207ac0698aef02c5) (ReplayFast.packedGroup 4 0x195432e8c5b154e006c00082670516076c97380110e6e01148c182bb00250006194801b0252197432a800d003e085c03e80250042007c10b800d0caa197400d807d004a0ca400182c5036a50dc3bf88090f021ecc3bb86d10c9a00140da83e526b61c1c0be80e10002008c2f54025800a00642d983570192065c102812d0d8a3c2200dc00d0caa2a9c00a8c5b0cba007c10b82c50036099c14581db002200ec39b873f008a460c3c783d10025006e094865d0caa003400f8329000a005403e8fbf0036008644e8db12ad1006e002801506fd00061858679146206d41ef935b076e00048958aa125822fca00bcecb04661b745b9400f809a00341f283df12da05f42588179046648c2004c005009a09aa002c00d000a0a1400494a100120ca40188005021225ec156800f0eb6089c358400f82620012004c005050a012c0848009065a0bd4a338ecb10dd002600282850012457c33d800b0096272a004c031000a0a14025800904460ad4062400980620134765802c800b0134004800504fe01f4194801b070e00c40018217061e008400b95ef0406218400740218cba001200dc0050652002413f807d0036197401880030022005c10b830f0406003c1518142801f003c1028f051f0e04b47bb400f84f63cac81c800f1ffd005e00a80d70062))) (q (ReplayFast.packedGroup 3 0x3241028271025a3c22000c00904ce000400a830505fe0c1c008800d009a316c55381db0e6e1cfc8c1878f000e34d41a38005009a01e40948003002a006c06982cb001e261c92d8017236a015a007c01b000a013403c8015003a307c01e800e803b121c00a801b01a606bc0ac801d0945002600a800d18b601f40008005004206d400881d100120464025804d0c26020421185c90e3603dc3c387910f1a1e2c8c187130fae1d3401194f7277a1c049dd9423036e01c40a486650d920734aad849880470014309904f04e240ea010c00d00fa000400280150012012c02682aa803700ec0084001858a005400f8217001a) (q (ReplayFast.packedGroup 2 0x4416c8001070e099c973801505160a340068aa7030a1cdc8c18013040619743a780150e0a4084a7b8f208007003403e80010652007c10b86550c9a196c2cd85950006528400282b1044608945bd875b033e08d41854005a942003400280010c9a197400a820115a20b0c0a08e248007001400c85b306ae) (ReplayFast.packedGroup 0 0x4e4001800b0001000e001816b042e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34517 : (runProg 6 (evenMask 217) (s34517,get4 s34517 0) p34517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h38 h76 h84 h86 h88 h94 h104 h106 h116 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,Z7320,(R u1 Z3 1)⟩,⟨(R u18 Z972 18),(R (R Z4991 u12 12) u76 76),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2036,Z5775,Z2036,Z2036⟩,⟨(R u113 Z2946 113),Z6627,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4102 u12 12) u76 76),(R Z7571 u104 104),(R Z166 u12 12)⟩,⟨Z1317,Z5105,Z1317,Z1317⟩,⟨Z2238,Z5992,Z2238,Z2238⟩,⟨Z3188,Z6744,Z3188,Z3188⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4744 u12 12) u76 76) u106 106),Z7755,(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5272 u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R Z2397 u106 106),Z6131,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3355,Z6880,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),Z4894,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1814,Z5573,Z1814,Z1814⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6423 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3618,Z7062,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3832,(R Z7360 u118 118),(R u65 Z26 65)⟩,⟨(R Z1154 u24 24),(R (R Z5011 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2090,(R Z5811 u38 38),Z2090,Z2090⟩,⟨(R Z2991 u60 60),Z6654,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z218,(R Z4211 u84 84),(R Z7614 u104 104),Z218⟩,⟨Z1356,Z5149,Z1356,Z1356⟩,⟨(R u124 Z2285 124),(R Z6023 u118 118),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u63 Z3239 63),(R (R Z6786 u85 85) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4777 u84 84) u106 106),Z7790,(R Z483 u12 12)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5297 u84 84) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2476,(R Z6162 u118 118),Z2476,Z2476⟩,⟨Z3418,(R Z6922 u70 70),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4916 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1846,Z5639,Z1846,Z1846⟩,⟨Z2700,Z6472,Z2700,Z2700⟩,⟨Z3661,Z7098,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3881,(R Z7422 u85 85),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1241,(R (R (R Z5029 u12 12) u76 76) u106 106),Z1241,Z1241⟩,⟨Z2137,(R Z5843 u106 106),Z2137,Z2137⟩,⟨(R u127 Z3057 127),Z6686,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4542,(R Z7658 u118 118),(R u15 Z309 15)⟩,⟨Z1392,Z5186,Z1392,Z1392⟩,⟨Z2340,(R Z6063 u70 70),Z2340,Z2340⟩,⟨(R u127 Z3259 127),Z6823,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4850 u38 38),(R (R Z7832 u104 104) u118 118),(R u79 Z555 79)⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨(R u49 Z2518 49),Z6270,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,(R Z6976 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4936 u12 12) u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R Z5717 u38 38),Z1897,Z1897⟩,⟨(R u63 Z2811 63),Z6551,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3696,Z7132,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R Z7460 u85 85),(R u65 Z117 65)⟩,⟨Z1285,(R (R Z5048 u12 12) u76 76),Z1285,Z1285⟩,⟨Z2153,Z5935,Z2153,Z2153⟩,⟨Z3124,(R (R Z6724 u70 70) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z364,(R Z4658 u106 106),(R Z7680 u118 118),Z364⟩,⟨Z1447,(R Z5237 u84 84),Z1447,Z1447⟩,⟨Z2364,(R Z6088 u70 70),Z2364,Z2364⟩,⟨(R u127 Z3298 127),Z6855,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4868 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,(R Z5544 u106 106),Z1783,Z1783⟩,⟨Z2541,(R (R Z6322 u85 85) u104 104),Z2541,Z2541⟩,⟨Z3566,(R (R Z7018 u70 70) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z924,(R (R Z4973 u12 12) u76 76),Z924,Z924⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5751,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2862,Z6580,Z2862,Z2862⟩,⟨Z3739,Z7158,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3791,Z7333,(R u1 Z9 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R (R Z4995 u12 12) u76 76) u106 106),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2040,(R (R Z5789 u38 38) u106 106),Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R Z6634 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4118 u12 12) u76 76),Z7577,(R (R Z188 u76 76) u84 84)⟩,⟨Z1324,Z5114,Z1324,Z1324⟩,⟨Z2243,Z5999,Z2243,Z2243⟩,⟨Z3209,Z6767,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4748 u12 12) u76 76),Z7762,(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R (R Z5278 u38 38) u84 84) u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2401,Z6140,Z2401,Z2401⟩,⟨Z3372,(R Z6888 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z731 15),Z4902,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1819,Z5587,Z1819,Z1819⟩,⟨(R u113 Z2632 113),Z6432,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3633,Z7067,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R Z7378 u104 104),(R u65 Z30 65)⟩,⟨(R Z1181 u85 85),(R (R Z5015 u12 12) u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2105,(R Z5819 u106 106),Z2105,Z2105⟩,⟨(R u124 Z3002 124),Z6660,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z249,(R Z4242 u84 84),Z7626,Z249⟩,⟨Z1366,(R Z5159 u38 38),Z1366,Z1366⟩,⟨Z2316,Z6027,Z2316,Z2316⟩,⟨(R u63 Z3247 63),Z6806,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4802,(R (R Z7801 u104 104) u118 118),(R Z506 u76 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5309 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2492,Z6168,Z2492,Z2492⟩,⟨Z3455,(R (R Z6930 u70 70) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4923 u12 12) u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1853,Z5668,Z1853,Z1853⟩,⟨(R u113 Z2738 113),(R Z6488 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,Z7106,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R Z7428 u85 85),(R u65 Z65 65)⟩,⟨(R Z1257 u17 17),(R (R Z5033 u12 12) u76 76),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2141,(R Z5849 u106 106),Z2141,Z2141⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z6696 u118 118),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4574,(R Z7665 u118 118),(R u79 Z331 79)⟩,⟨Z1396,(R Z5214 u84 84),Z1396,Z1396⟩,⟨Z2344,(R Z6068 u70 70),Z2344,Z2344⟩,⟨(R u63 Z3266 63),Z6828,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4854,(R Z7842 u118 118),(R u15 Z621 15)⟩,⟨Z1736,(R Z5525 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2526 113),Z6280,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3506,(R Z6992 u70 70),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4957 u12 12) u38 38) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1905,(R Z5724 u38 38),Z1905,Z1905⟩,⟨(R u63 Z2826 63),(R Z6562 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3703,(R Z7138 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4066 u12 12) u76 76),(R (R Z7468 u85 85) u104 104),(R u65 Z128 65)⟩,⟨(R u18 Z1290 18),(R (R Z5055 u12 12) u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2189,(R Z5956 u70 70),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4694,(R Z7687 u118 118),(R Z377 u24 24)⟩,⟨(R Z1471 u30 30),(R Z5248 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2372 u38 38),(R Z6099 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3320,(R Z6863 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z682,(R Z4873 u38 38),Z682,Z682⟩,⟨Z1788,Z5550,Z1788,Z1788⟩,⟨(R u49 Z2549 49),(R Z6334 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3586,(R (R Z7025 u70 70) u118 118),Z3586,Z3586⟩⟩,⟨⟨Z937,(R (R Z4978 u12 12) u76 76),Z937,Z937⟩,⟨Z1978,(R Z5756 u38 38),Z1978,Z1978⟩,⟨(R Z2883 u24 24),Z6588,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3745,Z7163,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3816,Z7337,(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5002 u12 12) u76 76),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2050,(R (R Z5797 u38 38) u106 106),Z2050,Z2050⟩,⟨Z2965,(R Z6639 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4146,(R Z7595 u118 118),(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 Z1333 94),Z5138,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2264 u12 12),(R Z6004 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u94 Z3219 94),Z6774,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4758,(R Z7777 u104 104),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5285 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6146,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3378,(R Z6893 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4908 u12 12) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1825,(R Z5601 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2636 113),Z6454,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3641,(R Z7074 u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7387,Z35⟩,⟨(R u88 Z1216 88),(R (R Z5020 u12 12) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2121,Z5828,Z2121,Z2121⟩,⟨Z3018,Z6671,Z3018,Z3018⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4406,(R Z7645 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1375,(R Z5164 u38 38),Z1375,Z1375⟩,⟨Z2326,(R Z6032 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3251 127),Z6813,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4819 u106 106),(R Z7819 u104 104),(R Z510 u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2503,Z6246,Z2503,Z2503⟩,⟨Z3464,(R (R Z6945 u70 70) u85 85),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u116 Z1860 116),Z5698,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2764,Z6492,Z2764,Z2764⟩,⟨Z3684,(R Z7111 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3994,(R Z7445 u85 85),(R u1 Z90 1)⟩,⟨Z1265,(R (R (R Z5038 u12 12) u76 76) u106 106),Z1265,Z1265⟩,⟨Z2145,Z5859,Z2145,Z2145⟩,⟨(R u124 Z3110 124),(R Z6711 u118 118),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4602 u38 38),(R Z7669 u104 104),(R u79 Z341 79)⟩,⟨(R Z1416 u60 60),(R Z5222 u84 84),(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨Z2349,(R Z6078 u70 70),Z2349,Z2349⟩,⟨(R u63 Z3273 63),Z6843,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4859 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1759 u106 106),(R Z5535 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2530 113),Z6292,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3524,(R (R Z6999 u70 70) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u18 Z879 18),(R (R Z4963 u12 12) u76 76),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1912,(R Z5733 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2841 127),Z6567,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3719,Z7144,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4079 u12 12) u76 76),(R (R Z7473 u85 85) u104 104),Z141⟩,⟨(R u18 Z1297 18),(R (R Z5064 u38 38) u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2217,Z5966,Z2217,Z2217⟩,⟨(R u127 Z3162 127),Z6735,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4734 u12 12) u76 76) u84 84),Z7740,(R u88 Z396 88)⟩,⟨Z1492,(R (R Z5259 u38 38) u84 84),Z1492,Z1492⟩,⟨Z2383,(R Z6110 u85 85),Z2383,Z2383⟩,⟨Z3326,(R Z6868 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z703 94),Z4879,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1797,(R Z5556 u38 38),Z1797,Z1797⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6348 u85 85),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3594,(R Z7030 u70 70),Z3594,Z3594⟩⟩,⟨⟨(R Z941 u17 17),(R (R (R Z4982 u12 12) u38 38) u76 76),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2016,Z5762,Z2016,Z2016⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6600,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3758,(R Z7172 u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7342,(R u65 Z22 65)⟩,⟨Z1141,(R (R Z5006 u12 12) u76 76),Z1141,Z1141⟩,⟨Z2083,(R Z5803 u38 38),Z2083,Z2083⟩,⟨(R Z2987 u60 60),(R (R Z6647 u104 104) u118 118),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4170,Z7601,(R u1 Z200 1)⟩,⟨Z1344,Z5144,Z1344,Z1344⟩,⟨(R (R Z2268 u12 12) u60 60),Z6012,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u63 Z3234 63),(R Z6780 u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,(R Z4773 u84 84),Z7782,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5291 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6151,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3399,(R Z6897 u70 70),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4912 u12 12) u38 38) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1833,Z5613,Z1833,Z1833⟩,⟨(R u116 Z2685 116),Z6460,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3647,(R (R Z7080 u85 85) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R Z7397 u118 118),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5024 u12 12) u38 38) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2131 u106 106),Z5836,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6676,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z300,Z4522,(R Z7650 u118 118),Z300⟩,⟨Z1387,(R Z5174 u106 106),Z1387,Z1387⟩,⟨Z2330,(R Z6050 u70 70),Z2330,Z2330⟩,⟨(R u127 Z3255 127),Z6819,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4825,(R (R Z7825 u104 104) u118 118),(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5464 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),Z6256,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,(R Z6970 u70 70),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1892 u38 38),Z5712,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6544 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3690,(R Z7116 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4018,(R (R Z7451 u85 85) u118 118),(R u1 Z104 1)⟩,⟨Z1274,(R (R Z5043 u12 12) u76 76),Z1274,Z1274⟩,⟨Z2149,Z5870,Z2149,Z2149⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z6718 u70 70),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨Z349,Z4634,Z7674,Z349⟩,⟨(R u124 Z1424 124),(R Z5227 u84 84),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2355,(R Z6083 u70 70),Z2355,Z2355⟩,⟨(R u127 Z3293 127),Z6850,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4863,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u106 106),Z5539,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2536 113),(R Z6310 u85 85),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3540,(R (R Z7009 u70 70) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z4969 u12 12) u76 76),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1922,Z5744,Z1922,Z1922⟩,⟨(R u127 Z2850 127),Z6572,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3733,(R Z7153 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4090 u12 12) u76 76),(R Z7482 u85 85),(R Z162 u12 12)⟩,⟨Z1304,(R Z5069 u84 84),Z1304,Z1304⟩,⟨Z2230,Z5980,Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z6740,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4740 u12 12) u76 76),(R Z7750 u104 104),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5268 u38 38) u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2390,Z6121,Z2390,Z2390⟩,⟨Z3345,Z6873,Z3345,Z3345⟩⟩,⟨⟨Z710,(R Z4885 u106 106),Z710,Z710⟩,⟨Z1808,Z5563,Z1808,Z1808⟩,⟨(R u49 Z2608 49),Z6411,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3614,Z7055,Z3614,Z3614⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4986 u12 12) u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2027 u104 104),Z5767,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2927 49),Z6610,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3762,(R (R Z7300 u85 85) u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R Z7325 u104 104),(R u1 Z4 1)⟩,⟨(R u18 Z973 18),(R (R Z4992 u12 12) u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2037,Z5779,Z2037,Z2037⟩,⟨(R u113 Z2947 113),Z6628,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z4103 u12 12) u76 76),Z7573,(R Z167 u12 12)⟩,⟨Z1318,(R Z5108 u106 106),Z1318,Z1318⟩,⟨Z2240,Z5995,Z2240,Z2240⟩,⟨Z3194,(R Z6746 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z429,(R (R Z4745 u12 12) u76 76),Z7758,Z429⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5273 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2398,Z6132,Z2398,Z2398⟩,⟨Z3357,(R Z6883 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),Z4897,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1815,Z5577,Z1815,Z1815⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6424 u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3619,Z7063,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3842,Z7361,(R u65 Z27 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5012 u12 12) u38 38) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,(R Z5813 u38 38),Z2095,Z2095⟩,⟨(R u124 Z2992 124),Z6655,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4222 u84 84),(R (R Z7616 u104 104) u118 118),(R u65 Z233 65)⟩,⟨Z1357,Z5152,Z1357,Z1357⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6024 u118 118),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3241 63),(R Z6787 u85 85),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z484,(R Z4780 u84 84),Z7793,Z484⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5299 u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2477,(R Z6163 u118 118),Z2477,Z2477⟩,⟨Z3420,(R (R Z6925 u70 70) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4917 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 Z1847 116),(R Z5656 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2706 49),Z6474,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3663,(R Z7100 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R Z7424 u85 85),(R u1 Z44 1)⟩,⟨Z1242,(R (R Z5030 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2138,(R Z5844 u106 106),Z2138,Z2138⟩,⟨(R u127 Z3061 127),Z6687,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4550,Z7659,(R u15 Z317 15)⟩,⟨Z1393,Z5189,Z1393,Z1393⟩,⟨Z2341,(R Z6064 u70 70),Z2341,Z2341⟩,⟨(R u127 Z3260 127),Z6824,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4851,Z7833,(R u79 Z556 79)⟩,⟨(R Z1733 u38 38),Z5509,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2521 49),Z6274,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3498,(R Z6977 u70 70),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4952 u12 12) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,(R (R Z5718 u38 38) u106 106),Z1899,Z1899⟩,⟨(R u63 Z2814 63),Z6552,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,Z7133,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4050 u12 12) u76 76),(R (R Z7461 u85 85) u104 104),(R u65 Z118 65)⟩,⟨Z1286,(R (R Z5050 u12 12) u76 76),Z1286,Z1286⟩,⟨Z2154,Z5938,Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R Z6725 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z366,(R Z4662 u106 106),Z7681,Z366⟩,⟨Z1464,(R (R Z5240 u84 84) u106 106),Z1464,Z1464⟩,⟨Z2367,(R (R Z6094 u70 70) u118 118),Z2367,Z2367⟩,⟨(R u127 Z3300 127),(R Z6856 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z669,(R (R Z4869 u38 38) u106 106),Z669,Z669⟩,⟨Z1785,Z5546,Z1785,Z1785⟩,⟨(R u49 Z2546 49),(R (R Z6323 u85 85) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3575,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z934,(R (R Z4974 u12 12) u76 76),Z934,Z934⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5753 u38 38),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2873,Z6583,Z2873,Z2873⟩,⟨Z3741,Z7159,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3810,Z7334,(R u1 Z11 1)⟩,⟨Z1037,(R (R Z4996 u12 12) u76 76),Z1037,Z1037⟩,⟨Z2047,(R Z5791 u38 38),Z2047,Z2047⟩,⟨(R u113 Z2956 113),(R Z6635 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4122 u84 84),Z7588,(R Z189 u76 76)⟩,⟨(R u94 Z1326 94),Z5116,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2244,Z6000,Z2244,Z2244⟩,⟨(R u94 Z3210 94),Z6769,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4750 u12 12) u76 76),Z7765,(R u65 Z441 65)⟩,⟨(R u94 Z1549 94),(R (R Z5281 u38 38) u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6142 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3373,(R Z6889 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4904 u12 12) u76 76) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,⟨(R u113 Z2633 113),Z6436,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3635,(R Z7069 u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3849,(R Z7379 u104 104),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5016 u12 12) u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2107,(R Z5820 u106 106),Z2107,Z2107⟩,⟨(R u124 Z3004 124),(R Z6666 u118 118),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z258,(R Z4251 u84 84),Z7629,Z258⟩,⟨Z1369,(R Z5160 u38 38),Z1369,Z1369⟩,⟨Z2317,Z6028,Z2317,Z2317⟩,⟨(R u127 Z3248 127),Z6808,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4815,Z7808,(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5418,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2493,(R Z6234 u85 85),Z2493,Z2493⟩,⟨Z3456,(R Z6931 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 Z1854 116),(R Z5680 u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2743 113),Z6489,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,Z7108,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3974 u12 12) u76 76),(R Z7429 u85 85),(R u65 Z70 65)⟩,⟨(R Z1259 u17 17),(R (R Z5035 u12 12) u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2142,Z5853,Z2142,Z2142⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6699,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4590 u38 38),Z7666,(R u79 Z334 79)⟩,⟨Z1399,(R (R Z5215 u84 84) u106 106),Z1399,Z1399⟩,⟨Z2345,(R Z6070 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3267 63),Z6839,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4855,(R Z7844 u118 118),(R u15 Z622 15)⟩,⟨(R Z1737 u38 38),Z5528,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2527 113),(R Z6286 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3510,(R (R Z6994 u70 70) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4959 u12 12) u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1906,(R Z5725 u106 106),Z1906,Z1906⟩,⟨(R u127 Z2834 127),(R Z6563 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3704,Z7139,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4070 u12 12) u76 76),(R (R Z7469 u85 85) u104 104),(R u65 Z129 65)⟩,⟨Z1291,(R Z5058 u84 84),Z1291,Z1291⟩,⟨Z2191,Z5958,Z2191,Z2191⟩,⟨(R u127 Z3152 127),(R Z6730 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4710,(R Z7734 u104 104),(R Z378 u24 24)⟩,⟨(R u94 Z1479 94),(R Z5250 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2376,(R Z6100 u70 70),Z2376,Z2376⟩,⟨Z3321,(R Z6864 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4876 u106 106),Z689,Z689⟩,⟨Z1789,(R Z5551 u38 38),Z1789,Z1789⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6336 u85 85),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3589,(R Z7026 u70 70),Z3589,Z3589⟩⟩,⟨⟨(R Z938 u17 17),(R (R Z4979 u12 12) u76 76),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2001,(R Z5757 u38 38),Z2001,Z2001⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6595 u118 118),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3746,(R Z7165 u118 118),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,Z7338,(R u65 Z19 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z5003 u12 12) u38 38) u76 76),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2051 u38 38),(R (R Z5798 u38 38) u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2972,(R Z6640 u104 104),Z2972,Z2972⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4147,Z7596,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1338 u82 82),Z5140,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6007,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u94 Z3222 94),Z6775,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4761 u106 106),(R Z7778 u104 104),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5287 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6147,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3380,(R (R Z6894 u70 70) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4909 u12 12) u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1827,Z5607,Z1827,Z1827⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6455,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3642,(R (R Z7075 u85 85) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,Z7388,(R u1 Z36 1)⟩,⟨(R u88 Z1218 88),(R (R (R Z5021 u12 12) u38 38) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2122,Z5831,Z2122,Z2122⟩,⟨(R u63 Z3036 63),Z6672,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4442 u106 106),Z7646,(R (R Z271 u22 22) u38 38)⟩,⟨Z1376,Z5166,Z1376,Z1376⟩,⟨Z2327,(R Z6038 u70 70),Z2327,Z2327⟩,⟨(R u127 Z3252 127),Z6814,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4821,(R (R Z7821 u104 104) u118 118),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5444,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2504 u104 104),Z6248,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3465,(R Z6959 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R (R Z4928 u12 12) u38 38) u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u116 Z1864 116),(R Z5708 u38 38),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2775 u22 22),Z6535,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3686,Z7112,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R (R Z7446 u85 85) u104 104),(R u1 Z91 1)⟩,⟨Z1268,(R (R (R Z5039 u12 12) u76 76) u106 106),Z1268,Z1268⟩,⟨Z2146,Z5863,Z2146,Z2146⟩,⟨(R u124 (R u116 Z3111 116) 124),(R Z6712 u118 118),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4606 u38 38),(R (R Z7671 u104 104) u118 118),(R u79 Z343 79)⟩,⟨(R (R Z1417 u12 12) u60 60),(R Z5224 u84 84),(R (R Z1417 u12 12) u60 60),(R (R Z1417 u12 12) u60 60)⟩,⟨Z2351,(R Z6079 u70 70),Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R Z6846 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4860,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1760 u106 106),Z5536,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2531 113),(R Z6298 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,(R Z7000 u70 70),Z3536,Z3536⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R Z4965 u12 12) u76 76),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1918,(R Z5734 u106 106),Z1918,Z1918⟩,⟨(R u127 Z2846 127),Z6568,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3725,(R Z7145 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4082 u12 12) u76 76),(R (R Z7477 u85 85) u118 118),Z147⟩,⟨Z1298,(R Z5065 u84 84),Z1298,Z1298⟩,⟨Z2218,Z5968,Z2218,Z2218⟩,⟨(R u127 Z3163 127),Z6736,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4736 u12 12) u76 76),(R Z7741 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1499 u85 85),(R Z5260 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2384,(R Z6111 u85 85),Z2384,Z2384⟩,⟨Z3327,Z6869,Z3327,Z3327⟩⟩,⟨⟨Z704,Z4880,Z704,Z704⟩,⟨Z1798,(R Z5558 u38 38),Z1798,Z1798⟩,⟨(R u113 Z2575 113),Z6402,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3595,(R Z7033 u70 70),Z3595,Z3595⟩⟩,⟨⟨Z960,(R (R Z4983 u12 12) u76 76),Z960,Z960⟩,⟨Z2022,Z5763,Z2022,Z2022⟩,⟨Z2912,(R Z6602 u104 104),Z2912,Z2912⟩,⟨Z3759,(R Z7295 u85 85),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R Z7355 u104 104),(R u65 Z23 65)⟩,⟨Z1142,(R (R Z5007 u12 12) u76 76),Z1142,Z1142⟩,⟨Z2084,(R Z5807 u38 38),Z2084,Z2084⟩,⟨(R Z2988 u60 60),(R Z6650 u104 104),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u1 Z201 1),Z4174,Z7604,(R u1 Z201 1)⟩,⟨Z1345,Z5145,Z1345,Z1345⟩,⟨Z2273,Z6015,Z2273,Z2273⟩,⟨(R u63 Z3235 63),(R Z6781 u85 85),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z465,(R Z4774 u84 84),Z7786,Z465⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5292 u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2454,Z6152,Z2454,Z2454⟩,⟨Z3405,(R (R Z6899 u70 70) u118 118),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4913 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1836,(R (R Z5618 u38 38) u106 106),Z1836,Z1836⟩,⟨(R u124 (R u116 Z2687 116) 124),Z6464,(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,⟨Z3649,(R Z7081 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R Z7411 u85 85),(R u1 Z40 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5025 u12 12) u38 38) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5838 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6682 u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4526 u106 106),Z7651,(R u15 Z302 15)⟩,⟨Z1388,(R Z5177 u106 106),Z1388,Z1388⟩,⟨Z2331,(R Z6054 u70 70),Z2331,Z2331⟩,⟨(R u127 Z3256 127),Z6820,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4838,(R Z7826 u104 104),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5466 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2511 49),Z6258,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,(R Z6972 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1893 u38 38),Z5713,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6546,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3691,Z7117,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z113,(R Z4022 u106 106),(R Z7452 u85 85),Z113⟩,⟨Z1277,(R (R Z5044 u12 12) u76 76),Z1277,Z1277⟩,⟨Z2150,(R Z5879 u70 70),Z2150,Z2150⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z6719 u70 70),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨Z353,Z4638,(R Z7676 u118 118),Z353⟩,⟨(R u124 Z1427 124),(R (R Z5228 u84 84) u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2358,(R Z6084 u70 70),Z2358,Z2358⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6851,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4864,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u113 Z2537 113),(R Z6311 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3542,(R Z7015 u70 70),Z3542,Z3542⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R Z4970 u12 12) u38 38) u76 76),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1923,Z5746,Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z6575 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3735,(R Z7154 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4094 u12 12) u76 76) u106 106),(R (R Z7488 u85 85) u118 118),(R Z163 u12 12)⟩,⟨(R u18 Z1308 18),(R Z5072 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2231,Z5982,Z2231,Z2231⟩,⟨Z3175,(R Z6741 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4741 u12 12) u76 76),(R (R Z7752 u104 104) u118 118),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5269 u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2394,Z6122,Z2394,Z2394⟩,⟨Z3351,Z6874,Z3351,Z3351⟩⟩,⟨⟨(R u94 Z713 94),(R Z4886 u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1809,(R Z5566 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2609 49),Z6412,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3615,Z7056,Z3615,Z3615⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4987 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2028 u104 104),(R Z5768 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),Z6611,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3763,(R Z7301 u85 85),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,Z7328,(R u1 Z5 1)⟩,⟨Z978,(R (R (R Z4993 u12 12) u38 38) u76 76),Z978,Z978⟩,⟨Z2038,Z5783,Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R Z6631 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z174,(R (R Z4106 u12 12) u76 76),Z7574,Z174⟩,⟨(R u94 Z1320 94),Z5110,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2241,Z5996,Z2241,Z2241⟩,⟨(R Z3200 u30 30),Z6747,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4746 u12 12) u76 76),Z7759,(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5274 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R Z2399 u106 106),Z6135,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3359,(R Z6885 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),Z4898,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,Z5581,Z1817,Z1817⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6428,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3620,Z7064,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3845,(R Z7363 u104 104),(R u65 Z28 65)⟩,⟨(R u88 Z1162 88),(R (R Z5013 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,(R Z5815 u38 38),Z2096,Z2096⟩,⟨(R u124 Z2995 124),Z6656,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4226 u84 84) u106 106),(R Z7617 u104 104),(R u65 Z238 65)⟩,⟨Z1361,Z5153,Z1361,Z1361⟩,⟨Z2295,Z6025,Z2295,Z2295⟩,⟨(R u63 Z3242 63),(R Z6788 u85 85),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z491,(R Z4781 u84 84),(R Z7796 u118 118),Z491⟩,⟨(R Z1629 u30 30),(R Z5303 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2478,(R Z6164 u118 118),Z2478,Z2478⟩,⟨Z3451,(R Z6926 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4918 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1848,Z5658,Z1848,Z1848⟩,⟨(R u49 Z2707 49),Z6476,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,Z7102,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3884,(R Z7426 u85 85),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1247,(R (R Z5031 u12 12) u76 76),Z1247,Z1247⟩,⟨Z2139,(R Z5846 u106 106),Z2139,Z2139⟩,⟨(R u127 Z3062 127),Z6688,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4554 u38 38),(R Z7660 u104 104),(R u15 Z320 15)⟩,⟨Z1394,(R Z5208 u84 84),Z1394,Z1394⟩,⟨Z2342,(R Z6066 u70 70),Z2342,Z2342⟩,⟨(R u127 Z3261 127),Z6825,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4852 u106 106),Z7836,(R u79 Z557 79)⟩,⟨(R Z1734 u38 38),(R Z5514 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6276,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3500,(R (R Z6980 u70 70) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4954 u12 12) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1900,(R Z5721 u38 38),Z1900,Z1900⟩,⟨(R u63 Z2815 63),Z6555,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3699,(R Z7135 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4054 u12 12) u76 76) u84 84),(R Z7463 u85 85),(R u65 Z126 65)⟩,⟨Z1287,(R (R Z5051 u12 12) u76 76),Z1287,Z1287⟩,⟨Z2155,Z5939,Z2155,Z2155⟩,⟨(R u63 Z3128 63),(R Z6726 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z368,Z4678,(R Z7683 u118 118),Z368⟩,⟨Z1465,(R Z5243 u84 84),Z1465,Z1465⟩,⟨(R Z2369 u38 38),(R (R Z6095 u70 70) u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4871 u38 38),Z671,Z671⟩,⟨Z1786,Z5547,Z1786,Z1786⟩,⟨(R u49 Z2547 49),(R Z6326 u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3582,(R (R Z7021 u70 70) u104 104),Z3582,Z3582⟩⟩,⟨⟨Z935,(R (R Z4975 u12 12) u76 76),Z935,Z935⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z5754 u38 38) u106 106),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6584,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3742,(R Z7161 u118 118),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,Z7335,(R u1 Z12 1)⟩,⟨Z1038,(R (R Z4997 u12 12) u76 76),Z1038,Z1038⟩,⟨Z2048,(R Z5792 u38 38),Z2048,Z2048⟩,⟨(R u113 Z2958 113),(R Z6636 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4123 u84 84),(R Z7590 u104 104),(R Z190 u84 84)⟩,⟨(R u94 Z1327 94),(R Z5120 u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2247,(R Z6002 u104 104),Z2247,Z2247⟩,⟨(R u94 Z3213 94),Z6770,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z446 65),Z4754,(R Z7768 u118 118),(R u65 Z446 65)⟩,⟨Z1553,(R (R Z5282 u38 38) u84 84),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6143 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3375,(R Z6891 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4906 u12 12) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1822,(R Z5591 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2634 113),Z6446,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3637,(R Z7070 u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7381 u104 104) u118 118),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5017 u12 12) u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2108,(R Z5822 u106 106),Z2108,Z2108⟩,⟨(R u124 Z3006 124),(R Z6667 u118 118),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R Z268 u22 22),Z4378,(R Z7632 u118 118),(R Z268 u22 22)⟩,⟨Z1370,(R Z5161 u38 38),Z1370,Z1370⟩,⟨Z2318,(R Z6030 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3249 127),Z6809,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4816,(R Z7817 u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5424 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R Z2501 u104 104),Z6242,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3458,(R (R Z6938 u70 70) u85 85),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 Z1858 116),(R Z5689 u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6490,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3680,Z7109,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3978,(R (R Z7432 u85 85) u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨Z1262,(R (R (R Z5036 u12 12) u76 76) u106 106),Z1262,Z1262⟩,⟨Z2143,Z5856,Z2143,Z2143⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6700,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4594 u38 38) u106 106),(R Z7667 u104 104),(R u79 Z335 79)⟩,⟨Z1405,(R Z5217 u84 84),Z1405,Z1405⟩,⟨Z2347,(R (R Z6074 u70 70) u104 104),Z2347,Z2347⟩,⟨(R u63 Z3268 63),(R Z6841 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4856,Z7845,(R u15 Z630 15)⟩,⟨Z1750,Z5532,Z1750,Z1750⟩,⟨(R u113 Z2528 113),(R Z6288 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,(R Z6995 u70 70),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4960 u12 12) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1907,Z5728,Z1907,Z1907⟩,⟨(R u127 Z2837 127),(R Z6564 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3706,Z7140,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4074 u12 12) u76 76),(R (R Z7470 u85 85) u104 104),(R u65 Z130 65)⟩,⟨Z1292,(R Z5062 u84 84),Z1292,Z1292⟩,⟨Z2211,Z5959,Z2211,Z2211⟩,⟨(R u127 Z3153 127),Z6732,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4726,Z7735,(R Z379 u24 24)⟩,⟨(R u94 Z1480 94),(R Z5254 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2377,Z6106,Z2377,Z2377⟩,⟨Z3324,(R Z6865 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R Z694 u30 30),Z4877,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1791,(R Z5554 u38 38),Z1791,Z1791⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6342 u85 85) u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3591,(R Z7027 u70 70),Z3591,Z3591⟩⟩,⟨⟨(R Z939 u17 17),(R (R Z4980 u12 12) u76 76),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2002,(R Z5758 u38 38),Z2002,Z2002⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6596 u118 118),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3747,Z7166,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,Z7339,(R u65 Z20 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5004 u12 12) u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2052 u38 38),(R (R Z5799 u38 38) u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2984,(R (R Z6645 u104 104) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z194,Z4158,(R Z7598 u104 104),Z194⟩,⟨Z1341,(R Z5141 u106 106),Z1341,Z1341⟩,⟨(R (R Z2266 u12 12) u60 60),Z6008,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3224 u118 118),(R Z6777 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4763,(R (R Z7780 u104 104) u118 118),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5288 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6148,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,(R Z6895 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4910 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1829,(R Z5608 u38 38),Z1829,Z1829⟩,⟨(R u124 (R u116 Z2681 116) 124),Z6456,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,⟨Z3644,(R Z7076 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R Z7390 u118 118),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R (R Z5022 u12 12) u38 38) u76 76) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2128,Z5832,Z2128,Z2128⟩,⟨(R u63 Z3037 63),Z6674,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4502,Z7647,(R (R Z272 u22 22) u38 38)⟩,⟨Z1381,Z5168,Z1381,Z1381⟩,⟨Z2328,(R Z6040 u70 70),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R Z6816 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,Z4822,(R Z7822 u104 104),Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5454,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2505 u104 104),Z6254,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3467,(R Z6961 u70 70),Z3467,Z3467⟩⟩,⟨⟨Z758,(R (R (R Z4929 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨(R Z1866 u104 104),Z5709,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6536,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3688,Z7113,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R Z7447 u85 85),(R u1 Z92 1)⟩,⟨Z1271,(R (R (R Z5041 u12 12) u76 76) u106 106),Z1271,Z1271⟩,⟨Z2147,Z5865,Z2147,Z2147⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z6713 u70 70),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4610 u38 38),(R Z7672 u104 104),(R u79 Z344 79)⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z5225 u84 84),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2352,(R Z6080 u70 70),Z2352,Z2352⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6847,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4861 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R u113 Z2533 113),(R Z6302 u85 85),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3538,(R (R Z7002 u70 70) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z4966 u12 12) u76 76),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1919,(R Z5737 u106 106),Z1919,Z1919⟩,⟨(R u127 Z2847 127),Z6570,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3726,(R Z7150 u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z153,(R (R (R Z4086 u12 12) u38 38) u76 76),(R Z7478 u85 85),Z153⟩,⟨(R u18 Z1302 18),(R (R Z5066 u84 84) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2224,(R Z5970 u85 85),Z2224,Z2224⟩,⟨(R u127 Z3164 127),Z6738,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,(R (R Z4737 u12 12) u76 76),(R Z7748 u104 104),Z406⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5261 u84 84) u106 106),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2388,Z6119,Z2388,Z2388⟩,⟨Z3328,Z6870,Z3328,Z3328⟩⟩,⟨⟨(R u94 Z707 94),Z4882,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1799,(R Z5559 u106 106),Z1799,Z1799⟩,⟨Z2594,Z6404,Z2594,Z2594⟩,⟨Z3596,(R (R Z7036 u70 70) u118 118),Z3596,Z3596⟩⟩,⟨⟨Z961,(R (R (R Z4984 u12 12) u76 76) u106 106),Z961,Z961⟩,⟨(R Z2024 u104 104),Z5764,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6603 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3760,(R Z7297 u85 85),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7356,(R u65 Z24 65)⟩,⟨(R Z1151 u24 24),(R (R Z5008 u12 12) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2087,(R Z5808 u38 38),Z2087,Z2087⟩,⟨(R Z2989 u60 60),(R Z6651 u104 104),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u1 Z211 1),Z4178,Z7611,(R u1 Z211 1)⟩,⟨Z1351,Z5147,Z1351,Z1351⟩,⟨(R u124 Z2274 124),Z6016,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3237 63),(R Z6783 u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z478,(R (R Z4775 u38 38) u84 84),Z7787,Z478⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5294 u84 84) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2465,Z6155,Z2465,Z2465⟩,⟨Z3408,(R Z6900 u70 70),Z3408,Z3408⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1843 u52 52),(R Z5634 u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u124 (R u116 Z2690 116) 124),(R Z6466 u104 104),(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,⟨Z3651,Z7095,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3879,(R Z7415 u85 85),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1235,(R (R (R Z5026 u12 12) u38 38) u76 76),Z1235,Z1235⟩,⟨(R Z2134 u106 106),(R Z5839 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6683 u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4535,(R Z7653 u104 104),(R u15 Z305 15)⟩,⟨Z1389,Z5179,Z1389,Z1389⟩,⟨Z2338,(R Z6056 u70 70),Z2338,Z2338⟩,⟨(R u127 Z3257 127),Z6821,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4839,(R (R Z7828 u104 104) u118 118),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5469,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z6262,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,(R Z6973 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),Z5714,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z6547,Z2806,Z2806⟩,⟨Z3692,(R Z7130 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R Z7453 u85 85),(R u65 Z115 65)⟩,⟨Z1282,(R (R Z5046 u12 12) u76 76),Z1282,Z1282⟩,⟨Z2151,Z5915,Z2151,Z2151⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z6721 u70 70),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨Z354,Z4646,Z7677,Z354⟩,⟨(R u124 Z1433 124),(R Z5231 u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2360,(R Z6086 u70 70),Z2360,Z2360⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6852,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4865,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,(R Z5542 u38 38),Z1770,Z1770⟩,⟨(R u113 Z2538 113),(R Z6312 u85 85),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3553,(R (R Z7016 u70 70) u104 104),Z3553,Z3553⟩⟩,⟨⟨Z917,(R (R Z4971 u12 12) u76 76),Z917,Z917⟩,⟨Z1955,Z5747,Z1955,Z1955⟩,⟨Z2855,(R Z6576 u104 104),Z2855,Z2855⟩,⟨Z3737,(R (R Z7156 u104 104) u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4098 u12 12) u76 76),Z7568,Z164⟩,⟨(R Z1311 u30 30),Z5088,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2236,Z5984,Z2236,Z2236⟩,⟨Z3177,Z6742,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4742 u12 12) u38 38) u76 76),(R Z7753 u104 104),(R u1 Z420 1)⟩,⟨(R u94 Z1536 94),(R (R Z5270 u84 84) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2395 u106 106),Z6124,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3352,(R Z6876 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z716 94),(R Z4888 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1812,(R Z5568 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2610 49),Z6416,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3616,Z7058,Z3616,Z3616⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4988 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R Z5770 u106 106),Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z6612,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3764,(R Z7302 u85 85),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,Z7331,(R u1 Z8 1)⟩,⟨(R u18 Z984 18),(R (R Z4994 u12 12) u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2039,Z5785,Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R Z6632 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z180,(R (R Z4110 u12 12) u76 76),(R Z7576 u118 118),Z180⟩,⟨(R u94 Z1321 94),Z5111,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R Z3201 u30 30),(R Z6764 u85 85),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4747 u12 12) u76 76),(R Z7761 u118 118),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z5277 u38 38) u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R Z2400 u106 106),Z6136,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3365,(R (R Z6886 u70 70) u85 85),Z3365,Z3365⟩⟩,⟨⟨(R u15 Z730 15),Z4900,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1818,Z5583,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6430,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3632,(R Z7066 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,Z7371,(R u65 Z29 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2104,(R Z5818 u106 106),Z2104,Z2104⟩,⟨Z2998,Z6659,Z2998,Z2998⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4238 u84 84),Z7622,(R (R Z244 u70 70) u85 85)⟩,⟨Z1364,(R (R Z5158 u38 38) u106 106),Z1364,Z1364⟩,⟨Z2300,Z6026,Z2300,Z2300⟩,⟨(R u63 Z3244 63),(R Z6792 u85 85),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z502,(R Z4783 u84 84),(R Z7799 u104 104),Z502⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5307 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2479,Z6167,Z2479,Z2479⟩,⟨Z3452,(R Z6927 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4920 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 Z1852 116),Z5664,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2719 49),(R Z6486 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3666,(R Z7105 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R (R Z7427 u85 85) u104 104),(R u65 Z63 65)⟩,⟨(R Z1256 u17 17),(R (R Z5032 u12 12) u76 76),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2140,(R Z5847 u106 106),Z2140,Z2140⟩,⟨(R u127 Z3063 127),(R Z6694 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4570,Z7662,(R u79 Z328 79)⟩,⟨Z1395,(R Z5211 u84 84),Z1395,Z1395⟩,⟨Z2343,(R Z6067 u70 70),Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R Z6827 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4853,Z7839,(R Z562 u76 76)⟩,⟨(R Z1735 u38 38),Z5521,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2525 113),Z6278,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3505,(R Z6981 u70 70),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4955 u12 12) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1901,(R Z5722 u38 38),Z1901,Z1901⟩,⟨(R u63 Z2824 63),Z6556,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3701,Z7136,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4062 u12 12) u76 76),(R Z7467 u85 85),(R u65 Z127 65)⟩,⟨Z1288,(R (R Z5053 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2156,(R Z5954 u70 70),Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R Z6727 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4680,Z7684,(R Z376 u24 24)⟩,⟨(R Z1470 u30 30),(R Z5247 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2370 u38 38),(R Z6098 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3318,Z6862,Z3318,Z3318⟩⟩,⟨⟨Z676,(R Z4872 u38 38),Z676,Z676⟩,⟨Z1787,Z5548,Z1787,Z1787⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6330 u85 85),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3585,(R Z7022 u70 70),Z3585,Z3585⟩⟩,⟨⟨Z936,(R (R Z4976 u12 12) u76 76),Z936,Z936⟩,⟨Z1977,(R Z5755 u38 38),Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u52 52),Z6587,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3743,Z7162,Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3814,(R Z7336 u104 104),(R u1 Z16 1)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z4998 u12 12) u76 76),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2049,(R Z5793 u38 38),Z2049,Z2049⟩,⟨Z2961,(R Z6638 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4134,Z7592,(R (R Z191 u76 76) u84 84)⟩,⟨Z1330,Z5127,Z1330,Z1330⟩,⟨Z2253,(R Z6003 u104 104),Z2253,Z2253⟩,⟨(R u94 Z3216 94),(R Z6772 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4757,(R Z7776 u104 104),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5284 u38 38) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6144 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3376,(R Z6892 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4907 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1823,Z5598,Z1823,Z1823⟩,⟨(R u113 Z2635 113),Z6448,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3639,(R Z7073 u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R Z7382 u104 104),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5018 u12 12) u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2109,Z5824,Z2109,Z2109⟩,⟨(R Z3016 u106 106),(R Z6668 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z269 u38 38),Z4379,Z7643,(R Z269 u38 38)⟩,⟨Z1371,(R Z5162 u38 38),Z1371,Z1371⟩,⟨Z2319,(R Z6031 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R Z6811 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4818,(R Z7818 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u88 Z1649 88),Z5427,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2502 u104 104),Z6244,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3460,(R (R Z6940 u70 70) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1859,Z5694,Z1859,Z1859⟩,⟨Z2755,Z6491,Z2755,Z2755⟩,⟨Z3683,Z7110,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z88,(R Z3982 u84 84),(R Z7433 u85 85),Z88⟩,⟨Z1264,(R (R (R Z5037 u12 12) u76 76) u106 106),Z1264,Z1264⟩,⟨Z2144,Z5857,Z2144,Z2144⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z6710 u118 118),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4596 u38 38) u106 106),(R Z7668 u104 104),(R u79 Z340 79)⟩,⟨(R Z1415 u12 12),(R Z5218 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2348,(R (R Z6075 u70 70) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3272 63),Z6842,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4858,(R Z7848 u118 118),(R u15 Z634 15)⟩,⟨Z1751,(R Z5533 u38 38),Z1751,Z1751⟩,⟨(R u113 Z2529 113),Z6290,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3519,(R Z6996 u70 70),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4962 u12 12) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z5729,Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6566,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3718,(R Z7143 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4078 u12 12) u76 76),(R (R (R Z7472 u85 85) u104 104) u118 118),Z139⟩,⟨(R u18 Z1296 18),(R Z5063 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2212,Z5960,Z2212,Z2212⟩,⟨(R u127 Z3154 127),(R Z6733 u85 85),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4733 u12 12) u76 76),Z7736,(R u88 Z385 88)⟩,⟨(R u94 Z1483 94),(R Z5258 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2382,Z6108,Z2382,Z2382⟩,⟨Z3325,(R (R Z6867 u104 104) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z695 u30 30),Z4878,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1796,(R Z5555 u38 38),Z1796,Z1796⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6346 u85 85),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3593,(R (R Z7029 u70 70) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z4981 u12 12) u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2015,(R Z5761 u106 106),Z2015,Z2015⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6599,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3756,Z7169,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R Z7341 u118 118),(R u65 Z21 65)⟩,⟨Z1129,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1129,Z1129⟩,⟨(R Z2054 u38 38),(R (R Z5801 u38 38) u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2986 u60 60),(R (R Z6646 u104 104) u118 118),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4162 u106 106),Z7600,(R u1 Z199 1)⟩,⟨Z1343,Z5143,Z1343,Z1343⟩,⟨(R (R Z2267 u12 12) u60 60),Z6011,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u63 Z3232 63),Z6778,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,Z4764,(R Z7781 u104 104),Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5289 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6150,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,(R Z6896 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4911 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1831,(R Z5610 u106 106),Z1831,Z1831⟩,⟨(R u124 (R u116 Z2684 116) 124),Z6458,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3645,(R Z7078 u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3874,Z7391,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5023 u12 12) u38 38) u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2130 u106 106),Z5834,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6675,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4518 u38 38),Z7648,(R (R Z273 u22 22) u38 38)⟩,⟨Z1382,(R Z5173 u106 106),Z1382,Z1382⟩,⟨Z2329,(R (R Z6042 u70 70) u85 85),Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z6817,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4823,(R Z7823 u104 104),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5461,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),Z6255,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,(R (R Z6964 u70 70) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z4930 u12 12) u76 76) u84 84) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z5710 u106 106),Z1871,Z1871⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6543 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3689,Z7114,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4014 u38 38),(R Z7448 u85 85),(R u1 Z102 1)⟩,⟨Z1273,(R (R Z5042 u12 12) u76 76),Z1273,Z1273⟩,⟨Z2148,Z5867,Z2148,Z2148⟩,⟨(R u124 Z3113 124),(R Z6715 u70 70),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4622 u106 106),Z7673,(R u79 Z346 79)⟩,⟨(R (R Z1420 u12 12) u60 60),(R (R Z5226 u38 38) u84 84),(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨Z2354,(R Z6082 u70 70),Z2354,Z2354⟩,⟨(R u127 Z3292 127),(R Z6849 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4862,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1762 u106 106),Z5538,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2534 113),(R Z6304 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3539,(R Z7008 u70 70),Z3539,Z3539⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z4968 u12 12) u76 76),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1920,Z5743,Z1920,Z1920⟩,⟨(R u127 Z2849 127),Z6571,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3729,(R Z7152 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4088 u12 12) u38 38) u76 76),(R Z7479 u85 85),Z160⟩,⟨(R u18 Z1303 18),(R Z5068 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2229,Z5978,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z6739,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4739 u12 12) u76 76),(R Z7749 u104 104),(R u1 Z408 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5264 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2389,Z6120,Z2389,Z2389⟩,⟨Z3342,(R Z6872 u118 118),Z3342,Z3342⟩⟩,⟨⟨(R u94 Z709 94),(R Z4884 u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1800,Z5562,Z1800,Z1800⟩,⟨(R u49 Z2607 49),Z6410,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3613,(R Z7053 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4985 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2025 u104 104),Z5765,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),Z6608,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3761,(R Z7299 u85 85),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,Z7357,(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),(R (R Z5009 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2089,(R Z5810 u38 38),Z2089,Z2089⟩,⟨Z2990,(R Z6652 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z213 1),(R Z4210 u84 84),(R Z7613 u104 104),(R u1 Z213 1)⟩,⟨Z1355,(R Z5148 u38 38),Z1355,Z1355⟩,⟨(R u124 Z2276 124),(R Z6022 u118 118),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u63 Z3238 63),(R Z6785 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4776 u84 84),(R Z7789 u118 118),(R Z480 u12 12)⟩,⟨Z1606,(R (R Z5295 u84 84) u106 106),Z1606,Z1606⟩,⟨Z2475,Z6156,Z2475,Z2475⟩,⟨Z3417,(R Z6920 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4915 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1844 u52 52),(R Z5637 u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z6468 u104 104),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3654,Z7097,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R (R Z7416 u85 85) u104 104),(R u1 Z42 1)⟩,⟨Z1236,(R (R (R Z5028 u12 12) u38 38) u76 76),Z1236,Z1236⟩,⟨Z2135,(R Z5842 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z6684 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4538,Z7655,(R u15 Z308 15)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨Z2339,(R Z6062 u70 70),Z2339,Z2339⟩,⟨(R u127 Z3258 127),(R Z6822 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4849,(R Z7829 u104 104),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5490 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6266 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R (R Z6975 u70 70) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4934 u12 12) u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),Z5716,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2808 63),Z6548,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3694,Z7131,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4038,(R (R Z7454 u85 85) u104 104),(R u65 Z116 65)⟩,⟨Z1283,(R (R Z5047 u12 12) u76 76),Z1283,Z1283⟩,⟨Z2152,Z5931,Z2152,Z2152⟩,⟨(R u124 Z3120 124),(R Z6722 u70 70),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨Z357,(R Z4654 u106 106),Z7678,Z357⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5234 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2361,(R Z6087 u70 70),Z2361,Z2361⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6854 u118 118),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4867,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1782,Z5543,Z1782,Z1782⟩,⟨(R u113 Z2540 113),(R Z6318 u85 85),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3561,(R (R Z7017 u70 70) u104 104),Z3561,Z3561⟩⟩,⟨⟨Z922,(R (R (R Z4972 u12 12) u76 76) u106 106),Z922,Z922⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5749,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2859,Z6579,Z2859,Z2859⟩,⟨Z3738,(R Z7157 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4100 u12 12) u76 76),Z7569,(R Z165 u12 12)⟩,⟨(R u94 Z1315 94),Z5104,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2237,Z5991,Z2237,Z2237⟩,⟨Z3182,Z6743,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4743 u12 12) u76 76),Z7754,(R u1 Z423 1)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5271 u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R Z2396 u106 106),Z6130,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3353,Z6877,Z3353,Z3353⟩⟩,⟨⟨(R Z719 u70 70),Z4890,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1813,(R Z5569 u106 106),Z1813,Z1813⟩,⟨(R Z2619 u52 52),(R Z6422 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3617,(R Z7061 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z969,(R (R Z4990 u12 12) u76 76),Z969,Z969⟩,⟨Z2035,Z5774,Z2035,Z2035⟩,⟨(R u113 Z2943 113),(R Z6622 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3765,(R Z7306 u85 85),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34517 ok34517)
