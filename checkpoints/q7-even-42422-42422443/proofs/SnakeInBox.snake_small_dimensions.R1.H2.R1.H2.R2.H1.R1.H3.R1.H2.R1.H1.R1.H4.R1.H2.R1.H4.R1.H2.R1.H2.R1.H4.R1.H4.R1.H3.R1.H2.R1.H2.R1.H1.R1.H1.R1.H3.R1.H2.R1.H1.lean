import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 57349) (lf 57349)) (node (lf 846764701413179532) (lf 113260167282716) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 118211393151111) (lf 846753702135431180) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860028456) (lf 846774592655032370) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342766217) (lf 927843783054671916) (lf 11342766217) (lf 11342766217)) (node (lf 123709085573265) (lf 111057050501194) (lf 123709085573265) (lf 123709085573265)) (lf 8255348851)) (node (node (lf 44532435656713) (lf 9150404794865009737744) (lf 44532435656713) (lf 44532435656713)) (node (lf 11363716797751741530132) (lf 16643981364) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441748119) (lf 101165002326036) (lf 119311441748119) (lf 119311441748119)) (lf 8389615723)) (node (node (lf 12282159251) (lf 1135007169977434136) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 131955623329876) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 127555295051826) (lf 778319) (lf 778319)) (lf 3293461))) (node (node (node (lf 873778601320824964) (lf 3195219) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1237135) (lf 9298140883638609985564) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 936830092729516052) (lf 13893197963) (lf 13893197963)) (node (lf 7449960523) (lf 945859282015502396) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 102816082649227) (lf 16643981356) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410819158163) (lf 1062977062656868447) (lf 120410819158163) (lf 120410819158163)) (lf 68727597867061)) (node (node (lf 936836693155233932) (lf 85764859985944) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 9002839851673342902292) (lf 66526963769369) (lf 66526963769369)) (lf 16980549821)) (node (node (lf 84628054252200188107210772) (lf 981897974504865816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570745373) (lf 138554572243056) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 114361826410556) (lf 942187) (lf 942187)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (node (lf 12953329809) (lf 100066832859176) (lf 12953329809) (lf 12953329809)) (node (lf 129756332376260) (lf 13959422032) (lf 129756332376260) (lf 129756332376260)) (node (lf 13429788193594314358828) (lf 9002984000946279481426) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652997286160605188) (lf 14227767331) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 96218744414351) (lf 9150404811357684154414) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 118756383326216) (lf 64327135158293) (lf 64327135158293)) (lf 1135041812513980628)) (node (node (lf 12013723795) (lf 1008898681950502936) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 9298113878533520130106) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 107763280150566) (lf 1794139) (lf 1794139)) (lf 2040049)) (node (node (lf 14698127515) (lf 85765396987932) (lf 14698127515) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 9150566961834990714964) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 111063962566726) (lf 7315693637) (lf 7315693637)) (lf 3326259))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 8855392010868080934952) (lf 100617059377319) (lf 100617059377319)) (node (lf 936862535504150670) (lf 103360469106748) (lf 936862535504150670) (lf 936862535504150670)) (lf 62129856946281)) (node (node (lf 5301985295) (lf 7084252365015470014480) (lf 5301985295) (lf 5301985295)) (node (lf 133053390700723) (lf 12482723892) (lf 133053390700723) (lf 133053390700723)) (node (lf 134704470319253) (lf 107761535320076) (lf 134704470319253) (lf 134704470319253)) (lf 66527500640313)) (node (node (lf 83418980840616371454885892) (lf 1116988373152940056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67623924883483) (lf 9150539929242110165056) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555816989) (lf 114360618450986) (lf 53332555816989) (lf 53332555816989)) (lf 3178761)) (node (node (lf 85837127663781805736280084) (lf 7822239228152575868956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459212463387459588) (lf 630578720997998600) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274535) (lf 14093615186) (lf 7047274535) (lf 7047274535)) (lf 3375425)))) (node (node (node (node (lf 548869) (lf 3195211) (lf 548869) (lf 548869)) (node (lf 778273) (lf 131951865233436) (lf 778273) (lf 778273)) (node (lf 1035945575395639430) (lf 936825694683004940) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803241) (lf 846777891189915704) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92368641532036) (lf 3277173) (lf 92368641532036) (lf 92368641532036)) (node (lf 128104447402121) (lf 12885426220) (lf 128104447402121) (lf 128104447402121)) (node (lf 1080987069898670224) (lf 972891875097378896) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8255332435)) (node (node (lf 10035389081661512728584) (lf 113259361976336) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93694038668630720082395158) (lf 1008922871206674484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118761685827734) (lf 114359142055956) (lf 118761685827734) (lf 118761685827734)) (lf 2072701)) (node (node (lf 14429905047) (lf 1080969471201902616) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 123159664394326) (lf 33539064438813) (lf 33539064438813)) (node (lf 12986944728738600517664) (lf 107764488110136) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3342675) (lf 4630585349) (lf 4630585349)) (node (lf 2214830097) (lf 9298275991627431346204) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 1044916484390510612) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726059) (lf 9002983988851651575868) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 128654538793098) (lf 1008922871206674476) (lf 128654538793098) (lf 128654538793098)) (node (lf 8929206032956583854226) (lf 81372987424776) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 112434676557187077582258228)) (node (node (lf 1543675923) (lf 864776894657298456) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 105565599039546) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495457816) (lf 7748515297854340235284) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 1007735)) (node (node (lf 1269787) (lf 981902372551442456) (lf 1269787) (lf 1269787)) (node (lf 105565801365660) (lf 9298113889528636407886) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990885) (lf 127555966140476) (lf 1990885) (lf 1990885)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 352291) (lf 105564391079976) (lf 352291) (lf 352291)) (node (lf 129756332327052) (lf 15570108511) (lf 129756332327052) (lf 129756332327052)) (lf 16980517101)) (node (node (lf 86321394720901) (lf 16107044899) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745411214) (lf 116559910174766) (lf 11745411214) (lf 11745411214)) (node (lf 64327403610181) (lf 134149546344456) (lf 64327403610181) (lf 64327403610181)) (lf 8121147479)) (node (node (lf 14161436819) (lf 95660598984728) (lf 14161436819) (lf 14161436819)) (node (lf 66524279021593) (lf 9298276008120105762874) (lf 66524279021593) (lf 66524279021593)) (node (lf 67626072694811) (lf 118758396592166) (lf 67626072694811) (lf 67626072694811)) (lf 1974465)) (node (node (lf 14698111115) (lf 954848888547016732) (lf 14698111115) (lf 14698111115)) (node (lf 12953559225) (lf 9150666041026793046100) (lf 12953559225) (lf 12953559225)) (node (lf 15638241477) (lf 134153707094086) (lf 15638241477) (lf 15638241477)) (lf 3359031))) (node (node (node (lf 22541666164743) (lf 3309929) (lf 22541666164743) (lf 22541666164743)) (node (lf 127005875314855) (lf 11677319212) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 936856481008582724) (lf 1712209) (lf 1712209)) (lf 13577312605488510992464)) (node (node (lf 13892722831) (lf 8264898028930557345808) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286643) (lf 12885426228) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 118756651761676) (lf 134704470204565) (lf 134704470204565)) (lf 13872496542763149099064)) (node (node (lf 85771907383428) (lf 426008) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648923) (lf 9150666030031676768320) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 129753781469226) (lf 68725987057749) (lf 68725987057749)) (lf 3326217)) (node (node (lf 86322065875085) (lf 7600896313666168111132) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674949) (lf 882780300131205128) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 14496268376) (lf 15503777959) (lf 15503777959)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 188431) (lf 8043735265026314502172) (lf 188431) (lf 188431)) (node (lf 50033081278475) (lf 1044912086343999500) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117020816129425576) (lf 9002983986652628320312) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160329) (lf 1116998268757737516) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438020456222141603906) (lf 115455097012306) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16443662515)) (node (node (lf 114908697059465) (lf 123154966773776) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957911) (lf 1135030259721961524) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 127553281785876) (lf 66526426882133) (lf 66526426882133)) (lf 68727329366077)) (node (node (lf 31337759301641) (lf 14227767320) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738221977629) (lf 123159932829786) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709622460577) (lf 115461069619256) (lf 123709622460577) (lf 123709622460577)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3178841) (lf 9463472261) (lf 9463472261)) (node (lf 4362346521) (lf 1116985074618040360) (lf 4362346521) (lf 4362346521)) (node (lf 14027415693) (lf 1062940778773078054) (lf 14027415693) (lf 14027415693)) (node (lf 62129722712109) (lf 972885277826285636) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 15944059559947) (lf 3441023) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723179) (lf 1008926169741606956) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933972369477) (lf 93467615510536) (lf 48933972369477) (lf 48933972369477)) (lf 136905641320661)) (node (node (lf 3422773267) (lf 1116978477548142616) (lf 3422773267) (lf 3422773267)) (node (lf 31339772715033) (lf 8855301948771138011194) (lf 31339772715033) (lf 31339772715033)) (node (lf 136904298930391) (lf 945837291782946836) (lf 136904298930391) (lf 136904298930391)) (lf 974943)) (node (node (lf 3959644179) (lf 1080987063388209176) (lf 3959644179) (lf 3959644179)) (node (lf 138551351550108) (lf 9150548944137946316878) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990891) (lf 111063828348996) (lf 1990891) (lf 1990891)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 1867944) (lf 9298023796645367906344) (lf 1867944) (lf 1867944)) (node (lf 100949364644900102929465358) (lf 16375513183) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584211047)) (node (node (lf 702640716170477700) (lf 702640708586242064) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 30240126951443) (lf 138550143057966) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995510293) (lf 81373255860236) (lf 51132995510293) (lf 51132995510293)) (lf 7986667575)) (node (node (lf 15944596496389) (lf 360472) (lf 15944596496389) (lf 15944596496389)) (node (lf 136901614297257) (lf 119859653066816) (lf 136901614297257) (lf 136901614297257)) (node (lf 120410684874907) (lf 134151559610406) (lf 120410684874907) (lf 120410684874907)) (lf 3187075)) (node (node (lf 33537051025429) (lf 837755296490618908) (lf 33537051025429) (lf 33537051025429)) (node (lf 614467) (lf 9298140915524447191126) (lf 614467) (lf 614467)) (node (lf 1941733) (lf 129755928952906) (lf 1941733) (lf 1941733)) (lf 3506487))) (node (node (node (lf 79790579942186610048679940) (lf 3260781) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981128999046) (lf 116553870114860) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62128917192721) (lf 1044942872669577284) (lf 62128917192721) (lf 62128917192721)) (lf 1657386792527921232)) (node (node (lf 13892706439) (lf 95667175669776) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299827) (lf 1116998268757737524) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098995421161226388) (lf 134149814779916) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905641238745)) (node (node (lf 954848892909928580) (lf 136347495333912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103366643826858) (lf 119860592590926) (lf 103366643826858) (lf 103366643826858)) (node (lf 12839492374438441861204) (lf 7453367404769078444074) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3326221)) (node (node (lf 103914654638229) (lf 9297996768450533867548) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 74773166784520) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 15570108508) (lf 62129454243881) (lf 62129454243881)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 1319063) (lf 9298113862040845713436) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 846758100181942292) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449976939) (lf 7969876248729490063420) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033385995) (lf 3539321) (lf 5033385995) (lf 5033385995)) (node (lf 58827026571307) (lf 14362001452) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410953392339) (lf 1044953867785855064) (lf 120410953392339) (lf 120410953392339)) (lf 68727597867123)) (node (node (lf 114909770817673) (lf 9150539902853831098384) (lf 114909770817673) (lf 114909770817673)) (node (lf 101167352135846) (lf 113261912113206) (lf 101167352135846) (lf 101167352135846)) (node (lf 66526426882073) (lf 6936777493816350752788) (lf 66526426882073) (lf 66526426882073)) (lf 14020088513050675216444)) (node (node (lf 48929945329673) (lf 16107044888) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311901) (lf 131956428636256) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 129754720993336) (lf 876645) (lf 876645)) (lf 3473695))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 6510092321) (lf 819747494782468136) (lf 6510092321) (lf 6510092321)) (node (lf 15906513093) (lf 93464864456746) (lf 15906513093) (lf 15906513093)) (node (lf 13429788193594314408036) (lf 9003056050843736145988) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 548908) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 1135043453861691436) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 107761266884616) (lf 64327672045651) (lf 64327672045651)) (lf 9298276040563618513108)) (node (node (lf 10134659219) (lf 819747494782369816) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 123157785346106) (lf 35737953542169) (lf 35737953542169)) (node (lf 1117015867454570708) (lf 93469628776486) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 2072825)) (node (node (lf 85232590957988797898440714) (lf 1135039055815114776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516143) (lf 9150593980134220103758) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 13154091076) (lf 7315726437) (lf 7315726437)) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (node (lf 114912858300559) (lf 1062950674377728056) (lf 114912858300559) (lf 114912858300559)) (lf 7449927727)) (node (node (lf 3154255887) (lf 9663873040) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 12214255668) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771155) (lf 93467883945996) (lf 134704738771155) (lf 134704738771155)) (lf 66528440295513)) (node (node (lf 46732801187861) (lf 138546786959384) (lf 46732801187861) (lf 46732801187861)) (node (lf 136351858475176) (lf 138551351017536) (lf 136351858475176) (lf 136351858475176)) (node (lf 14698496154) (lf 101166478721066) (lf 14698496154) (lf 14698496154)) (lf 3285391)) (node (node (lf 51129237020685) (lf 1080949679992504348) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 8855446081551400173658) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 13959397456) (lf 1892455) (lf 1892455)) (lf 3440955))) (node (node (node (lf 9740061028098951421958) (lf 3285391) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57728185999399) (lf 954863182198259756) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271053890756624) (lf 1062958370959122502) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16175145169)) (node (node (lf 44531361898509) (lf 954842291477315600) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864341) (lf 14362001460) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587159) (lf 972854491500707852) (lf 48934106587159) (lf 48934106587159)) (lf 16711884985)) (node (node (lf 1677910023) (lf 927841584031383576) (lf 1677910023) (lf 1677910023)) (node (lf 1548349) (lf 138552290541646) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441811996) (lf 111062620389426) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3522833)) (node (node (lf 720662262378037388) (lf 8265006121918684200988) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 765688908842614796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 134155988795496) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342661))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 270363) (lf 116558702215196) (lf 270363) (lf 270363)) (node (lf 1035945575865442498) (lf 882782499154460684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835915945) (lf 9002857882564526833714) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 79174032212100) (lf 3506545) (lf 79174032212100) (lf 79174032212100)) (node (lf 15637749927) (lf 954865381221548076) (lf 15637749927) (lf 15637749927)) (node (lf 16175079633) (lf 1044946171204460618) (lf 16175079633) (lf 16175079633)) (lf 7852679251)) (node (node (lf 10035172900632860393480) (lf 105562780467216) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11363716799950966136852) (lf 16912449588) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311441649815) (lf 103364025614356) (lf 119311441649815) (lf 119311441649815)) (lf 8389615707)) (node (node (lf 14429642899) (lf 1008908577555300376) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 136353669906516) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 129754318340146) (lf 1843297) (lf 1843297)) (lf 3326229))) (node (node (node (lf 1089541) (lf 3227987) (lf 1089541) (lf 1089541)) (node (lf 87971266216078) (lf 8855446047466539712540) (lf 87971266216078) (lf 87971266216078)) (node (lf 15772377291) (lf 945837291984273428) (lf 15772377291) (lf 15772377291)) (node (lf 8255266891) (lf 972880879779774524) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 129204361715851) (lf 16912449580) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 76974940848136) (lf 133605361377491) (lf 133605361377491)) (lf 66528305913909)) (node (node (lf 936836693155233928) (lf 783712100156669976) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558581) (lf 8043708257722201391158) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900407449987498068) (lf 7231970434992514236436) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 16980484285)) (node (node (lf 84628054252196339615170568) (lf 1008919572671741976) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115557187741) (lf 138555109113976) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 115461338054716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3277149) (lf 1613957) (lf 1613957)) (node (lf 15100813457) (lf 9150404808059149271080) (lf 15100813457) (lf 15100813457)) (node (lf 114362766885004) (lf 14093639762) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175177963) (lf 1098993765584699474) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321394720907) (lf 14227767363) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218677297294) (lf 105564793733166) (lf 96218677297294) (lf 96218677297294)) (node (lf 51133264076869) (lf 9127559176) (lf 51133264076869) (lf 51133264076869)) (lf 1135043461982748884)) (node (node (lf 14161207443) (lf 1080956277062172696) (lf 14161207443) (lf 14161207443)) (node (lf 35737953443865) (lf 8043744288718243676218) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398278219) (lf 108862791794726) (lf 51133398278219) (lf 51133398278219)) (lf 2040033)) (node (node (lf 12550627475) (lf 864776894657429532) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047702560) (lf 9298140914424935563348) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7852564549) (lf 114362497499206) (lf 7852564549) (lf 7852564549)) (lf 3375413))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 96218610196615) (lf 9298113868637915480104) (lf 96218610196615) (lf 96218610196615)) (node (lf 114363102478478) (lf 1062952873400983612) (lf 114363102478478) (lf 114363102478478)) (lf 62129856946257)) (node (node (lf 9731956875) (lf 85771570872336) (lf 9731956875) (lf 9731956875)) (node (lf 133053122240658) (lf 954865381221548084) (lf 133053122240658) (lf 133053122240658)) (node (lf 134704738771141) (lf 108861046964236) (lf 134704738771141) (lf 134704738771141)) (lf 13872496543863466164280)) (node (node (lf 83418980840616371656237060) (lf 1135002771930857496) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124558541550665754) (lf 9298113881832055013440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 118758665027626) (lf 68725718605909) (lf 68725718605909)) (lf 3211529)) (node (node (lf 85837127663781805736280076) (lf 9297978754052024352796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259480481796) (lf 666607518017028104) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 127557442535506) (lf 6912794663) (lf 6912794663)) (lf 3408193)))) (node (node (node (node (lf 90119) (lf 3244363) (lf 90119) (lf 90119)) (node (lf 221207) (lf 136349911810076) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 945832893937762316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 8560136028093227171896) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 12416524425) (lf 927847081589604396) (lf 12416524425) (lf 12416524425)) (node (lf 1728595) (lf 114355585384528) (lf 1728595) (lf 1728595)) (lf 8255332403)) (node (node (lf 10035389081661512712200) (lf 116557896908816) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 93696104730989123407855638) (lf 1080980466318344244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211594469526) (lf 115458653700116) (lf 118211594469526) (lf 118211594469526)) (lf 68727732084845)) (node (node (lf 963870385950048390) (lf 1116998268757737496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860077) (lf 131955757547606) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600452128) (lf 108863999754296) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 4362346525) (lf 92362466754600) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 1062930883168428052) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 7969939303522319876164) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (node (lf 128655344099466) (lf 1117009263874179116) (lf 128655344099466) (lf 128655344099466)) (node (lf 8929206034056095482002) (lf 6789068426640514777096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 112434528969722038816768052)) (node (node (lf 1812111379) (lf 10469212184) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558569) (lf 7600923351756606799930) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691900407449987481624) (lf 7969876226739257507860) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 1007727)) (node (node (lf 1946378259) (lf 1008923970718318616) (lf 1946378259) (lf 1946378259)) (node (lf 138551351550138) (lf 8043744299713359953998) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876163) (lf 129754989428796) (lf 1876163) (lf 1876163)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 8265006128515753967656) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 15838576703) (lf 1695823) (lf 1695823)) (lf 16980484325)) (node (node (lf 9731940485) (lf 16107044931) (lf 9731940485) (lf 9731940485)) (node (lf 96218677297294) (lf 123156980039726) (lf 96218677297294) (lf 96218677297294)) (node (lf 48933972254741) (lf 6936804508817045258248) (lf 48933972254741) (lf 48933972254741)) (lf 8121147447)) (node (node (lf 1220629) (lf 3490021400) (lf 1220629) (lf 1220629)) (node (lf 94300641436780481776877592) (lf 113262583201856) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 104576584825608357357961290) (lf 11140825126) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1843393)) (node (node (lf 14698373275) (lf 1008892084880769052) (lf 14698373275) (lf 14698373275)) (node (lf 106115490054304) (lf 9298239993616737894484) (lf 106115490054304) (lf 106115490054304)) (node (lf 1908965) (lf 114362765934666) (lf 1908965) (lf 1908965)) (lf 3408183))) (node (node (node (lf 13745036271621) (lf 3178861) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617059360903) (lf 100059182432300) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 945863680263340100) (lf 62128917192783) (lf 62128917192783)) (lf 1657386792662171752)) (node (node (lf 11745222795) (lf 9297915697060171284496) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 954868679756480564) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098997070630109380) (lf 9395994636) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16712114409)) (node (node (lf 954848892909928580) (lf 113254932578328) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 9298276011418640646208) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767837) (lf 134151828045866) (lf 53332555767837) (lf 53332555767837)) (lf 3178765)) (node (node (lf 103914386186389) (lf 8264979100320919928860) (lf 103914386186389) (lf 103914386186389)) (node (lf 14295801989) (lf 909801897895477256) (lf 14295801989) (lf 14295801989)) (node (lf 127558852591782) (lf 127557845188696) (lf 127558852591782) (lf 127558852591782)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 778263) (lf 8265096193911231774748) (lf 778263) (lf 778263)) (node (lf 12175328519692063694914) (lf 1062926485121916940) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465768) (lf 1062950674377703480) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5033271307) (lf 3424633) (lf 5033271307) (lf 5033271307)) (node (lf 1044936279962468488) (lf 1135012667535654956) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102157552558725185994768402) (lf 1044950569250971730) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16309182643)) (node (node (lf 88520417976457) (lf 131951059927056) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 1135039055815114804) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 129752305074196) (lf 48934106603545) (lf 48934106603545)) (lf 68727329235005)) (node (node (lf 48929945346057) (lf 14362001432) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723839311925) (lf 131956025983066) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101206689) (lf 118759604551736) (lf 15101206689) (lf 15101206689)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3211609) (lf 10000343173) (lf 10000343173)) (node (lf 6509830169) (lf 95668786282536) (lf 6509830169) (lf 6509830169)) (node (lf 15906463941) (lf 11409285162) (lf 15906463941) (lf 15906463941)) (node (lf 68726792478765) (lf 9002983993249698086980) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740152582155) (lf 3506559) (lf 24740152582155) (lf 24740152582155)) (node (lf 59926403964941) (lf 1080987063388209196) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610195) (lf 97865662087176) (lf 64327403610195) (lf 64327403610195)) (lf 139104664576213)) (node (node (lf 5570256915) (lf 1134992876326060056) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136297) (lf 9150449853951027707962) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930389) (lf 9002956945263654748180) (lf 136904298930389) (lf 136904298930389)) (lf 909407)) (node (node (lf 6107127827) (lf 1117015860944044056) (lf 6107127827) (lf 6107127827)) (node (lf 532543) (lf 9298122896727891165262) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 114362363281476) (lf 1990851) (lf 1990851)) (lf 3408175))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 15302197380) (lf 113260972589096) (lf 15302197380) (lf 15302197380)) (node (lf 100949364644900102929432590) (lf 909824987639660594) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7584211023)) (node (node (lf 1171471) (lf 79168327057424) (lf 1171471) (lf 1171471)) (node (lf 63225610018867) (lf 9298113871936450363438) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327672045589) (lf 6789068428839538032652) (lf 64327672045589) (lf 64327672045589)) (lf 2039929)) (node (node (lf 29139004497941) (lf 116553870049304) (lf 29139004497941) (lf 29139004497941)) (node (lf 136902151184553) (lf 123158187999296) (lf 136902151184553) (lf 136902151184553)) (node (lf 14698561738) (lf 7305739406784581795878) (lf 14698561738) (lf 14698561738)) (lf 3195139)) (node (node (lf 51129237069845) (lf 864776894657495068) (lf 51129237069845) (lf 51129237069845)) (node (lf 680003) (lf 8855446079352376918102) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 134153975529546) (lf 16443547845) (lf 16443547845)) (lf 3326265))) (node (node (node (lf 9739988966106397196292) (lf 3309933) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981531652230) (lf 123151745187884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1513271053890756686) (lf 1062957271447494724) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16175177961)) (node (node (lf 13892968591) (lf 819734300642934800) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 1135012667535654964) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098997070629994644) (lf 6936804511016068513804) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 136905641107641)) (node (node (lf 116558702747780) (lf 138546787024920) (lf 116558702747780) (lf 116558702747780)) (node (lf 103366643826842) (lf 123159127523406) (lf 103366643826842) (lf 103366643826842)) (node (lf 12839366271999406669852) (lf 101167015591986) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3375377)) (node (node (lf 103914654638221) (lf 105563585773596) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834057990151) (lf 1062924286098661384) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642341) (lf 15838576732) (lf 66528037642341) (lf 66528037642341)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3260753) (lf 1138823) (lf 1138823)) (node (lf 1319055) (lf 8043744272225569259548) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 882786897200971796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255283307) (lf 9002893916859104002108) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 14630469676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092925651) (lf 1062968266563772504) (lf 133605092925651) (lf 133605092925651)) (lf 66528306159669)) (node (node (lf 720655664502898824) (lf 9298113855443775946768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101167352135830) (lf 116560447045686) (lf 101167352135830) (lf 101167352135830)) (node (lf 66526963769429) (lf 6936804515414115024916) (lf 66526963769429) (lf 66526963769429)) (lf 14020088513050138345532)) (node (node (lf 48932092846101) (lf 16643981336) (lf 48932092846101) (lf 48932092846101)) (node (lf 33538661785629) (lf 136354475212896) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 134152767569976) (lf 942181) (lf 942181)) (lf 3490079))) (node (node (node (lf 1155205) (lf 3490139) (lf 1155205) (lf 1155205)) (node (lf 10805813393) (lf 11274715176) (lf 10805813393) (lf 10805813393)) (node (lf 14027366541) (lf 1062942977796333610) (lf 14027366541) (lf 14027366541)) (node (lf 13429734148749317144620) (lf 9003074065242245660740) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652990688889487364) (lf 426019) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 819750793317351470) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995624981) (lf 111059801817096) (lf 51132995624981) (lf 51132995624981)) (lf 1135043461982863588)) (node (node (lf 10403094675) (lf 864783491727163416) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 131953878499386) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354006221012) (lf 97867675353126) (lf 136354006221012) (lf 136354006221012)) (lf 2072817)) (node (node (lf 10537361555) (lf 7084306414808068325404) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 9298167932724164952142) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 127556503011396) (lf 7852597349) (lf 7852597349)) (lf 3522863))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 131952670539816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858267791) (lf 1098979471933300792) (lf 114912858267791) (lf 114912858267791)) (lf 7449731119)) (node (node (lf 5301739535) (lf 1008885487810838544) (lf 5301739535) (lf 5301739535)) (node (lf 133603213631667) (lf 1008906378532012084) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311307530389) (lf 97865930522636) (lf 119311307530389) (lf 119311307530389)) (lf 66528306077785)) (node (node (lf 83418980732527781374738436) (lf 95661001654296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261800) (lf 7896134310629814681664) (lf 136352328261800) (lf 136352328261800)) (node (lf 120410617757850) (lf 103365502009386) (lf 120410617757850) (lf 120410617757850)) (lf 3293443)) (node (node (lf 51131384569877) (lf 1134992876326256668) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 9298167939321234718810) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 127557308317776) (lf 7449944167) (lf 7449944167)) (lf 3473723))) (node (node (node (lf 9740061028098951421956) (lf 3375473) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 1116992771199516716) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206735) (lf 936859779543466058) (lf 15101206735) (lf 15101206735)) (lf 132506990739664)) (node (node (lf 44531361898505) (lf 1080943082922737680) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325524299797) (lf 14630469684) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 91269397528596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136904835801273)) (node (node (lf 3691192343) (lf 1008906378532012056) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026805) (lf 117661971955796) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 114361155321906) (lf 794719) (lf 794719)) (lf 3391763)) (node (node (lf 846764701413228692) (lf 8855301932278463594524) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12027736550504384708614) (lf 9396019212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 134156257230956) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 270359) (lf 119857237147676) (lf 270359) (lf 270359)) (node (lf 963883583311200390) (lf 891789698409218060) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789388457) (lf 7231970454783723536440) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92368171745412) (lf 3539313) (lf 92368171745412) (lf 92368171745412)) (node (lf 101716168335497) (lf 1008908577555300396) (lf 101716168335497) (lf 101716168335497)) (node (lf 15101206673) (lf 1062960569982378058) (lf 15101206673) (lf 15101206673)) (lf 7852679219)) (node (node (lf 10035389073414974177288) (lf 8265006115321614434320) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1499191) (lf 1008919572671742004) (lf 1499191) (lf 1499191)) (node (lf 118761685926086) (lf 107762072190996) (lf 118761685926086) (lf 118761685926086)) (lf 8389615675)) (node (node (lf 12282159239) (lf 12885426200) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555800657) (lf 134152364916786) (lf 53332555800657) (lf 53332555800657)) (lf 3375385))) (node (node (node (lf 872488965) (lf 3277139) (lf 872488965) (lf 872488965)) (node (lf 1318945) (lf 9298167905236374257692) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 972858889748545556) (lf 14698504331) (lf 14698504331)) (node (lf 7181262891) (lf 8560262131081817030716) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 102266259726474) (lf 1008919572671741996) (lf 102266259726474) (lf 102266259726474)) (node (lf 120410953375891) (lf 6789032397843495747592) (lf 120410953375891) (lf 120410953375891)) (lf 68727329169461)) (node (node (lf 936836693155217544) (lf 85765396856856) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772813353) (lf 9150593966940080570422) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210438565912) (lf 7969840197942238478356) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 139104664527037)) (node (node (lf 84628054252200188107210760) (lf 1008922871206674456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139101174472891) (lf 8265096221399022469198) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 118759872987196) (lf 1892581) (lf 1892581)) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3293533) (lf 1006706695) (lf 1006706695)) (node (lf 1008911880453062800) (lf 102265856147496) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129756332376204) (lf 14496292952) (lf 129756332376204) (lf 129756332376204)) (node (lf 16980484331) (lf 1098997064119582808) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940491) (lf 15033172003) (lf 9731940491) (lf 9731940491)) (node (lf 11745444006) (lf 7600923345159537033262) (lf 11745444006) (lf 11745444006)) (node (lf 64327672078421) (lf 127552476479496) (lf 64327672078421) (lf 64327672078421)) (lf 8121147507)) (node (node (lf 12013756563) (lf 1116985074618007576) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 8265105217603160948794) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398278171) (lf 114360350015526) (lf 51133398278171) (lf 51133398278171)) (lf 2040001)) (node (node (lf 14698111123) (lf 10469343260) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047669792) (lf 9150593983432754987092) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906709733) (lf 13288308806) (lf 15906709733) (lf 15906709733)) (lf 3391797))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005338443943) (lf 9150593959243499175976) (lf 127005338443943) (lf 127005338443943)) (node (lf 114363102445710) (lf 891820484734795844) (lf 114363102445710) (lf 114363102445710)) (lf 62129856913489)) (node (node (lf 9731956871) (lf 7084306408210998558736) (lf 9731956871) (lf 9731956871)) (node (lf 133053390676114) (lf 1080966172666970164) (lf 133053390676114) (lf 133053390676114)) (node (lf 119311307415701) (lf 114358605185036) (lf 119311307415701) (lf 119311307415701)) (lf 13872496543863466033208)) (node (node (lf 117108525670547) (lf 100059182432280) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 8043744292016778559552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 11409260586) (lf 51133398294557) (lf 51133398294557)) (lf 3260681)) (node (node (lf 85837127663780156267462668) (lf 7084387479601361141788) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 9127321608) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 129756465823826) (lf 15638257863) (lf 15638257863)) (lf 3440961)))) (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (node (lf 221199) (lf 138548935098396) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 972854491702034444) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 8707709980683172020280) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1006739467) (lf 3342709) (lf 1006739467) (lf 1006739467)) (node (lf 15637881001) (lf 954868679756480556) (lf 15637881001) (lf 15637881001)) (node (lf 50033618214931) (lf 1062963868517261392) (lf 50033618214931) (lf 50033618214931)) (lf 7718199347)) (node (node (lf 79724190736521) (lf 117657408552976) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 1008926169741606964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 118757188632596) (lf 1777753) (lf 1777753)) (lf 68727732019293)) (node (node (lf 13745439023113) (lf 1135012667535654936) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 136353804124246) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738332016672) (lf 111063023042616) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244315))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 6509830173) (lf 864783491727196200) (lf 6509830173) (lf 6509830173)) (node (lf 14027415749) (lf 882796792805621798) (lf 14027415749) (lf 14027415749)) (node (lf 1941613) (lf 945863680062013508) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944579064422538) (lf 1135023662652096556) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1744981) (lf 6936642379230459625480) (lf 1744981) (lf 1744981)) (lf 112434676543674628493180980)) (node (node (lf 3422724115) (lf 1008892084880637976) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 7822284280641524072506) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509781) (lf 9002893894868871446548) (lf 123709622509781) (lf 123709622509781)) (lf 1007711)) (node (node (lf 3959660571) (lf 1117010363385823256) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730652) (lf 8265105228598277226574) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925351) (lf 134153036005436) (lf 1925351) (lf 1925351)) (lf 3391789))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 15369314437) (lf 8855301938875533361192) (lf 15369314437) (lf 15369314437)) (node (lf 44535523139655) (lf 15838576735) (lf 44535523139655) (lf 44535523139655)) (lf 1135039063399416036)) (node (node (lf 10537279629) (lf 16912449571) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 131953073193006) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 7969840191345168711688) (lf 64327403610133) (lf 64327403610133)) (lf 7986896951)) (node (node (lf 15944596496403) (lf 100059182366744) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288719529) (lf 116561118134336) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357961242) (lf 127554489745446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1135043461647171776)) (node (node (lf 1286173) (lf 1116978477548273692) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 8265123247394833252438) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 118760812511306) (lf 16443613413) (lf 16443613413)) (lf 3424567))) (node (node (node (lf 22541129293829) (lf 3195245) (lf 22541129293829) (lf 22541129293829)) (node (lf 127005875364007) (lf 105557411659820) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 972885278027612228) (lf 53331750412305) (lf 53331750412305)) (lf 1657386792662171728)) (node (node (lf 13892706443) (lf 9664036880) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 1008911876090232884) (lf 64325255864371) (lf 64325255864371)) (node (lf 972894631594852500) (lf 127552744914956) (lf 972894631594852500) (lf 972894631594852500)) (lf 16712114393)) (node (node (lf 116558702747794) (lf 123151745187864) (lf 116558702747794) (lf 116558702747794)) (node (lf 102816351084699) (lf 116562057658446) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 6936804527508742930474) (lf 68725987057693) (lf 68725987057693)) (lf 3244301)) (node (node (lf 103914386186381) (lf 8855274910680699322396) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543813) (lf 936823495659749384) (lf 15369543813) (lf 15369543813)) (node (lf 1908841) (lf 129756868477016) (lf 1908841) (lf 1908841)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 8855392004271011168284) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 9932627988) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621449384) (lf 1098979471933538360) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 13825065004) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 1062964968028889170) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 134156727763122)) (node (node (lf 114908697043081) (lf 136349106503696) (lf 114908697043081) (lf 114908697043081)) (node (lf 100617327796375) (lf 105565330604086) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 134150351650836) (lf 66526963769431) (lf 66526963769431)) (lf 68726792364093)) (node (node (lf 18143619751945) (lf 14630469656) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738221912093) (lf 136354072559706) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709555343520) (lf 12348784696) (lf 123709555343520) (lf 123709555343520)) (lf 3359007))) (node (node (node (lf 1122437) (lf 3227993) (lf 1122437) (lf 1122437)) (node (lf 4362346513) (lf 7600842277067709333544) (lf 4362346513) (lf 4362346513)) (node (lf 13624713357) (lf 882798991828877354) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930605) (lf 1098986069003305028) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944059559941) (lf 3539327) (lf 15944059559941) (lf 15944059559941)) (node (lf 59927477723149) (lf 1117015860944044076) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933972369429) (lf 101164197019656) (lf 48933972369429) (lf 48933972369429)) (lf 139104933028053)) (node (node (lf 5570453523) (lf 92361929850904) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 9298023806540972556346) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867454570708) (lf 972858889547218964) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 909375)) (node (node (lf 6107127819) (lf 1135030259721961496) (lf 6107127819) (lf 6107127819)) (node (lf 516155) (lf 8265123242996786741326) (lf 516155) (lf 516155)) (node (lf 1089999768121016514) (lf 115461874925636) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3440943))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 15302197380) (lf 116559507521576) (lf 15302197380) (lf 15302197380)) (node (lf 100949364644899552838074382) (lf 909828286174543928) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584210991)) (node (node (lf 1140973579) (lf 819734300642705424) (lf 1140973579) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 8265105211006091182126) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 7969660049559096819724) (lf 64327135043605) (lf 64327135043605)) (lf 66528440393833)) (node (node (lf 46731190542357) (lf 123151745122328) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532897448) (lf 131954281152576) (lf 105565532897448) (lf 105565532897448)) (node (lf 120410617757850) (lf 846767995585265702) (lf 120410617757850) (lf 120410617757850)) (lf 3219847)) (node (node (lf 18143888187405) (lf 10469408796) (lf 18143888187405) (lf 18143888187405)) (node (lf 1614019) (lf 9150593984532266614870) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 115462680232016) (lf 2007269) (lf 2007269)) (lf 3359035))) (node (node (node (lf 9740061023700435124228) (lf 3342701) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 138546787024940) (lf 1384489) (lf 1384489)) (node (lf 1513262256791076880) (lf 909835982755938374) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 132507057856721)) (node (node (lf 1187857) (lf 864770297587728400) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 13825065012) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 828739303424589836) (lf 1761367) (lf 1761367)) (lf 16712016089)) (node (node (lf 1237015) (lf 864791188308672536) (lf 1237015) (lf 1237015)) (node (lf 103366643761306) (lf 131955220676686) (lf 103366643761306) (lf 103366643761306)) (node (lf 12839492374438441861148) (lf 103366038880306) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3457297)) (node (node (lf 103914386137229) (lf 7600923335263932383260) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736550504854511682) (lf 666609717040283660) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454227497) (lf 16375513180) (lf 62129454227497) (lf 62129454227497)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 1269911) (lf 8265123215508996046876) (lf 1269911) (lf 1269911)) (node (lf 14698537163) (lf 891794096455729172) (lf 14698537163) (lf 14698537163)) (node (lf 7315742795) (lf 891816086486958140) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 15033172012) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 118211795902611) (lf 127550328922204) (lf 118211795902611) (lf 118211795902611)) (lf 68727597867109)) (node (node (lf 7674566190327676371080) (lf 8265105194513416765456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101167352037526) (lf 123157516910646) (lf 101167352037526) (lf 101167352037526)) (node (lf 53332287332377) (lf 7969822183543728963604) (lf 53332287332377) (lf 53332287332377)) (lf 14020088509751603462204)) (node (node (lf 48932092846089) (lf 16912449560) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570810925) (lf 138553498501216) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 107764756545596) (lf 876647) (lf 876647)) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (node (lf 12953329821) (lf 954855485616848936) (lf 12953329821) (lf 12953329821)) (node (lf 15906513037) (lf 13154115652) (lf 15906513037) (lf 15906513037)) (node (lf 13429788193594314407980) (lf 9003074071839315427408) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652997286160605194) (lf 12885426211) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11142328850567594852366) (lf 11677368366) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 114358336749576) (lf 64327135158341) (lf 64327135158341)) (lf 1135043461982863572)) (node (node (lf 12013707411) (lf 11274616856) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 136351925076026) (lf 31339638497305) (lf 31339638497305)) (node (lf 136354476007638) (lf 101166210285606) (lf 136354476007638) (lf 136354476007638)) (lf 2072801)) (node (node (lf 10537361547) (lf 92369446043676) (lf 10537361547) (lf 10537361547)) (node (lf 11806208975238779568160) (lf 9298276019115222040654) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 129755526299716) (lf 7047258181) (lf 7047258181)) (lf 3162419))) (node (node (node (lf 13355901063) (lf 3260771) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 136350717116456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 882808887433527356) (lf 113813078204559) (lf 113813078204559)) (lf 110620845065368920025317422)) (node (node (lf 5301723147) (lf 1116971880478343184) (lf 5301723147) (lf 5301723147)) (node (lf 133603213598867) (lf 1080963973643681844) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319301) (lf 101164465455116) (lf 134704470319301) (lf 134704470319301)) (lf 66528306077753)) (node (node (lf 83418980840616371656237074) (lf 819750793317302296) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1531963) (lf 8043708263219759530048) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 107763548586026) (lf 53332555817045) (lf 53332555817045)) (lf 3326211)) (node (node (lf 51131384569869) (lf 6863008536317934354460) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 9298239996915272777818) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 129756331606096) (lf 7986815079) (lf 7986815079)) (lf 3506491))) (node (node (node (lf 92918464454791) (lf 3441009) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999369) (lf 1135007169977434156) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948559) (lf 945866978798223434) (lf 16174948559) (lf 16174948559)) (lf 1990771)) (node (node (lf 18143082815497) (lf 1134986279256490000) (lf 18143082815497) (lf 18143082815497)) (node (lf 11363464596172608782356) (lf 15033172020) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 103367511432038939215052822) (lf 93468420816916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1121530463204868280)) (node (node (lf 5838675991) (lf 1080963973643681816) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 119860995244116) (lf 35738222026797) (lf 35738222026797)) (node (lf 778331) (lf 118759201898546) (lf 778331) (lf 778331)) (lf 3195157)) (node (node (lf 846764701413228684) (lf 9150449837458353291292) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98531217821735768159698950) (lf 801717705861644300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004648) (lf 6936804531906789441586) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 270351) (lf 123155772080156) (lf 270351) (lf 270351)) (node (lf 1035941177349128326) (lf 909804096918732812) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835899561) (lf 7969840217733447778360) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92368641532038) (lf 3178869) (lf 92368641532038) (lf 92368641532038)) (node (lf 128105521160359) (lf 1116994970222805036) (lf 128105521160359) (lf 128105521160359)) (node (lf 16174948497) (lf 945870277333106768) (lf 16174948497) (lf 16174948497)) (lf 7986896979)) (node (node (lf 10035389081661512728588) (lf 9150449830861283524624) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339772796967) (lf 981901273039798324) (lf 31339772796967) (lf 31339772796967)) (node (lf 118761685926038) (lf 111060607123476) (lf 118761685926038) (lf 118761685926038)) (lf 8255135803)) (node (node (lf 14429642887) (lf 1008911876090232856) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 119861129461846) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944728738600517712) (lf 103366441533496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424537))) (node (node (node (lf 1409359877) (lf 3293523) (lf 1409359877) (lf 1409359877)) (node (lf 2214830105) (lf 9298239962830412316700) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 81370236551188) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 8707836083671761879100) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 128655344124075) (lf 981901273039798316) (lf 128655344124075) (lf 128655344124075)) (node (lf 8929188018558074372242) (lf 7231754255613330292744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 112434676557187077582389332)) (node (node (lf 1204243) (lf 837755296490422296) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 9150666024534118629430) (lf 31339772813337) (lf 31339772813337)) (node (lf 103972048137830297584173080) (lf 9002857866071852417044) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 139104597409980)) (node (node (lf 84628054252200188107194376) (lf 1117009263874179096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 139100906021021) (lf 9150539936938691559502) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 12617220156) (lf 1925349) (lf 1925349)) (lf 3162411))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 319523) (lf 7822257249148155150376) (lf 319523) (lf 319523)) (node (lf 129755929673868) (lf 15570108479) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 9003074085033454960744) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246859) (lf 15033172035) (lf 10537246859) (lf 10537246859)) (node (lf 11745443982) (lf 113261375242286) (lf 11745443982) (lf 11745443982)) (node (lf 51133264076821) (lf 129751499767816) (lf 51133264076821) (lf 51133264076821)) (lf 8121147495)) (node (node (lf 14161240211) (lf 1134999473395925016) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 9298167921729048674362) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398212635) (lf 115459861659686) (lf 51133398212635) (lf 51133398212635)) (lf 1974497)) (node (node (lf 12550627467) (lf 927827290380140572) (lf 12550627467) (lf 12550627467)) (node (lf 106115557171361) (lf 9298167936022699835476) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443580645) (lf 129755660517446) (lf 16443580645) (lf 16443580645)) (lf 3424565))) (node (node (node (lf 22541129293831) (lf 3228009) (lf 22541129293831) (lf 22541129293831)) (node (lf 100616656707719) (lf 9150666016837537234984) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813011087502) (lf 909834883244310596) (lf 113813011087502) (lf 113813011087502)) (lf 62129722695761)) (node (node (lf 11745239183) (lf 92368640737296) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322962) (lf 1135009369000722484) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134704738771093) (lf 115458116829196) (lf 134704738771093) (lf 134704738771093)) (lf 13872496543862660726840)) (node (node (lf 117108525670533) (lf 105557411659800) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648939) (lf 9150593972437638709312) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 127554758180906) (lf 68725718605853) (lf 68725718605853)) (lf 3293449)) (node (node (lf 85837127663781805736230924) (lf 102265050841116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565910645915652) (lf 9127583752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 134154512400466) (lf 15638257831) (lf 15638257831)) (lf 3473729)))) (node (node (node (node (lf 155659) (lf 3342667) (lf 155659) (lf 155659)) (node (lf 778267) (lf 8265069172313467502620) (lf 778267) (lf 778267)) (node (lf 58829979639883) (lf 76972190040076) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110461608) (lf 9002857885863061717048) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 15637749897) (lf 1008911876090232876) (lf 15637749897) (lf 15637749897)) (node (lf 63228026183699) (lf 972892974609006674) (lf 63228026183699) (lf 63228026183699)) (lf 16443662547)) (node (node (lf 114908697059469) (lf 119856431841296) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957927) (lf 1080987063388209204) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 9932865556) (lf 53332287348821) (lf 53332287348821)) (lf 68727329366109)) (node (node (lf 48929945346069) (lf 13825064984) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738221977645) (lf 138552827412566) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101272273) (lf 114361557975096) (lf 15101272273) (lf 15101272273)) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 2214797329) (lf 11274649640) (lf 2214797329) (lf 2214797329)) (node (lf 15906513099) (lf 91265841201190) (lf 15906513099) (lf 15906513099)) (node (lf 68727060930667) (lf 9002956971651933814852) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 1008923970718318636) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133264076883) (lf 91268592222216) (lf 51133264076883) (lf 51133264076883)) (lf 112434676557187076642734132)) (node (node (lf 5570207763) (lf 1080949679992307736) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 8265006138411358617658) (lf 66524816023607) (lf 66524816023607)) (node (lf 136903762043093) (lf 7969939277134040809492) (lf 136903762043093) (lf 136903762043093)) (lf 974959)) (node (node (lf 6107144219) (lf 1008926169741606936) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 8855401038958056620110) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990887) (lf 108864805060676) (lf 1990887) (lf 1990887)) (lf 3457325))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 1376388) (lf 9150449844055423057960) (lf 1376388) (lf 1376388)) (node (lf 44535523139599) (lf 16375513151) (lf 44535523139599) (lf 44535523139599)) (lf 7584211051)) (node (node (lf 10537246853) (lf 16912449603) (lf 10537246853) (lf 10537246853)) (node (lf 32439284441139) (lf 136351119769646) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 9002983960264349253640) (lf 64327672045637) (lf 64327672045637)) (lf 7986798647)) (node (node (lf 29138736029715) (lf 105557411594264) (lf 29138736029715) (lf 29138736029715)) (node (lf 136902151184567) (lf 117660629778496) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 129753513033766) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162371)) (node (node (lf 15944730714125) (lf 1134992876326191132) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 9150566962934502342742) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 13556744266) (lf 15906676933) (lf 15906676933)) (lf 3473719))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035923583082487942) (lf 426028) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62127843434513) (lf 107758515617860) (lf 62127843434513) (lf 62127843434513)) (lf 1657386792662138960)) (node (node (lf 11745222791) (lf 1008885487811002384) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834773) (lf 1080969471201902644) (lf 33538661834773) (lf 33538661834773)) (node (lf 9002984002601856041108) (lf 129751768203276) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712114361)) (node (node (lf 116558232961156) (lf 131948911951896) (lf 116558232961156) (lf 116558232961156)) (node (lf 846779546229620890) (lf 117661569302606) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725718556701) (lf 7453331375972059414570) (lf 68725718556701) (lf 68725718556701)) (lf 3293453)) (node (node (lf 88521223348365) (lf 9150422815860589019164) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 972852292678778888) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642343) (lf 134154915053656) (lf 66528037642343) (lf 66528037642343)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 1319067) (lf 9150539909450900865052) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 9932890132) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 9003074058645175894072) (lf 1925227) (lf 1925227))) (node (node (lf 2885902347) (lf 3506553) (lf 2885902347) (lf 2885902347)) (node (lf 32438747504683) (lf 14227767340) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 118753631895640) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2007157)) (node (node (lf 114909770817677) (lf 138548129792016) (lf 114909770817677) (lf 114909770817677)) (node (lf 828762948696850582) (lf 9150449851752004452406) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332287348761) (lf 6789203541226405904404) (lf 53332287348761) (lf 53332287348761)) (lf 14020088513050675347516)) (node (node (lf 31337759285257) (lf 15033171992) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311917) (lf 138553095848026) (lf 68723839311917) (lf 68723839311917)) (node (lf 843877) (lf 127555697705016) (lf 843877) (lf 843877)) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 6509830161) (lf 7822203205952626606120) (lf 6509830161) (lf 6509830161)) (node (lf 15906463885) (lf 909820589593149482) (lf 15906463885) (lf 15906463885)) (node (lf 68726792429613) (lf 8707908145663846449220) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 24740957921293) (lf 360483) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351139265865949196) (lf 1135030259721961516) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 51132995625029) (lf 103363220307976) (lf 51132995625029) (lf 51132995625029)) (lf 136905641205973)) (node (node (lf 82814444134824463330082835) (lf 92362466721816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953542185) (lf 116560715481146) (lf 35737953542185) (lf 35737953542185)) (node (lf 123159866687700) (lf 9002983966861419020308) (lf 123159866687700) (lf 123159866687700)) (lf 14093861976347205419070)) (node (node (lf 6107389979) (lf 1117024657037197336) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 8855419053356566134862) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 118760409858116) (lf 1876069) (lf 1876069)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 1867908) (lf 119858042454056) (lf 1867908) (lf 1867908)) (node (lf 114912858300615) (lf 101161445851192) (lf 114912858300615) (lf 114912858300615)) (lf 7449960527)) (node (node (lf 1140973575) (lf 864770297587499024) (lf 1140973575) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 864791188308672564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311307530437) (lf 91268860657676) (lf 119311307530437) (lf 119311307530437)) (lf 66528440393785)) (node (node (lf 46732801155093) (lf 136347495268376) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261814) (lf 136352327729216) (lf 136352328261814) (lf 136352328261814)) (node (lf 14698561690) (lf 97867943788586) (lf 14698561690) (lf 14698561690)) (lf 3227907)) (node (node (lf 33537050976269) (lf 954848888547082268) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 9298167937122211463254) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 118761215164496) (lf 1876165) (lf 1876165)) (lf 3391803))) (node (node (node (lf 9740061028098481635332) (lf 3211631) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31338833174537) (lf 12214255660) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513271052884099088) (lf 108858027245638) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16175177937)) (node (node (lf 9346855575561) (lf 9664102416) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524332597) (lf 14227767348) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106587207) (lf 7969840193544191967244) (lf 48934106587207) (lf 48934106587207)) (lf 16712016057)) (node (node (lf 1677910035) (lf 12214255640) (lf 1677910035) (lf 1677910035)) (node (lf 102816283967642) (lf 136353267253326) (lf 102816283967642) (lf 102816283967642)) (node (lf 12839492372788973043740) (lf 107764085456946) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3490065)) (node (node (lf 6936696433977169445004) (lf 7822284264148849655836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027664488512300269574) (lf 747674510333100044) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642281) (lf 129757942218856) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3162451) (lf 1204363) (lf 1204363)) (node (lf 1269903) (lf 8855419025868775440412) (lf 1269903) (lf 1269903)) (node (lf 15772278987) (lf 909808494965243924) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 7969930291925018607676) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532267569981440010) (lf 16107044908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605361361107) (lf 129749620613212) (lf 133605361361107) (lf 133605361361107)) (lf 68727597867093)) (node (node (lf 936828446616682632) (lf 756690501989793816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 100617260679318) (lf 131953610063926) (lf 100617260679318) (lf 100617260679318)) (node (lf 66526426865689) (lf 828743701471100948) (lf 66526426865689) (lf 66526426865689)) (lf 16980549869)) (node (node (lf 84626873552489231146975240) (lf 963883575726948376) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570810909) (lf 136355548954736) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 111063291478076) (lf 942183) (lf 942183)) (lf 3162407))) (node (node (node (lf 1220741) (lf 3195229) (lf 1220741) (lf 1220741)) (node (lf 15100813469) (lf 7084369471799921393704) (lf 15100813469) (lf 15100813469)) (node (lf 15906414733) (lf 13288333382) (lf 15906414733) (lf 15906414733)) (node (lf 13429788191944845590572) (lf 972892974407680082) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997285959254020) (lf 12885450816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11142328850567594819598) (lf 954858784151732270) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 115457848393736) (lf 46734814781461) (lf 46734814781461)) (lf 1117027414004498644)) (node (node (lf 14161191059) (lf 963862685005709336) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 138550948364346) (lf 66524279119913) (lf 66524279119913)) (node (lf 136354476007636) (lf 103365233573926) (lf 136354476007636) (lf 136354476007636)) (lf 2072769)) (node (node (lf 12550643867) (lf 9150341751067296202780) (lf 12550643867) (lf 12550643867)) (node (lf 1441187619047702584) (lf 8265123246295321624660) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 134153572876356) (lf 7852630117) (lf 7852630117)) (lf 3309875))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 138549740404776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114363102478534) (lf 909830485197799484) (lf 114363102478534) (lf 114363102478534)) (lf 1974385)) (node (node (lf 5301723143) (lf 6198808649475800924176) (lf 5301723143) (lf 5301723143)) (node (lf 102266796662930) (lf 1116992771199516724) (lf 102266796662930) (lf 102266796662930)) (node (lf 117112149942421) (lf 103363488743436) (lf 117112149942421) (lf 117112149942421)) (lf 66528305946681)) (node (node (lf 83418980840614172431630340) (lf 11677319192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064487979) (lf 8265069192104676802624) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 108863060230186) (lf 68725987057755) (lf 68725987057755)) (lf 3350935)) (node (node (lf 85835946946058649289785356) (lf 100066027552796) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459221260487139394) (lf 9298240000213807661152) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274567) (lf 134154378182736) (lf 7047274567) (lf 7047274567)) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 3457393) (lf 92918464454789) (lf 92918464454789)) (node (lf 12416524455) (lf 12482723884) (lf 12416524455) (lf 12416524455)) (node (lf 14027448465) (lf 972888576562495562) (lf 14027448465) (lf 14027448465)) (lf 7986913395)) (node (node (lf 44531361882121) (lf 100065222246416) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716799950966136882) (lf 16107044916) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441748167) (lf 97866467393556) (lf 119311441748167) (lf 119311441748167)) (lf 8389615731)) (node (node (lf 5838921751) (lf 1116992771199516696) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 123159530176596) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 11946131506) (lf 778327) (lf 778327)) (lf 3277077)) (node (node (lf 846763051944411276) (lf 9298023790048298139676) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127008023109831) (lf 828739303625916428) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044840) (lf 9002839868166017318962) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p30427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6c254440b87ae102a7b5c5d11dd13da62ea8ef89ecf171c35d4f6583423d8e4268787912a1e1a7b0c02f07c93d7e0b08f5d9e1e0f927adc5af0d7520be429882e8f9b22543e64f5980de32d27abc6ab07ca3d563fb888a9ea704b42534f518f02222a205c05f0bd2102a7a7c0ef01d600821f2c3cd07c916262bd85889a57343c6d381d719d534a669584b3099a13246944d2b9e9e130425e8d2a9e9f34bc26a8e2a86630f6c1984f4d81ce0b22696c0351e9a16941294b338a3615ac49d822d10aa07843c9c7ed0f25290e11c8a428b1b15ec2c643ef806e0fba51fc5e70c2126ae28f851b0a2226aa4bac84d11272254449493b8af608b42b58588927325d451f893b065e24e251fc347066a28fa4bac34906660d144ba4b178bce1832543cd2d1c6612d471744a7879a00bc0af8f0f07c90cc634984a686570cc41954945928a27f44f7837d1399293e6df8d15097e379a253c149094d290e2bd85891dae0f0a4a2cb3315220dfc5434081806a014c040433186620d0c1968a428663293c1988b16865725fc4a2832b13153d36029827085ab092c16a4b3387120e545994f4b87b604fc2534f498c3e09241588ebe9e8f0f6c2534f458bbe012c2fe80771e8721a43b3c8470ecd3d061eb85e5080d3a7e33787b19d3e1ec279fc0d9057d3cf611d83a71e7706fc0fe4f398c5602ac1554f378d421c6279ac23d07953cce2ea825695e32bc47954f3199b2337c1588cee9e5f16f42fe4f2d89ee14a21f0c3cd07c13cae124809105391e9e15987a69e53146428b8b9a9e4f16f41f24f2584fe0c6c1394af19d321daa56fccb501fe337256bcd01196a06646c949719cba25c45788ad7068e2b7a578c32d066a2bc24b8ce5d12e2259419789669e4700fc0b44f219a8209ec6dd4f1f805a0f9a78ec24901360a7278dc6bd0d1e13b21f3c5c107cd1e9e2e0861f079a0924048802d053a1e9c1f347f7908e1fda786c5d71e193c662ea86ba8f03211c3c04f178076093a78ac03b04ad3c4e2e687250d753c461e681d91d1e3b2c787c7f90f071f7c3c14f0d8086094a732c5e91cc93c2e28d85889e1303a42314f078caa0ee406c82bc9e0b039c0904f038caa3c0631a866c9dff15ec238858a9dfb0f342e083e29d2b16fc74a4edd84863b723dec199099a057a092c89b0f79047e092821b023d3bee68281991b6d3be601f82549def03a408e4ef5829212aa185c3b706153bce3b187f09de3172c1294ed587663b52777c02907c53bb61878e649dd7172c774c03b04a53b9e73680210376088a772c8ad0f613b8e4258ee191461e3a76fc2411dbb039c0914edb81e6118a76cc57b04723b542c58ed78fd2214642988509dab08e41e24ed3807204ec0104ed18e0e06dc1b14ecf807e13ca766c69302920b8a100c0e70482046a0ffc1ff042e080275fc5a31d7e18fa765c2f309aa04b40b04ec98bc601341fd4763913a1d8a763c73b17013b160e681689d871c3c31f4ec18ea21fba75fc86b1136215a75ec70f09a61ab275dc0f501053ae630e863a9d6f187c159863a9d6b00d40414eb381a23ac60f481ef04453abe13a824e9d5b0f8c755c63f1d531fcc437c88f10dd3a960f9811301a105ae0e6816a8f4f3a943d347598eb222243564ea783120c6a403c8071d4b226c3f74ea3803600540414e9b80360054749c11501053a3e2e1802f09aa0f9a745c4c1025e0582740c1890a0d39fe1e98683025e125a3bfc8790efd39ee3c58853112d1ff6273816c82e7172c128416d82e6005c0b6408981420342043c0890026021a3d2c6f50c15190602d82708c7b19042cc863c8f4304ec0b4479f8c3a18fa09dc13b0272088a004c27f049d001e07d800700121e7c21f8e7e8f3f00a46d9843d1b791d563de889b110d01b62fe8e9b0f3d00267408025001210e46724009804a33ba003c0d901f601b406d80f501a63a8c73d8e8b0052009c682802304ae00a40118009000616942d58db3086236c430e841710121d543d087fd000e3a3c6a08e931b5e07a40f780c700be102473682228ebf1d7c3d24803908e200a73dc0231cf53a8e7458e809d431cdc33788ab1d3f22b443d47fb9136201a3a8c7510ff5001e00380010bc2096a74ec7fb1d37226c4314e9991361e9a74bce8510113a56388863e9d2700a40138d0500463a46068801f02d11f4e3af87d29ae3187c30e8d70904b1d644124e8f80120004746c5df07f13a2e2eb802304ad3a262fe88658eaa2192743c5fd0b3e1a9a742c7550ff93a0e2eb82569d0300a40128ce09cff10ec6ee4e7b805239ea73ec89d0f4139ee12b85cb0bae36ea73cc4e51ce939de44d879e9ceb0f541f747a9911e1ea2739c5e10bf939c609f84db02e139be427877591021dd2736c183030e0082735c18503020082734c1c10aad399e06c81089ccb017c1384e6388fa398620e8462913f1f54456889e87870ecc1e14e5f827a0b8a361c07d00fe008235ec6c30b521af272ece5d1cbe0d0419489749cbf397458b83271315397619d8323067225fa4d6c51d0a36143c4d64b2d87062cb272dc13d1cb31a441714e578436087c0fe4e55861e0d5a729c5af05b609ca728c1bf06e516ce09e80210b660b92727cdab0cce36a2726cd830cce3602705ce0b0cce383202bc05700b6088a725c3cd09960f82724c2b5056233621e0c2390781) (ReplayFast.packedGroup 6 0x17f481ac8650fe140ce03182590bda0a4a818c0cd1ded38a60198ecb004138667148d2509aa3862817cf570b1140b610f8122a0570e5480950298f0e1f941e250278c56118a812c4e91ce93e4611c8f90a04704f40b750218baa094280fc2a9054a18ac7d0501d8b963c5280dc0352033174412b5017905a213280acf9b1da9404e1e181e320231e443f4500f81b6041a806c5cb051a3be2805c82b10921632135c26b05b20082804c1bb037a1b0a803c0c91dcd3f7e0d68fdea00b06ec0de80209fbf0e347ef500382f60692800c1c103f93ffe18a82e290f721ec3364ffd837e0dd27fdc1bb02ca07ea7b1c58d1ec6069a7f8c65501b221244278ee50eea21e47838ff1020d3fe631f88758ee221d27fbc2831ed13fd632d82bc9e7708f479d4ff3807e3cca7f8c2b30cd93fbe01f82569fdb1fa47f5c8510b193fa602a80829fcf12642ab4ebd81b2195475e4fe587320f0a32cc38d0cb13f8e2b6858a9fc306b47efc70506c93f7631482a69fb7174c73a4fd987861c6c7ebc8770fc53f56731841d01e203b42aa84a100413f4e0e08fa89fa33e043364fcf8b1a3d8c0d24fcd819e059c0fc4f719ee23bfa7e5c86510d93f26737858c9f8f3b943b94fc5877a1e2c0d24fc39cd60c727cbc0e108a521ae2b6822d08e202dc77f8f97109e08343ba81068cb31c140d683b50ada08b42bd884910961f54770887706ca0d8c0f081e30e361c6445980910c3e1a14096863b10d63a64092879b05360b54367865910b13f062388f909f1b194c7c64fbf87863e6c0834fbd81ca048a7ddcf870cd922a638d87938f2622a27dcc1b70e0e0d927dbc05304dd3ed67b8858a9f6705f40d24fb18ba209427d7c1c10ab13eb624c85529f57087c08e454f835e159c381854e9f5310742ac4f97845a3e5a7d3c42101593dfe3828f030caa0a5c43d8ee50faa3dfc15e4fa5819a04827d1c41d1f43072c2ac4f9f82aa07827cec22b07853e6e3bb87e88f5f0f0c15b87af0fcd3e6601a82549f2f3bfc7cacee303c53e4e07382c69f230f0c7c7ced70b153e3606d84509f17171c3084f8990f219ba7c3c7eb11093e163a787ee9f0700d47784f819ef216323c5c78b0fd13dfe10683649efb194c3374f7b8b163de642888829eef196c15f477982121de43374f75904a1fd27b9c5891ee31c6c7abc87710953cfe77f8f279cde0422792c0171e8d3c463fb87969ddf00fc7784ed99b3235646c487a719b93b2e027805104453b0e3ad879690bb085442e4ebd820e19b43bcc77911093ace2e18f569d5b036c0844ea5806a093a746c56d0b113a1e25e8d049ccf328c66382b31961392e6768df70566359a543c8790cd924e60a4869305c922d666385c1197122ce38c85bf0e3522c601c8eb2915f3c9413748ad879a3ab2455c5bb1d0d228e6948a868f7b009c3de48a18b7e3af244ec5bf1d85226e1d98ed8912b00a4793488f87723cfa195c93906550f9e1e683e691130f347774881805e3c4243fc3cf1d19214e0188ea4908f00bc76543c587660f1215ec3b905790a76124829c853f092414f429b84920a6a20dc3d1083520ee11a8e668b1715ec2c543f5879e0fd21fdc3cf07f50c361db830c84bb091c12e425b848e096a12fc24704bd0afe1dc82be882f0f4420b4309876e0c2216bc24b05ad0f061d983c0877f0ecc1df43bd87660ef21f1c3cd07c51fb60178e4a87bf0f341ef449587a612521fbc3cf07ed0fe61e783f887fb0f3c1fe449187a61242249c3d30925153e2be854e88a31604228454b8afa152a3c6c7ed0f191fae3f687ea8f771fb43dd47798fda1de210ac85304291e4642987909027214c40947df90a620ea3bbc8530eed1e2e429878a80231f7c00847718fbe1dc23b4c7df0ed11f063ef87c08eb7211c3ad4845908e211240ec84710391dbe423876e904f211c4134879910221fa3dbc8810f6d1ebe44087ae8f8f22543e3482d912a20b209bc8a3026d21de45188a09073228c41c47d791461f5a3e2c8a30f891eb645187ac90b322b442c475d915a1d72415c8ad1055204645688108fab22b43ea47c9915a1f22430c8791111210e43c8842906f21e441b41b9911e06e2420c88f1081206644788189017223c405476d911e1db232ec89d0cb920ce44e8832902f227440b479b91361e6a3a7c89b0e9d207e44d881e8e6f22d439b485f915e1cda42ec8b30e6d216e458873690b322ac39b465d90ee19722d1c85d0b45215e42d85a28f3b21642d1479b90ae168a3ccc8610b451e5e42f85a2842b1e6c10a47958f3208523c6c79d04291dee3cb82148ebb1e5410a41b98f1a06e209bc77b026d00463ae80108eb71d6c00847578eae00423a9c75300211d3e3a780108f1f08b42bd858b1096228c3c781ad03c222843828719109222b43ea82f306c53dbe215845708910d8e1da836286cb0ed41b2454d8afa153227dc57f09f513f62bf84fc88ab160422a44538b02114a20ac3d1082910661e8841888270f44209449787a6125a2c3c57b0b0d34b611c858887df0a0469643d587aa0fba040c28101013cf60668f3c9ddb17a47764eff846e3bfa78ec6251e393c161208f049deb1a4c77a4e8f879a3a3a768c3b51da13b261e78ec89edb172473c4009807e0022215c3d9085512ae1ed84aa88130f5c204440787ae101a201c3d7080510161eb84048953)) (q (ReplayFast.packedGroup 6 0x478e2d884aaa31f463c3fc51e1815618ac21551df8d220b928eed0991735476e00d80d0a3b31dfc06fc7f50fd9037606e80df0e9d475e7eb8716a3ab46d488781f8a3a7175478a51d1802a095a8e7c31f06ad473602084e502dd472e00984049ea33d443564ff581c23fd28e4c6490911471e8df858aa38b3c3c0ad51c38a4a470641987f09d8704bc3418ec29f133e241e251bf9ef219ba7c4cf890fcd46f609f84aaa377174477c51b9827a3c8a8c6c685025a0f943f787f90fea04943c1918c9deb0f6c77a51b784ea3ec28dac5d11fdd46ce02a8404942328642af8a10a363072c1ba51af8e063f62785c57b0ad21a7c78589750dc9430e8618a00a35b13741ea51aba06a17ea8d4c5bd234f1b8413c85fc9f57085c7d551a58bce465a8d1c3671e71209e869842a8f7f209c3df51a18db6148a8cfc093017546761e98133011f023c3a75199812646628cdc5df00960fe28ccc61d082d45562ef91549e57187c1598f2aa32f0c3c13851958bc241da8c9c5df0bf9464618782e2905320a48c7c78302bd463643082d7108e0e34356518b877a46268b786e4a30f3f943ae87e0a30b171c34791838de21afa809c22b2025460609a868d092d45fe2e686c0a2fb066403b517b801e0b5a8bcc61f0c7d45de37986bea2eb1bcc35e51738dca45c61e2916f8fd622628b6cf2f10d21fdc1ef516b90c221c23ccc2d70f821e628b4c5b10d71459e2a184968ebf1d7c3fc51658b3e0b528b0d16110e618fa8b1c197094d45863fb8e8e80e301240cb80708d5712f4355515f8dba1aaa8aec61f113945560259154a2b7199c2fd515980ea3d0c2fd51578bbe012c226875107f1455622683f8a2a7177c2fd4e979d2e105a3d5c7ab0ede442a8a8c68f1e8d453e378860aa29b00a41f28ef300e9452e0cc8996a29309f401487f90fe21da44328077066a3cba3bdc7cd0ef5451e08a9072a28b05f485991439cf606828a0d0e70f62223a89fc8610d553d4e26a8f52a27b012c03b513b8dba2c0289cc5b10d7544de009801d02dd44d6025819700ed44ce04880ba855b18ac05582aca26341242fe512f8c3e1e6a896c625082d3fae13f8ef88fa33fac3e851198b760bcc88c4801904a2002895c5bb0db63d12894ce850ea544663429118a24f17a402f8272a24b40440f05123833a01da890c5df07e9447e27f80550811447604d86250831446e04980bea2331b6c26686aa9edb01047b651178f761cda88ac0430bae39d2889c0431ce944460af8f510d55443e2e88f14a21b0dfc573510b812202fa884c01f02dd40960209024a20f1bcc1ab51058b9239d2881c5c70d7d27464e989d10702276a880c6d306ad43fe2ef83fb80960fea87ec5df1e5d3d2e27f8f4aa1f71a3409a8494a1f3138487bc13f02dd43d62e984e307a943ce56c8969065a2ba2812c5d3204943c60208e74a1df174c1ea50ed8d0a1aaa875c0350baa0952874c01704a9439e32a866ca18f146486350e587260ef2871d0e315d20e0457050e3870e0e4c59450e18f921f827dfc2351f7d2426870890916e611bc488490988e211ac48450e192262dd42368b98a1bf2754581838d15c11c6e382871aa1bb086c23150db904a168a86cc0cd21af08ec0fe50d5809200a403b8ef307c1434e0e58556a1a3038c0728020a19f3e6c1e250cd835a1c141b150cb8abe162a807c23708da403a7f0c3a1052e3f82864c56d03c5431e0be86c909f522a61c688a89da7028476950c58ace15945e35099a1322e7a861c46b14113e5611681af0ac23e542c450b1866a42c2860c33502f642fe365830c9e53265c7948b88a15b42b44cd4cd583b6077466a50bd8bee3df285dc1890a153f3e1198fcea1731c0c7da50b78466069285ad0b5171a14844c950b58a2a145c4cd50b38d921b92858c17b2151050e0a38143044542be28e8b82a15b146c4c850ab802a006c04250a9846614847e750a784620e4c19c83bca14b06fc11150a3922a2e7c2378b76a14307042118558a13f033c1f58448a13b15a428e8a429fff394c7ff509b9f9a06ec0105027a04e0aa284cc46b16ed425e0798464a12724548498b9e9f4f06f40768fa6a12b0df414b8fb8a12711c45cd509183e204ea847c7d70fc54236050908aa06f40dc1f1508b8c520aa2844c3a71ff9421e11c83c2a10b2e6c48a846d16ed420e34886be90f708d47838ee50fc20f12383c7070f65185642c887a8c27184c2d28614a1033f8c83fce6f020d05fe0bf86d1042a1f44185507d846e15ec08487730eea1d74427818f0b1941ee24c8506a0f3173435d50778092097283ac7030e353dc67b881e0a0e700cc041431783020c5a0ddc1bb02ca07e2838c2cf1da141be3e38302a0db04f416f506b83121422834c5891eae1c62833c4ab09e141967a782c8a0c70f6c1ec8554a0c303cc16447b3852e3c1c3d98364a0bf12642aa8507084a39b282ecedb1e7240fa82dc4250392156282cc03320af020c82ac01d02d1414e20e90518ab2087c231504f869a41123c9c79303c53dc63c887dc8f671f5c3d948a9835a1c1445481e2950f18d42388eff1ee2213c3958a86a09b1e4c38c504b807203423c7c56d0f1d4126432879ca08f0984162504584c20b24110831ca087126474050418bd2017c204503f81e60b1a81ec0bb20771dc43fc5039853a01243ad87aaa06f) (ReplayFast.packedGroup 6 0x4ce636583350dcd19a6334858ca66f14742908aaaa66b08c40a9839117ba068a999c145044539ee73d81a4a6630ce41968a6aa65f1c543888e14a65b14fc24c853ca65713d429e53298bc60ff2993c18906394c96945801d01054c160a29304a6130e641de483990721f8a83ac243090a04823c9c1af0f2641d2102c153033d080e984855883cb079410181e6834f126486941a3834e08140d1532384160782990c5e3009a200c12d531f96aa2c7c1968998964f070c361490192022c9c469832911a92c9e19a834111e524064808b01064e237256ec97d16022b7419a896e92fb2c9c1a0832912f92c9e5938327136d26261a48988a63b121429e4fc584623f12974c09f25d14c6e92e83a301114c66028850aa62f24f40a989bca62b0a2c75253139332145c5c5531183960dda987c05f04dd4c36779807aa61726643e5cb9f0a422e623e2c7c50f950b0e07582c2a1c308c4870475780924b020dcc1b90ead4c260e581c1075d4c1e02e850308114c161b482e4a15b42bc856530184661484365817b26014c0e24c84eaa603163442692ff8f0e1f34449928903420bcc37252fd8ec201d2931d26317894bee4ea8afb0a423e5297cc1570d460c0a97bc6a10dc92176365817b10b94bd611992f38a4216328edc01323b54bc619c8a2ca5df29bc976ca8906722542975c75f1ec14ba60f680d09d2300e474852e79d520f9a401c7a310063b22972c5191f653fb611c8feca5c72a841a38a88a1c3430487083bca5c3121429f52df86d60aaa161c0a105854b767b2858ca5b70e9417252d98342082c0ef52d78442046a696cd2d1dae0f027f6cfed07814b567a18074a5a7178481b52d194e22ab43508aaa9d2307d474852cf803e0342966c0cd07614b2e8f3858ca593055c4e452c78de614fa060c6cb0dcd02f6060800301794b0601492c0a58b3c4474752c380aa3d02960c075257f3bcc44452bd92ea1632533c23b019a046a526c349129d216e42d86e68cd3213c43c866892872934533834712854aee1ce8b58a57329bc544839315454ade11d8122a56b1a943518ab8a567085c10f811aa56308ec0fb52af8d0a0b5e09682d6a55b00b4955d1ab07c54aa694a875f24214a9e01f824ea54b08ec08d5255825a4952920c30f2482465a448c8910dc94a8e2d485a5061e465c00e82e6a06f16f481b51638b7a458a8a2c519228905fe2bf817e9ec708cc7b148ad8b8222b28afc5bb22bd47fe25b91fea45b024491652298b7e48a2038c27700e1456e2dc915aa54300b41f150b98abe42e28a0c65522813ffe02d8ffea19308b48644f7f87163dfa3c7c3870f1d4996264928e935b08b493249ab935626b283fc23720fd402e28a900aa2cf12ec8b34f618b7a3d828d4c5e1235149de01683e48f3f17043cf50c58ac24312857c521215d21ae1d0886a9f8308dc7e0429b85660a6a0c2c18524ed40c623f9030a32b09ec8ca51ad8ba646b2866c38d21993d2e26d8f4a9fcb08ac7f2529f847e40027f1c22d1fc53c7e1e68f1e912b0f3444a529d88f6414a94dc217043e048294cc3ab252f0ec40df8376a52b16f444452938bae3c5214dc0910c3e0a6a948c4cb07c94a3e2e183e4a51b0b241524461884203b4230528b806605ba785c51b1e154a26365830aa50f172c1495285814202741635283893239a2940c23f0b2949fe02e8404a4fb087410c81f8a4f707042518556a4f30164111527784ce0c7293acb850a3a2672939cdd7198203fc674527184760394111526f8516021a936c5e104b53e0e1478f82a4d703a4111526984620682933d0bb0312136428452658ac21622468c22b046a08c446852638da63ca2930c515216547fe2a191ff0aee2f564208822942f24c40ab8a16935b26b44d989ad0a262f5292fd10f0cf541fe06c847120fe3bfa815c22d2055114e06d846f0ca6114a92ec0a1055540c611d9030a4b708b40f0525990aa1fac76a525784fe3ec292ac68505a9402e119900b218d459e0979166a4a707d4050904aa4a32dec28b8b7ea49f1a4435d4e9380623a4a508ca11142520ae859882b112149362ea827f04a945de2ea9176a49712b48895135804e44d2924c4ad22293a0e0218e82a48f03fc05c524585023e6289dc2f92275490e14090eaa4830074171523f805e0f943f78125025a0b5486084a6a47b1d8c3be523b8fe621bc31c523981420aa291bc769100948d682485faa46716947f7512f849216e48975231867248be0d08bdd8f160ef2513cbdd144d48b615781dd017d48ae81a8f2ea4531c3c353522786ba1e9a912c3cd099e45747548f1ea447175c7f7522184ea3c3290fc03f1d5d487613a8254a4371fe43b8913297bb2f742b08bdea43304f40b45217889a0fe290ac3e5242740ec05f51fda3fa1fc2908c5e1009209ec12d520f942e02dc48c520d8c520aaa905c239078a3b5c6964bc197822f142b08a16891b282c2b08b9a87e712341f9874e9f9311b406d82371f920422904c06f0171481e2e8864ca40b0104901c5cf1ce94806314864ca3ff150c8c051fd90ca17e28fdc13d05c947e61458f98a3ef17548f951f5802e3cca8f9c03504ad47c6159910b20760f9a42dc89310b547be5c4846b171547b63fa83e087f301342f183f8a3d71d5c8f4c80b2331479e4ba86e6a3cb201c1f347598eb21fd28aec2b322b9))) (q (q (ReplayFast.packedGroup 6 0x3bde12184811ded506e073811a8cd719ac1e24f7b9ef619b2a0cca4914ba0d1c49e54179f760f12a0accb51b2e09ec69e5033a0662a7a518ca8911362a72516ca2d126a0d1c5185413853635aa597ca5314b211ac52d49cb93962cba335cf870cd55046073811ca81f29245178395137950367dd83c2a72b4e544cc540b9fa22d4a896c09b2259502625a84c71c8534c626684c5096634c27c2c12d1f09129e09784bf094d501e6fd84d51a2550163338cc6a8071a1435654019bde135468653ff9b7e36dc2668d04a7fb293c26084d51b694fee5c08b6d08d62dfa9fcccc11bd609ec6a453f7a70240b4091926b00b1144e5c48513132d4fd652e8a590a4224f29dbccc11bda35249db8db6a61b2224014930ca7e700bc26a8eb2a793012c0248d429ff31a4c9e440bb8c3e0acc0488ff901752cbe59789f8a7b34f644f98a8907122ca29eecd5b056636aa724c2af1c9235a2931d3dd24c52cbe5978389151d4f669ec839506fe29fa9ecc9c506fa279a9a8c53f26a214f23edc335270d1ede3ed87b71fe9498e9d99262a75f4f641e2479590f21e52288c511275e2e0c2898b8ca5c74b8c4a8525b835e158492d53eb96a64fac5aa50ada15a42bc4cb53f18a123ca29f7cb1f08d62c62743ce871a153de67bc8670a7db364c6f586dd1bdd4fae2358b4aa7d308e42c68ed7210d2a1643c866a93972a144f5837d13954f9e0cc8d1aa7cb3e1c1e14a85872a0dfc542533d818a4cf29f1c219044204729f0ca070a4224aa9efca9d0a4225429eed3b3046208ac49653d18a7e127429e454d8e0606bc2b3854ca57b14349e850698b9a493a28ac515257a49821b1d28904160d8a7abc69f0a3615a48344f379eae3cda9edc46d16954f668b786e8a7af013412e506fa0de1f9273dc17d1cf642ca7cfc56f1f3d4f562908e8ca45f14649175323868214849ba47c58f8a4d027efd3231fbd4f4e1c2838713fd4f469b18f28968f0e7c5a341e782a6079a9e7c48312212386118822711c14f3611c858ca79711c44cc5379827a4de2965c6c90a2a4b2a9e4c1490951241e5748341130923769e488dd120e0d0446b48dd86720cec46e53c9960223d41a388d2a78f01642855329809a4ca29e2c03101054f0e2008060a5b3089c0a992d8a7834dcc5d050afa15a42bc28f8b7ea77f04fc27553bd870e279a9cad395132d2c9e0e38b26a7770a2c140831c96630c6c142831e95df051436149d993b22bbc598838513f54ee60728060a76f17043ab53b5893a141a9d9c239045a08cc49453b196062bf42af8afaa75f147c28c8b7a8a2326444c9851113354eb62b0856b16f94eae8358f28a753007c17252d784324b5a9d3c01b0026099c73580609bff0bbc6ff4dfd9c1e346c1798dfca16b054c4f64f29a16a3ca29b1c3d726c54e2e1bd8391072627c29c0c2192701498e4c3822713f148be0be922e935726ac8569262a0230d1c19d896883cf0e449c5901103cd2b962e092c093db08ac1c8938b2022077a4ecc9ed13b20dfc57249ed87220dec4f64f198d223c629d2c09f013a088a02cc059080d4e8e0538222a05b085c81653a189da13cc34786baa15f42bc5cd539f87360e84579539da62a4da29b2c21926c94e6e3508302a1930d1c8645323913e1c6a864c51f26452aee19a8aba942715b450990c8a73320bc3f45397874a2cea9cac46b131d4e4e01d8088a7231a5c181493b9276082c0aa8b3281830cd406052ff82f61b2c97f538f8a3a25429c6c8130fd14e2e115839107794e2611b846d0b194c8e0aa8231073215bc1de87e50fd21e1c3c89322a70f05ec3659142a70b3ba41298035023d4e0e245882d218d4dd60a9856d26e94e0611081228377033408f8121253606ec0fc803321a14d961108120a5e7121c08f5189868e429c4bac6a12311030611992f312ea030299bc3911511030629080c0956b126c283495592aa255c99b8ab492ab25549b28aa8a6ff08742ab5373845a4dca9bec40721754dee11d80e9019a11fc0905379807205a29bbc0cd03fd4dce1cf9372a6eb089c2c4884d10961e1c7709323a64606829b9c56d26bb1a849ae85889ee343341c681ad1ee14dae296936aa6e31a7c372536f867248ba4e1c39f138548be118922ea6db09841a89326a45f054c1c8922ea6d7126c2838505030e101a998d33115110f5e1ed83d70a094da678a811ea6cf0f6c34985b4a163145c54c5033953a11ac54a40c18fa242c481980c0a6cb255499b89529ecb0cbc060493b8a3a08cc0aa8f6512753b8e771894b12a6056449053639cda14224aac51f0a3625529b0c69f0e314d7e32393588b0f1a842c3935d909a212c44988770dca1ca479b535b814a0aa29acc4870cf54d5e5d18b850d462c0a9aac17d1f894d4e3528b00a693224c43b86a126914d4626b850a83cb05540f25143a2861b929a7c367054d4d36241867aa6972c048588a6aa593062418f502f8a1a41aa38ec2270ada1484817871c942b4b2450a89d8a593054c0aa8b0a942b055c50a4ee39dc64b244e04ee382a605545384a139dc616224f0ca13260227829a4c7170e521b929a3c8770e39285e0a98a169f4b08ec7d25345973e147c5c05343847649aa696c56d073234b29a0c17b25113e3e3b1875287833e3c1e0533f8d9213f23e8c233218214843e8533d819639aa99dc52116ad) (ReplayFast.packedGroup 6 0x53345f84831a96a3144234883107aa2deca5888211046205c4058bfb299a527c5f54b7b97f60f542bf94d3293e31f45f594cd102a1d4487f8b7b18e9534e1ea880d1012210c40b94cd17e20f542be857b0ae607645f1d0f117c553362c0857b299920c62be857b09ca135c41888232962302c6488c7d1846527ca68c1d9101a526e4218572906316042be857f0af6202c4188c07082a026c0458bf92116483476d8fa1176a14b45d548319082202c2be857b293e3204a4c8c1e807b2064628857d0af6326c418803d1826327ca6884e509ae30ac64a81d9293652c2a68c03d182620c440c8c9b296a31442c0857f0af60f545f980ff08ea20543a8881f21fe52c463c8c9516f713fc5bd403d9062206464d94b518a200f4a68880d104a52c464a84d71ce9534621a8c85013630ec2c0857d0826185c23488358b0215f492e92391f423b6c5b84831a96a12b46288e75193e01042698c2a90333134628857d0af610fc2198819095a468441888350ff6207c42094b117f6527c6408c7d0ae6137c0ec8c1e903352d462885810af620642628c0f1902527c404881708ea03fc1ea8bf0903352d462885810af6468441888350ff6206423a8bfb293e03fc1ea8bea976316042bf857b17621d0c5d654cf8c4e16d2a66c0ff08e9531e40b8472a96f00b4a4f880707c5106e60594b7180a2f842d794c6813716042be809b0c4a106a5ebc57f0af62d14557838b17ad532e8da8c1aa9930be48af54c7a23e3032a4ad4a3292a52aaa5dc5810af6528c2398817101146862bf857b234152d62eb94b52976172c63854bba96a52ec628537983ea4de2a5dc5a918de52ec2e88c72a97716042bd866717aa11cc635881510361d4442191212956319426984c518363d2c63654b598a216dca5a85d1297600bca6484cf297a0f7c3f794c7103e52c2a64c5a90b6e327c6139493297a205440b8c970ea21fc489083df18ee12f47a58c90a97717442db94b329760f8ca63c4690fde1fc43a888172242524c64a8c791936531627f94c308821074a6054938b0215eca4954bb8afe15ec26486db29760f92a61c57d0afe2e1aa60c5810afe2dbaa5fc7f507bd000e3ff875110161fbc20a800307c552f62bf857b09921b6c1ef94bba382148aa4fc5810afa527aa5cc69b0f3552de6058bf5180a3d2c60654b58b963122a55c57d0af652aaa59c4bd07ca3dd4a58c57d0afe1a0c24854738b0215ec23a947307bd2f562be857f0d0612e4a588bd5092152c62be857b0e1e12e42b854af81460082a56c2430105529e2be857f097a1a0ca5383e6a9571c3c2b854a9899e31daa53cf75092112d62bf857b033212d42928493103e20c2a52c09d0146118aa51c5810afa187420954a183321492890c5810afe4482a4fc093082952760ec849329372f542b9549983b215ca249c57d0afe04bc2495497882a52563fd883ca927199c23954918ea243faa47c581291b15ec5b9548b80960fda433c81910cd06c674c8097053a06c43a754898d1a0b52a43c61d083145262f080490fde452473b9076a02f163480b84fc9f6f15b41cc8fc09f333e642d28fb6878308e41e0548180be5202a42d0dd0b29520e02b8272a90317a4203547f954629bca3ec6a1154151ee3508a3aa8f30b24a3c82c4a6af4d5c9a98af70d422e0a9a9c69f26a551e607582aaa8ef0a340b9547588f251ce40c87f2a8e308a41d080b703c551be2ea86c0a8db0e5c1e1546b82ca059c7a74f7781c23ddaa34c39924b54e263f287e9105a214499f938922a63a7443f54678b8a182aa32c655111d1e2e1a1878aa8c7194c237866ca8bf08d4a2f54618d921464373545fa19e04223c5c06f216e1e2c76a533f82fa146499f545d8e5e19baa2dc23708e2163203dc3471da901e603d800100f151662698e8f1d0e15da7a8c5c3108e1a147a8533586724cd2882c03d2209515e351869f160551566f78df5098636faa29c627085551461458f0c86f7438c1bd4ac78ca619545635203888a480c221544f9b2a36643878d9aa89b4104164544b88f6425aa24caff11ee11bc57a5447846a5032a22c23507850dee5ac837b167d1ec632a866d0f620afa88bc5810772196c88b82bea887433c08354418b8e182c2d79102a2d317348b4864ca87f36cc6ec84d11a1150962d7860aa8031cf435e4b2d965a5004538837b150550061c7837d15c52cb65468b2d15d54ffea12940127fd4ae695c943da5762ba41cb8b02a5770e3c95d5421a84236e46fa84d51a1d50ee2688db4a87316942d6864ca86f11bc7df4fbb9b72378425f8d0e8f2708a41d080b70f25058e7278da082bb3eec1df400582c600140ae4bdf83b207746814a2397b22f7c2b38a22a86b2e745a98399140d4a460139290a86716f49504071804e01c2a18c5c125413ffe0a08ffe91c308bc4705341866a4d027cbc65b1f2d49960149264a61f17a49875063874e39421f9c3cf07e51e661258798a0bf418c82f4fd5a0c63f5298cc055263150be8df858ca85b2e645c98561141150ae285853ca85318e475483dea43700b490d83e2a84f4fb436f86e11bf1021600b801d010950969ff84c909963452699c8a31a52132c2588d32a8470f949fec5711d0f21043f94a4fa7fa3a1c52742538ba2094aa10d4211a2a133c682542189a613446df541f868a26caa0ed2d70639)) (q (ReplayFast.packedGroup 6 0x21b43a583d70b021cf40e486e3042e155c3a1800309322db45bc8b4b16ee43244c746e388d2165443641c988d20f5c2c0886d25022802001c86d0e7a1d2c1eb80030d2e1cb42c082090afe2d6c5d9899f07322ec43a383470dc62eba0e2c1c903892d9601894ae9687318462e84d1183126be01e855890db523c1ebc46920a60f5a371c6e31037475c1de43d78afa21b41eb881b0e9626541a38b50903715ec2be886d07ae206c4d7481d84820f2a1ebc57d0af62e442be857f170e1d2c43680030d2e1cc42be83d70a1a1b9444c87eb16a208241e243d78e96000c2be820f08d22d4440e83d68dc7000c34b87310412199c371481d8b9a174c57d9281089228144ca80af21690f5e23483d7103a52142ca841f04360f642da486d90da208250dc2430b2921b63a1857d172920765d3873d0e86000c5a186970d2220743a5850d10da14b435e486d8e6215f4104857f17a22d945e78a1b10da462a5a1c81d177a530a50dc57d0afe0de41cc8381143639445a14bbd974e000c347846917792e9e410881d80061a3c234841d10392c367eb83c2903b117c40e846293532e9c23244278b6a109c2ac486d8afa15fc5b28347135120663478e688397072c1b941e78672079a371c3c522de1b8a251c6bd00050f6e2b7904d1f3d0f661ff8464807b0f642e694ce8007000c234886d007a0f6c61c8b0d17c631442c084a316d9000e234886d007a0f6c61c8b0d17c6000ca5a8c510b0239d400980410b2a08642848f4110322db2586cb0d20f530e62c0857f16de2f8e1ed929d0079206664c84cd185107160e2802089472f8c264881887b716042bd8b73007a21b4a5a846918720f6c62184a3188a0ffc2da842720a1311623282210a11310e2bf857b171130e601e841d0aa600f22adc21d0ab5207610f845d0ab500f62bd881d0afe15f45c3886d08d200f45dec507161b08642ca403d904221b4a5a8469177a00f42ca821907b616042be857f170e2dc424d850908c60ffc586403d904231442be874300792ef6436846904361652586c41f0b6921b6436857d0af62c345c84ba78442142a586cc3910da2c345d38003296a31442a984ad188a1bd49964b0d90da2e9c2c0857f0af62c345de8bad1f5a2e925decbbd08d22e9c6218b0c987311a45d38c43177b15fc2bd8b8910db21b4a61846920a65304436cc510a622ef423494b500062e9c296873d10da31d42c08c3898eb117c1ff87470c15310e22f846309fe30fe10f855a987330fc5bb4bbd8006143429685310e962e0c398820913222d341a391710dcd2e9e2bf8581161a10745b78b0d083a31442c08c39188614b4298873d174e4d4c5de4c438b0215ec586841d16e530e6586841d000652d462885811886327461c886d16d930e600184ad093230e46494c458b0215ec4368ba4988752d4586857b0b02107462186d318a231145dd8c75174a1a8c5824c758932155c10e850b0bca1cec3054c458af610742c086a11609310e586841d0b0214b45b6873d18a2160461fc69f16f12c36a618b0d104214b4628857d007b1cf401e4c39800631445ea94b11942209421984370fea31c460885c324ed2fbe0748464961b530c2be857b0a622e42436cc9d099e134c63890f1185120d62e194b2904315f42bd8b90903b15f45c8481b86822c3201ecb7d172e1a7c5ca4003906a00f4001866718a216042bd881b103a12b426b8c912962531c410481d807a52d4889481b8006199c62894b50b0215ec239881b1086492ca554817806e3fa201ecc51000600f46378c51000600f438786670b7652d42c0857b08e6206c40b881d108621b443494ab0c72134c2ce8c1b0bf600fc90e483598a2000c01e86670b7616042bd8c450db611cc40d881d106e21a430082751e1a20648d043d58082137c73a403d8cce16eca4994bb297a205440b87510fe2448474783df1dfa222426784bd004600b420d8c8107be12f426794a91922028c1ec83df099e22247478c2717e204fc02a80208007314401e800318e60f5423ac4cf193d0f562dd8c73297a326c23483df0fde1d4440f9121296231e4a628c94800700f423a83d5187a10dc62885bb0afa15ec00183df28e61fbc3fa80f50ea2207c4219121296220d46408c7518fa15cc27f81cd2986416c5bdc03b01a120d62c0857b18a216ec00183df0fe2205c239865f0fea210c3f787fb296a15f423484130136185c41a864d18721c242b840038b7611a426784d5097a32046138c910006448463b8f4b0b5e16c488f883517e230e444488070135000e2c0857d000511d601e846908860f5401e8c510b7611d45f783df0fde1d448908c3f18a22fec2dd947301fe2f9c2dd83df0fde207ca588b7b18852fbe01e8c3c96f701542be857f0af613fc88f91b30b5e107422e8bcd0956050c00b94ac88eb30f42dd85810af6133c26a8c0f184e00b41f187ef0fe21d4440b912116f611d463b803300aa3aea5f1cc6d1063133c64b4819898a31ba1eacc45007a31442dd94bd187900f6a5a8c510afa15ec40c803d087e10cc4188c0d192e31fca4f880d101220944218817299a2fbc1ea84ad0ae652c40ec8c8f09be3092418d4b518a220c42568be3102a1feca6a949f181e134ca6954d5895a320426990f1183d2f8ea5a8831095a0f546288b7b09a6534ca668be2a9a743c45fa4b7b981e) (ReplayFast.packedGroup 6 0x4d22832c01920c9181e00c8606839300640e44b6580322d92213c019084d071600c81c4a8d70064a3550078032401a802c01920093f0e00c8fc2a67b006499e4b2780322c9a804c01920114e9e00c93a6837700640dd50d18032434284dc01921353b4e00c8ed284d700641354e29803238a2773c0191dcd39ae00c8e6a9cdb006473646c380321b0a010c019004116d600c85b4a9cb1c3c31e54e3805a30641f2516b8d0645748b592288f3304b43428798a8b30764a2c4a13845a284a259c4c50965098e03e8262a9c3195433749d187762742a6fc02d07c13e2e1cc8f8aa29309dc8a443d784720f5a9bec49b26f953160e194c4a76b14bc9da500381e2400a81ec5c32079537611c88daa9b708d41e24f9985023e62610c003184131060018c4098d3000c6344bed80062fb2645c003191530260018c08991b000c6464c7b800631ea643c003190d32260018c889e9f00647a7485d876e21724f0c34113c14bfe19492fea84f0c84a13522f868e48ba0f3c23103cd4dd61cf9374a6fb16bc9be536b8b5e4daa97cc34125f105fe1db817ea8131334a0453d5844e4f52870c32d21c14c061a093008c73170431c4707836e1c1aa6cc87921cd535e2968594a00308f480054d586ee0ea2a69c0db28bd19b6329846b0cd9533e2348444966318d438b4aef803203a40c48b3124d62bbc04f8120a6bb14849ae54c585b20dda8e2c4ff2081451e3298f889d37145ca624e2f92de18d44b94e2d8b3a48ea69bd147022a3a6c028804f116134ce5ce8a070ace2e42694c02f238a0f92451cd29114634cc69b44b3899212cc7164d2b898a130c2578e2e8acb15942b7856b17b52ebe5d78d2aa77308b4115822912094b160cb819b1981098e13193b8a05308c481492689d7b08dc2388ebc9f8f119c24446ab85da1aaa41dc83b1f8e223a8c3c3b3035e461a95fc029257d1c0638086ff0f391a7634e869925890cbe365832f0dc950de3828239286d3e3e7c78076a99b0d1c9e6c23107893a768cd8e9d2325496692c93cca5bb08cc96e54c78b7a3d842ef8f10988b08dc62254c582fa49a2a61c33d06922c02793c2371e4d15162a290c6a98309647bb54bda3820f82892d125288952ee11581af03c1404e3818718911b02dc80947c19e1e0f82355c5c30d0a04d43e0888d0d5552d637e8b00a21b06fc1b749d193a24432a59c567223952be1418270a92352443f754ad8b82222295fd2bf00ed52a63508deea7af178c9eb4d379a6e12fc7204d338a1a34caa49c43d024539461d18e508ef3036c23786530bee1de2a44c17d0a2e3f3a32cc6531fa116ae7f1878f0cb100662d5801904ad38c671f8e31097a3912a42c0f308cd51ce88781fea11f423c76853878d3e147c9c3538ba67626124e8c39913a144364e8938b221951761a483451319514e23e9480a86f0e047ab534795fa14844b44fdf871a3f7a7dac56d045a3ed2984c56d26120e649a387e291bf34b446f5323873e4c8a9e9c5cd0d831a3c36053a38b6a18a41635389942a24bc0ac896ea693401411d82230242030c73551398b4e44e270dc1491d0110a607684289c33090c0904ac1864e2b02691ce191c36348c2648d269c37132c2668e1aa667474c279526186e60a928d5c3df0bc246aa875c28b21d5492e01783e2a3b300b48bdc5bd0bc24aaa0e8c1d1025605821afc02f025a132c0cd91d902bd0a761af917b053910a621484629ebf00bc2688f5ea45724e4753521d9bbe375c2648db2a37f18a492e51a7846e163213cc68505da09e27aecf5d000939261bc8e491e61468651788ed00de25428b8d22b25291eae3d58f2aa2df37ec67882b31ad5448e2f091a6a23f067489e5113809209dc8915111a46e44f285bc5af0b52182a85ac7512335414613082c89f373e6c082477b82f61dec9a04e9f9d3e3c1a826c32d282d078e0d6838d03c5400e20084649e370cb480146bb9e361aea4e8c9d127164f4c4f2503d899e49da81dc5af0b5218427f8c4ad02da50827ebc683025e44427d6c13b02dd081e6ac8d7306be361a085c23b03f50416082820702151b9e3f287e7112621e4a2e86e69f3f0edc0bd878c9f1706bc2b390129ef3036ca1b4f5586b60c7277fc0d9020d3aeea40906a9ceb0124723c5bd229932662d285af0d812a1e1ce8a86992711c47bc8efe86c70e1c1b14c8f854a029605293a298eb195462ed45b08e246fa622d45b08e23fc2621c1a3046240a209ac1352911181e30186070b6930e601683e3183340ec05c4be38886514c2244b698b8216f42e18e4693130d144c449b7936e0d0c5b44bdf83024ccc18d4bd188ae4b0a5e7c02b03ae02fa5dec01f002a05a25d8c6f11f15236e118823511b51e2e29087e5112620b43c3834704720f5c99f817d28c249843c590b70b76012c9c44baf97be33440ed8cde85ab0f7c7aa915e84f3178418382790bfa218c73b812504ba003416a4ba7849202443a74b5b8b963fba4cfc15f247a01da4c7c4f71d9121b681e88888dc713dc87f46b786760ef43f293490fc514c609784c109471a0c24b436386520b3c38286a106c61f0c17f43638f921f541b143d7a8b63b5c1e241c98d6e1ac42da400387ae1b8c43680030a62072425146e38e7a21b21ebc86d0392000c3a1853a8393000c43683d70b0215fc2968b6e80070f5c2c0857d16e2)))) (q (q (q (ReplayFast.packedGroup 6 0x56be3878cc8ab53044cad455ad8c4e118a96fc0a725bd561eac3891089af135c88a4b258a422c22560c4d5231d25861938b2492bb0cd41a08ada92b7256c4ae8341158125764ae8960ab573e0c08f55a9821a04ec36155a7a50e3c52302c6051e295696a3395a38e4650e2513c0e32135287e513856d0abe287a50dc4851435386e70d8ea6ab431efc87d436b86d6323a803c0c3200d2576194895cab3f4f4486853c5a5d23a8c9e288531d9556560628e6c9aa717842ef8d52a273173489c864ca98b0314a62558983e25652a83cea720814da62108462a6bb08cc9ae535f96b22ba43508b56890f2ce458e958915f90a9e243935f26d10a9615282a7002a541aacacfef03d656528efd1f523bd48ae9158e80ab3b1cfc1d7559b85b24342accc23b03f15316a628020ab2f045c0878222a52f0eac16d9296ab2b16944c9559394923fb452c4271849e094400982709cf3010473c50e184b243829d5c50d275556467668504a3ab086c10f91d4ab172e74ac58ba2ab1f25b419a8adaab1b2c0c4ce83271641562e581899d26022c82ac3d58711ed23d600e8eb491e723d4469832d11e53d5e2d882aa9e1708dc7ab87291e1556261b18b9aab0f238c48b88d926462452ac2c23311ad560e26c9176ab030a04164557f94ce0ec2abec723076107160e2855885cf16c4173554d9e9a5532abdc6292ad553260fc83ae86d70dac1115389a9922d4a50aca1527122642abccb15064e2612abbc73f2ad94f9e1d0898c999b33340ce93e6aaeb1b0c86880acaae72c9c1ba5571a7a250aa9d6cb7f275a280a13cc6dd0b7609e2ab7c5a70b625442ab3c5e12acd027e04f80d0aadb174490042718b4a09c2ab5c7390c993336656819b19994f9e0cb8d249997332c9f38e06aad3088c7359482aab714bc820539f843e086c0fd5291a5224e7c4f95291872e0e545064a19a5220e5c1ca8a1884d7039c06481bf20c6429413580571cda556a948cb63074227da779c4cb03324a4469487f9001a1da48be405b8142016c825407983321fb47798078aacf00bc9554ed394120e545aa48b1a9020b2202dc0a1116207bc02d8ed291ff240c48a88ff21c22362aa1d5430fe155962ef92ab8b7a4aaa956c5bd2559558e23e8402aac30904090555f89ce1af28acc0490bc24562483c90716ad4e1609e8020a267121c9c285cb26bd1c5638787151b591b062e984dd0d812bc65789132957708ec0df81f892b72c0455d895aaab355644765347a68e2c02aaec1c50aad556e0a0818a9c7b1c543898e3caab32a542368a9caaaf36540ec8cdcaaab0a3c7865553818a1b0aaa8c5a10c2e125c2a0842aaa9f20dc291554d81060074832554b969611bc5aa53dba7b6240a42bc91716f211b45ce45a392723e8477a44a38b7e18741e885430d06215c2d1880b104a128aaa4c1c5084a02b2aa3caff15ea11ac57e55458ada157c50241c7838e070c010554390ca17fa2cac5950432142294bd29706e150761a692871e2a507276bd2f51dae01eaaa0c0ed01c61222a9fc23b214954f615082c6aa770d9c49c55399e9e0b2aa8dc2ed2a3554de0a48693232154d634194fca90f00a4a43553389a23d8292ac04b04fa4952745c02b03b23a2aa98c4e3222939ce2dd8e72a4ab065c01380769e1f0bcc92a484789aa211c787928eaa5f00cc3d0552d963a0cd44cb552b88fa118c76d935a840b08ac19c8204a84b088c80287a0a7a713849e952178cf247a6a1286b8837708ec0dd451f82aa147c3ed499380ba101a356c6df1d6518362d086ac87830e641e0444da42e11348f487fe8a2716a4306450f8a26143c28e8992a9932d3c28b89849ea7170c7a947558d0a0c1c92a87552991267e097899ea5d748e42d38f14a5471a0c89751cba396095a0dac367254609420bfc1b502fd469697593d6850f0a1c8d2552985263c32a93cef322f94156009905491ab235419188d6aa4b004c13755238dc240daa90c53d09e53d4e1798f52aa3f172c1418ef8aa3b01bc05e513f9d1e1fbc092812d0d0a49542e18e8f231e1fd419a913eaa370c1c09a54af8bce52ba400c4f7131e200487d5519932a265c2af899caa2f179c3075515973a54344ce51e3a3c610aa7aec48d17291f060178f5c82c300bc3e08160a90f03fc43644a3a90e003c25155138d5a168474a4f5185e63d42a88c2e32a1f005c12b550d8a2e2e3a8c7ce8f005e463aa85c04922f954268a49294aa0f169c12b508fa11e0ef2a82c5a904ad540e19c89b4a9f708c4a7d52dd82fa4b72872c23928193f560e08fd507d64392a80c6430c8e16d2a7fc02f07c10a7634285bf0e22187c35688871d32049414e4fd785f2065c7eb54fd825e12fc24a5081816e42023b5c76b22153f8673b8865232a0c147f054fb82fa48c29aac51926a953e611b8106a8e3036479f52f78a324406364834125ed3f8688085fc9dc33b84a3847b7852e1edc7f052798b8a193202ec05d24f11e4e2b38792a9ef02dc7df54f59c5207e2a79c23b019a53c680281f8a9df02ac31582a8a9db03c40104f57846e3d5aa75c55f14ad4dfe24c937f20f53cfe23882371e7d53a6000800d02bd539e0978496a74705ec96e4803808204fc26f816e8c03200c9eb45ff8c02165c2ff517d804e45f2872c1c11faa1074067844292eb0cec4ba90e4803300649d153498032) (ReplayFast.packedGroup 6 0x17dc4cd523d933218d44ce47798c6a2e72357c06f045e1de2354c7f50db6553a2cdc6af0b361aa2542d23d00091e4e31a87928e3b18d4119856d27aa0e8438e8f73109e1b743958a84ac2317848b846419cca19042844a2b94564084b08899b02e64fb2b08ca2b16c6093c01f8ad6abf70e3c52154c3854e23da515d02114553b3e81094c31b2628ac8568f0d1d9e093a5b1cb632bf5583e32a8fd0a98728acb078b63a9862d8c4b4560f945657eeafd8a5cac1b039c9ad4b63a9860cfc4cd4145828a0dd2515c1730df924d60a082e4866f28ac19b8934864b530c19f832496930e141cf8b48944315942b48a2093ef2d8c2b689f6a84f16c4a13560b96ae17dc5aa438187022912871cb5916a6157c5a84b8797122e3c2af8b8686f7438c1bd8b028abb15742b48b969c4f13dc3004e259c4e38943338e1e90371a7c40d465988d6196250cc31106d2088a4e4ca19155a2a341cc89c8abfb57f46cb56098cce37cab03c6671a2558166d08ddf1af6358414e8ddcac0707cc0f682229eb74fb45804a3982820c5a49bc5a51eb50cce5808333160228e419a8936ac03340c6d682f31ae957fe68482fb1bbd35f66be8ded0562358aafec6671b3150063a1940086670d24199534b94e64d2c4a555fb94760d0449e55f9945e2a842fb8a9eabef2bf492c8ae8abeb341425b8d0a945729b44a58343145557ce6888df905e636024bfce59028305140a08222864b0c944bf55f19a02366c1798d72a237446c683433da3e2356219bc33d066e253aaf7c99115ee054c5015419a7d6551c19c9394a5e3179c7a65251a4a2264205dcce11b7a02ec6ae51b3a83200bc0168cd095e3187c578513f82a6343a49ad2f1126909b613690ba92cb3c248d9466b8caa19aa199c33312c93f663958fd899f333e40eb8d34936f135489f4989a07e3ce4a424943928626244db55ed890a3ca2af5cd991b1e57a63338d96abcf15ac2b48a0cabcb3e841d642ad9a12134c6ef41cb83960ab2af1c49b0b6955868689560abc336b468184d51b39574e76083f88397072c8f045138b5e144aa9ec4b71c8153fe6cd8d0109aa3622861d0c3140d5156a2a94ff1b6e133c6f454ff899213146dc54278b5219329f6d42727da365c36d8d9aa83333840158d0492cf259ca0c54f788fe3c229dacda51bde0bec68651fd8b7a47f41f24a1f8b06287a28fc2270a3d1d5617c8754a27f0bcc89f52dd8a2e4b729aac39529ed3f5e2608fd6a6670d1c9aa4fd588fa3f5214ec2f10539461e1159186a09b07d499949c384624132302c6051385211e0178846a7531344a7f4f5189aa3d428f8c02d23e13a361168e8c81d703aca9e4f8d88de3e329c3c18327694c261b385a90b4e4ea41555125845244921edc22707b50b562e182d490db00a443651878afa461a918c335270d1dee1db877aa09b195482641b1849206c28c0c231246122361ca888c952308b498447ab85661eaa136cea704da4d9a526c9cd15210b7616e8372945b29345164d7d9bda35f46f7829d1ac527464e895d28f7f46043df8134949739ac18d494194962502ae9d0e316b1507e3f783e4a7a326140a989f28b6700fc2d949bb868e26ea532d0ab2ba5292ea0f834306922d9a4a0ca4b14ca0d1c4a0537d8a7a4df429f4b618a7a4f4485d49b586822d824d3c33b0672269a4c1c339133525ee4b689b3130625ec4da53f18a1a4fc256dc32d06722b6a961d0f306460ce44bb519f963a265c1968b529d73467c43a8eb893bf27544ef8a0a890f121c5ce4b3d96ae146c5a649e79cda141a4efc9e7141a0d8c4ef478f94162e8c3c78b3c9f7b275457483991605018673684ff00c13d067a092c31f79577e08c81110445574680d8292939f2a24ae891329387273c4e18a92abbb08c435bc3930d6d576e4a88aa114ee2a749808a6eabb32a7492c8a888193030c0648020924324844a7553f876254fc1d555d79ed6047aaeac3b11b0d574e0428e28a71f2a5c9c78a9caba327141c88a6e939b27341cc8ab8924325641cc8920939f0e4c1c889cea3af475c1e150b192a242c454e4a4d949a2a441a18956949b0d1452653dfa7be2a82ae7ca8927d22a72ae6d0d306624c42899ca891fda2a7255dcabb07550a9e1539132ab9716ec8ac55459b4e34ce6999545141a15845cb411d84860472ae4c1fd03fe00cc8024c19805a3064a6f46b98b9a1ae288bc0e1222d571e2b68a02ab8b033411d93e31f560474513d271144d570e0bd8fc4ab830b8c94c533da67a4f8a4c5cea70b6a0b6c1d54967a986259c19b833f1315259e5808349068a259aa92cce51b66377c6848d7b11023762510c55d144151d6a3a92a0a2b309ec8ac542984a2093c2d295249faf009c7eb4b3586920d0c4fe49ff8b82133c387942893e34c1418f49e5966a27c44f2838b13fd507ea0f8986ab7f29249f48a58ab7b292492c8a589d773aec96455bb9e524eaca4092c8a7bb36a465b827b1a7d3cc666e8d99056a361a724ce4927ba3cc2adccea712e127c61be839713e12cd61ca83a107122cd2979d10f023d18161c7839b073a27fa153d5b9054e181497955b9a5e604547c1925ea6b313c429f52f3a5e6406c9ac55b783760ec24bdc36312f54d669ac92f2ab6b16f42dc8dbcab67434495253599f064d626a1c5d90bc2177c2038d42ab6335646cc82b319b9)) (q (ReplayFast.packedGroup 6 0x3cea030c01300c109ae061826a9cf701fcaba469d879a1a72251c4b9094528862e39216943b146473d479985e61e62508c3cf298d27ae19695c28ca328445108a1c8c9f193c328879a837b3cec0fe81bd24190e1e9da838692b329d44f5895899a721842cd4ab99f42416c9064933926628a255bd0dd079529f668d81dd03b6334a535d00503f927ae55c8a7d26022ada4e0c16702ca00824a5c62724f10516171814505c1147e5808a75129627045388a6b26a6147a1c3cbaf2842275a1c2c1ff175e58044f58387070954462e895109a37346c70481d919e559261309326a16b42d43f75213805a484a708c0d90ef537f6b2696489a3334646fe4e079b0e366c1788d729a3b384470382fb1a395936b268d1505ea36b2b26c2f705f2340ab25c17d26dd274e4e98347124959266c38d9b05f63402b23c14105bd59163e69340a73306f40564e45a7322bfa415c27b19f50ab61568dd889fb1464364817d105613f266cccb119b203fc6b04e3f9bc2343c2608df49a6b34d472284c11c7d590e6ef8dd909723752b20cda90db636b2148c2911d49465e00b91910b5e465ab11c1f103d63b2aa26c58f0e9945b62f08a258b7a45b250bd4ed08c927860a989e1142d24ce4998a24a6d30084a76936893bb1fc436d9622924f0f243a6438792660e1c493930113b9449eb199126950b13ac54284aa81df513407780f3080956f6ade853eac7f3bec65c50678a5a419a19ac1ef066958f68968cb0a77f0da416d83769693171449b860a950b4efc27949e3950a01da499c9332602278a5a3c4d51b6527be6a28ddb04f632f24f5cb4914520e1c4f7438593d60e145a34b25964a2c02b1dc93909e158e665b8da91a7e09ecb17563789e613ac09f8f229a4712b40b68d22ac6b09fc1ad55b39b6a36fc25c8db8a8773eec25d943aa5634accad992b09c6338c45c24ae195c22ba41bf89d4ac6740fca4082c49ddb09fc7765631807e408ab08cdb31bb632f4b088d44ac5f36a465b8d9d2c2234faaffd5ff1b411d7e3af9194ac5b46e47918139063d58ae6548cb91966211c66441f7843e086c0fb56299fda2d321b4c21d06d20c7aad9c16502ce56cab13d3571bdd4ef6884816f1cd604f418f46af94be245c4ce8b790d5e2e8286fd0df2c4e4ef45065627873e0e1459f562596aa2e841cc8a08ac472194739562197422e742358b78ac3f239c52d847114b156f629e84db0802142aa76c0ed29d954f61ff85ea946b19543298a34a9b319540ae539991ee11c457e4e2ba59238ac7405109802a44223e7d4d90f9d390e7fe906c9c6b39ac18f46e78dce4f32719c917174211bc5bc4d2b970a280c2b38b7c929b4e6499f44b3896634ac71984cf129938ce695953d1c652d9e5b383c49c63157c5be44b39c6212cc71a84b11c8555e62fb8670aa4f05ec81450818382155250eca250ac628727e3c42f1f8d38ae7fc91b112712d9e7c3867093d728941c389ea94f711c45bf494d897238aa1a2c345126118ee5b3863a864f2534193834114f529ce5808a7314d603044a54e03846e42026b7d61f145d349e30f861d1add346669382f905da3462693cd2705d6380a9f3c4e722054f6e22d8992a78735049eb8dae995b00bc0148caca663337c6d080ff196d4b9e973863ca65f15ac90552cf802e4b3a939d35b06d53f5e7eb927312513f5e1ca93e691e71b742dd8fd691ab23544794b4195a60a5c5a052c381b2517a879c4cf0e1e2392195c7470e820caa70bd0f3258655e2709d32f1c2e1c4c70952ab96b226741968b20a4e70e5c4994fbda6622542655c99d072e261253fc9c5071a29fa5b1d239130753bc22349579b5a36ac3878da6830f061c7de4907920e40444c18b00929b25344ab83291295239665583e686572394195829316c50cae339832aa477334407f8d08865719e41954ecf92a22a841a08a6e91d7344c67e82b319a10cae76788eb04ea2394195923b0a7a4c9c3a48970a47749cc9db4ecfab4e23ae5b188e591ca505414982a70cbe362465a8d3d1b2e239c49e806b22f5239633988e491d333746ac82af1b0d239676782930cf65054195874908d256f246fc8e511d2237c4754fbd81e24f0a302c6051f793b3e33c84492b4e3baa754d3db16a52d9e75483e295db086ca3581f893672bb45b389b3130d2d9e1a0833916cd38b60ff8ff30e4d345e17882fb1a2d2bb65808aed068e25b24d9c33b13650cd60b281e900ba0082199c3e31c5a4aaa192c335064a0cca655cea90c7118262e0923b1df90cae286832b0c120a4c76746098a1a1824767432b9956549c19586730525549ea938293282a4fd2a93d52704ea32ac2e290ad095a14346c48cb51a7a3fbc56b90d4aa4f14347674cab8a1a28ac14986090e923ca499390ad095a4a1c13a89711fde362465a8d991a7a34042e08cab07ca0124a93561588020082195c32b1e5149464858b7f08da2db2287c50f24a14b162e490f095af2b5cb0a92c4ac3f239c05b89bcac3b296c31a8a5ea823090ca08561b816e337a520d481148156fe0a082e289d313a422354bda81e56fa962cd93258a343293fcadf1b1d2906993927f06390cd649e8a41066a2972195d3270e920caa294d4bd0a5158666de8d9d056a3382b0bc5cb2a2d58560ce819b195101ce0148072ac2717547744cab805200bc655554f9332) (ReplayFast.packedGroup 6 0x169c91c8cd50e7e0dc415393f7257a55c486f8b6b1c4a154266ac3c916d12dae153934715b2551c57e93a312d12da6066806100722da49c0921906ae09fc18f4b69819a018401c8117821e045c3d04b2ba4e24a9407189c0964b2c9466a8cf8964b349467b81d91c450186146806095c339ac1ab4481848603a4240812294ff48041ba49cd939a2dac1d089fc93eb0a9c84c8521272927a65aa8a0917263e2c5d043878cce45621c2c30f2b7d029e18880a7044502ee2968ff880c302ec887806086ff0dfc1c289e906fa27d21c2c389072a2caa030c061017600ec13f8275070e29fc120834d1e9a3a0c12b85a70b5248e495084ad01ea2b84256838495c3593ca82964d1cea38ea53fc38700c202ec13f827514fe3a0c25680f5278203343024a7f80c21c9a1c3c3870e8a1d2c4f8c73f0a7e072a252c0272b950e1e03080bb04fe09d488a8727019a18147f8838581ea4f02061c935063d018605d803b2526030c030838509e613c4adb82410e8a1d2cacf8122870b01849c0902d018602ec78a85a7252600ec96682411dbe048c939926b21a203349d283af088210acae684a521a5018606180bb252600ec13f810f022e0e1427984f102864b343a2810f018a0084030931c870b02ec08b810f01863c542d49293259a1d141a695bf25c21d2c9ff8991070a03341d784311f4234ca1c2ce21164a37a20e5d0ad2c4d030e05d8f150b52169c949803b04fe3d3491c81cb09e613c4061902d0e7a0f2406680c529aa052439c90d10042018429e40c38df2030a0e5c0bb252609fc13a80f50e7a072c39c90ad276d072e39e814481870f241ab80c3043a27c2061d597062239ac06194d4828b1ce429f40bb823e072c21c81cb0ba20e1c05d92b1023e11a495982a714fe4804a13848506ea13cc37c944d069a05145d7838513a929fe0e5838709e613c42e8811f04fe121423f864514fe1ce42f595e30a7929fe27f91ca83973a0c0e549db8e261c546fd49339be61c446fa41cb870e02ec95884ad256609fc13a80f50e4e4f044ed834d039613bc7668ae0839702ec4ed8201069a1d1407a8275070e12b413f93c1023e11fc2428727256211a495984f1088e2ebc0e5893306ea392453f4ae186e6437a4edc38701761c9c95880f504ea12b413f8605278124ce49989da839747840e5932d06a23b3205dd2b301765664abe415d82ba502a05dd2b32b323a0c05d49cf804a00ac65449598b7e16e46fc40bb87920e1c279811f0b1e02ec1d849458bc2097205dc50d06f2047c23492d704fe09d419080f50e120ea439c8357063e0d9c8d995f70176273cac88b6911d6399c0a9930c870f4accacc83868a3f4f245724387a22a4b5c95982a71c6e597428f85d104ae004c4a282410e8a1d2c39f926b2872101c9f88386928b0a9c08f91150a3e174412b80132cba38dc23492d70642251439c94390c0a121423f84072cbe14242874945a22a147c2e88257002a597471b827f06420d5c08f8955090a25124aacf4d2115251608f846925660dd471589ab1bde597c4a28ae10d462cb228fd65d1c6e4b5c9598d2304821d141a682010e961cfc08d851f26b655bcb2b451f823e11a49598e4906ea25644aa851f06c61a946f74d23acba38dc88a827f04ea03d439386051a464f02b2fcd2326a55976b2d965caafb0f24abe565d823e121471b83c9215a0de408f911508d20c849ff93529c6f1be471b565b8e8a537271bd2e1023d02ee71b80baa5ab4b542fe54418de25102289c5132205596613f8f16acaf0dcc6475653969a226c5bf46ab860e1aaa415cd11105632a2b14c9bd141617dc50455059ace37e46c08dbb1bee344426a829ca2c3187c8b05353ac522dfa95ad3571b5929d69a992b514e939fe16f82e1002e5412414c8291cfd567602f80208b6310ac2d891fa95172d549f48b9895032e749f48b58938f1bc4309437f9516271c1bf8a80ab23281c9f489f2814f029c1b68f57126938eeac88cc69c732da471bce3b1c7216fc71b4e3b8b7216ec71d53c1996e34fc0248d9d196e391c6d451618b7e458299bc39b266e27129a7d61d145d0e6e1c7839b13e5259608a8b6512c910962128446a3c7594c52c50b5a16a22523c7d04105951d662e187588aa32e7c50493c11731051e9b9878e8153051c054855123c528a6ace83a8939b27341cb839514510b9e1b382e7269d59568698f390aa5594e5cd85f71731537639c83b0a54356fc9ad8144930f53749504905a9ba261c1178904aca336f46fd8d83108e344ab27cdbf1aba35dc14e8dbcac9b34ec6a78d51053a34e26bfcda71bea37cc6bf829d1ac958166ee8da11ac20ac4b0255c384f637e24c3d4dd2542261aac8ccb1196e332414e8cb2a2ff509c8bf55858bc23cba589cdb31626375aabac01f093a279aa63d06b2b214f9e1309060a76b16f41ef535d99a233c41798cdaa54308dcac250cf9aa233ec1798d3a9c43343c6bf82f31be92ab626784b71bcd2aae65c80ff19c10d8e53c8aab155a29c41b18a829a8f09ec6a34e1d994609ec66b48d191a224a2589c4cb1a1123f65888b1308e223f25d6c57b0afe16045d64e01807205ba081c235219e040a6aace231c02388470e88011aa9274e4e98b009bc3378425e8df4a427484c950521786824d7286ec6f127cd0a76158829c9f4f031c7d34f3b8746))) (q (q (ReplayFast.packedGroup 6 0x81e70380c7221e3c5c5ad83351a6e19ec01c8e6b1c0e07a40f78ecb05020a2c0fa8e831fe638a44e09385062e4434103931f02c62ab459642078e4e382410343359fe6381c0fa899316b63a0c01c833506c61bf46c990f709663cd44d343639e2e09fc19a8e07018e3fcc88781f50e4e264c7f785a916b63a0c01c836f204643dc7f084b31c261d2c3a4834d058a0d8c48d8da5073a35f219ace07018e3fcc88781f50e4e264c7f785a91d0600e419a836f23f64ef43a591b0a77b0dec6d251b1895a031c3a49363150a3ebc7e98431121258124c9c9931c0f4b3c79149938a1a3fbc2d485a516b63c5c8878e831fe600e40f481f503de1c9c063836f1fc2381c940843108f615644c99363150a14427f0c2751d061b4c37e827f05160d4c1bd962e86df07d401c910d23620dbc8118a85066a41aa703c0c7007242b419a92bc9b4735d46d682ed1b0d356e1a68f35177a46e41a68a4a95cf1fbc7f087f0937f170495f49bb937626fa103ce07040e2b9a1e9cda91b5636b46ad8d9d1b4634fc1ef85e107a527be4f7961087a70f4c3f7429d9b0237dc6b3829d1bf10ba670382e905ee3612709c35706b609fc9de4e0f89ca14fa706c4e5222938267098e0f1c121c3c70653b789ca05b2036c27b00da465290ac02d24294e9e0ed8f5ea7471714a1c87a49c870a9c91e895097972f2c26884cb1bd12f2e68684c31a1d2f1e6bb8d0505e636fa569cff906ed0dbe0df8e4306dd246e5698bc71796311448d4147828e0d6a9a5c1c706e94cd6329846b21c9228e119865889df228c2778b82a64b3c342e58f8324e54c7612c9326a59b4b34970ce831a494b362e28250a5632ad479452af803e0054150953899a73a3c17c8cd30fe92b9602480f515c94a8e1419516a54317948a7c5c7229d0d7e175835ea4e7184c51f832a95830be4560527180821394811519d8e4a44e2433c6ef227111de43384769ce300cc7384fcb85123a9227dc82f042a467427d4eb7887619ea1c3c0ff070d03ae075908a8f530a34778476d8332132c3e0463b8b8218ea1c6c0910f521db44378f2b017e0e348bc45fb8b7217ec7e58eb6a4cf0a2c030524183e64f6cb0150b592724b221c0ca5f0702564a7cdd47d154537fe0668f569a4337c466190b51b89345e01f8e6a95d73e6ca6d49b59a2e37fc69049a793222bac4d389b495d72c041a38aeaa467041ca7c89049a4b0a346924b07854e28fc043832a8f1f1e3ca424ae386ae4e9c1ad4abf920e12b419e470794e223e455f8b0716161c1c5714e8788f647826f0ce8707c92ab6ad98aad1bc147fe483833d9b32337419e8d88a10707d43934d9f948242ea43acd751b3e36746d191ff1b4d193e379908288a3442c43a9178881f04bc01385df0ea2207c327879b2336539c20780dd08a11e2e3c5807aa3df402475251e9aca638c45bf51cb80664c928acc5a90b4a49021e9c3d32545030e85280c2a17b36546808cdd1b1235cc4408d9a8a93552c481436184621464364834722e506e67528a2a834b0d1c36485190caa036411783b902fa15fca66887b0fca1fa43f08787105a085442c81a5218e025c2a4813306c2019403581b88dcf0d1c3734f8188d63e0485e50999732482c5aa4ff1854e4fac9ca90c3266a551a7c3c07d1d493d5e752811e9ceb3a940914e6b89b643da251c5e109450b7e16f82e1003e3d5a733c3391f8938de9f294e0961f53847c3908693632c3c19c89b095b70a9c9ca93eb065a4fbc1538adb272938ae193934a9c4b171c8f44e2380fe434436180a11c3135560438a2a9a4b0a0c147832a80b70b0402d4d23922a02dc5054a218e4618a4a95920092ab1bc451041f785e64aba075cfb10ba20a34145827f03ee48047418257002a48344aa80eb20c20ae439e89091a8a376c6d992a9197907de13f82c9043e18a4a3c85d103ee1cec3a0924f06e507de741910f04fe0a2c1468275236a19dc0fb8d2292ab1744900827f20c23494075c0eb04fe2552692c73d091107de13f873b0e920b240fb86049a474cc4af093c099f32a7c4768471153933de5b6846f121517ae27f85ea96d74b24a40926696d30ffc28449e3804e278a2aac5551989289e8d095f9198903865b980e1159527c69f08a0a904f501c6de455583323442030c061236a051e413814713e208ec95981fc828f27c408f847f028e01840b690551e464e1c202813f13e246e413f88270e8a155421686f92c6d1556959816d0e4e33dc2568cd50aaa0dcc4e88d331aa9209e0a3873900c2289c81889f1028e1d141d5803f2446095c24390f7088e169c884882696572dcc7fa8aca944f596c0a349f1828e1d1403080cd29ba1c9c302900d0da609d413f92232c5d277e03a8f432325051e0a3900d00c1045e01c80cd022d27668f78b6e86ff27644e5865906fd121e96b92b30476289c952414780c246d45b48b2b023e12144f88b6916560904100811f090a046c07280e32566018484d8487028e46e49304147a5ae090408d80e913be4fc439f811f08d24acc1a6814b06420dd40a349dfa4660162243c3c91655051e5b589df090e051cac54cf7890a11242728a1a99ab13942234b2b80c209fc01f8357277a01841ab827f16d24b5c9598b2b2c592da6030814b064200e406280cd16d209041a687a102d2486411080e701d2043c3a582570b4a) (ReplayFast.packedGroup 6 0x3741b2861f0f3601145ee85db10b9011602280950e9d037636583b702f604b4125802f079a1f643ee87d70f9a224c10a885f247e4ce406e85db0cc2186415d865c8e3706b438d88a91fbe229c5d38045042934de2ed86191d7d347e6ef80ff19e1347694a87f90ed21fbc73b85e104f601249089195144a435470880749a3709ec8bd460d8c1a18225e7c2b5179d20a60978828994f00ac6534cf58892111c23e91e0994f009c0178ca697bb3e7c44c933890eb21d4a0484d3097639025e7c7110b7e544a34ec6250d392d869ee93c086e30dc486f47598eb24a3a59cc5bd2355298e6fc86851b01277e02589de94c317dc4894a539a060ac467e4a47809209ec960446b88d64bd251bc2330c6a1962519ca63148e28dc7bf8a609147294c49e93f51146296231dd5791e0628ca09ccf23237204e418d42bf8caa0afa14dc15307220c0a0e7ccb51b12362c6cb9491252904a67528ca8808f02442e09487079a187c0ea81cf004a18ec444886d0fde03dc74c829b0caa19bc44182150252011c5d34b2d860a3c3a595c02922251e3e079878e930f005caba45898ad21622482c9050b06261a0e1c2a703852c6692791ce96130a0c0b949e182ae2782199c5b9066506f611e81bc8e3b148438e4adb8476401a53ec01b2a9124867eb892084db09b49934a2385f2463a50dc21b1f9a53b24fac46903750e0e1c18fb893271074a7b48fd881a153a46bca4120d522c657e8af52a8e11b4a614589846614742c440a5814a0aa2336c2b31a710fbe4ab8a6e86ff0a4c7d840bb81763bd21aac31912e108a611382290456235a14bc629211a0aa4a77829685bb02dc3d74297802a480a135c73d2ad9070e13581c3143509ae80d86292c1a0a5c16e826b04321c8ca9f42dd848209aa14bd56d0e7e55b4314960d05ba070c14b835504d608ec39c8971221e406401f8e8309e642b468e899286ab01841aa42ddaada1cfc325862907de070c16482612af60d6c515426ba926046a0e1c2dd04d6090c33680e7052e48042e7848520ea3b7473a8e230e8646fc06581c3028604ec11184f1144614ea16ec73d04d7406c16e826b2ada19b407392d71f62174423f8f4d04ca1ce4a4080190a7e14f424d850a85bb10f4135d10f0cda09ac286862d1e0a047c93182dd054241740d1837f0752368216ec66d2ada192c7ab811f0d8648349b2929b01ce0b7445887392ae10b7647e872305ba00624f5cafd14862ba24c9c971132627524ecce530b6a09a4171499394fa346c67a81d71a3d19b631483ef8552005480c426baada09ac79e8fdc84d755b411d826b2036506a135c23b237e09ac7a642978e3e55b2102c2931455071e0a994fa816702cc3a741a39d4a0a2c7418205054e4e542348f8300c6071c36982971d4a1d1413a807f27d62b6c51183ef0a1214346cb8d89279a362c2de87e521fa1e1c43481a30fee492a1f7cea500fa19b214bcea5040a06249dd41c7840a11a403181c7148241ac9d58b610a7e3a940dd807f13b23fc20e3c2a71d063e0c0318ea504ea27d49f58adb038e0fbc14b41c7854e27d49f58adb1d4a01fc03e8993054e4e5411883c51b261f943f087cd038d0a5e1539395046211a4286853f206612b40dd90c3078a365c6c48d3d072a1f9c2de91ab13d621e4333829693eb11a41028ea500fe288c03e89d90cda007cab893628cdb101c2d291f2852f19b458e41c79dca0a9c8ee939527be27d45658b2b163a0a5c14a934116720b340e38376944756549b249d9aaa65582336c66d1631081610282a7165a551a102c2a7040a2c248614205854e288c9f58063272a27640be82052a8d2cb6153939506720d049f5874523b92c26234823b054e0334090939500c62764511817d03764fac2878fc506f2395a511cea50e8a0a2c50f420584620e445ee8204943f14f47948d9293b70a9ca0c499381ce5604752497b86f207fc4e44961932e4f2c46c495d96a611c45aa495791ee02dc4ea49339d6a0a4a47ed0610bd2425a43ad4091a691f6e0158bcf03ae003c0ad47c98092170494a827b0bc21fbc96092bf22e239dc11787db23291e262e592a28f0b09f4370819d1e891c5621f8eb687a70a047524373809644a487f436f81fe1d5a1b1c7030abe3dca19ac21f043607e218bc4e703eb4b1c39e917483df287c51141e98dba3d720d0c95713b624ca02dcfef0b4e06849c9923900b607d40f4925d0072419409e837283433c5c70381f503de09740d0429d988a2c2212ec28b1e69081e4bd895d12c1068619a80391cd63c5c70381f503de081c3a48ff3221e1c9c4c98fef0b5216dc13a8b5b1d0602bc0a592870e8a356c3a583211cbe14fc2568d7f1c760c5cb26829d2c9e01242f08895229a00a43f787f90fe239dc3b4886504ba096c03b85fd0d9605ec06c822f0342450c3c287890e261f243ba9341020e0bc447e420784fe3cd20f7c3351fe6443c70381f50e4e3fbc2db8b5b1e2e3a0c01c81ef04fe39ac103813d221a0dec18bcaad07a5081e19a803903de39ac78b827f1fe6443c70381f51fde16dc5ad8e831c0212b43938ffd06f60f4a0f7cff31d06443c7f785a91c0e07d41038f17250e0c5c8fd81e903de015c19a81cd0b4e169401c8e6b1cd20d8c4e0802102720c6c139903f08562ab46bf8b2d1b561c5443a4363818e381a18bc1f51ff9)) (q (ReplayFast.packedGroup 6 0x2dfc928855f1fa62df20e2c011197a2e04131811f121611c45bf873d0e860712131c43f1972330c13187fb0fde4ea41ef8ca90b6e3fba131c011070610dc65d8cc3170a098c06681c3140652cc6584263802210dc65d8b81197a242c67b846f1db644b414b8cb0843b00441c18b85198e0874008867b220a349477540bf8022047c4858cbd017e2dfc1be847117021d040e2c6bd26ae332205fccc30e7a2e14a0095ae802307145c28011017e2dfc2b68cc2817f02fc66381c5170a120c10ec2d71701071639e80bf198e00440e6870916fe0dac651843b086232e445a8cbb19860f7c30e93ad0ac21fbc3f9855920b63e843fd886f043a087c59b911d08261e7c31c83891962112c32f8cb7203e4b7c94684890b4e520406581c504c63ba21b5c36b19850e0e65e838314061cf4066837c870732f439e81cd015e2dfc1be82a7205a4e049fd8a971f5249ac5be93ad048206bc8158b4c86fb2dfc48584711d8d0dae00881d9115232a205fc011039a10f46618ca303b205b46544011817e10e40088cb8817f331c05f84830e7a2e045c282d78c6a2a5a05fccc306d62dfc5018469017e157c5c28a97198e0df41bc82d70e4d0df639f8b4d196e421c9f483a70fc2143459b8af70faa4254838838315922c6c14a963320d50b5e15a91d3194502fe5018b7d017e15dc88a8843197222d4a5f40bf86d649ec66387090e1e51bc6644011940611a45f38be50c5a10f42178cc3194632ec01694df01261fbc3fc87f518321fec3b8884301ea02fc0088b7f046e0b5c20c84150b3a1884311844b1d5a3f2424487730cbe19d442c8cc50db247f216bcb7f087a328c2178cbb0126330c31684690a82157c2a18b85197e472439f86491ff2112c5a68b8120c6105c59b862106fa4392008c8c31182160c24185731702264416b817702f200421b5c5370a1e330216bccc717ce2f94217848508f632ec4858b6d0a8e036c117879528c5097eada92c082c30b241b5407392322f242388bc480cf09d4752827500ce01cc78b8cec80e7019c13a80731f6237da039c07327ba16840338d4d009209d47868f211c3a00a42e082b51e3e1fbc3fc87f50fe639dc3c1877110c221bc1c68161105600fc77c8f690b5238ec3888bcf1d2a18f4178859d0c32360472f813d060a097c16b80ff1d3d0b5e3b88ec5017905863ed81d72a3901ce0578067188e31242d082751e1a3c8470e8fb11bee3c7c3f78125254e20ac0b08d671c9601ca0b0c275049e005412885a7254e20ac810806726120aac7088a632be60d7416b4073808e47c2033c27500ce4a9c41540678b4209d413d80671e2e335a033ce751c76168413a8e41282a3c347908e1d112a1fe43b887690fde16f413d816127ba3ec46a7807300de019c7a98d3b0cba04bc6a3953b1272489c69c465d80520f3413a8ba71d5e0942039c2751f62353c3e082510cba3d4c0398d3b00164c24336886c8cbb00a41e6827500d219745d38d3b1d5f4c2469c47c18052003c00680b9029a01ca0b0c8950ff21dc42de802905f6075c0b087c1001e482273ac2752041394e34795829c3b12b42d08e41282a394c41584d5099612fc71d93f91c3a351a729c5a104ea00fc7b48e3b099212f49fc8e6b1a8d390613e82771a99351e6a38de29c3b1a3c8bb45a184ea168433ed0211991168613a8cc51e1a32e490f882b09aa3abc00b803b1c3a46dc6638f1f1c821fcc2d0867d0d0a1a0c4378cb3197e0b941ae87a7196254ec9ee82b51d293906662921f10563abc01d8e1d04ea32bc7868cb909aa16f41e685e1048e3c7c3f787f50fe60494897879b10c221bc658861d19763ce4128835d03ee32cc98493dd05f62f3a71dccc92b863542708cd3b196609ec6c04da384fe456412a4d7fa0824e1cace4b1785062c5a6bed0ff227a14648c94395a66e29bc574839513a911be2378b8094c357e4b1480b71ade29846914d5baa663dd48b3406d8bc201b2514d1d30076434407280e70442086c10f8f151ab61694a418a29115d13be2778ff31ab513be073803b21a204f4072822109dd0ba61748da289df3c54205c5a5115d043e07380e3007643446be96591c0e043c8e98d7f2526102c9bc8a4a8817102c0718a4b02920b6485d8e231c224fb42774e238e8a1ce41d54e1189e214ea205c0e908163a9c514c2d9019a28a2704cddb1b1e377c89d8d089b4b376c2ef8dc29aff086c10f94830b4a3c52087cd7d1c0e04340878d7f1b42369465b4e0785063baa6d2d6591b0e36ac6d48e4f04fa3a0c8e98d9d1b5a00a477e86dd2a8535fe10d8d7d2cb20f2c07392eb1b4a35fa700ccc71bee37ec6f288f31a253696b2c803b21a2039c110821b043e3c542d29483120e0c6c39c82d906f535fe6cc82b11ab135f601d8f331ab7043478b8f150b962f769338292965b1b7468a4a23832e076400248e187a2024c8f548d1885a119a114c22911c22342454c1cd02d9229e26a875490bf012401485bd0bc24b5242ec4eb22111f7617690ec8fb3065c51147d799de03fc6ee47bd809245f436d8f430575197617986851d1e4fcc3f786d3024a2cb41ac436589aa170c8c642bb84f639ca022c5bf0d0a009c3ac8e8f27e61c2c3f787f90fe21e0c02240dd805e13543ac40958b3a17e2022c8471ea6089c09281f7035a3c3c342812d0496135401783cd0f7a) (q (ReplayFast.packedGroup 6 0x31fc3078c832aaa2fac0cc85270dbe1ea462a460f8db644642cd8c5305f654ec62f45e3880a14d421685d71006307a2ebc40502d60fd462885d718fa52c44118841295632022ebc42d0a6b31441fa8535080a319c0b583f518a216042bf8c6f0e1e52ac421887122ba30d42eb8e870e7a10745d984991751175e410841d0b5f16042bd8bad09322e9229acc6b17aa31ba202c16b18a20fd42c09199101a210ca558e8318dd05ae62884ad02d61014418911518dd11d62c0857f26511016924816b095a31441fa85bf18de21d401694a7192204fc5e1802d296e0f8c64087ef01521d443ed8c7687fb15f42bd948f07ef10745c8416b895a314426784b909a60fdc0b5911518d50fde26284cf095a4454636416b87ea3144057816b222a0a2463280a9088d05ae387857d0af6445460d813f02d615d441e8751027e0fdc522416b807e05aa1fbc04b0b0215fc8cd83fd18e2178c61686790f110fd614483f518e649241fb4403812616042be949717910fde14483f518e610b464285d701260a241fa8c7318a216042be8415101a209442194b1192a0f546158bc9193d0fd61448c510b8600b41fb8c9b09920fd44038ca1190a101463c8403106a3252202c28918a20fd465084c90afe15ec94787ef0fea1d4441b87db0a462fcc36f829118b1100e2c0857d0bca115c2018b7109322db21fbcc510b860a241fb8c790a6a32540548c8508ea201a054c4ff08ae10145d680a90b22017229ac28918a212f4a5888250fea40f464f43f785120fdc6508c51193e40f43f787510fb63e0c5f943f7805a3144144847512310fd626486a8851329945df8c5111462cc44368c03150e306c637949f101a20244128e85051231ac25c94b0851331a429a8c65051217148908c70851331a429a8c650b0215fc89083f707ea3b24638804b0bb230b433a860f05122fa229ac4db09fe16bc39c858f0a692efe4518c510b8652dc5df4bc3a5162fc25dfca8710da46d45fa4b3191462a1c532886d18a22cc42e894cb0b8620c44038c0d181e2df46088675179e49947c18be096fb15fc2bd86db0a4647049da4831899220c2598cc0918d232242e184c9100d228e54388a3236a307a2d7cf4b09fe16bcab19426950f2994451886d18a215f42bd8bc3150e319c26a8b7c8d5315fc2bd86a8950f314443688a314ca2f0c59885bb150e2f1459885bb17862a1c5df4bc98afa15eca4c4bc38b0215f42bd8c03180e13547478c0f0fde1fd409287fb1086026c20a84130ae62fe4045861703b60aac600835d06ce07dc5fe4b3196622f245e18c03180e30442e286751d1e303c5e7c7ef0fea1fec421809b11522fe4384920097872f242be857b1786319c5bece8f19022df43fa4bc989aa2f162698c6e97872efc2e18806977f15f42bd949f29a231ba5bec1d929352cc66048c7b18d2170c543c4d5100d2996451886d18a210e42e78c0918f6322c2be857b293e2034412884314ca3084269949894cb43c426f84ad2962321a451c86d18a210bc60488a3086631a2451cc8b0afa15ec81e84cf0fea210c2b981d91145298e2be857b207a133c9fe4807a93e201c93b4a578b864a3c75987f10b3e3a2252ac6df0a4529169458be892334a3c461cec1224122d60ee92148d531aa494748a98afa15ec2b848a3a36a308243ac4cf09aa309a436c43d188120ae0e691b88fb716042bf948a8a27144c35e47c1837e0e8c0fd4453a9b64e34229479f846a510a3cac48b0a991dce31a93348db3043c091466d859a4b2232ec1c3085e4e62328cfad006600e408d463d854e3e0c03086128c7718d47bd440f846605f4364858d202e3f3c42688490096224c408817d0d9208cc80b900b21664b2c96e8fcf0d0617cc013840f25f9144e39d85128c472b5c4a845659c7e159468584b91a2916862d088751a623452310c8f715d22bfc7bc8af48b6f2d345be908f166d168643a8d351a2a12e469745659c7e12ec2698de68ac3345436e8d10871711c49f443638de21364712410b8ca243142b28bc30ada2efa042d1e314be296c042810b11ce587c1b1838b148a15845178a87147515861d181bf047a157c2b081fb14ae033c7d090d3086239ac87c93f5086e38f470f438ba3c6042c47382372c3e297c1c593f50b190e2e3828a5d14b6212c43b95f9071651ec59845618abe400452b43638216239c52d8a5f23c658a44358a2e8217297452f91e3127a042cb1493231475042e8f1810b148a28bc52f893d04664fd452d961d0716228c1b183819326295a085d1e3127a08cc9fa80850482297452d8a5f037e0e8cafc961d114603a41c08469256e29940854381874609042c6884f10f218ec7c98f351ca2029c1ac408594ba297c8f18a490ac24fd44b38d2d2c520e040df925904762cbc0669031010a42aca7a43819492297c5228381286e27d452a4561949229748f1961f1dae24f22a3c4e31fb50f061e08a9e88df054c4a8441984424f1a1e0c0b714110ef65d78e4913890e261188f1a8707331c0cb8d1285e30bbc1788d1486fb582c524436bab523a9216bd0b122650a5e1a383bc84c715b41e0421d8a5e41ea0e2c17d0a2e4dba05fc01705b2292a008c011198e087405f4011838a2a5c3248b85054e242c6618011140634ac05b856d0742328c5bf8cb7086e1d2caf2401199860a9c0088cbd0e8e) (ReplayFast.packedGroup 6 0x229443c8f011561084e104828907ba15f42bd83f7088d08262be857b0b022ed40e08bad065a0a241ee80390d2e1cc410481ff03f20de44d1823d16be084c24c84ed0a1a14bc5dc83472315084e2bd85810afa2ed40e0832d03f208f45af89a303fe0de41448213174a12bc61384c323022c12257c57b0b022e944d1815716090ff62658c7e865b12bc01c832d07fa0a241ee93d3088d12be01c83fd05120f74249c71f088d0cb61fe85531042026c23d80390926139c196937f08750cb601c849309ce1d2c27085810afa15fc4d08bab16ba3a04257832d164512be2c0857d00721d2c5ae83fd0136000c399820909d2120c3169417176d124ea00803887fb00e4249940107f9124e04d803909c2139c24985810afa141422b937f16e1124e249843b813616042bf843a892715f42bf857b175a10745e6409b8926026c610449381020a24016857d0af6322c26881d90ae6210c8f64405880a30aa23ac57d0af6320460f949d18f9101664f840319090a2614485810afe15ec2028b89087711ec5b74413838208fc0fc440581363a0c60d80810826101463744139d060a2401c85810afa15ec209843b17222dcc40c81c108ae0ffc4d7844688770a2404d843a88270a2404d85810afa11d411f81f90382104a23ac09b24fa00e42c0857d0af62e445b98819038217542138b690a161364376853e887708fc0fc81c1083716042be841388f62dc2144c09b010231a46108289191610160ec85810afa15ec5008a07253a2812144c289191254c401c42899916073461084c7080a2fb4209883d0511104e01c881f092646b464344058a1a4a0461084c7007215ec0cc84b5190e13744d24289807215f42bd85730aea12bc38486c1190d066e01f90f881373fcc01c4081807202047f98bf48103302401c85810afa0204256809b180600bc0cd8c13085e301c1448c0d09b2302c2498823104a202c3fa84130b320f92144c19b1826026c6018081095a303c0a580390afe15ec28684ed0d1e4ea43fa88371086148c45486d30e1241e20cdc09b180600bc04084ad007215fc2bd83e70fde1fd440f88370926302c26c8c0d0a4a020401c84ad0136300c01783e70fde207c2498c0b09b230340cc819b17c243ac5ff416b8b7a0f9204dc081095a00e426e8c0b0926208c405809b180e3024a5184391825026e2168c088103302401c8c0f02d6020460889550e121c7c609809b222a300a04dc57d0af6134401785c128450206607809b180a0a2460184d101010a2660480390b0243bc5f08439085a466c6098c070ffe202ca51409b82d6303c01c809b097613446058c030d1e13fc792854682d7303460784c70137175c604408191863d8201cc16b0102303c0b5808101362fd41448c130072310462884d3292a10b4603409b810205ac04d8c0b0512304c6288bd5181d026e01c84df222a00e2040c0390876310201cc16b18a200e4040809b180631bc269805b1835026e040803902d63144267887500b6303a040c41b010200a42f18039080a310414484310136327c1fa8c80813731442e183e50fea210c3f787fb051215f42bd85350ae23214389809b18c6494c61d44058836020401485e3007231041448c510afa15ec23a84b9080a1f6c3fd881f296210c43078e8f190a327c3fa809b108630ec2b981cd272512e620d8081005231442e1941e88eb0a246288c270a6a30aa20dcc4102d60a246288c0318e611d46374081988205ac1448c510102300c6398c6f083611d6a4a843118cd106e0408be918de05ac601803918a2131426984b918da306c23a8c6a810300e462880810836133c25e887510622fc46488475a0e639c4028804f1d61106e0408039083611d402d8c2688eb0a2464f8c41005e0fd431e441b81020a24628841b005e14d45f9828918a200bc29a80390a4e32847e58c3100621aa463c867908e91aa601c8fe88a4f00c4628802f0a6a0a2448c8fe918f1106e04080390512106c02d8c2a883731442e194ab108652fa040cc51007231040b582891826303c5f084cf17aa52ac2f1883d005e1d443fd94a3180e02045fb8475083630145be8bd1182100e601c852702d62fea293cc41022a2f9a01ccc3d02d6314440185270d52133c25e8875181e324401c8e6a8d5300a46208c510bc60fd429a863d8862320229ac5c30a69149e0148c4118a220c42f183f50a4e10c463f4527805231442bf857b24ca149c35487f5033a20dc42185230da652ac62b863d1939200e1448c4c8fb71f6c33ccec11d1d183e62885c307ca1fd44218c4107ea52ac6488c8118ee02a464b45e398a2170c0b582891826303c29acde12955149e264857f0af6470c932440589aa15fc2bd92650332470a1fad1e5294505ae0b58c5105123234645870f14c63a0c634416b98a20fd42df816b080a00b4a5383e50fea210ca558c9102d6101462883f50a6a149a2ebc5810af62dfc23d8b6c8a4f00b42df83e50fea210ca5588370fde1d444038c81184e15fc2bd8527192e2df464e900d14aa315a29acc5107ea05ac202802d0b7e0f943fa8843295620dc3f78751100e3204293857f0af6325c5be8c9d1f0652845f84527815231dc48c87db08ea32745f88fcb185d10160b583f518a215fc2bd84050a6a175c2168c810e1e52ac41f8843108a20cc438888b22ba30dc2f1804309ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce474183a71cfe25c46c48d9b1a023d446b941819d0607b4071818101e2017439f910f1cfe385c85e4181a1120e9c84681fe81e3038c07880e303da017439f8709039a1c9c39c8e83074e0a94a1082791e2a40742d481811b1235646ca8d9b1a0236646cb861f005e3d448798d730cce24e46c78d9108621a0c6ad8d8c830300ec1558ea70636292c4d38181014613c47d784aa855724e427889a684f350840e6927d067a269cb1d831a81c707b402e82ab01c61cfc39e81cd0e7646d4393873921060e9c1fe8e831fde093415285a923f609e40c283f7157e442213ccfef0b4a172c0f881eb290612244848ddb1b1e377c6bd82791a890ff68da872703e207ac1d3908303da01741558e831fde09341528449088e16947d38459212255a4714928687ef4e14525426580aa0a4a0f6c2650e7607b2132c05d208a0aaa0f6c05d0556038c39f873d07ee0e9c39c897107fa101482e903f13123ce474190612082111c13281ed250a033c7364405891224246c743fd8e460fda00cc5d100310fde393805d01c61cfc39e873912e20fdc21e91b503fd0fde6c78e45236a37f202ece83055609fc39c805d0642038c39f873d07ee1c9c1bc83a707fa112401d8405284224141ab831f059a24e473484f10b6d102e333802906650ff61fb8727074e0aac13f873900ba1cfc1fe927d08163a0c39e8357063e24e49ac440b8e7e0fdc155827f0e4e0e9c74184471e72017493e87390e7a13cc1ab831f12723a044d58ded1ac637bc6db8ce9244a37a21fec3f70e4e0e9c1bc82ab1d0609fc39c805d0642038c39f873d007610c47d79421080a0ff4279890506ae0c7c16685b6880b031c57043fda8420de413f832107fa143423493528807178457343fd89e224e48e743f780ba03c6887872303fd017639c805d236a1c9c1d390830e7e488c1ab803f1fde002470985a909d647ec9648e35084a46f202ec73d0e72383c8da873f0e720d5c39381eb03e20e9c84180e3088e0fdc1fe80130036017402b8ae31cd638d40788e690b610ff607191b521061124223873f0e721cf439d803f1c262704210848887ef588c83942aba54e05cc39f83f7074e0ff439c87231e2e093c12880150b4e0aac72588eb22de44ec1ad95b087fb1ce4202873d07fa100c55444059d0650821fec73f145a29bc1fb83a7080a0ff454644058e7e28b453783f706f2421c3f087d5080610141ad95f0880b0e9c5418379059a24e47688e69154d100e39f83f7074e29bc51683fd86b657c4741963a87ef3ec439340e3819a038a0b7d43b2bea3eea071ce8307ee05bc95280e701ca038c72b83a725ae00fc9538b5b1e663fbc2d9840b17b905be752807d0476572403f83f702420444848816f095a07ac1d3873f039a38a498a865d088e3ce439c91fe87ef56648f792b2824308ec066929b03f208ec066812101c63d5c08f807f25363b2c74180e9138243dc7348be287eb047c09080e903450f6e066937b0346047a1d6c73d0e7e56e429c43638a7a3552196d559054e40ca144d355041a2232109c213173a281c2b78b7e8427579cae38b84841f13648a84209a4a247a20f6c1ed2481037ea839126807353a48be40038006474c01c40a98dd6519a04dc4d9230902061418a3e800702a4040809b01be000c9bf85d6800710ec00140df8136106c00140a98136163c00140818512082406f84d1097e325c64880a918ee083c0408c9c841f0a2406f84d10412325c25f8c9100721a3c10740df84120cb41448c27184a12dc61180a9183a02041098c288153037c054809a81030a242de8081005a230c1f1421380720cb41448c27096e308c3478209184a083e25685c72305082619682090511037e1968289041e037c104c4cb0986309a06fc08101be527c3fd87ef29be0a2206fc20f0a1a0cb414480810afa15ec6408c1f041207642b9884301bd083e196809b01020a2401c857d0af6083c6408c1f18fe076426884750ae6210c3fa8f611e3e320c64286750e3e0d8a107c32d01360204144802d0072527c4068843041e084c1fa8405075a1bc433a871f16910eb61448081100e16f41968c9d179230a2109c081293e1fec3f7832d051212b410983ad185216f4a5b43ad81360a241ee83ad0071084e256809b05120f7401c84d1042632741d6c49312a9084e14485bd2495083e19682890102325c61284d117910826196828907fa307a001c57d0af62e440018581013611f4a4640038412026c14483dd0072000c1098fa3083a11fc223905b0aa6483438f820f093245a43a289e5075a100a107c72d041e15fc2bd8b4517ae24745e9878f0f662b52109c0030412026c04085810af6283c4d183db085e084c15984b50b5e595461943db8b0215ec1048a0f13460fdc14483dd00721a5c396820f088e100c392855317760f6c2d744b5865a055460b40038006026c2c0857b095f11fc5b940038412026c14483dd007215fc2bd80030912107422389c5155e0fdc2a984030d1e126439287450d71100e196828907ba020462f8d031686100c63043f7865a02040eb81dd184d000e104828907ba000c39985810af62a945598a8f11de3e8c20e89cb088e18b4a234213865a020461581d9193d082604d8213085e3ebc01c8213065a026c0ff872506f218b4104847d0d2e000c399872d0afa15ec5ec8bdb0e2e) (ReplayFast.packedGroup 6 0x148c0cb8077001a1f646948ddf23a620d20bfcdb3112a1fe43b485ed02fe21146eb81b51b863bb46a280672a1506d644a87ef0ea221643718dd482ff052c44a87ef103e1d442f680291bbe05fc6e18da500960fec43f88591baa14c434183f3048e092445d8d451ac257fc13f81b487e704bc225881f07e6284404584112aa2372a42cc5ed1d9a54dc1828d4500ce4692403cd09197a201c436819910b2375a436c8071bbe36cc65e902104ea09fc42dd0d51a8905fe44a87f90ed21fbc40f8e77064200a42f683cd059a3bb442d8d4500ce3754123864f0092484409785312a6a391c3a7807701b208bc0bf48079bb21a5c6848db31af6549434282f30076201c06e485b9d9a3bb418291951a8921666ef8845a3a620f41564809807e1b7445588071bb104f64018d09027a2024256928a90133a941e98d450bc2363c13a86dd144a36ca401c8031d491f3e4048d448ebf1b7452b464f8ebe2252156c0eb02960ab46ec8ddf19ca00ac1908e831b66220481e87ef1cee11243168fb124ae09d4145828d1a8a27bc65e8ddb22f643548ca9211031a1f3c94440eb99ca00ac37980eb1d0612ee2248db31f62495c8ce8275051a351432f917b1bb503ae7298dd519ca376425d85d5029636840ff864f09c61124a3b8db31b4243ac65e85d50056376c94a87f90ee248b48e880eb1ac1193e32789d705de35ea420c4bf107f44546d9483d829620d625a8dd890673e0c6ef94771b66375425f812f197a1f646c748318b96208e2f2860a904344f46e1481989ea4102405cd7b05d604b46d99163029650fa404cd7b05d604b413a8307101232f40138197009219e43b0807690130a3c190825905260a2c6c7828f1bb60a046a28d7b23ee052c6ef82ad0ea9200e1458d8f051e0a2c01a8dd910123ccc40148098296382478c805d0e421cfc6d082f503b6274a401c28f1bb6200c21a8db30da600d46ef8dd909aa334c403c70f2032377221ac03509ae151cb218dd51bb2377c34182f922be221c445881f0f02459c7458dcb086a3392401c28f051647dc37e47ff9f8e11920b5d123206a05aa109c21312162dfc5a68fc117011f6e48b88e3122223dc48189150d422a423e0c5c50c151ef60b68d0102ab0554af747b38a7e42b46c9478fa7664ee44fc478d8c0a57523bdd009022a435a0a0c6c3021a05023aec2f705ea34521c3c0250b720e1a37fc6c50dfe1a640c088908e6f137488a46b18d0244ba0f8c6eb0a2507ae0f581f1044512d625a8ce48c0f1dec3ae927d03fe375c9408d09039a1e3439b8fb120363a0c3588275197a36cc2218ef30c4e16f43038dda8f1b427c799477ba3a61d7674184f28e6f4ac478945ad8b5a169c305473582da340a399d2f10c151cc655d81fe8e5b3eac2ab471bac1237c238bcd091b1e376c65e8ddf11e63752389ca2902451bbe50c89348d831be449346b9847653c2354c9cd14991846786832a8c171844970860a8cf339dc092916520ed04d6ad081348ceb4b843a093248ccb4b840b9465d9dc6340a320d06b0c81194610f8aec8c7b13cc7a344a3848e128a30ace972335183e2f285d68bc71bc42eb8721126d175e8a792e1176116de13d95848b6708f43e045b182da34522d7c6a51a290f6e23483da8b3309d40b982750b3114d634282f327e5055629a81551255166613880668b2313546dd45819bf61b746fb457f8e821d24483457da8ba251c1a38a50819308ec7fd80c903fe059c535457ba47632a22bac665030115ce19893271d9914e60e18f9282ab05540ac89688a6b05540ab89d48a4f09ec3de45258bee3a9466245239bb609f465e4171807e51bc02e81708a17033424344fb82da08ec32844ed94de2c0c31a8afe89d3016c27844d3a5c23baa268c69128dd133e5e58d05098e36da249d5bb06ad10660278466849b2b2c249891082d342b42868e830832175427987490832143497085d11e5219ec23e90ad054e261c74185d526064f7c12685a900b605a467a8e490e7656249d595c084cb4b84153826512651066741873b215a14347f793a0870b11f49b4436d8e42493a167d35716362bdc59b82cf1b090d264d4853c8623091411142918a16116c20c420b851e082a018c0312789082e87a82910b8e1bc458340cb88e208dc0378521069250bc8548f630e6a0844105907c814f17549ce8311014e085c10c959704ae1cfc39c8e551e9a032c02189828623029c10b87210d220c42065c0a7042e1c8434881c306ea47d417240a78e421a4405381c301960c461ba950f05c9032e0e1821f126a032ca4992b2814f1a4439080a712fe24d4188822306da032c78a92b2819755cc75240a7843e1c84053837523bd029e7418691070a1cfca7786ef06ae029c0658446898b3c5472443859e9a039c1c240a78622323cacd80a68973164412244b7883e117a19dc93112520cec49244b583b23422255ce6f28b5124e06c879e81e329bc55e8afd11ee311457f405d80ba03c43928ff328e5000e001885a88eb000c68e40458006011221dc0030e35011e00180468837000c27d4405800618521fec0030ef50fde0018ea0874f000c7cf421580060852155c0030eb909e6001878c83db000c39b418180062162078c05d23a61c8471640e39b1e34246d28cbd1b860fec91b913480bb038c02e873f0e12073407881810e4e)) (q (ReplayFast.packedGroup 6 0x28ca0b5ca7525a1057e85b8f66827f0184153873f10cd04f609e8a5929d6297a09ec06f2a3104ae0d1890881d7402486c40e38416271a020c055083100dea7688d0800b2e8c5cd8a0b10d62e7a000c001222a03aa000c0051bae00dc65e80011a1206640208ddf1bb2181c49591d3096900de075803701c503ae0958f8301d504ae07580011a1236cc0178005162601046ef8dd71bb616f42ea91f91b1e05ac9218d4481d700040028b13082200146eb80011a1232f40cc8b131b660ab402090211bbd038e0208f331bbd010634b80011a1200146eb804100863c340718cbd01d61ea413f8ddb0a4e3512075c0051bae000468486970082038c65e81991b1e0be44b440e3800200147c194510dfa3822020c0011a1200146eb8db300823e0c6ed86db0a6a200c6bd40419b66000468480051bae133465e817f24ca376c3fc87690082351459594771b1d01060028dd7197a49943fa883710c21fe43e985cb000234240cc8f531af6170c26682831dd23bc408f8013050e52bc6c78675060a1b7c17c88d312de0d2c2cd852b1f6e1db2000d2230082377c0008cbd000a375c6d9921d24ca05fc3fc8ddb0ed240346c78b2b097501060008cbd236a37740028dd71ed209d40208ddb201a3fdc6c78d45033a012481289bf1b6501060f88001000a375c1ee817f095a12c40718dd4800300146eb8f831bb64c546c780411ed209d41408d4501d636cc8d488631cee04ac0008945060a0c1c72d8d7a825700146eb93151b1e01047b482811a8a3e0c6ed80eb1b6646a443487f7236a3bf46ee40eba04a010698a8d8f1f06376c6ef804105da35ec741813c808300146eb8f831bb6377c36d8321296900ce02e864c800b06d40208d09000a09d40198cbd1b6650fc0bf8ddb05060a346a28d8f032e4352071c13f0d1e05c2002c0eb09ae001425680e30256377c6d984d51a1200fc0028db301d612b4071812b1bbe13547358d0882571bc428940e3800a12b407580e309fe0cc40208d091bb600cc65e812b09ae394c4058d8e81c701046ed80eb006632f40958e5301c609f46c7412b9a1200146ef81b5168d038e020803301d6394c2ea80e309ea43a410740419a2e03aa002c0051a1204ac21a80411cd603aa095c0051dde3422002c033197a00140cb8d8f0256052c12a412b8066376c786817e800b03ac00284d90d1e175478686bf0de210d2002c033029606d40bf8ddb0b96377c0af877f10c232f4013850d1bb20fcc09582551b1e49cc17c86d30e860014511859b132e076c50942559dd609520afc7f5006632f401380eb02be377c26b928f1b6506d626b80ea82bf17540758e5300663c3421a86f124e503ae01981b5095a057c6ef84e30baa05fc6ed86f101d60c5c93943f39a12056c77484b4862f00cc65e81b502be377c2738d0901d6363c0cb84ad09c605fc6ed8db3055b09d4141885a81d706d4256803302be377c271817f1bb60a34075415f8d2e06d4256803302be05fc6ed883316b634220afcdd50d0606d42568033197a13940218d091bb2009c09782ad0f52363c17c81971052057c2a187811b96222c21988a11bb90ab601981b509ca1a5c38b929304ab376468484b5055906d60da8ddf1baa00cc12a8d09007e44546d984bd02fe376c18b83f319ca3c7c3f781250982408c6bd44c1a01a363ca8d84bbaa3e35121f9c05b09de13ea18bcddd04aa46d46844255836a095488a883284ab06d46ef8dd509820fca0dacdd5036a3fcc4208d0883e340946d941b5836a09d40f880eb862e34242ea8ee9107a03aa0f8c1b50066363c291827503e106d612a8d09204a10d437883171b1e437434881b4886b00cc208c17f1bb509560198cbd004e09541f986f11d06440c3488d7b05d60bbc6c78da123a612ea1f9c0331bb644540bf42559baa04bc0198cbd004e09546c7819702be1df43b183f31bb6458c41f43f38066183c4108cbc84ab20fc01983dd02fe376c1468a3c80674c5412a8d8f00663424aaa84351bb509566c780331a1236cc7c18ddb07e635ec12a8ddf114e0f4c6a242559b1e00cc68483f30baa00d412a92430f9d0fce01988031a1100ce7c18ddb1fe6377c01984db09ca37546d993151b1e1b741e98d450d560fca019cf831fe6377c6ed91151d4a0a2c6c786dd1b660f4c6a28033027a43dc6bd86ab1ba90fce09e8d7a836b0eb435e417f997a36cc2f6817f1a120fcc6bd84111b1e148c0da88950fe221943fa88611011104601f8db3112a16f42f68da31a8a019c327804908060c14723906d01ea486402d8f3a87e705fc684803f1b6632f444a87f110ca1fe43b485bd00520fcc6c784e11bbe0c5c7b4924d0822375c13a8d45009216dc20180770da61d2c85744e19a1236cc44a87f110ca16f42708dd70db60aec0048d4489c346d46ee8685007e1fd443087ef103e39ac6ea8dd921f648a427a86d30a7a1d2c1ad827504fe100c6a244119b1e00fc44a87f110ca1fe43b487ef103e1d442de80290d2e0c5c7b4924d09c2375c13a8d451baa35f402485b721f613f403b43f382fe34246d98cbd112a1fbc40f85bd0bda00a429191491a8a0fcc57b875f1bbe139c2708dd71baa1e1487d88191b850fce17681b59fe6377a0bfccbd1b66052c0bf8d7b100e04b46c782eb22c505fe0a58db3197a22543fc87690b7a17b4014817f1b1e) (ReplayFast.packedGroup 6 0x3b5c5ac4183973a14843a48ba103062e7436984710196297c1a6958a80f72e742908385172e26b442a87eb00f60f621c2cb9d054e245c2368b791cc6087c1c283d98e922d621c2cb9d0da61e2c22f8fe7171d06fe5ce853d265a069c4e880c9122e0e2c2368b79083a30fc73140c9854e264cb10401f96b22e7403d87e10faa1f9429083471dae11a411986d30d1a14f458192ff16421ab416680c906f21b64153891708da2de48018fd509862e5c7688b3f037e007c16d8a1b070a0f6421a46d986f214f40c49621071603a4a9f40c98a7a06245ce86d917425884238891726ee56f406446d9973a11a4153891708da2de426192b91b0d130e7ea8b9720060b341ad8e5525c254f495c8ed1167e0b6416d84c28d5b2d6403d87e50a4208cc58192ff16420624369831b2c6a0c7a346cb9d0a422d641a38d931dae11a436983570d5a052c62180632b8a4ae434646ad95461b4c5ce852116b20d1c6c98357287a1a3406687308d1b2e745ac85211dae11a448b838b0f1611b45c78b7903123a048018b69156a1274261d501213e4da222fcb9d0a7e2e8c5c2851b26ae1af46f742e7827e060e6c98341160504d6313845e8083205c9a840319f0600c46fd8df91f064c5437e874b27da37bc020873f0cea4f7c31a8ba280830f4c16090611aa217847c18067262a366c0208e831b7d0106a918b9f1736289448a8acf005a130c83f4031a62a00d43a58031036a1d1439f8f35010614f498c932d1a6637d2018c74b07a600d409a8241047a020c47a803105823c8c67890611a2a01048b789c503b237d2020d4ef008104d61e98d51048e3e0c6fc85e11bf6256498a874b006a1d1429f853d095a13d4993954d026a53bc3568dd3030614041e8861d05ce379c6c2868d21b643ea09ad31507a61d2c75287450a7a4c9c27a853f095a35446cd8f831bf237ec36c807d0dde45bc74980010256199c4be94a5021a1b0c0a081431b0a379c18381348ddf4c541e9874b0a7a4c9c6cd8f831bf23a9454f83270cce29ca36cd31507a64c9c3a28d9b0e9600d4031808311ea00c41608055142e45bc2348e2a8d5b02942d391f28d570d4429e4691999a332a347c1eb20a913a627484428bcb17943e04679973e0d1c5aa4675854e4c2a252cda30026465a1c4c34702f63d94197838921821294934429d961629c414e88f88c77563c58044ef89de34620fdc23d038240042d081fa8c1f20e42a74607911e40e415e45919bf2164468845b7a36a0d5c09f8bbd20960d5c09f93b7088e181c22c85b7078e00fc3d046078e9212222dbd3b70ffa112423487270342562a2d8c52d0a111686066805a8a630bec67f42f185e258021c5cb59122e2e741c58ba089a708e435b420988ae111a04fc12d060e19e2044c03b054e1684104808901a2027c241873b0e92416c1d8837513a25512104d10f0e92474c02e82a70b4210c4298805b0cbe50842d893152cb208249cf81a105924bac7fe837b1b5636746568d2711c908262d8965906420a9c02d91d30a621684a1084d3007610c47d7847d0e921d1c127827500ba1d04234865f06f20824826850d2bee2a042db8df91aa22ce46df45b7a6be1a847f68b9a8b63443c01d82a70b4210c4298805b0cbe15fc6c48d8d1b3234046ca802f0c3a43cc7998d9a8b43134c92f45359b7634146df8d410eaa35da298c4d30e29149e37782e28a4712cc90285a08a2712248308b6287cb00a41f243cf879e2e1212ac46904a9032e2fb80ca87eb11a41fa44fd84f6217a27dc0291a3513be3ae89b4817f005453e401f803e02fa272c4ef00b513862e58b16852f08c414b44c58a5a4dfa260cea5144d0f3e83384f286e70f3c1b944bb89921ab2228c2b308a10e36158838c896b0acc57844b180aa2592029cea5262a416402e907300a6574497093a2890f1264396444f9fb2503221dce031fc60834770884a886b540484f441988f60002208c65510750fce4288e8d1fc61f7c3c8822724b606bc2a7818f089e08521d4c3a1045a15b431a863b0e563ed21a5c6d9023d0c5e1d5805d07510c4e498833913f90b0624482c085cb34846dc42c192120002156c3130582088a143d2e1010d09be20f8466806f00dc244425597de068a107cb9d24162d6200dc01b0026214c7c392e91d9507be6c6912d1ab1075637f879a80573374ad8862d08d223a46ac8d950ba23fbc0488d01005607640ea84391b12083c12a8d9b217a40f43f787f90fe2094412b8e990ee2219400b80b904de1c8ca1394390c9a1e9421782e50c2e57447d0835d053e09642c7874d22823cec0f7426f84ea1c8c369862d284e193437a82e50c2e365c1ae829f0bfe39cc8a042558dda4672107cd890ba23fbc6808d93041e46748fb90210dd632d413a8d970b7a3bca107cd890ba23fbc6808d9b0b86094480d82751de632d20eac6772b610116179804481bb1a1401683cd05e6220409680dd1d1e211c7a987ef03aa0634092843b03ed082e77185b083e314fc6c941db961a404a0dac13f103905fe01094ed0802119a0b8cf1723a6499a09fd31502e20d341a99267027e17548e98257023e4acc1008015002e11a42428e590792498426295da82e351dc98a82a7254e093c1288fb11e2e004c00a85a50b4e047c100826f055211a40338a2f147624f44758e49262e055c02e83a3090e))) (q (q (ReplayFast.packedGroup 6 0x4b8495086f1002a11a41a4890884d309a404d80e325c24a8437880151d06057c220848908ce0884a1542698bae038c97092a10de214fc27384ad0bce3a0c0af8001086233bc67091b319ae338cae983e681c73a0c13480e30de2171c81d917724e509a607186f10b8e138ca3b9272802b1bc41538613002a0a9ca20401582be3e0c37885c709c613648e982572566047c22380150aae16b423f842a84371d0c261859483d70764228412980de04a20f0c59914b5072e3c3882d1126059610792e5009605920dec2e70b5505a60b68a151a0105463818231035e0e642b381831f1605740a881e082cb0ecca30933f06c21b242dd91530bbe1a6443188650ea21e6c380887f0cae07b20aec1830a9a150c8d740339d0605740198165011206f20aec169043600cc0b2815d0c8e07ac3a3805d088616849d086bb039507ae0f5821b06ae05a40b2803302ba1d1c323805d1f624b84153853d0a7e0a14a80907904d217ac274428586ae14f40c4853f26fa126c1338b1909d105a60198749006605743a3843702ca06f415380011d523ec4458821b210a0174316890510ae05a435b421b8e8200ca0dec0330e823ec43a481bd27ce0d5a0dec0330e821d241ab8033037a3a0c8da8fb10e824b843a4874702ba01740ff92971e2654042bd86ab09e6072a0dec62929de4d6c231415d806619240ae41658cee00ca0aec0330cee3ec401992e1054e197c13a83210c5a3a0c0b281bd03d60ec4302821b06a236746d48cdf005a1f6c8bd815c84371d041ab41eb8e9200ca0dec089006505963a3803282bb34fc1429330806716cc0ae8fb104ea51dc2e88e8304fe0a2c8da8f15000200cc67d8ca91a22334468285bd06dd00ce10d816502ba3ec42e88f151d0646d48d99477051609fc13a80330a1a4ffc0de84f3121506f60008aab053a1fb46628cc913ba32ba019c21b065a05940ae8fb1000209fc16090610ba2095c00a908b19f239140de8f151d0646d48d9947705160de413a832103d600cc5558cd9053a0f341248299198a332465785bd1d1e13542f087ef29722892019c62d1206244411c95fb0f5e076422188e30c4e00ca14ec0011556347c07f85c307c633b42018cd683d72b0c4788acd07ae2b2a0dece831f620a2c7d8828d0436057419681650002391467c8fb104ea05fc6d68d9d1b5232dc2e19295080609fc69f417f8736017495d4165a36a0f240b24135826a481a0b2d577065a086c7d88353069a14840ae85d104ae443c00b81ff0e7e509cac382e306e24cc20aecfb105163ec4146832d043612242d9842f087210f47d8815d06a606f40f5800506a60d34244844b0a1a14fc29e816509fe3b3426d80f126ba1854af9416589e216dc7d3816702ca05fa0f5c67d2ad906f67d8834d06a610bc21c80f3207e5214077820b09fe140c29f84f10b6e07ac0de415d84360cb433e848902ba55b481f415d84360cb433e843908d20c8431692b902ba143414e874c82bb2a2c31294d90caa2d4c481823702b9189656192591595185634687ef0d3a4a546d88d5d1b5e024c31286148d3b3324661903d19711a363a887fb0d1a466cb1e8cba8d1b37048968d5e8cfb0cb42d9873f087210f4234925700ba46d43918baf072a5644307d6412c7116ce38f886684373ec49338fb105163ec40e185b3087a219c053815f0b9a10e409f827f25ae0c7c1ab9107043503ae066807d00fe47bc08880eb0d72424473d45b382e2148408f432d8e7a219c741874b065914861458fb0865b0cb43a18356865b14842d9873d25720cb22d9c1890e7a0eac1d8823f23aa4292196cfb106a20cb439e92b48af709a4a9e4521a8ee0cb47d883510a2214ec182828b04fe46d466093ff1b6e35243278dea865b0cb42c784cfa36a13ca196c73d0ba219343138f1508850b5e19682d689871724411415d82ba2a2a236d22f0349079e19c81e70b0a4b62167d3b113d50a767d8827f0ba23ec41a894772af64c5410dc6d304161ce4a1382572572005cae096388417086c2368749000901ce741910f0885001610d813f0e7e46d43a5821b1d06130c43380050b6613cc9ff90ad041610dc21e91bf000234346f58d631bde36dc6e6807311822e045c285ef0d39082e43384f327fe16cca13823d03f207fc9828fb1069a0b3a002c21b10ce086c09f874b000a10e421e85d10912480481f813f28aa46d427990ad04162b246f7891b19d20a74350920e800b46d43a5821b099e000409f9315221e00142bd9586800b2584ac38e45000a054c03d89f12951133e09f8cf900010abe6b28ceb055e369a10dd01b1d061d2439f87450ba2086c307852084371d1439f874928721f0410285d10c9a189c900874b036a0f2c2678217043629fc7e3912724564102307d19d1fde13ca290cfef22d24ffc56b8990841705ac10544cf8e9606d455b82c089874b3493c86f70b5911b61a98fb088cb2f2c2678db888bf09ec03b415fa5c21c7c375815e887744444c7434592520d1448f443588ca10c423343d9995232cc179867c870b15bc05b81e485cf15b421d415182a222cc75c420f846225341e241838c1e3f92064d405198901ee5ce852100f6245c173807b122e2e745ac8ed7173a2d641a385210da6083c22f801f019234ca03dcb9d0a42060c5ac834707ae2e84369838500f6283400f845e870b) (ReplayFast.packedGroup 6 0x33453392d701a6039c072850b040651dc0308a811516189431a87b1198e36f46fb804904f6097a030c0051d06121405582a701ea143428790ad0a121b4ca40840707ae019c64c80612c39080e9c795ce840351dc0048b60836b03343c640a588fe50f457e8ae915fe4cd457a4085814a04fc05580850526096439f8241036a4b5c959926b050a1d140028e83090a0a9c07a948127e20804290820309da0d046c9932b039d080e6de8cc71bee371c025825e84031cfc12080ab0236034c1008469054e26644af8e430f61021639f8241015606d496b92b324d608041428745090a11a41538a2b0a1a24f452c8233010a081a0dac1b5022e10c4066873f040604fc39f8485055e001424280ab1a6636546f98cc3032e390a157cd331a1d0a461778364850b0294033827501563c5c1009428814b1d1415386130b96090405582a7036a42dc2d6860b0e7e1ccc2f38f15283a4b5c95980a516b6095c00b82e306ee5322002c2a70066001414287452b4a2072142c005221e0a441538b090066171405592d7063a2d6c7d8815f050a070c741963709e214343d28ecd0c06568c1aa88e90a2100160e180330ba2443c7f780050056340414889c508de29ba148c2cf05090016055910f25664b5c2e88fef050a1214153829104821d14002873f24d644e4286842f0a1615642908d330ac20a666f8913b1be90a4697780ab221e4acc14281c3090a241c39c850b085e15641d88d33055d0a1624282850a6e155c3a281c301560a9c39c843d287210bc96b92b30ab20a64a9f83ab15a60a4214cc0ab2566121486c829902da181432e42858066155c14286fd0e720cea142c5571f6202ac2e887450386121415386032ad6189c23f843d0e724b5c9598559050a4e3c14c953f25320164a63850e8533436408582ae850b0a9c24280330156155c21e92b30e7217b429c874508d215ec86c816d05322c944978285125915ee05592d72a7e47541d84557890a14fc2ab8005854e00122abc033090a14fc85689071b251536a1888891949144e8708b1c8a231214234837088d74f94338444f890a498c23482a708fe11ac31a844e89fb1214234940d0ca62dca227c4fd089e27141cb9335140113f6302933516f1113e2b68399089d13a623489f315120ea61d48b58895f1de454e446b872e3e442b68a0887ef2e6428e9098815b5504056439b890a498c23482a70c0a56445408a8b0736573c1d48f010ca612ba1ebcdf7198e353c27e8dbc8737220c44288510fd616347ce8b5284c72674495898504c6265a103c20714b50cb62428996859f02ac28542c7ac1e1964562428b84fa00944ef422d8a22364a0dfc447065a3dba08ccf4f200a088a040c5c901010456a8a8f910abe265428b8b8682230efc3f28893065d03ae36b86dd07ed030601995d0803f0d1c369807b173a143429f920b24b2007c0df8d32817f57c417c82ed19fd02ae05f850d23ee3a947c180c1017e143405581cd23ee121485680e19d0658da055c0bf01d602ac24289f0815703ac05f839b01d602fcaf684ad01d602fc28680ab23ee3a9403e807f04ea045408881191f0603d424293df20123b9caef808b273206249a3847f29e610b4217885d1c72392c8b78ecd0db60a2c1e980e1067a0bb46bb40eb817e14348fb8ea51f06030693386fc817f3a948fb926701563a9403e807f022a044408c80bf1f5a54bc4e09399085e03048fb8f830dfa3a9403f8111023202fc7d6807d284a0454a9780ab1382022c3bd805d039a12b4735813b239a0b1c3a286d304ea03d471c8e23253211fc7ff80e11b7236f46df8d5d19c245ac6da40e1a9c60f5c67640bf818202fc8fb87391d4a1d1403e807f022a0464a7883b11bf902fe06091f71d4a1d1403f8111023202fc0709647062e1dec3d093d91a06361c6d68e831aea26dc6ce40e1822202ac7528119164e0ddcadf85a923e502fe08880ab01823a943a2811502322f7c39c86c30e8602fc070957306f20b3a070c37b059d030627480ab0a263e4c752873f08fe12148fb84691f060a9c29093ed0a7a0384566899916ea2e6497a80c1109208b458f40e1890a47dc7c184e908fe144c39f852127da14f40558f93022a11a40758a9d159603845ce802b0c6a54b498e87b081d711fc27480ab0a263e4c563848523ee3e0c752873f0a424fb429e846901d625445348a9508d603044248a77045b3b94a60932681d747dc27480ab022a11a4015854d015647dc7528f83054e08cc116923d1256160421780ea8a9b3f44a17862d0dba45ba290c2a715422e7c4cd8b77173628dc5d14513822a02ac24284e9120e11a401595d889d33a948fb926681573a0c752807d00fe0454088811901550f5e6a18a248157070c23f84470156478401081432ab90ef666e8d9503b20cf21cdc48521590dc697195d88693055c2d7433b8e8245fa196c62b05950c4e4e9833b06820c4a14ec05d1e450a661d8860502da1a42142c58324c6248414e8b0f050a0a644a4429d931a253c1d4892885330ea44914285937238dc4b14207946a50ba071c90115ba11c4103863a8147028c5bd409b843e155a00ac01501c64b8437890b70e7a3d9a00ac0e325c2005404d826988960b0204dc09b015e178c071815f25c2005474184490de2175c29f84e70bce16b40ff85130779026e134809b01c6)) (q (ReplayFast.packedGroup 6 0x5f41c78e6684c708dc80a8eac84af4c2412b4207a2de44ec47540418e8202243a48907054e021c0778ea3006a081c1e98265257a020c0288a1f1b264c6429f8041265a136c2568cf5077a3402103c483040d086626a8044840f0a9c143813884070d1459a89ba840309fc25240398332133417c86df0b36222c3c08767007106ee0e08fe7037507fe077864c837706ec1008f2903fe1d041604201a502104c26d8e6883ff107484084630886137c19a41f98382087482f82191f99061605780f703f206a410a417fa0c20b020a3d2e101de4d3209cc0ef0cf5046e35b84d311b503be0448e830ce603bc32f80330afe46dc66e8d89005a046a08bc3b11b4d03be7d892e101de00cca4095d081df03bc1e980ef02723a92077c03301de4b8414985d11fde11f43a08033028e1d240448649054e07fc08b41478112174482085e904b21924153803306f2190c23e874913161d042bf927f11fd03be3398649028e143415380330e8e03bc987832b00ce173c21f8e79086611f43a0874908c6088419a8f5512e249fc46f40ef828e00cc07790610a060ffc732831b08fa417416d950082f34d2c9ec4147828e05e401985d1248a09920bcc179054e00cc2e887411fde02243a48ad7133623644c2901124fd05e60a394530271051e7528033145504e601992cd2ba1046e6c58d972aca362208bc3b10c0a4cc446e878c803b00749c38408821f371c1fc8d4e81cf019c149832b2c3d013600086d31b7636bc2ef80e71d4a0a0413a8d41009a043c67081172b6a36f42fe86670bf611344318d5d1b6239dc12d82b929dd045e80d80e6821f36ec000810f0cce443c6de410f81ce3a941408275021e1d046dd86d30bfe218c73b93c3060a1d1498f40e7821e0c843a08daf1b76000465c80e71332065c682811709ca016c0918745047604e498f4117823e2aac48940e799721b4c3338dbd01ce16ec6df8117100a1da492a8ff31a09045e3338dbd197245548cd8db1089610dc08f87431211039e65c827d01ce464c21b886322ae36c2087cdbb1b12000498a8cb9021e00fc12780331b7a09fc6a0838719c205c402d410f9a0a36ec6c480332b6a36bc2ef86d3000236f433385f910c61d443a08cb913322bfc87f919b1df6055c0a984f508961bcc5c08a091b7e14cc3a282fb0582112416b810f14cd039e6708cb915560a2a05cc0e7000a047c70c83d320c2068a055c17702f21d6a053cea50c2102965d0805d141102160d38a9a80f3001408f4061a7a22ba2002c06100ba01e40308085000a02ac0528739028d029623480a5017201e4190925908fe01840428485014e124c23480a5017201e4190925900c21ad40b686971daa1f943e3850d1d06119408b8a030536264208bc50d022b119457b407980c2017405c80a5010a11a403c850d022901e6030805d01720294042846900f204561ca93e880f3018403c847f010a121439c93471e52235c72e4079817211fc05280051d0602ac23480f524b2143451582751b1232d403c8d0116b636646c485c1196a09d476a87e50f0e0a4ca40930d1d36073a05cc485054e2e640308085090a045405c873913661eca05cc11508fe02940308085000a121405580b90a7e051c1ab8697014e3aec08b411580c2045439c847f014a01840428005090a02ac0a383570d2e029c5b58117932e2e241b08b9a822b018423f8085000a3a0c24280ab08d2046c05c817f143e061408b8115196a452c6804185888e00ac0c281a71e7104562428005010a018408d8d930172287c27a8115095a02943848e83015611a42188d951b32362465a8d8d00520f9c3fa88430ae2150c6c884ff039e17b44cb86e70919061622391e1005505fe9ef95d882371ce44d940a5890a02940428b52814b02144c2808515d202e4052411580ba0182052c085054e2d54042933b046611a42c6884f10f221343e38115060a02940308085090a02ac15380f508fe2d5c48388bf117a2d2c7be85ed06fa046c312826100ba05fc5ee93d12721046e11986591f02163442488111dca21343e38ff505623ddc7cb92f9081e180208ac08508d202e458a930116ad02e639c8060814b02145444061810a1214030811b040202945a9847f017208ec04282a7019a2d540428635130a0c84042848504660454286938911ae385a08ac085015611a4a0d82c6814b080408a8485010a018419c82a709da029208ac201090a0a9c23f811512e638bc4b6896f12d60e5c99a411588fe08040308085090a0a9c191838f022a4c7c8cf89810ee625e208ac11b019a11fc030823b064200147418485015611a4101850d1456235c0c2832d022a143c21281c12135080e242846927d2265a100c061010a4bba08dc061010a4bbc0428605090a498c0308201040611fc103811b2a062c42103c485054e26c2101c201010a113c242806108d20214302847f06424fa4286951511ae5632100c085090a2d4c04282a716aa080404284690751080604282a709d227ea08dc63509f902e60428b5880c3021495c8085000a3a0c05580f500c236646c48cb50f1a361c01485c1039a08ec06683ab0a9a046c66e835d0ff2039c25a87711ab202e4a7780931b190186042848508d2018413180ab010a0ec465b8e8301ea0e6c0cc8d0302da12b4100406188fe02140028e83090a02ac23482a701ea) (q (ReplayFast.packedGroup 6 0x153c8cc815c81f308c438483bb2c4a0f0c3f188770fd22144504909d1d1a2e0428685171716038c5c9841d20f612642ad40e390a23a343ef879104620ecc0d7946902a2063c07c821481a301bc54f823128da1fa43c887e5112620b43c387eb072e1c241dd88c91196034450489e9070a2e042628b8b0e862e7c33c816481a301bc54f839701a23efc06d841916e90346118946d0fca224c41687870fd60e5c1dd88c9119611a43a19281173e19e42868165171614b45c093710d3e1ca436286c70dd2206c31986372092456a05cc14b031a061204ec0ef28961ffa044c14323a600ec02d8e831e2a16a400d80452cb23c5c80e910f25d2022406892cf01464e4c04e80b907625354293873d048902e6220846925d2156406882c3013a4b3c8ed942106f20f1c1a9834d274a149c0c580b9074a1d2c07184f30a0213c2071c99109521c1c4f08d0b2be638848678d151a26128c68340b9879e0d341a984692b150116741814300b6474ca10901d221e474c085801b1e2e038c1a680450e12596498a82751e2a16a4887901d23a63a0c71c814300b600ec05c81cd01a24b3c05183af01160b8c1ae8127034636f46828d411b6235c46bb85e107a21e620d1c3cd07be1fbc74c81250ff6068c0ea868503ee33ec67e85e1225d07566598d791aae34ec3ab84fb1e3a1e4c88e41a39a2607dc6c141279a2a36fc6648d6b1aa236140178f61079a01241248f848173006c78b80e3069a596498a832104ea443c80e91d31d0638e40a1805b02de049c12385e11a2a36fc66491711ec22ce405c87ee824f596478b82751e2a16a4741910f00b605bc12385e103460f341ef8b39144a1fdc35086990f2e18bc6898df32ca23d7c09382e28347068c6de40e38e12006cb2c93151e2e09d4887901d23a63a0c71c814300b60ec40e69421021605bc0718dbd1b7e068e3878db882df353c6a8870f1a95042e6fb8df90e1e37c2071c24707be1fdc3f783cd0642178459c8a2501721a643cb862f0806331a05cc3cd1a2a37ec6648c4f1de6198405c4045803659640a1808925d605fc0a1939323a63a0c02d803b2842006cb2c92eb20c2073412b8f150b4e4c6c98a901d011202bc1bc874306ae0c14b1586212be62f1c32790ce8037050c02d80e31a023c5c78a85a90b4e3a0c88780890076474c6cc94ff1b1200bc00d874b2636011405183e70fde1fec13481ee808b35646c494ff1b36366468081cd00ba0e8ca278f511ae6458449c82e109e2411c5a0401b81c63a0c6c483cd0286016c8e994ff1b36443c6cc901d1b2e340478b82751c7200ec1bc801b196a0f9402287ef0fea1fc46b988611086219412b8d590c3e042c0e6805d1de6513c6ca88ab13fe15e42f7866724b244bc34d8af28217443c0718d990076050c02d91d31d0653fc80e831706ba006c6c483791a02366c65a80451ae6095c6ac861f1c720f943f888650fea21843f787fb1d323c5cad38259005e0f346cb8275076203440518709011607bc19988ab053e1b542f786b1222d006e0a1801a81c7050c071801b80363c5c140901d1265038e78b8e83203a050c01d92e900b602248e995a70346038c1d880a30e960ec4a10855903aa1d14085829902dd0756a1084f309e2471469982c11b72112c69040e3818e474c74181430076022402d8f171e2a16940d195a725d207cc02b85a7004207543a2874b26360e8c12a827301c640fc244800084ab5084525893909e2264429f8ad683ab050c01d8f172b4e4ba418b8e1704c20b64975837683473c542d28f17028600ec974805d01a24e4c02e809d23b6569c94282730e7e535418a873d062105be2b08bc11a1d050e002807d055e050c0b787090346047c0b8873f05623a0c78b82751c2e06d66c48d971b32102c65a40e981d213ca0d1c16f0e7e001403e811f02e200ec78a8f172b4e0c5c2d3826104ce48e4a62416f80fa001408f8a2902de01f4abf416f80fa0014120871300f1058e5cc8a0914262e820a1c07d000a4bca090c005024105061e680f501222e9c0a68c38822f070c1ba411382f61b340c0868b061504363438689030103a627f84f0817318bc0ea407980f201f698a807c80ff199c8bd407d800a00040a081a3000a3c2403e87390282068c210800501d23e94086929b00fa3a943a2807f1f060a9c05c9019204e0ec47248375153e4f640b1410d80fa3a943a28141000a044c08680c5019a00041b586c30346050c7418e6102de474c27887391392042c08b41418e8601f60a08e83000a112403e873d0e96241c0da414180fa1cf43a58907036a0a9c03e873d000a3a0c2218627240d01f603e8ea50e7e09d40a08e831f06001415383d3000201746cb95d11b320b5c3338a9f173e26645cc8a091da624ea0a0c07d0e7e241a03ecea5055e095403e807f055e068c074800502824d241678241058e2bbc8208a3909610b3e483878c82830abc16781a301d209047c182c700fa00147848b65028652941b5814100fe09d474182a707a63ccc21b8031149e0b5c29a8add1c9a0bb434282d5136e344216bcd891b2e34f46cc866716710b3e03e82af034600144838a1f059e4a6c9b293430f190b3e0748adb0f190b1e120874b07e90ac600285cb1e2a56aa157c00500010a6e2ae8e308517238c2388a08850f02442e0804724250a160cb8ac084cb) (ReplayFast.packedGroup 6 0x2d5405a8a0915fe026c0628b80818f1d1404d80c30e9614fa061c0b514122bfc04d8b811332030c0638b55018b03445d083490b420312068c0330e4d0316118809b17021a941c9909d018a2e62063c0c301362e0457f899902ae02d4504813f018e44dc839805d17421a943a2813f122608bc04d8b81173e4d149188ccf163e01bc1a68a5a818f026c5c08349019d031604d8b81253e1cf45c98ba10ac6076a061c09b17022bfc4cc80b5141201745d086bd0e8a2d541c9909d0e862e6205acaff016a0e441cf811d16a902d604d8b8115fe05640e6873481372bfc0638a09016a026c1cf811c8137031404d80c3018e50b46d340c581a2031404d80c71412030c4cc942d15fe3a4489f40d1818a244c04d80c7018650b41e08cea818b001403e811f016a030c062837901362e4c0638a09035e02bc39f8162818f031c067c05d1741031e54f8aff016a030c5cc899901362e4c2af839d242e1d145cf40b5818e01740618b55016a244c04d8b93141206bca16888d153d031e05a891301862e645aa823901362e4c5d087030abe031c068815d288a46bc7c88a430fd218b423489090a1a1f7c84f8445081a10844cc854b0a2e122c4f38b8a818f030c5cc809b17262e842af80b516aa02bc4f480c7019e2a7c1cb8f911486242428689990a2e1f2c5c58e6d270e585428440d181862e6404d8b931742157c5aa8239141258940c191af1f22103431694ce816b2d540618b9901362e4c4cc8151285a02d45d08a9f1da6290c39c8674818b1d1433a40c381861cf45d040c38e962d540618a0904561d0c5cf809b1726159c1cc81db0d422bfa061c0c302a2244a061c743173e1d2c5aa89990462241c1e287e90eee1cf45d088c9119603145c5852d250211a40618ead01f1030e46588c90e862e7c3a58b550e7a2e844cc8907018a2e2c296928108d208c41e287e50f8e1fa411f83b3018606640c9847b16ea036c3cf8215015e06a40fe8aff06f24e6a061c999119623243a18b9f0e962d5439e8ba1120e03145c5852d250211ec4cc88cb11921d0c5cf874b16aa1cf45d08907018a2e2c296928108d208c41e287e9102608fc1d98b7526d6036c3cf80af017240a40ba817b0b622c7c1f894811f2e030c3288acc818b08c41e287e5112620b43c387eb25ca01bc0b240b581c602d45ba409b81a203145d081272c4a026a062c0d1018a13145c5874b1d061ce41ca899902fa2d545cf89070a320d8414b90290d2e1f940a5938309e1026e04d8127018a13145c587430205049e3a580c481a3026c06284c517161cf43a18ba101a20de43a58103973e266411788c911962d54483944526661f943f5806f0395034639e8ba113324a745ba80db253e07ec0578b55120e034408140c5813603d416081271742026c5cc80c51192232c7e98fa3141206f459d4127824e1cfc5aa4127824e05345d0815d87262bfa0a6c09b1732031439c8b9f1dae2662093c09b173203149f48127083a154c24c9312824f026c5cc823707861fa43bb8851018a4fa407a8b750912403c057812717423f8c0dd8a08824f01745cc809b046e0f0c3f4877716ea0f0480740c581ea049c484409b922603145aa809b17421cf40a640c58e9601f4002902d0e7e05445d08241055e0fd44c98b751412001403e8edf159a031454f901f0f6e2cec0a1837482a301f4285409b92262664157807d000a571404d414d855e1cfc5aa814d13ea2bfc1c88a08829b1cfc5aa82af173227d457f8a09133208cc1e187e90f221f943c382af00fa00140f381c5015e121c5c5412b835a4e5a093c46920a5047639f8ba081f311ec5ba40e39412089c2b381af01360e647f282af0fd2244c3bb80db224a3ab40c69186816b026c157891304621c241dd962507861fa43bb8a090fbe21447f18b9901f2042403280e3016a1e44464844b253a2e4c2a7815d0ace52ec0a688e081f3036c06c8b75159a11ec94e8edb11fa2e4a071c09b0e120eecb1282af12263efc09380db16e9026e1188709077658941e187e90f221f943c38a09013603e45c080e31732079c57f40f98ade0792071ca0901363e2c1dd870913d208c4b1283c30fc21f543f288930f9a20b43c387eb1192232c25684c517161d0c5cf86792666059491790c70a3201bc245838921a61efc8668b3a813711a41188709077658941e187e90fbe2824057809b1726153c0ae840d0c5a111204dc0e3015e08c438483bb2c4a0f0c07c8b750136244c07f811d0e862e7a08eca090e120eecb1290c926662e042628b8a813715042c184690fc23b943f488130fca20b407a807d023a50443a1847901a6026c5668b9f102a122c32d8ff51eee1d443fd90c7223a3b2422a40e3815e08c438483bb2c4a0f0c3f188770fd221445048b99213a4f547468b81173e145c5c5815101c62e4c10e80f908d204ac9f1890882a308c438483bb2c4a0f0c3f4885114123a3428b8b8b27aa2e7c84e8b81015e11a41d980b7122601f407c93e316ea08741f98b9281f311a41188709077658941e187e90fbe21445048127015e03e405b891300fa4f8c77b8b99213a4f547468b81173e143428b8b8b043a141c3ca8b92824f08c438483bb2c4a0f0c3f48791141227a494e8b990ada078c7d18b3a81f3112c1188709077658941e187e90fbe282407c8b9908e64a7440a8b930ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x94c0e191bb1f56008c29f8d01022e12b402693d90e7e437a026c2a7006e026c03e8cf3196e36a46b68e0529be17d4aa787ef00d20502020c2af1b3257a41538056806f3a0c03e8005023e010401b82a7014a00ec0a1874b04860abc03e80052702048c76e8d971b0e4e9407286671b32422c0668178806f0104121807d000a03d47758e07006e12047a08d89196a366413a851e80831d2c3a18906806f0a9c2e2873d0c9a1d0c2d6403180fa49bc01a8ea307a600c47e1812900fa49bc020812b0e8600c609f89070e7e014409f807d07a649bc020812702fe021c08180632b0e00c408c803706822e6ca388ace806f265ca38895e806301f401a88f524de020c02a804f0082013409382c1027e241c018803700a234cc7d183ae806f3cd42338037083a34cc6dc4031827e241c0a3807d07a649bc020812702fe0b040268469006a020c02780551d46018c028958700623f0c1e5895b2b1a089406c843508ce042420e8775175e281442790cb140d00c68fb83dd00fa04fc483814724de006c8d980352032049c028958700820b0422583d302fe021c081804d08d2020c02a828f00c638e401883e326ae1fbc3a8810f020a4c9ca90410592b656341dc865501b21c3c3858f3f01d62e6a028c13f120e051c01a807d0106013c0288087051e49bc1e9825d047a006c0b0901923ee04147674147806a01f4041804f00a2021c82b868f04b904fe03e926f0082049c095c2c1089600d40418055010e0a3c1e98d971a7a362c1fc87510fde3a0c6c485bd276a492c25691371a01049e741804d0b1e01f4937874b120e36241e9803501060154043828f1b2e354c13a91f71b26365c9f68d9b09922892026c07d010e0a3c01a808300aa040c000926f008223d402681270e96241c6cb866720323662093ca170581013603e8087051e00d404180551d06040c000926f04ea3a8c1e986d31f86013409381298e8a385a093cd971aa6199c7978d9910d2443c3fb943319b90476a7f833c82332bf4a388abc822300bc0ad877f0fea3d841f38df6820b56c41038e4a8207001c05240f98cce0292071c3cd1e2250c206bc5d309c61afa067c469003d03168108dfa803f000424180c50642007c0038001055e355428687491492240c5a9898500de3f2406740d1855e239c4de8a5905ce28ba062c0d1003e001c00082af0e9229244818b53018e2614037805d29122d3c23e8b4b1f923ab4286851d0eea3a0475d8b4d109e24e4062858a80f72e8c03d899c81a31d24157801f0f1e240c0038a490002261403780d11d5a033a068c01f13e62d4c3ba884f1fc61cec5ac401f81ae0c8400f800700020abc0688a591222265c037847d29a62dca06bc01f00020abc9e7801f000e01040688a59132e0d0c7ac40c391b21464486401f8e760abc00f85830776001c000874112ce226c92c855f0a1a3ca4856847d20862dc4487813d29a5007e3a08747003d001e970813909061cec06187410776241c970813908d2001c44d92590a1a007c8568f290abe4dfc4ca8ed71729001e07c805d173a03e406187410776241c1538911046a0f143f487770fca1f1c5cd8afd07261a8418182ff02960b340968007015e0cd493e80d70212038c18f827f0635038e5ce8b9b2296038a06bc0c30e820eec48382a7122208d41e287e50f9a2e6c10880d915960b248288259217e2c72003c0c30e820eec48382a7122208d41e287e90eee2e6c46388c504ea09340828fbf000e034c06a80d7059241442898f8e81f3000406187410776241c1538911046a0f143f287c71736281c07c873b173a50d457e847d0d422dcc18180db03b21e7a07cc0c3054e24441448a9c81c70eec92c95f712ea1b2c58e40d18906000200fc3bb1746007c4ce40c7845e2612061c1470e761d245a980c30e824d7c9708139018e1af459e853f1bdd031e4838b53054e240c11b935f16ae11a428a8b4f15d22d6406292b9018d033e23e8b4a818f2d5c9c58586818b069c87140c38e821cec3a4935f15d22d645ab82a7120622fc45e890725c2197c594837b0e0a051c5a98f0b046e2d3409c8469037a14544f98b4f2506438c79b858a816b05b40aa8d02814b015c3a1809b8186026c05a8b811732266428e8b5507ee4cbc2b480a481871d1402b40b580ae1d144cc8b5506722bfa02bc0c300ae02d404d890702d1030e0628b9f01862662062cb9f016a026c5c0874b1732146c0f84057973e266402b80c386822bfa02bcb9f013602d44cc934500ba2e846c9853b0a7e1d2c5aa815d047e13d404d8b810d3e266405a83bf04624ebc8b981110fc21f8c2f68729163e3b9443b93611d4e0624993856304b22e4c85081c1253a015c5ba8a411b3e3ddc0a48acd04da046413083ed1d4a073a05ac0c514120c840618b99016a2d5476a87e910a2026c5c089990b12033a062c32101862e6405a809b170215ac1fb8998816b02d450480c715fd02d609f8913016a030c5cc83790642026c5c0805d174203147858b9e818f030c5cc80b506f20c8404d8b81039a05640638b9f0a362ccc0958550818f04fc489809b06a626640b6812914b5030e3a180c2818b0d3c1a981e081872a7c39e8ba10e96026c4cc9345173e2e0457f86a3064223244658b5506b608c48c493af2bba09d436386c50b7218cc91a40b58186026c4cc81f5018e) (ReplayFast.packedGroup 6 0x1bf47ad803300321d2c03086fd005a46d448395f080c30184034c74b00310186034805d072a01a402e8033028e3fcc8fb87250c5a340c34880611256254416e805680d303bc89c80598e860062016c01900d21d0c39e9069005a016494080e080d31cf407794272a2100b602c874b00661d0c01688d71c3648ac740905305b612a2016c0330662148c01640598e9600cc3a18439085e11ec46b85a309d612cc016c9a7045900762388f2728b5006607780ed287200649d192790b8a252c05481651d0600b4039846900d210a400e945500b1007610f8e830f82007450d844301ca13ca039c0ed01de006493c862902ca40fc74193a3041650e405485ed28aa027409480ef17022dfc56480730caa428414d91c6813b03b474180ef2872006405493a3099d01ce077862d17022dfc56489c92766195423589f7238d00b607680ef003249e43148165207e3a0c9d1820b284e50e405485c50bda18b425b817508d20884a2a81190a122a145c08b7f15921954094850f0cd1006601880ed003203bc03985cd0dda082c900802d006618b410291b52082037c56b84d126fe25444ca899d132e32ac0c48129217101ce8da80ed00e6000421e80ef287200b401980190dfa1434741809d238a13fc07984090026094a04ed42109e21d144bd8b7f27d22d32039c0310066006437e8e8301de00b407391c52ab601648da8a4e80b3029453d8082803300b400c80ef01da50e402c845b08ba01ca00cc0ed01de0064105874c80d303bcad6864c80333a0c077802d006601a407980ed28724c1c8e2805f284e174400c88af1e323fbc9ac406981da03bca139439003200cc0dc80ed01de00b49878067023e0004217943900663a94983806901a2297a034c06702ba0c7427f8325210232d46ca813d00d100b607680ef284e50e4016809d013610f408191b50669040e2e881a8813b03b4077813502c900b607781651d0600b421e8461022d00b6077816501da04d40778165013a112c217814d1be233ac6e78dc51b72024c2de802d07c61fbc3a887fb233644b420b8cc31aca185c08182a8829b03b40778165284e50e469985d1023303bc0ba821f084d03b602e80ef02ca1ce408c85e502ea03b408b87c10bce00cc110831d02fe19149ad95a50e7e05344b888e8829b045c4e28b5b175d046639180ef02ca046404e80330e3e191439c805d0e7e05d410f935b1f520dd49ec8da91b0e36b40f48da6823300cc08c80f30e3e191432587390bd216d4391814d0d2a0ba48e28f5a829b19143258033023203cc02e871f0e4617a49b3814d087a10e45568fef175e37f427889d6829b017407781650e460534000864b00ba03bc7f78baf0316281a0a6d4a5022d04fe4ae807c82331ce40778613023200cc052813f0002060c2fb8d97067e049a09fc11901de184c02e8033087a05346cb8ced027e0cfc0b4413f827e2a820a6c0ef087a10bc052811902ca017431691e30bee05340208ceb1d7a3d745678ab9207d0466077861300ba00cc08f8a5d000210f408c8cdd19da1b8439f94bc81e700c4149409d81e602720c7c18f1a2106ee033963f037637ac8b68d488377019c2aa8a250bc232bc0cc8cfa836b2cb468041a984de16d20d3c99d14be01bc03c41a380b611220c7d60700010016002854881870014061409d800a02720c5c0050515062600289608237001408d4185800a51220bfc00502fd039e00280e6830700148494179800a2352051c005014505d600287fe81e300140784171800a0e2a0b4c00507dd014e002805282cb00141604163800a084a0b0c00509710576002836282b700148e54151800a33e20a6c00514c1051e002822880b7001402d4143800a255a0a0c005246504fe0028d22825700142604129800a2412093c0051c89048e00286ae82430014719411f800a587a08cc0051add045e0028b7a821f00149c94109800a4682082c00511b9040e0028ea281eb001448440e5800a412a066c0052145026e0028488810f001447b4083800a242a03ec005120501e6002891680d300144734057800a236202ac00511d90146002890e809f0014488404d800a23ea020c005122900f600288e2806f1c0c364857528c10016002807d023e05c40a1803d006e0f6c157403d807a20740268739120d00f640e804d1c2e0144027881d009a01f400282a7008250e4a138907267a0c7402a803d0169015600282a712963c2201ec00517de3c24aad803d0df9010602880410896013c40e804d04ea0abc48386d3056236a472782af01ea11dc2ff4051903a013401b89db055d013e40e8604809b3a0c0268143103a01f4002811f205a03346c3811727b10136020804d05063624020827500fa34f46cc8ae5196901360a1804d054e2a7c020881d055e09d403e8005036a0d2c6c383a1072e08ec4fd404dabfa0aba020c0791dd6001403e811f006e010452c82af006e0104153804d137a02bc03e8a2b0a1a2cbc0278f950701013e0208a2f009a26f41d0940f0e7e297a026c0051bfd0106090804100fa01340a18da904fa32da026c04d0e8a1ce4302404d86f20104027881d0099013e39f8966809b00dc1538a2d0d5225044a1820312421c742be4041808201f400295d680830104157804d02861ce43a286051c15013615380a4808301f45158037000a050c78680411ed6)) (q (ReplayFast.packedGroup 6 0x56d401885ed1b7a0f3401c8d13198e009c92587ef1cee01dc41380571b0608046a78067048e012496991952422007c86a830505720364677819500864bac1fe874f012e35a202bce832b6a00c46de8d132496331c03b8dfb104e1fd44308c4b00ae047c179940319de01146d540778d2e01dc13a80c480ef1a5c74195b5006236f4689924b0ff21da43f78e7700960f3401c8321198e009c62580771a9e091c02492d3232a484400f917d08be0c1436582b901b233bc0c6819500861b94975874f112e35a404b821480ef00e434b827f0189012e01c804b04fe01dc78b8cee80ef00e40188cc71d06012c1008d8304fe36f46898c4b018a015e08f80dc80973a0cada80310bda36f46638d4f00ce1d5a021c12f025a360c7668de48073001c0188cc71b3200e413a827d04ee37dcb0b8d4e807300e46f68d130062331c6cc8197004e010c6de80ef0fde1fe43f8881f0ed2219489e80771b8e003402482851a9e37ec00a85d51bee56d400a8df7238a41046f284f5097e129c87d94fd05ea360c2cf8dab029a3cba021c0071a2600c46638197004e010c6fb80151bf61e2426b82f91a9e37942b28049133d010e2f680430062135c2a38e00807300c46638d131b32009c04f8d4f22261da43fc80cf2a52001c0188cc71a263664013809f1a9e444c3b487f9019e1d9441b80391b8e065c2f684c3014a015c02586d30e7212b4295899d08e2324c000855f0ada10b44ca8faf1255027e00380391b8e366404f87891a2636f42658031198e065c0138df70dc22064294409f8072371c018850d1a26331c6cc8197161237dc370904113361bf488a84dd0e8a3a0470b404b9a2626442638df28073001c1f880310a1a344c6638d99032e04c46fb85cb007236f406784cb014e0d7c3fa827504ee360c41b8d4f0bce138436986411e5a379434981491dea4d9c31e84232c26111a01cd221026237dc0188cc700960fc42868d131b32065c8be87610ea200e41fd8ec90bb2353c1418641127d00e60188cc70096344c8be8765106e1d840988df71b32065c27a84f71bca027c6fd84cd0dbe0be401c852b13c615b46f9409f800e36640188cc71a2613741988d8305d6027c6a786eb09c104c66898031198e36640cb80270f0a09f489e912b2b6a1d846fd87510dc61cdc6f240ef9b7a344c0178e8f1bf600546fb95b507c5033e3f68dbc811f001c6fb804b1b7a00a46258063011e37ec2e192bf25820f8c11787ef0ea239dc05394771b320e0c0c8805b19de03fc07b80a50f1219c46a78883048e3b249eb86d10835029e6de8029011e37ec2e183e30ff21da402592bf0332447c689900d1b31023e025802928ee00546cc8ded033a447c95f87610ed2165c3a887f907f61fb427b8d130336379200fc5e101ee03f407f80250092091c62595b51b7a0f3481b888922f64afc3f78e77232a096c0bd90e710fa220c3e68215268204c404740078e82001c00f80cf06b1007e3a08747000e19943a489670f6612b40b484f51e1a3a94053813908fa520400f40cf8cca033a053c007014e51dc003874101dd05a64b38a1e82c742d474040ef86b2033e0678138803f04e4234800701de007c1928cb51b1236646cb8d8b0b8252441f2415d806232d20a6c6d306d901a61b382df054a4c24128904f062d007632a80d9077208dc2c6801d188a583c63a806910922154032806b1dca3c1c447861f012205740d8814d0ed505761d382ab232a02ac3d1414d81b206b40d58606828f31742c6872f23cd04fe00c8726827b332417d8ca8826b08240b2412b823e0862094c52f03f1047e0178290823703bc8ce411981de5692063c235018d045e07795a2820700cc6de40f58b861832076c27b0805039e1ee825e81cb0c841d640df8b7234da066c02908e90276309812a810f0094923407d8b82291a034c471095653e201bc005006e11ec00c4037800201a400c8743006e03bc89c4037800a00b4077809d00fa021c0668af70a6600da066c1470c0a00b40668b4d130a4f442968533169e241c5ab935f22890336016850d006618b406686b7170a28344ce852d245e2e3a066c0cd132214cc4cd40cd8a1a0ce43de852d0a662e340e38a0a810f181407780a5005a14343168127027e058c0b8811b030614bc0c48339010e11c4503964b1711021e01e9375009d01f600c809d01de02942348005005a1434019862d0e86241c01b808716b22d345ab807d26be261429680c718b638545a7910102fa28748298897113203ec5a8882f0a8a09e2043c50d010e01e402095dd00ad021e48381cd29b61f943f487e3253a1e1c3d68087170a233c4668ba3133a14b45c781a5041e2b441f8944a810f08d41d9823f0a1a0e4c35b8b8313362e542968703171a475ca7d8fb301720adca3f4037920e02940438b0315ee2ba4580896929b64a7429683b30fca1f8457d8af9112600da04ec059095a00cc9ab89071b350016077809d01be03340c280f501a200b4286862d0e96048400295dd0d6e08d402b40df813a03bc3a180f481a31cf400c40a9806646d4277409d805a00642c7800080e707640da406182c2088a016c0190e8603bc00c874b04d601cc07784e100c217b401680330c5a0b1418c80a515d225c455e8087046a19aa030c07300c200b4077803316b613bc00c95a30e861f02039c0610066) (ReplayFast.packedGroup 6 0x16fc1ae805d0e7a498c2a0870907ba0f7c01a87f5108615dc008802f003e0f74166808900ae334467693152322074c65180cd19ad014668782f91b2a51dc98a91911d0637c46618d4b0c9e36e2023c0351a0a07ac6ae40358f4e516467e4017800e005c0098011005e00c40b280350e4e13c4223845908ae1ce402384f5093a126c2808051017e073c96d890680a3017439f831700c20d5cb1a8368808f005c29e4035800e00bc00f8469006a05942788447083a3bd401c86c1017d00d600380a5095e0594286852f28fe18d491e8ba3119e233403c958b003a032c56893e7269d005e009858f0891004e008802f0066006488785d1005a00146fe80bf0e9601a480c8fb1062e40fc009801701822764313858f088500462f68f83006a0b34a3b8dfd003601a40b9828300be011c00f8019005a004429981188023006c7c185ed00220462023d1b3005e18b402b83b5008e0be46828ca911d633440288cfc808f56c40234011800e2e043a2808300222d3406383b300e234046c48cdd1ab22b7c5b382b3050d01c63a28b4d0672264202fc4ad0ae6293a023ccb51a02362466e8d59008e047202bced905f2341466887a719f90146a1887f310de1fe43b887ef1d3216fc912921b1e56442c8bc80fd1ee100d60179477017d00be7418dbf00a237e42de8d15005e0f3401a80571bfa00e46d6803304020b3400f8d51048e01fc000805f262a10c46648dd3009252b407392bf0fde08bc0a781570e9e0264066405f803e37e468a8dbf005e17842de8cf128620ad40eb92ad25a61fbc3f992130cc239dc1c6800b001e02349368945057a50843da96450221015e00380511d06015c038805f003e006480c910f0ba23ec401680050e96004c00b80c1207e0c5c4ec86270e461d0ca26844280bf01c4166805706f200d47418dbf00a237e42de8d15005e017c78b801b262a09fc1908cc91aa2508417f92d30c9e1f1486a405f9ad6187c3168dbf005e33c48b7805f012222b4909870503b2433444f871880e3015c6b58d151b0a0bac6cd8033003e187c7418dbf00a237e42de802f00e233c48b7805f012222b41ae92130e1207341d740719a2a0bac6cd9315199200cc00f80571ad63a0c6df80511bf216f41e696591aa21784a10924b0c9e1fbc169912e80bf36fc0178cf10f4e05643d540579a2a01a46c282eb025a366c14a80351d0636fc0288df90b7a345401783cd00664c5400f8cc900ae35441238049249645ec9698757257e1fbc330822f0332055c73b874f0c9e484406a92ff0f6a0af202bc007262a3324019801f06420de401a8e831b7e01446fc85bd1a2a09fcb2c82712852080452d825119e2199c2d383c900024b7c15680570b263bccac940359d0636fc0288d1504ea00d401c8d851e2e3ec4175812d19e2366c98a8cc90792015c02f94210221017e0cc835b0df237ba02bcd1503b2388201ac05100ce09d46fc8e831b7e08046fe8d9b00363ec413e8cf1003e3324a1880351f321fbc12b82b91d32504a028c1731f0633247418dbf1a2a09d414682831bfa366cad38d51032e0bac0248d8500a2015c4df801e80af374c7c18cc90b96345400c8005089628846b5912d101e1da4038847b1a3d01467c18cc91aa201246cd85cb00a2007c00c81170c4e1d2c8d183170b6a10bc9df8d1f02f1014666489bf1b7d013e00386128097001c04d4043800e059201fc5c11d560f9a01cd60105e214c46c240278b8a3fba00fc01f0062331a00fc0510086009c02885d5009e00fc36980391bee007c7f58d990dc2012c6f680e50d79014601f8027007237dc6fd85810db636646f68e0d0012007a027c03f007237dc013963100963664100801f24e23fcc6f686db1bf5007e01c80671a9e009c02d8cef1bee36f4ada801f0ead012e01f80391bee009c370858109ce37b201fc02700b633bc012803f007237dc6258e831b7a56d494a87ef0fea1fc474c886110ca012c6cc827d2a1240dc87e85ff1a9e16742cf85dd0bb6371c02f804f1bf6015c6c19631270a0144256808b1ad21a9c03a80ff22821014382829e80eb58c4256882b1831015e0278dfb1d0600e46fb8dbd252a1fc4432804b1b3209f487e8dc7004e016c6778025206e167ca848d4f0fea2184ada82ed0fba12ec25e8ded238a3792028c04f1bf6009c02d8cef004a3a0c6de80391bee012c6cc827d206e167c01f963104ae12b46d582f705a9013e7f9802680973a0c6de802700b633bc012803f007237dc0258dfb1ed2493413a92d31a9d012e74180391bee36f494a87f110ca009c15d80091a9d010e81280268073001c2f68027007236f401494771b32016c3c48d4f009209dc0478dc71062010cb1884ad07c21fe43b480750e8604d43eb4043800e51dc6cc87891a9e360c18c830715b20bb46fd80151bda06744bb4039800e009c7b68ded0b9217b462580a5204a4b141ea8dfb095a37946f98683007233bc0218469085a19c46e888830126150c025809b089610542a9880d17220144412823701ee124424b84f902660852025c743000e17b405280271eda37b42e48df30072010c234867110fa1f34677802507aa379496284ad0c26020426182751a9e371c282843b100213dc71393411719010e7b680010fae1614027821b0e86030c020403980b6009e01c802728ee37da013c04b1d06))) (q (q (ReplayFast.packedGroup 6 0x54343f08ee500ae2c8402c8ad10f221f943e68193033249d4032806b00de018c3698583119e2334680802b0282403c069820d01aa2de40308b0300be096418683090e5e1b3c1688f89282e1d4c2dc8e8880bf0b2c0c3805e80c3283430281de80bf270495c80a1255e0eac679402b933a01e4003847116b2013492c81991a0208dc5518ed50fd21ddc01d81a72a1a1f84772805716420164568819324ea14341d98583003202bc05b80f7141a0aac094816728d62e5c0db8b3f000200ac15089e726c635fc26f81be80b33bfc43d82b31385015e03c800706a24c9cb24825928ca2b42026cb59133a011619c8b02808301e400393272c9209642088ad08077160c0208045007501065d18b2100820ca4581404196422e8c003807908e2160c0208ad1012e09643e8899c80832e8c2c18041008b143403d4041800e195436583b700f211c411b88cf119a469c0a38c452c1e213442485ef0be6224c0c086e50c361a0475f403b80f2001c2388ba3234e21543f588491dca08dc0208ed5028e2d642f685f714be0d348278ad101b200ec15f40419746010419f8b0280830c8403c800708e2469c427887910923b9452f804101b20afc01e94e080832b448278906804301049c3858300f208bc019832111363b54575945f04c61f94057821101b22de43c38ad1033e052c0ec8a0d24fa14245b48ab5080200842798447083e0722010c3e907d616d49b490050042107c151809880830c84a868b8f24b252245ac8353034d002e02e874300162e8a01ec5ed00770964079400b8e9601745ac803b0832017403c805d08d200f41a387432502010475281a7009e002c65a404188d2017401e8007250214341188347078a1f9444987cd039a0104590817b25123d9419790291ea2199c74181031b110106234805d007a001c940850d119a233c01d8231068e0f143f08ee50fca224c0e693e715a2069406c82bf171e09642969327170a00cca2b801f0cce1ba201dc05d007a08fc003807900a208c41a383c50fce21e43f08ee50fd2204c3bb87e50f9a20b41d981cd119e23340308b7904ea036c7568453228e3e34a31879f00d601941f885f30bde187422880b901263fd401d9321171e0dcc8608177164240bc814403d80ba267201dc3470a3205f41b090c71d8640a2004c03b007a056c2868033003e3fcc02e814b1c1a4a9c004804106a605ac0224041801238340ad850d0066007c7f9805d029601045498a8d14da1a94022cdbf19921f246a840419a2e38347f98321155a11a428692590b1e2aa201ec50d1fe60c8402e814b1bf238349538d1702d636ec1a88de306a612f44a98a8d2a4e29e201dd315001500a67d88059001b002c13a85d1001a00643a580011d06110c31381ff00ba241c6cb8d9515be33740148041007a46d439280728047019c011402980022b7c66e8d951b0e077401e400da21e3a0c003801f0076016c00580012bfa03240c78667032e36ec2e092bf001a2b047998df88047002c0008293011a3c340118f6b2c26016c00f95fd0192063c33381971b7635342c890d48047002c1498f0d011a0004011801f0cce36ec2e0809c80470dfc005c0010066007c02f800b1d0636ea005c033003e143400085c10046002c66288890fde0494014809d04fe026c0464029800200cc00f85c111121fd442188610ff21e0c0148c4707ba474c02d96591bf216446888d4d02561d5c86a8d81020203ec0c6804d0cc611c402b8da9011201140e685790e35015e17d81d10e221d6413c86810cfe07b2026c05b1a220f742c88df90066007c0268da900ae0bec07a404d8076011412b86090c3e359a005c0010066007c1908667011a09fc00591d300b6013465795671951013601484fb0666354402287111a7d002e00086670b82027c94a802909f61fe43f8833319ae1dc443280ff0bfe4b04a3a804d00164dcc043409f995e4764651409d998a33b41b78d4c804700cc00f827500ce008c77e87ef024a001c04dc20100660004726801f0cce00241389021031e0c147878df88047008c1274007800e029204cc0070159025e003817e811f001c5c0408d800e296a045c00701e1020e00381708103001c54f407f800e054203bc007013901d6003812680e3001ca264061800e048a026c0070099017e00380f880af37e43888da880a3001c090404799921c3c66140399b921c3c6e24035803e0de40178dfd007216fc38882fb04023344a3b8cfb056a344401a8031027a2ebc4e783870002011c31f8873085a1dbc88d40478c3a10b46834035805e0bec1bc8dfd28ee344401c820119f61784123801f19a20ad40338c150e2216fc8d98d05006a0f341f188ad22f61a6c36a80df1e921fbc3fc861b03da4c5473b87710f7604f45d792111e0e02f201ad0371a09005e39e8e830e7e005c278805d09d6006402d844919aa00d47f785a7177a3c8c0b0842b08b204ea00bc04700ba022402884f30032005a028c4db00ba58da023c0350e4e006401680a901763a0c8da84f0806b00d439e813e806b011c250829d0069011e869873f062d00d602e80351d06004c08784f3002f005c22440359d06004c01a8db9005e150402e8709095a13c45e384990022004c00f89390b4638e41ae80a32366011c6704035895a1c9c39f831721a6128424f802f26223b341828051003e) (ReplayFast.packedGroup 6 0x4f7c006402980ce00a2010c47128b62144010402b800229a2012cd9300063402008ce830021006605f802e801f2a247de902912a1003603f95d8801301fc1b8400380b600c40018b5b0a1a052c706800d1fe6345c00b8aad0012010c015844b000e0b94007803b0015003e019801f0cc218bc0074009801a345c7f98e0d00b6000c286814b001200cc00f873d0016001c31786610002003ca3f8df4801f00cc0d083790062007c02380172b6a0c84387870d1b7e33c46278de706061f243e1816f0302043410085dd01c6092c6c2400d801a1cf4005800f2abe1d2c01b8907289d003e3a1800d9c1a016c01880030032010c01595b508960034369873900161bb400f80470072513c13e8e9c801b383402d8b5b006200ac000853d09ea3b3c0e74003806200342348b5b198a37c462380010a1a052c02d8e0d19da36ec012803d064200cc7f98d17003e38e40858df9002e378c55683e7007e4b9c34187ef0fea186c30c881f10c248a4001866f0d9221f487d84950f8e003c45a82fc807b00d45ad8d97001a38346dd805b08d2007c2e0803d0fea1fcc430886f008a58c40208d80808b2d6c6f88c47000212b426d84e71bc637e444e86832452539430d861901d5010600b82ed1fe637e2006c00d1c1a068a01ed4311112328a01ac03500310026299816d0df600042998008805700640158448806b1cf401b402b8412012a014c001145d009e0008599145d008632a87b91106223c01e866e802f00045374013800201da002c27f01da33ea000c005000200da002c01f0002002c31a800680031cf400080050e724d1a000c00512d21cf4002805d000205b40098e830229004e0a2800180ba005c39c80010d661ff400a80d709b2474c002801301a2007c6758cd119da338467385b9025e4e9c3908cde80033a0c009801700020344002872706f21ce4580805d088e010c20e92fb15f90006002873900b63a0c03a80430a7a00040748431290a022a00bc01300ba33a48e980e08027001402e8142801b014c0138028800b0174002801702aa004a002c721204247dc39c8021003200140af802d08f60032010c01323ee3a0c8e9801f005651dc810827f2c320f342e08ca700420f8c3f780351aea32dc66f8d3f1b52092c096807d009202ca01ac2ef056a336a010c0210057474c39c801300ba3cc439f82f5020a586c18940218e7a3a0c8e98e490402111c04b94ee8027017401580130e7200d4680805d23a6008408d873f175e0c4a010c01300821c846814013806a00bc6fe8e83017e0084009806911d500d602e8709006600ec00f8045002e00d4044810f14a500d6019801f005e16fc01a8cd111d6340c98a94771d0601a465495f31a0a33fc94a824b0d0a1fd43f887f310c22194437804d011e18e43518094809b341400f85bf0c62038c2f785f1284222aa022c033003e00ec19087090d2e51dc0208d11008a334415993151d0640841818ca9139e341413a827f0f860ccc67d8ee500fa3c1c9544045807600cc02080211a05010600f82b523a6334201dc05d00573fcc00b816c80430174044400b933a002c015804516b1002e0108b9d0e86002c01d802b06ae013201dcaa300f2283405b802b252201045ac804d007600845ce835117462c0c1d8851902a627b405a8b8f035e13145cb4041800e297c0d380411746013c292404d80422e743a5804d0762002e010800b173901360108b9d1b0e002c302403b807600c45818021173a01e40058a0d02a62a8c65480b700b6328a01dc03b00562d6201dc0070076195403c94db0fc23b9444787e50f9a21ec1dc806f045e233c46680511f12505c2dc85e10c3e0134369806d022644c2026c00700f200ec43d822f0caa0144a0b861f29b61f84772888f1f1217842dc80d90fd21ddc0838091160609643f187e500ca01ac0108b9d119e23345d1804d25fe11b45909195171e1e8c73e84c525921d6c055879d172e0b340a781b3091e04da028cb0300f2001ca6d87e90f221f943c3803b00422e7446788cd08d203fc028837925b228343a1928117460134296846d171d01462348b03007600845ce88cf00f22334003874317460134028846d042e535c5c740519606001c01d865500f2536c3f08ee5111e096443d82950fca08bc0108b9d119e23345d192ff08da2c845c7804d0a5a0dd40b1404d960601e4117800729b61f945d192ff164200ec32a87e11dca223c12c88cf119a11b45c792c9059a1f1c5c2935702ae0c0201dc1a700f208bc568802b16b2536c3f2803b00a22c0c0208ba325fe4f9c590403b80762e8c020c0210e862e7201dc00700562d640108b9d0dce00ec0058a0c8077073403c800700562d64a6d87e90f221f943c38ad100d6069c11788cd160618149b792d925fe48bc0bb80b116420dcc22993e716f100ae010874b1739008601d8745133a001c03c847116b200ac01080570a1a54340dc804d00822b4495592c280af2a8c2c1943d010501365518b59005626742c1804d171e54541328b02809b00840dc802b00764db4955815c804300ac5ac899d007601e4003847106424964286802124e900ae01d81a7000e01e411b8471133a2d64551804d1daa1fa43bb92592a1a1f847728057164201645688583012e069c13f800700f208dc238899d16b22a8c0268ed50fd21ddc01d81a724b2)) (q (ReplayFast.packedGroup 4 0x160008003000a00ac01c80098e8a000a002c50d0002020403f8a9d116e22e400e895080070024001801702e600c49538027000a00a41ec40098006005c81092a71f623c5c00083371a02555c0064005800600040844003800651dc00183210002005c13f8a8900aa031c4a883c50fca1f1c4498005005e0d5c550873d00163e6c95c92f705fe19b454c40058006005c7418009006200044a8827f06421b4c1a88005029600ec7f9800f2572183c3a18036800b3a0c018827f0066007cb1f81bb0b824ffc0ab91d3000900260018321000200c413f802308d200242c7802e8013143400183210002005c1a8800f002a14ccaec4003802e0024001800100622d6c311400380060042004c01704ea002400c80310079006601686fd0e7200fc6c98d970f1a00c47418ff32b6a073465a8d891de63402006ce831bfa0064a7f806900360cf2004c50d0002020401a800d00124b8c39e80712bd500362868001002e00fc012800d0a66005201fc00125d900f600092e31b2600bc65a873d15462a244a892b91f36429c0cc906e802b25440ab8a96802300540084005806232a46888cd11a0a0014a18402ba09e00aa01cc07f2bb500de0058001001a01fc01b8a9d075628c49c7855f010900de858800c801f29dc007817b12a100a61878028805f) (q (ReplayFast.packedGroup 1 0x1540028009002500160018001001600040018005002e0024003802b064e4f7c6c94007800e0004004800d27be0082006c0011539002e1a683530071) (ReplayFast.packedGroup 0 0x21d2c00140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30427 : (runProg 6 (evenMask 217) (s30427,get4 s30427 0) p30427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h110 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z723 u110 110),(R (R Z5149 u36 36) u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1809,Z6059,Z1809,Z1809⟩,⟨(R Z2673 u36 36),(R Z7584 u110 110),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3830,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u82 Z999 82),(R Z5355 u86 86),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2065,(R Z6615 u110 110),Z2065,Z2065⟩,(R u49 Z2917 49)⟩,⟨⟨Z371,Z4836,Z371,Z371⟩,⟨(R Z1312 u18 18),(R (R (R Z5549 u36 36) u90 90) u100 100),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2219,(R (R Z7083 u24 24) u88 88),Z2219,Z2219⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z550 79),(R Z4990 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R (R Z5771 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7498 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3418⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3699,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z751 79),Z5186,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),Z6143,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2712 49),(R Z7719 u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1063,Z1063⟩,⟨Z2116,Z6703,Z2116,Z2116⟩,Z2978⟩,⟨⟨(R Z403 u88 88),(R (R Z4905 u76 76) u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1394,(R (R Z5616 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2261,Z7117,Z2261,Z2261⟩,(R u128 Z3216 128)⟩,⟨⟨Z588,(R Z5031 u76 76),Z588,Z588⟩,⟨Z1520,(R (R Z5787 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2518 49),(R (R Z7515 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z792 79),(R (R Z5237 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z6375 u24 24) u88 88),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2779 u38 38),Z7836,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4561 u36 36) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1167,Z5441,Z1167,Z1167⟩,⟨Z2146,(R (R Z6801 u24 24) u88 88),Z2146,Z2146⟩,(R Z3016 u90 90)⟩,⟨⟨(R u65 Z446 65),(R Z4933 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5692,Z1410,Z1410⟩,⟨Z2295,(R (R Z7310 u24 24) u88 88),Z2295,Z2295⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u79 Z648 79),(R (R Z5074 u86 86) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1629 u64 64),Z5845,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2547 49),(R (R Z7531 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3561⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨Z948,Z5295,Z948,Z948⟩,⟨(R Z2025 u111 111),(R Z6519 u110 110),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2860⟩,⟨⟨(R u15 Z320 15),Z4757,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5522 u36 36) u90 90) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2172,(R (R Z6949 u24 24) u88 88),Z2172,Z2172⟩,Z3091⟩,⟨⟨Z484,(R Z4964 u76 76),Z484,Z484⟩,⟨Z1467,Z5736,Z1467,Z1467⟩,⟨Z2352,(R (R Z7404 u24 24) u88 88),Z2352,Z2352⟩,Z3351⟩,⟨⟨Z694,Z5120,Z694,Z694⟩,⟨(R (R Z1734 u36 36) u38 38),Z5955,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z730 15),(R (R Z5154 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1815 u100 100),Z6075,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2691,(R Z7639 u110 110),Z2691,Z2691⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3847,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1006,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1006,Z1006⟩,⟨(R Z2081 u100 100),Z6635,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u49 Z2929 49)⟩,⟨⟨(R Z378 u24 24),(R (R Z4860 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1362,(R Z5568 u90 90),Z1362,Z1362⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z7088 u24 24) u88 88),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3177⟩,⟨⟨(R u79 Z557 79),(R Z5009 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1508,(R (R Z5775 u36 36) u100 100),Z1508,Z1508⟩,⟨(R Z2477 u64 64),(R (R Z7502 u24 24) u88 88),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z5192,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,Z6159,Z1913,Z1913⟩,⟨(R u113 Z2733 113),Z7726,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5399 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2134,(R (R Z6734 u24 24) u88 88),Z2134,Z2134⟩,Z2988⟩,⟨⟨(R u1 Z408 1),(R Z4910 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1398,(R (R Z5653 u36 36) u100 100),Z1398,Z1398⟩,⟨(R Z2266 u36 36),Z7131,(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R u63 Z3237 63)⟩,⟨⟨Z618,(R Z5042 u76 76),Z618,Z618⟩,⟨(R (R Z1547 u86 86) u90 90),Z5822,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5258 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z6391 u24 24) u88 88),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u102 Z2793 102)⟩,⟨⟨Z284,(R (R Z4577 u36 36) u100 100),Z284,Z284⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z5466 u36 36) u100 100),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2150,(R (R Z6805 u24 24) u88 88),Z2150,Z2150⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z4937 u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,Z5707,Z1414,Z1414⟩,⟨Z2314,(R (R Z7315 u24 24) u88 88),Z2314,Z2314⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u79 Z659 79),(R Z5081 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u128 Z1645 128),Z5850,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2570 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3572⟩⟩,⟨⟨⟨Z149,Z3799,Z149,Z149⟩,⟨Z952,(R (R (R Z5317 u36 36) u86 86) u100 100),Z952,Z952⟩,⟨Z2030,Z6543,Z2030,Z2030⟩,(R Z2880 u64 64)⟩,⟨⟨(R u79 Z335 79),Z4780,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1289,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1289,Z1289⟩,⟨Z2182,(R (R Z6954 u24 24) u88 88),Z2182,Z2182⟩,(R Z3097 u64 64)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1479,Z5750,Z1479,Z1479⟩,⟨Z2360,(R (R Z7409 u24 24) u88 88),Z2360,Z2360⟩,Z3359⟩,⟨⟨Z702,Z5130,Z702,Z702⟩,⟨(R u102 Z1755 102),Z5991,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2636 113),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z5173,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1886,Z6091,Z1886,Z1886⟩,⟨(R Z2697 u100 100),Z7681,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1016,(R Z5371 u86 86),Z1016,Z1016⟩,⟨Z2104,(R Z6659 u110 110),Z2104,Z2104⟩,(R u113 Z2947 113)⟩,⟨⟨Z386,(R (R Z4864 u36 36) u100 100),Z386,Z386⟩,⟨Z1370,(R Z5583 u90 90),Z1370,Z1370⟩,⟨Z2245,(R (R Z7092 u24 24) u88 88),Z2245,Z2245⟩,Z3195⟩,⟨⟨Z573,(R (R (R Z5014 u36 36) u76 76) u100 100),Z573,Z573⟩,⟨Z1512,(R (R Z5779 u36 36) u100 100),Z1512,Z1512⟩,⟨Z2498,(R (R Z7506 u24 24) u88 88),Z2498,Z2498⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z764 15),(R Z5206 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1954 102),Z6287,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2757,(R Z7759 u110 110),Z2757,Z2757⟩⟩,⟨⟨Z249,Z3883,Z249,Z249⟩,⟨Z1085,(R Z5408 u86 86),Z1085,Z1085⟩,⟨Z2138,(R (R Z6779 u24 24) u88 88),Z2138,Z2138⟩,Z2994⟩,⟨⟨(R u1 Z423 1),(R Z4919 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1402,Z5660,Z1402,Z1402⟩,⟨Z2274,(R Z7159 u110 110),Z2274,Z2274⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z630 15),(R Z5051 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5826,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z5267,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z2001,(R (R Z6399 u24 24) u88 88),Z2001,Z2001⟩,(R u63 Z2811 63)⟩,⟨⟨(R Z294 u86 86),(R Z4733 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1238,(R (R Z5472 u36 36) u100 100),Z1238,Z1238⟩,⟨Z2154,(R (R Z6887 u24 24) u88 88),Z2154,Z2154⟩,(R u63 Z3037 63)⟩,⟨⟨Z470,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z470,Z470⟩,⟨Z1429,(R (R Z5712 u36 36) u100 100),Z1429,Z1429⟩,⟨Z2339,(R (R Z7319 u24 24) u88 88),Z2339,Z2339⟩,Z3318⟩,⟨⟨Z677,(R Z5103 u90 90),Z677,Z677⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5856,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7544 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3578⟩⟩,⟨⟨⟨Z162,Z3814,Z162,Z162⟩,⟨(R Z967 u81 81),(R (R Z5333 u86 86) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2050,Z6559,Z2050,Z2050⟩,(R (R Z2885 u24 24) u64 64)⟩,⟨⟨(R u79 Z344 79),(R (R Z4803 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1295,(R Z5540 u90 90),Z1295,Z1295⟩,⟨(R Z2187 u110 110),(R (R Z6958 u24 24) u88 88),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3111⟩,⟨⟨(R Z510 u90 90),(R (R Z4977 u76 76) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5763 u36 36) u100 100),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2369 u38 38),Z7445,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3380⟩,⟨⟨Z709,Z5137,Z709,Z709⟩,⟨Z1765,(R Z6015 u110 110),Z1765,Z1765⟩,⟨Z2654,(R (R (R Z7561 u24 24) u88 88) u110 110),Z2654,Z2654⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z743 79),Z5177,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),Z6127,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2701 49),Z7692,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3864,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1027,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1027,Z1027⟩,⟨Z2110,Z6679,Z2110,Z2110⟩,Z2966⟩,⟨⟨Z397,Z4887,Z397,Z397⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z5609 u36 36) u100 100),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2252,Z7096,Z2252,Z2252⟩,(R Z3200 u64 64)⟩,⟨⟨Z580,(R (R (R Z5018 u36 36) u76 76) u100 100),Z580,Z580⟩,⟨Z1516,(R (R Z5783 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2510 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z768 15),(R Z5222 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1962 102),(R Z6335 u110 110),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2774 u38 38),Z7767,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4275 u36 36) u86 86) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1129,(R Z5417 u86 86),Z1129,Z1129⟩,⟨Z2142,(R (R Z6796 u24 24) u88 88),Z2142,Z2142⟩,Z3012⟩,⟨⟨(R u65 Z434 65),(R Z4924 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R (R Z5668 u36 36) u100 100),Z1406,Z1406⟩,⟨(R Z2291 u76 76),(R (R Z7293 u24 24) u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z643,(R Z5055 u76 76),Z643,Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5833,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z917,(R (R Z5273 u36 36) u100 100),Z917,Z917⟩,⟨Z2007,Z6487,Z2007,Z2007⟩,(R u63 Z2824 63)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1273,Z1273⟩,⟨Z2165,(R (R Z6932 u24 24) u88 88),Z2165,Z2165⟩,Z3079⟩,⟨⟨Z478,(R (R Z4951 u76 76) u86 86),Z478,Z478⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5716 u36 36) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R Z7399 u24 24) u88 88),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3324⟩,⟨⟨Z689,(R Z5112 u90 90),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5863,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R (R (R Z7548 u24 24) u88 88) u110 110),Z2594,Z2594⟩,Z3593⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3823,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z979,(R Z5345 u86 86),Z979,Z979⟩,⟨(R (R Z2056 u36 36) u38 38),Z6595,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u128 Z2902 128)⟩,⟨⟨Z357,(R Z4819 u90 90),Z357,Z357⟩,⟨Z1304,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1304,Z1304⟩,⟨Z2193,(R Z7027 u110 110),Z2193,Z2193⟩,(R u128 Z3116 128)⟩,⟨⟨(R u15 Z517 15),(R Z4983 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1500,(R (R Z5767 u36 36) u100 100),Z1500,Z1500⟩,⟨(R Z2374 u38 38),(R (R Z7493 u24 24) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3399⟩,⟨⟨(R Z719 u110 110),Z5144,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1788 u36 36),Z6043,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),(R (R Z7565 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z726 15),(R (R Z5150 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),Z6063,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2682,Z7587,Z2682,Z2682⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3831,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z1000 82),(R Z5356 u86 86),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z2070 102),Z6619,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u49 Z2920 49)⟩,⟨⟨(R Z374 u24 24),(R (R Z4849 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1314 u18 18),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2224,(R (R Z7084 u24 24) u88 88),Z2224,Z2224⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z551 79),(R Z4998 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1505,(R (R Z5772 u36 36) u100 100),Z1505,Z1505⟩,⟨Z2454,(R (R Z7499 u24 24) u88 88),Z2454,Z2454⟩,Z3420⟩⟩,⟨⟨⟨Z35,Z3701,Z35,Z35⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5187,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u102 Z1905 102),Z6147,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2717 49),(R Z7723 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1065,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1065,Z1065⟩,⟨Z2121,(R (R Z6717 u24 24) u88 88),Z2121,Z2121⟩,Z2981⟩,⟨⟨(R Z404 u88 88),(R Z4906 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1395,Z5627,Z1395,Z1395⟩,⟨(R Z2263 u36 36),Z7118,(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u128 Z3218 128)⟩,⟨⟨Z589,(R Z5032 u76 76),Z589,Z589⟩,⟨Z1529,(R (R Z5788 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2524 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3746,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z793 79),Z5245,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z6379 u24 24) u88 88),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u102 Z2782 102),(R Z7839 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z275,(R (R Z4563 u36 36) u100 100),Z275,Z275⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5454 u36 36) u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2147,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2147,Z2147⟩,(R Z3017 u90 90)⟩,⟨⟨(R u65 Z447 65),(R Z4934 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z5693,Z1411,Z1411⟩,⟨Z2300,(R (R Z7311 u24 24) u88 88),Z2300,Z2300⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u79 Z656 79),(R Z5077 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5846,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2549 49),(R (R Z7532 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3563⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z949,Z5297,Z949,Z949⟩,⟨(R (R Z2027 u111 111) u119 119),Z6527,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,Z2862⟩,⟨⟨(R u79 Z328 79),(R (R Z4758 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5525 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2176,(R (R Z6950 u24 24) u88 88),Z2176,Z2176⟩,(R Z3093 u64 64)⟩,⟨⟨Z485,(R Z4965 u76 76),Z485,Z485⟩,⟨Z1470,Z5737,Z1470,Z1470⟩,⟨Z2354,(R (R Z7406 u24 24) u88 88),Z2354,Z2354⟩,Z3352⟩,⟨⟨Z695,Z5126,Z695,Z695⟩,⟨(R (R Z1735 u36 36) u38 38),Z5959,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R (R Z7554 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3665,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z731 15),(R (R Z5155 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,Z6079,Z1817,Z1817⟩,⟨(R Z2694 u100 100),Z7640,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z194,Z3848,Z194,Z194⟩,⟨(R u82 Z1010 82),(R Z5365 u86 86),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2083,(R Z6639 u110 110),Z2083,Z2083⟩,(R u49 Z2930 49)⟩,⟨⟨(R Z379 u24 24),(R (R Z4861 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1364,(R Z5569 u90 90),Z1364,Z1364⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z7089 u24 24) u88 88),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3182⟩,⟨⟨(R Z562 u76 76),(R Z5010 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1509,(R (R Z5776 u36 36) u100 100),Z1509,Z1509⟩,⟨(R Z2478 u64 64),(R (R Z7503 u24 24) u88 88),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z761 15),(R (R Z5194 u86 86) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,Z6163,Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z7754,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5401 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2135,Z6736,Z2135,Z2135⟩,Z2989⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1399,Z5655,Z1399,Z1399⟩,⟨(R Z2268 u36 36),Z7132,(R Z2268 u36 36),(R Z2268 u36 36)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z619 15),(R Z5043 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5823,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5264,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R (R Z6393 u24 24) u88 88),Z1977,Z1977⟩,(R u102 Z2796 102)⟩,⟨⟨(R u102 Z286 102),(R (R Z4579 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z5469 u36 36) u100 100),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2151,Z6818,Z2151,Z2151⟩,(R u63 Z3025 63)⟩,⟨⟨Z459,(R (R (R Z4938 u76 76) u86 86) u90 90),Z459,Z459⟩,⟨Z1417,(R (R Z5709 u36 36) u100 100),Z1417,Z1417⟩,⟨Z2316,(R (R (R Z7316 u24 24) u88 88) u110 110),Z2316,Z2316⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u79 Z660 79),(R Z5084 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1653 u88 88) u95 95),Z5851,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7539 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3574⟩⟩,⟨⟨⟨Z152,Z3810,Z152,Z152⟩,⟨Z960,(R (R Z5327 u86 86) u90 90),Z960,Z960⟩,⟨Z2038,Z6547,Z2038,Z2038⟩,(R (R Z2881 u24 24) u64 64)⟩,⟨⟨(R u79 Z340 79),Z4783,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1291,(R Z5535 u90 90),Z1291,Z1291⟩,⟨(R Z2183 u110 110),(R (R (R Z6955 u24 24) u88 88) u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u128 Z3108 128)⟩,⟨⟨(R Z507 u76 76),(R (R Z4971 u76 76) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1481,Z5752,Z1481,Z1481⟩,⟨Z2361,(R (R Z7410 u24 24) u88 88),Z2361,Z2361⟩,Z3372⟩,⟨⟨Z703,Z5134,Z703,Z703⟩,⟨(R u102 Z1756 102),Z5999,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2645 u119 119) u123 123),(R (R Z7558 u24 24) u88 88),(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z737 15),Z5174,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1892 u38 38),Z6095,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2698 u100 100),(R Z7683 u110 110),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1021 u88 88),(R Z5372 u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2105,Z6663,Z2105,Z2105⟩,(R u113 Z2958 113)⟩,⟨⟨Z390,(R (R Z4865 u36 36) u100 100),Z390,Z390⟩,⟨Z1375,(R Z5585 u90 90),Z1375,Z1375⟩,⟨Z2246,(R (R Z7093 u24 24) u88 88),Z2246,Z2246⟩,Z3196⟩,⟨⟨Z574,(R (R (R Z5015 u36 36) u76 76) u100 100),Z574,Z574⟩,⟨Z1513,(R (R Z5780 u36 36) u100 100),Z1513,Z1513⟩,⟨(R u128 Z2500 128),(R (R Z7507 u24 24) u88 88),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z765 15),(R (R Z5212 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1956 102),(R (R Z6295 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2762,Z7762,Z2762,Z2762⟩⟩,⟨⟨Z250,Z3885,Z250,Z250⟩,⟨Z1086,(R Z5412 u86 86),Z1086,Z1086⟩,⟨Z2139,(R (R Z6793 u24 24) u88 88),Z2139,Z2139⟩,Z2997⟩,⟨⟨(R u1 Z424 1),(R Z4920 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1403,Z5661,Z1403,Z1403⟩,⟨Z2280,Z7162,Z2280,Z2280⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z631 15),(R Z5052 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5827,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z7524 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R Z5269 u36 36) u100 100),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2002,Z6419,Z2002,Z2002⟩,(R u63 Z2814 63)⟩,⟨⟨Z300,(R (R Z4737 u76 76) u90 90),Z300,Z300⟩,⟨Z1239,Z5493,Z1239,Z1239⟩,⟨Z2155,Z6889,Z2155,Z2155⟩,Z3071⟩,⟨⟨Z471,(R (R Z4945 u76 76) u86 86),Z471,Z471⟩,⟨Z1438,(R (R Z5713 u36 36) u100 100),Z1438,Z1438⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7334,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3319⟩,⟨⟨Z678,(R Z5104 u90 90),Z678,Z678⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5857,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3587⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3816,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z969 u81 81),(R (R Z5336 u86 86) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6563,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u128 Z2896 128)⟩,⟨⟨(R u79 Z346 79),(R Z4813 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,(R Z5541 u90 90),Z1298,Z1298⟩,⟨(R Z2188 u110 110),Z6971,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3113⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4978 u76 76) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5764 u36 36) u100 100),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2370 u38 38),(R (R Z7489 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3392⟩,⟨⟨Z711,(R (R Z5138 u36 36) u100 100),Z711,Z711⟩,⟨Z1783,Z6023,Z1783,Z1783⟩,⟨Z2658,(R (R (R Z7562 u24 24) u88 88) u110 110),Z2658,Z2658⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z744 79),Z5178,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,Z6131,Z1897,Z1897⟩,⟨(R u49 Z2705 49),Z7696,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1046,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1046,Z1046⟩,⟨Z2112,Z6683,Z2112,Z2112⟩,Z2969⟩,⟨⟨(R Z400 u88 88),Z4888,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z5610 u36 36) u100 100),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2254,Z7107,Z2254,Z2254⟩,(R Z3201 u64 64)⟩,⟨⟨Z581,(R (R (R Z5019 u36 36) u76 76) u100 100),Z581,Z581⟩,⟨Z1517,(R (R Z5784 u36 36) u100 100),Z1517,Z1517⟩,⟨(R u49 Z2511 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3739,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z786 79),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1963 102),Z6343,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2776 u38 38),Z7768,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4381 u36 36) u90 90) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1148,(R Z5418 u90 90),Z1148,Z1148⟩,⟨Z2143,(R (R Z6798 u24 24) u88 88),Z2143,Z2143⟩,(R Z3013 u90 90)⟩,⟨⟨(R u65 Z437 65),(R Z4926 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,(R (R Z5669 u36 36) u100 100),Z1407,Z1407⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z7307 u24 24) u88 88),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u79 Z645 79),Z5062,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,Z5834,Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z940,(R (R Z5274 u36 36) u100 100),Z940,Z940⟩,⟨Z2010,Z6489,Z2010,Z2010⟩,(R u63 Z2826 63)⟩,⟨⟨(R u15 Z309 15),(R Z4747 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1274,(R Z5517 u90 90),Z1274,Z1274⟩,⟨Z2166,(R (R Z6946 u24 24) u88 88),Z2166,Z2166⟩,Z3085⟩,⟨⟨Z481,(R (R Z4952 u76 76) u90 90),Z481,Z481⟩,⟨(R (R Z1446 u76 76) u90 90),Z5726,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R (R Z2347 u111 111) u125 125),(R (R Z7400 u24 24) u88 88),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3325⟩,⟨⟨Z690,(R Z5114 u90 90),Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5865,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z7549 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3594⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3826,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z980,(R Z5350 u86 86),Z980,Z980⟩,⟨(R u102 Z2058 102),Z6603,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R (R Z2908 u88 88) u119 119)⟩,⟨⟨Z360,(R Z4823 u90 90),Z360,Z360⟩,⟨Z1307,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1307,Z1307⟩,⟨Z2212,(R (R Z7054 u24 24) u88 88),Z2212,Z2212⟩,Z3117⟩,⟨⟨(R u15 Z518 15),(R Z4987 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1501,(R (R Z5768 u36 36) u100 100),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7494 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3403⟩,⟨⟨(R Z720 u110 110),Z5145,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1789 u36 36),(R (R Z6047 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2670 u36 36),(R (R Z7566 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z727 15),(R (R Z5152 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),Z6067,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2686,Z7633,Z2686,Z2686⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3832,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1004,(R Z5359 u86 86),Z1004,Z1004⟩,⟨(R u102 Z2071 102),Z6623,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u49 Z2921 49)⟩,⟨⟨(R Z376 u24 24),Z4855,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1341,(R Z5562 u90 90),Z1341,Z1341⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z7085 u24 24) u88 88),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,(R (R Z5773 u36 36) u100 100),Z1506,Z1506⟩,⟨Z2465,(R (R Z7500 u24 24) u88 88),Z2465,Z2465⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,Z5189,Z758,Z758⟩,⟨(R u102 Z1906 102),Z6151,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2719 49),Z7724,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5393 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2122,Z6719,Z2122,Z2122⟩,Z2984⟩,⟨⟨(R Z405 u88 88),(R (R Z4907 u76 76) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1396,Z5648,Z1396,Z1396⟩,⟨(R Z2264 u36 36),Z7123,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3221⟩,⟨⟨Z590,(R Z5038 u76 76),Z590,Z590⟩,⟨Z1530,Z5819,Z1530,Z1530⟩,⟨(R u113 Z2525 113),(R (R Z7517 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3747,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z810 u76 76),(R (R Z5248 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z6383 u24 24) u88 88),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u102 Z2787 102),(R Z7845 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4573 u36 36) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5456,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2148,(R (R Z6803 u24 24) u88 88),Z2148,Z2148⟩,(R u63 Z3019 63)⟩,⟨⟨(R u65 Z449 65),(R Z4935 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,Z5694,Z1412,Z1412⟩,⟨Z2302,(R (R Z7313 u24 24) u88 88),Z2302,Z2302⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5848,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2568 113),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3564⟩⟩,⟨⟨⟨Z146,Z3794,Z146,Z146⟩,⟨Z950,Z5308,Z950,Z950⟩,⟨(R (R Z2028 u111 111) u119 119),Z6535,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,Z2865⟩,⟨⟨(R u79 Z331 79),Z4773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5529 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2177,(R (R Z6952 u24 24) u88 88),Z2177,Z2177⟩,(R Z3094 u64 64)⟩,⟨⟨Z492,(R (R Z4966 u76 76) u90 90),Z492,Z492⟩,⟨Z1471,Z5738,Z1471,Z1471⟩,⟨Z2355,(R (R (R Z7407 u24 24) u88 88) u110 110),Z2355,Z2355⟩,Z3355⟩,⟨⟨Z696,Z5127,Z696,Z696⟩,⟨(R Z1736 u36 36),(R (R Z5973 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2623 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z732 15),(R (R Z5156 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z6083,Z1871,Z1871⟩,⟨Z2695,Z7641,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z195 1),Z3849,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u82 Z1011 82),(R Z5366 u86 86),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2096,Z6647,Z2096,Z2096⟩,(R u49 Z2932 49)⟩,⟨⟨Z380,(R (R Z4862 u36 36) u100 100),Z380,Z380⟩,⟨Z1366,(R Z5577 u90 90),Z1366,Z1366⟩,⟨Z2242,(R (R Z7090 u24 24) u88 88),Z2242,Z2242⟩,Z3185⟩,⟨⟨Z567,(R Z5011 u76 76),Z567,Z567⟩,⟨Z1510,(R (R Z5777 u36 36) u100 100),Z1510,Z1510⟩,⟨(R Z2479 u64 64),(R (R Z7504 u24 24) u88 88),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),(R Z5197 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1951 102),Z6255,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2753,(R Z7755 u110 110),Z2753,Z2753⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨(R Z1075 u81 81),(R Z5402 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2136,Z6737,Z2136,Z2136⟩,Z2990⟩,⟨⟨(R u1 Z414 1),(R Z4917 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z5656,Z1400,Z1400⟩,⟨Z2269,Z7136,Z2269,Z2269⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z621 15),(R Z5045 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1550 u86 86),Z5824,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2530 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z906 82),Z5265,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1978,(R (R Z6395 u24 24) u88 88),Z1978,Z1978⟩,(R Z2801 u86 86)⟩,⟨⟨(R u102 Z288 102),(R (R Z4585 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1235,(R (R Z5470 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2152,Z6834,Z2152,Z2152⟩,(R u63 Z3031 63)⟩,⟨⟨Z460,(R (R Z4939 u76 76) u86 86),Z460,Z460⟩,⟨Z1425,(R (R Z5710 u36 36) u100 100),Z1425,Z1425⟩,⟨Z2318,(R (R Z7317 u24 24) u88 88),Z2318,Z2318⟩,(R u128 Z3316 128)⟩,⟨⟨Z671,(R Z5086 u86 86),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5853,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z7541 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3575⟩⟩,⟨⟨⟨Z153,Z3811,Z153,Z153⟩,⟨Z961,(R (R Z5329 u86 86) u90 90),Z961,Z961⟩,⟨Z2039,Z6551,Z2039,Z2039⟩,(R (R Z2883 u24 24) u64 64)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1292,(R Z5538 u90 90),Z1292,Z1292⟩,⟨(R Z2184 u110 110),(R (R Z6956 u24 24) u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u128 Z3109 128)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4975 u76 76) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1490,(R (R Z5761 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2364,Z7423,Z2364,Z2364⟩,Z3375⟩,⟨⟨Z705,Z5135,Z705,Z705⟩,⟨(R u102 Z1757 102),Z6003,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2647,(R (R Z7559 u24 24) u88 88),Z2647,Z2647⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z5175,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),(R (R Z6113 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2699 u100 100),(R Z7684 u110 110),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1023,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1023,Z1023⟩,⟨Z2107,Z6667,Z2107,Z2107⟩,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z392,(R (R Z4866 u36 36) u100 100),Z392,Z392⟩,⟨Z1381,(R (R Z5598 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2248,(R (R Z7094 u24 24) u88 88),Z2248,Z2248⟩,Z3197⟩,⟨⟨Z576,(R (R (R Z5016 u36 36) u76 76) u100 100),Z576,Z576⟩,⟨Z1514,(R (R Z5781 u36 36) u100 100),Z1514,Z1514⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R (R Z7508 u24 24) u88 88) u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3460⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3727,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z766 15),Z5214,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1957 102),Z6311,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2768,(R Z7765 u110 110),Z2768,Z2768⟩⟩,⟨⟨Z258,Z3886,Z258,Z258⟩,⟨Z1096,(R Z5413 u86 86),Z1096,Z1096⟩,⟨Z2140,(R (R Z6794 u24 24) u88 88),Z2140,Z2140⟩,Z3003⟩,⟨⟨(R u1 Z426 1),(R (R Z4921 u76 76) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,Z5662,Z1404,Z1404⟩,⟨(R Z2289 u100 100),(R Z7163 u110 110),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u63 Z3245 63)⟩,⟨⟨(R u15 Z633 15),(R Z5053 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5828,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7525 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5270 u36 36) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2003,Z6463,Z2003,Z2003⟩,(R u63 Z2815 63)⟩,⟨⟨(R u15 Z302 15),(R Z4738 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1259,Z5495,Z1259,Z1259⟩,⟨Z2156,Z6896,Z2156,Z2156⟩,Z3073⟩,⟨⟨Z472,(R (R Z4948 u76 76) u86 86),Z472,Z472⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5714 u36 36) u100 100),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7349 u110 110),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3320⟩,⟨⟨Z682,(R (R (R Z5105 u36 36) u90 90) u100 100),Z682,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5858,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7546 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3817,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z970,(R (R Z5339 u86 86) u90 90),Z970,Z970⟩,⟨(R (R Z2052 u36 36) u38 38),Z6571,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z2897⟩,⟨⟨Z353,(R Z4815 u90 90),Z353,Z353⟩,⟨Z1300,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1300,Z1300⟩,⟨Z2189,(R Z6978 u110 110),Z2189,Z2189⟩,(R u128 Z3114 128)⟩,⟨⟨Z512,(R Z4980 u76 76),Z512,Z512⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5765 u36 36) u100 100),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2372 u38 38),(R (R Z7490 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3395⟩,⟨⟨Z714,Z5140,Z714,Z714⟩,⟨(R Z1786 u36 36),Z6031,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2660,(R (R (R Z7563 u24 24) u88 88) u110 110),Z2660,Z2660⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),Z5183,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1899 102),Z6135,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2706 49),(R Z7701 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1048,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1048,Z1048⟩,⟨Z2113,(R Z6691 u110 110),Z2113,Z2113⟩,Z2976⟩,⟨⟨Z401,Z4890,Z401,Z401⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z5613 u36 36) u100 100),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2255,Z7113,Z2255,Z2255⟩,(R Z3203 u64 64)⟩,⟨⟨Z585,(R (R (R Z5020 u36 36) u76 76) u100 100),Z585,Z585⟩,⟨Z1518,(R (R Z5785 u36 36) u100 100),Z1518,Z1518⟩,⟨(R u49 Z2514 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z787 79),(R Z5228 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1966 102),(R (R Z6363 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2777 u38 38),Z7832,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4513 u36 36) u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1153 u24 24),(R (R (R Z5421 u36 36) u90 90) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,(R (R Z6799 u24 24) u88 88),Z2144,Z2144⟩,(R Z3014 u90 90)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z5670 u36 36) u100 100),Z1408,Z1408⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z7308 u24 24) u88 88),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u79 Z646 79),(R (R Z5063 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1627 u24 24),Z5837,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2544 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z941,(R (R Z5275 u36 36) u100 100),Z941,Z941⟩,⟨Z2016,Z6495,Z2016,Z2016⟩,Z2829⟩,⟨⟨(R u15 Z315 15),(R Z4749 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1280,(R Z5518 u90 90),Z1280,Z1280⟩,⟨Z2170,(R (R Z6947 u24 24) u88 88),Z2170,Z2170⟩,Z3086⟩,⟨⟨Z482,(R Z4953 u76 76),Z482,Z482⟩,⟨Z1447,Z5727,Z1447,Z1447⟩,⟨Z2349,(R (R Z7401 u24 24) u88 88),Z2349,Z2349⟩,Z3327⟩,⟨⟨Z691,Z5115,Z691,Z691⟩,⟨Z1712,Z5867,Z1712,Z1712⟩,⟨(R u49 Z2596 49),(R (R Z7550 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3595⟩⟩,⟨⟨⟨Z173,Z3828,Z173,Z173⟩,⟨Z990,(R Z5351 u86 86),Z990,Z990⟩,⟨(R u102 Z2059 102),Z6607,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z2912⟩,⟨⟨Z364,(R Z4825 u90 90),Z364,Z364⟩,⟨(R Z1309 u18 18),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2214,(R (R Z7068 u24 24) u88 88),Z2214,Z2214⟩,(R Z3121 u123 123)⟩,⟨⟨(R u15 Z519 15),(R Z4988 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1502,(R (R Z5769 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7496 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3413⟩,⟨⟨(R Z721 u110 110),Z5146,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1791,Z6051,Z1791,Z1791⟩,⟨(R Z2671 u36 36),Z7567,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z728 15),(R (R Z5153 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1814 u100 100),Z6071,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2688,Z7638,Z2688,Z2688⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3842,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1005,(R Z5361 u86 86),Z1005,Z1005⟩,⟨(R u102 Z2072 102),Z6631,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u49 Z2926 49)⟩,⟨⟨(R Z377 u24 24),Z4857,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1343,(R Z5567 u90 90),Z1343,Z1343⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z7087 u24 24) u88 88),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z556 79),(R Z5008 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1507,(R (R Z5774 u36 36) u100 100),Z1507,Z1507⟩,⟨(R Z2475 u64 64),(R (R Z7501 u24 24) u88 88),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z5191,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R Z6155 u110 110),Z1911,Z1911⟩,⟨(R u113 Z2732 113),Z7725,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5398 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2133,Z6721,Z2133,Z2133⟩,Z2986⟩,⟨⟨Z406,(R Z4909 u76 76),Z406,Z406⟩,⟨Z1397,Z5650,Z1397,Z1397⟩,⟨Z2265,Z7127,Z2265,Z2265⟩,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z591,(R Z5040 u76 76),Z591,Z591⟩,⟨Z1536,Z5821,Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5251,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z6389 u24 24) u88 88),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u102 Z2791 102),Z7852,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4575 u36 36) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z5465 u36 36) u100 100),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2149,(R (R Z6804 u24 24) u88 88),Z2149,Z2149⟩,(R u63 Z3023 63)⟩,⟨⟨(R u65 Z450 65),(R Z4936 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,Z5704,Z1413,Z1413⟩,⟨Z2304,(R (R Z7314 u24 24) u88 88),Z2304,Z2304⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u79 Z658 79),(R Z5080 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1644,Z5849,Z1644,Z1644⟩,⟨(R u113 Z2569 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3566⟩⟩,⟨⟨⟨Z147,Z3795,Z147,Z147⟩,⟨Z951,Z5310,Z951,Z951⟩,⟨(R (R Z2029 u111 111) u119 119),Z6539,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z2871⟩,⟨⟨(R u79 Z334 79),(R (R Z4774 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1287 u81 81),(R Z5531 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2178,(R (R Z6953 u24 24) u88 88),Z2178,Z2178⟩,(R Z3096 u64 64)⟩,⟨⟨Z503,(R (R Z4968 u76 76) u90 90),Z503,Z503⟩,⟨Z1478,Z5748,Z1478,Z1478⟩,⟨Z2358,(R (R Z7408 u24 24) u88 88),Z2358,Z2358⟩,Z3357⟩,⟨⟨Z697,(R (R Z5128 u36 36) u100 100),Z697,Z697⟩,⟨(R Z1737 u38 38),(R (R Z5975 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2624 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z734 15),Z5168,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1885,(R Z6087 u110 110),Z1885,Z1885⟩,⟨(R Z2696 u100 100),Z7642,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z199 1),Z3854,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u82 Z1012 82),(R Z5369 u86 86),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2102,Z6655,Z2102,Z2102⟩,(R u113 Z2946 113)⟩,⟨⟨Z383,(R (R Z4863 u36 36) u100 100),Z383,Z383⟩,⟨Z1369,(R Z5581 u90 90),Z1369,Z1369⟩,⟨Z2243,(R (R (R Z7091 u24 24) u88 88) u110 110),Z2243,Z2243⟩,Z3194⟩,⟨⟨Z569,(R (R (R Z5013 u36 36) u76 76) u100 100),Z569,Z569⟩,⟨Z1511,(R (R Z5778 u36 36) u100 100),Z1511,Z1511⟩,⟨(R u128 Z2497 128),(R (R Z7505 u24 24) u88 88),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5198 u36 36) u86 86) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1953 102),(R Z6279 u110 110),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2755,Z7758,Z2755,Z2755⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1084,(R Z5404 u86 86),Z1084,Z1084⟩,⟨Z2137,(R (R Z6765 u24 24) u88 88),Z2137,Z2137⟩,Z2991⟩,⟨⟨(R u1 Z415 1),(R Z4918 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,Z5659,Z1401,Z1401⟩,⟨Z2271,Z7158,Z2271,Z2271⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z622 15),(R Z5047 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5825,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),Z5266,(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z1981,(R (R Z6397 u24 24) u88 88),Z1981,Z1981⟩,(R u63 Z2808 63)⟩,⟨⟨(R u102 Z291 102),(R (R Z4587 u36 36) u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1236,(R (R Z5471 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2153,Z6877,Z2153,Z2153⟩,(R u63 Z3036 63)⟩,⟨⟨Z462,(R (R Z4941 u76 76) u86 86),Z462,Z462⟩,⟨Z1427,(R (R Z5711 u36 36) u100 100),Z1427,Z1427⟩,⟨Z2319,(R (R Z7318 u24 24) u88 88),Z2319,Z2319⟩,Z3317⟩,⟨⟨Z676,(R Z5087 u86 86),Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5855,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3577⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨(R Z966 u81 81),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2040,(R Z6555 u110 110),Z2040,Z2040⟩,(R (R Z2884 u24 24) u64 64)⟩,⟨⟨(R u79 Z343 79),(R Z4795 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1294,(R Z5539 u90 90),Z1294,Z1294⟩,⟨Z2186,(R (R Z6957 u24 24) u88 88),Z2186,Z2186⟩,(R u128 Z3110 128)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4976 u76 76) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1494 u95 95),(R (R Z5762 u36 36) u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2367,Z7436,Z2367,Z2367⟩,Z3378⟩,⟨⟨Z708,Z5136,Z708,Z708⟩,⟨(R Z1762 u100 100),Z6011,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2652,(R (R Z7560 u24 24) u88 88),Z2652,Z2652⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z5176,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),(R (R Z6115 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,Z7687,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z211 1),Z3863,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1025,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1025,Z1025⟩,⟨Z2108,(R Z6675 u110 110),Z2108,Z2108⟩,Z2965⟩,⟨⟨Z394,(R (R Z4867 u36 36) u100 100),Z394,Z394⟩,⟨(R Z1388 u95 95),Z5606,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2249,Z7095,Z2249,Z2249⟩,(R Z3199 u64 64)⟩,⟨⟨Z579,(R (R (R Z5017 u36 36) u76 76) u100 100),Z579,Z579⟩,⟨Z1515,(R (R Z5782 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u49 Z2509 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z767 15),Z5215,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1960 102),Z6319,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2771,Z7766,Z2771,Z2771⟩⟩,⟨⟨Z261,(R (R (R Z4273 u36 36) u86 86) u100 100),Z261,Z261⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5414 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2141,(R (R Z6795 u24 24) u88 88),Z2141,Z2141⟩,Z3005⟩,⟨⟨Z429,(R (R Z4923 u76 76) u90 90),Z429,Z429⟩,⟨Z1405,(R (R Z5665 u36 36) u100 100),Z1405,Z1405⟩,⟨(R (R Z2290 u76 76) u100 100),Z7166,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨(R u15 Z634 15),(R Z5054 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5829,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R (R Z7526 u24 24) u88 88),Z2541,Z2541⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z5272 u36 36) u100 100),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2004,(R Z6479 u110 110),Z2004,Z2004⟩,(R u63 Z2820 63)⟩,⟨⟨(R u15 Z305 15),(R Z4740 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1260,(R Z5510 u90 90),Z1260,Z1260⟩,⟨Z2164,(R (R Z6918 u24 24) u88 88),Z2164,Z2164⟩,Z3075⟩,⟨⟨Z475,(R (R Z4950 u76 76) u86 86),Z475,Z475⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5715 u36 36) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z7398 u24 24) u88 88),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3321⟩,⟨⟨Z688,(R Z5108 u90 90),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5859,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7547 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3591⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3820,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z978,(R (R (R Z5342 u36 36) u86 86) u100 100),Z978,Z978⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6587 u110 110),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u128 Z2899 128)⟩,⟨⟨Z354,(R (R (R Z4816 u36 36) u90 90) u100 100),Z354,Z354⟩,⟨Z1301,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1301,Z1301⟩,⟨Z2191,Z6987,Z2191,Z2191⟩,(R u128 Z3115 128)⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5766 u36 36) u100 100),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2373 u38 38),(R (R Z7491 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3397⟩,⟨⟨Z718,Z5141,Z718,Z718⟩,⟨(R Z1787 u36 36),Z6039,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2665,(R (R Z7564 u24 24) u88 88),Z2665,Z2665⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3697,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z748 79),Z5184,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1900 102),Z6139,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2707 49),Z7713,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1049,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1049,Z1049⟩,⟨Z2115,(R Z6695 u110 110),Z2115,Z2115⟩,Z2977⟩,⟨⟨(R Z402 u88 88),(R Z4904 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z5614 u36 36) u100 100),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2258,(R Z7114 u110 110),Z2258,Z2258⟩,(R u128 Z3214 128)⟩,⟨⟨Z586,(R Z5030 u76 76),Z586,Z586⟩,⟨Z1519,(R (R Z5786 u36 36) u100 100),Z1519,Z1519⟩,⟨(R u49 Z2515 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3743,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z788 79),Z5236,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1969 102),(R (R Z6367 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2778 u38 38),(R Z7833 u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4515 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1154 u24 24),(R Z5424 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R (R Z6800 u24 24) u88 88),Z2145,Z2145⟩,(R Z3015 u90 90)⟩,⟨⟨(R u65 Z441 65),(R Z4931 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R (R Z5671 u36 36) u100 100),Z1409,Z1409⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z7309 u24 24) u88 88),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u79 Z647 79),Z5071,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5843,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2546 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z943,(R (R Z5276 u36 36) u100 100),Z943,Z943⟩,⟨(R (R Z2024 u111 111) u119 119),Z6503,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,Z2859⟩,⟨⟨(R u15 Z318 15),Z4751,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5519 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2171,(R (R Z6948 u24 24) u88 88),Z2171,Z2171⟩,Z3087⟩,⟨⟨Z483,(R (R (R Z4956 u36 36) u76 76) u100 100),Z483,Z483⟩,⟨Z1452,Z5728,Z1452,Z1452⟩,⟨Z2351,(R (R Z7402 u24 24) u88 88),Z2351,Z2351⟩,Z3328⟩,⟨⟨Z692,(R (R Z5117 u36 36) u100 100),Z692,Z692⟩,⟨(R (R Z1733 u36 36) u38 38),Z5870,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R (R Z7551 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩⟩,⟨⟨⟨Z179,Z3829,Z179,Z179⟩,⟨(R u82 Z998 82),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z2060 102),Z6611,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u49 Z2914 49)⟩,⟨⟨Z366,(R (R Z4828 u36 36) u100 100),Z366,Z366⟩,⟨(R Z1310 u18 18),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2217,(R (R Z7082 u24 24) u88 88),Z2217,Z2217⟩,(R u63 Z3125 63)⟩,⟨⟨(R u15 Z531 15),(R Z4989 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R (R Z5770 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7497 u24 24) u88 88) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3417⟩,⟨⟨(R Z722 u110 110),Z5147,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1808,Z6055,Z1808,Z1808⟩,⟨(R Z2672 u36 36),Z7577,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30427 ok30427)
