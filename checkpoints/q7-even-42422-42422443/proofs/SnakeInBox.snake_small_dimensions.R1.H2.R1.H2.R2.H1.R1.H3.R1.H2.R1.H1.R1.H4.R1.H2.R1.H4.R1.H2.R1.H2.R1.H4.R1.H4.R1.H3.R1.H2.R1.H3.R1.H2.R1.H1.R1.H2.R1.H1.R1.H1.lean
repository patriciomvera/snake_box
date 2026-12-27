import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s13274 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1062957271447273508) (lf 90117) (lf 90117)) (lf 105564794618000) (lf 7584211023) (lf 9298023803242437673012)) (node (lf 3020038157) (lf 138001260109979) (lf 68727329366109) (lf 891794096455729172)) (node (lf 450583) (lf 5033730061) (lf 3326259) (lf 1044942872669577284)) (node (lf 10805813393) (lf 1925349) (lf 113260167282716) (lf 7453367386077380771848))) (node (node (node (lf 4630683653) (lf 8707755023276515573828) (lf 4630683653) (lf 4630683653)) (lf 1089973376620331187) (lf 16175194345) (lf 74773166325768)) (node (lf 3154239499) (lf 68723570810925) (lf 909407) (lf 115461539381284)) (node (lf 10537361555) (lf 1974479) (lf 3162443) (lf 1062960575552520266)) (node (lf 126455515504774) (lf 15906709733) (lf 105564793733166) (lf 828739301008506892))) (node (node (lf 11208351879) (lf 101716973740181) (lf 16846315699) (lf 1062924286098661384)) (node (lf 9731940489) (lf 11806492703664705568800) (lf 3293453) (lf 1062954526560845862)) (node (lf 88521223348365) (lf 104576584825608357357895706) (lf 3211625) (lf 7231754255613330292744)) (node (lf 1417261) (lf 16175145191) (lf 1572928) (lf 801722100888141844))) (node (node (lf 5033271307) (lf 855785096552530086) (lf 16376463544) (lf 909804096918732812)) (node (lf 12013723795) (lf 7047012361) (lf 3195173) (lf 108858027065404)) (node (lf 1319063) (lf 8389369885) (lf 3187075) (lf 891787497707962376)) (node (lf 61026049810471) (lf 16846250155) (lf 7084369473998944649260) (lf 8707745989688981749780)))) (node (node (node (node (lf 1106053) (lf 1062942977796046890) (lf 1106053) (lf 1106053)) (lf 131954281644176) (lf 16175194343) (lf 105565599039546)) (node (lf 95117487743115) (lf 1126004372998078618) (lf 114852675792889672658419772) (lf 1044940126843371540)) (node (lf 1237127) (lf 7315628101) (lf 3277117) (lf 1098986069003329604)) (node (lf 1319057) (lf 1990891) (lf 6715425576528734748700) (lf 8707754990291166740488))) (node (node (node (lf 13221568645) (lf 8560280153176907939914) (lf 13221568645) (lf 13221568645)) (lf 1482805) (lf 1974509) (lf 105012487749640)) (node (lf 11745222791) (lf 95509714830349899919687724) (lf 1958079) (lf 134153237332004)) (node (lf 8043618171440365453450) (lf 1728595) (lf 3408207) (lf 1044950575089516626)) (node (lf 58827831894059) (lf 15906676933) (lf 105565196386356) (lf 8707628891700623392780))) (node (node (lf 13356032135) (lf 101167217918100) (lf 1675407238955417652) (lf 76972189581324)) (node (lf 1187977) (lf 1613956) (lf 3457297) (lf 882798991828877354)) (node (lf 990879889489084564) (lf 138003542139083) (lf 3375473) (lf 8559919828922833928200)) (node (lf 33538124898317) (lf 7315742795) (lf 1966192) (lf 801722101559345172))) (node (node (lf 9597722763) (lf 1515577) (lf 8389615707) (lf 1044912086343999500)) (node (lf 14161436819) (lf 860169) (lf 3326245) (lf 127556167467068)) (node (lf 1269903) (lf 16980353181) (lf 3383707) (lf 7231952413996934955016)) (node (lf 16040452267) (lf 68727060930605) (lf 8855419034664868462636) (lf 8707908119275567382548)))) (node (node (node (node (lf 1204359) (lf 7453367412465659838520) (lf 1204359) (lf 1204359)) (lf 63225878470707) (lf 16040943791) (lf 138552290541646)) (node (lf 95118293049477) (lf 68723839311931) (lf 139105067180253) (lf 105015306240036)) (node (lf 466965) (lf 12322848423038629232654) (lf 3440961) (lf 1044943978019749958)) (node (lf 1315106070263537668) (lf 7047258181) (lf 98967589650476) (lf 9003056017858387312648))) (node (node (lf 882786900221427845) (lf 64325524299827) (lf 7852679219) (lf 891817738707189768)) (node (lf 10035172900632860393480) (lf 516151) (lf 8657969217) (lf 105014501015590)) (node (lf 33537319477261) (lf 1522279352254488594) (lf 3342675) (lf 1098999268176199772)) (node (lf 10994736881380184383498) (lf 16040927463) (lf 138550545711156) (lf 8707691942095406694412))) (node (node (lf 79174032212100) (lf 31339772796967) (lf 16980549875) (lf 860285394758287372)) (node (lf 3422773267) (lf 1630279) (lf 3293461) (lf 882803389875388466)) (node (lf 270351) (lf 138003407855771) (lf 3539313) (lf 6789068426640514777096)) (node (lf 59927477723173) (lf 7181262891) (lf 6715398563727063498796) (lf 882786895388966932))) (node (node (lf 11476787339) (lf 1405158271937331252) (lf 16980599003) (lf 1098955282677751820)) (node (lf 99516339626131) (lf 12175328519692063694858) (lf 3309867) (lf 891820484734795844)) (node (lf 1564815) (lf 1810593) (lf 94567664025616) (lf 8707691939896383438856)) (node (lf 12953444525) (lf 139104396091565) (lf 102266258800686) (lf 97860561813540)))) (node (node (node (node (lf 2483101701) (lf 1044942872669356092) (lf 2483101701) (lf 2483101701)) (lf 11289920815357093109778) (lf 8855513644349823500462) (lf 860264503768612872)) (node (lf 774704907278172292) (lf 68723839311925) (lf 139105000063196) (lf 107758515421220)) (node (lf 3959660571) (lf 16040714443) (lf 3547567) (lf 945866978798223434)) (node (lf 56628540203047) (lf 7315693605) (lf 1409068) (lf 7453151215494289850380))) (node (node (lf 9597689991) (lf 33538661720085) (lf 16846332147) (lf 990866691188293640)) (node (lf 1224996691971768328) (lf 1564855) (lf 3285391) (lf 945860936248999974)) (node (lf 51131384569869) (lf 1720518) (lf 3318163) (lf 1099008059235991647)) (node (lf 1053944579064430763) (lf 16040911015) (lf 105565599039546) (lf 8560181039900245147660))) (node (node (lf 9664798852) (lf 65424633258023) (lf 16443547829) (lf 882810539720867852)) (node (lf 10134659219) (lf 7047012421) (lf 3473695) (lf 909828286174543928)) (node (lf 778263) (lf 1126020867820175514) (lf 3309941) (lf 8707529810309797806088)) (node (lf 15906218155) (lf 15906726059) (lf 6862999537914772619308) (lf 1062930883168141332))) (node (node (lf 13624500363) (lf 12953526453) (lf 2072701) (lf 860285395295158292)) (node (lf 98966516703378) (lf 128656686538890) (lf 3522863) (lf 945863680263340100)) (node (lf 4362346525) (lf 942183) (lf 98966515908636) (lf 1044909887320457224)) (node (lf 16174817455) (lf 1080994218402152620) (lf 100067638165556) (lf 129749620326436))))) (node (node (node (node (node (lf 155653) (lf 1044943972181000228) (lf 155653) (lf 155653)) (lf 131954281660588) (lf 7584210991) (lf 138550545711156)) (node (lf 3020136461) (lf 138001260044443) (lf 68727329366077) (lf 909832138022010900)) (node (lf 12282159251) (lf 7315628107) (lf 3424567) (lf 1062957277017636932)) (node (lf 12953329821) (lf 1990885) (lf 1277980) (lf 8560172030501967134728))) (node (node (node (lf 4630814725) (lf 8560199085085080240196) (lf 4630814725) (lf 4630814725)) (lf 1089971177462849682) (lf 1974511) (lf 860278797419986952)) (node (lf 5301985295) (lf 68723570810909) (lf 115457138689183988937637950) (lf 120952655151140)) (node (lf 12550643867) (lf 1695889) (lf 3195211) (lf 1062960569982378058)) (node (lf 126456052375686) (lf 16443580645) (lf 1425454) (lf 76969840771084))) (node (node (lf 13355835527) (lf 134702591025331) (lf 16309182643) (lf 1098953083654496264)) (node (lf 10805715085) (lf 12953526433) (lf 3375377) (lf 1098983323579875366)) (node (lf 121506840682637) (lf 121510733439179) (lf 3178861) (lf 7305541231908302716936)) (node (lf 33538124898341) (lf 16175145189) (lf 138551351017536) (lf 81367887282196))) (node (node (lf 2885902347) (lf 855785096552530070) (lf 1999032) (lf 945860934504169484)) (node (lf 14161207443) (lf 860229) (lf 3227941) (lf 111063492804668)) (node (lf 1319055) (lf 1567320846287716380) (lf 3391869) (lf 1044909887320260616)) (node (lf 11142328850567594852366) (lf 15772246187) (lf 7084387488397454164012) (lf 9002893894868871446548)))) (node (node (node (node (lf 1138821) (lf 1098976173398392882) (lf 1138821) (lf 1138821)) (lf 1466419) (lf 16175194319) (lf 138550948364346)) (node (lf 95118293049483) (lf 1126004372998013082) (lf 114852675792889672121417788) (lf 1062954525352886292)) (node (lf 1499287) (lf 6241689613) (lf 3350935) (lf 909835982755938374)) (node (lf 1581217) (lf 133056612319460) (lf 98966515908636) (lf 8560199052099731406856))) (node (node (node (lf 10000375941) (lf 8707908148962381332554) (lf 10000375941) (lf 10000375941)) (lf 31339638579237) (lf 1974505) (lf 74773166522376)) (node (lf 13892968591) (lf 95509714816837451367415836) (lf 16779165886) (lf 860280998456541222)) (node (lf 1286173) (lf 185825116242003) (lf 3539279) (lf 1044950569250971730)) (node (lf 10994520702001000833034) (lf 16443547845) (lf 113261777895476) (lf 828739301277106188))) (node (node (lf 73735) (lf 134152768102578) (lf 1675403390463279156) (lf 860278797688422412)) (node (lf 1204243) (lf 15302434948) (lf 3490065) (lf 1044928579018416170)) (node (lf 990879889489084556) (lf 121510733373595) (lf 3457393) (lf 8707493781512778776584)) (node (lf 59927477723179) (lf 7315742763) (lf 2064508) (lf 8560090972305744085012))) (node (node (lf 10403029131) (lf 3825655861) (lf 8255135803) (lf 1062954524816015372)) (node (lf 1220629) (lf 1663051) (lf 3162407) (lf 127550328922172)) (node (lf 1564827) (lf 138553297944732) (lf 3441023) (lf 7305739390291907379208)) (node (lf 11745419407) (lf 7584194605) (lf 9298140892434703007788) (lf 9003056024455457079316)))) (node (node (node (node (lf 1204363) (lf 8707746009480191049784) (lf 1204363) (lf 1204363)) (lf 11289668611578937106450) (lf 16040911055) (lf 105014501302310)) (node (lf 702640716170477700) (lf 33539064504349) (lf 139104664527069) (lf 105015708942372)) (node (lf 466953) (lf 12322920488879339945998) (lf 3473729) (lf 1044943972181205062)) (node (lf 10773348927599370608644) (lf 7047258149) (lf 100067101294636) (lf 9003074032256896827400))) (node (node (lf 2617319431) (lf 29140480991253) (lf 7986896947) (lf 891787499385962504)) (node (lf 1224988445433233416) (lf 516143) (lf 3162371) (lf 882810541465698342)) (node (lf 33537050976269) (lf 14698569875) (lf 3391835) (lf 1062977062656868447)) (node (lf 102816082665643) (lf 15638257863) (lf 102266795671606) (lf 1062926485121630220))) (node (node (lf 79174032212100) (lf 31339772698647) (lf 16443662517) (lf 860288693293219852)) (node (lf 5570256915) (lf 1468229558850871302) (lf 3424537) (lf 1044940128856637490)) (node (lf 778273) (lf 138003407790235) (lf 3178869) (lf 666607515668217864)) (node (lf 59926403915789) (lf 16040960235) (lf 6862972516317008347180) (lf 891794094777925652))) (node (node (lf 13624270987) (lf 106115288719541) (lf 16980598971) (lf 105013292859412)) (node (lf 99516339626117) (lf 120410416439435) (lf 3326251) (lf 909834889686761540)) (node (lf 855771900466610318) (lf 1802400) (lf 1179664) (lf 882780298319200264)) (node (lf 11745468561) (lf 139104127590573) (lf 105564793733166) (lf 1098976173398310948)))) (node (node (node (node (lf 1409392645) (lf 1044943972181000252) (lf 1409392645) (lf 1409392645)) (lf 102816619602099) (lf 1974385) (lf 630578720997998600)) (node (lf 774704907479523460) (lf 35738221912093) (lf 139104597410012) (lf 108864469516324)) (node (lf 6107144219) (lf 13893197967) (lf 3162439) (lf 990902975072010314)) (node (lf 1324087980348203014) (lf 7852564549) (lf 131952938975276) (lf 8559955859918876213260))) (node (node (lf 10134560903) (lf 64325524299813) (lf 16443662547) (lf 1044940126038065160)) (node (lf 9731956877) (lf 1564847) (lf 3293443) (lf 990896932522786854)) (node (lf 85837127663781805736280076) (lf 1720470) (lf 3514795) (lf 5460866824533992112136)) (node (lf 1053937981860438154) (lf 15503777959) (lf 1523770) (lf 8560199054298754662412))) (node (node (lf 1138699) (lf 93696104730989123407757334) (lf 1135041812513980596) (lf 882782499154460684)) (node (lf 10403094675) (lf 4765294601) (lf 3490079) (lf 1044940129259290680)) (node (lf 778255) (lf 1126020317460381850) (lf 3342709) (lf 9002677715489687502856)) (node (lf 15906218125) (lf 16040943819) (lf 7600869300864496861228) (lf 1098959680723976212))) (node (node (lf 1155085) (lf 105565532897460) (lf 68727732019261) (lf 105013293056020)) (node (lf 98966046916740) (lf 128657491845258) (lf 3162419) (lf 990899682979577924)) (node (lf 270353) (lf 942187) (lf 100066027552796) (lf 1062924286098374664)) (node (lf 12953428113) (lf 1135039063399415980) (lf 102266661453876) (lf 134148203708452))))) (node (node (node (node (node (lf 155659) (lf 1062977062656868388) (lf 155659) (lf 155659)) (lf 1080969475363537040) (lf 7449731119) (lf 102266795671606)) (node (lf 80999653353768227677749252) (lf 855786745484361882) (lf 68727329235005) (lf 909808494965243924)) (node (lf 1237139) (lf 6241738765) (lf 3277113) (lf 1062957271447494724)) (node (lf 1319069) (lf 1925351) (lf 138548935098396) (lf 8707745983091911983112))) (node (node (node (lf 9463472261) (lf 8560280149878373056580) (lf 9463472261) (lf 9463472261)) (lf 1089973376486105234) (lf 16175177961) (lf 860288693024784392)) (node (lf 11745222795) (lf 68723570745373) (lf 2056431) (lf 127556167467044)) (node (lf 14698127515) (lf 1974417) (lf 3342667) (lf 1098989372571549770)) (node (lf 1035927981531652230) (lf 15638241477) (lf 100067638165556) (lf 1062926485121433612))) (node (node (lf 11208417415) (lf 134702322573461) (lf 2007157) (lf 860268902083624972)) (node (lf 10805715085) (lf 106115624272032) (lf 3408145) (lf 105014769451050)) (node (lf 121506572181645) (lf 138003542139091) (lf 3244397) (lf 7453115184498247565320)) (node (lf 24741897609229) (lf 131957033582820) (lf 1687630) (lf 1044916484390027284))) (node (node (lf 5033517067) (lf 855785096552431766) (lf 1900728) (lf 990868890211549196)) (node (lf 12013756563) (lf 565257) (lf 3260709) (lf 111057050353724)) (node (lf 1564833) (lf 16980353243) (lf 3416479) (lf 1062924286098178056)) (node (lf 11142328850567594819598) (lf 1941613) (lf 8043708252224643252268) (lf 8560199058696801173524)))) (node (node (node (node (lf 1204357) (lf 1062950674377441336) (lf 1204357) (lf 1204357)) (lf 32439284441139) (lf 16175194287) (lf 138551351017536)) (node (lf 95117487743109) (lf 35738222026805) (lf 139105067245805) (lf 105014500835364)) (node (lf 3825377289) (lf 7315431437) (lf 3375425) (lf 945864779774967878)) (node (lf 1315079681447600132) (lf 1876069) (lf 100066027552796) (lf 8707773004689676255240))) (node (node (lf 13221601413) (lf 33538661834789) (lf 1990771) (lf 882810539452432392)) (node (lf 7600842263877932630150) (lf 1564735) (lf 8658067569) (lf 860285396503117862)) (node (lf 33537051025429) (lf 185825116184594) (lf 3162451) (lf 1044956066809110620)) (node (lf 10994736881380318609451) (lf 7047274535) (lf 1474612) (lf 7231952416195958210572))) (node (node (lf 139273) (lf 134152566751380) (lf 13724936101522781798452) (lf 860280996711710732)) (node (lf 3422724115) (lf 15302434948) (lf 3522833) (lf 105015306321970)) (node (lf 990878240020267148) (lf 138003542139035) (lf 3482023) (lf 9002641686692668473352)) (node (lf 59926403964941) (lf 7449960491) (lf 138554572243056) (lf 9002812830075578630164))) (node (node (lf 11476770955) (lf 4362543159) (lf 16980599027) (lf 1062926485121916940)) (node (lf 3557007381) (lf 6107553867) (lf 3162411) (lf 129755190755388)) (node (lf 1237135) (lf 778331) (lf 3506559) (lf 7453313342881852227592)) (node (lf 16040452263) (lf 8389500973) (lf 7084360467899201519662) (lf 93462515236900)))) (node (node (node (node (lf 80273610948740) (lf 8707773031077955321912) (lf 80273610948740) (lf 80273610948740)) (lf 11289920815357227335731) (lf 16040911023) (lf 105014769737770)) (node (lf 774698310208405636) (lf 68723570860061) (lf 139105000128748) (lf 12818284580)) (node (lf 10330428900450144256008) (lf 12322920488879339913230) (lf 3506497) (lf 1062958370959122502)) (node (lf 1368103) (lf 7852630117) (lf 102266124582956) (lf 666609714691473420))) (node (node (lf 4764803079) (lf 64324987412517) (lf 8255332403) (lf 909801897895477256)) (node (lf 1224996691971784716) (lf 1581247) (lf 3187075) (lf 882796792805621798)) (node (lf 51129237020685) (lf 133055538421906) (lf 3178845) (lf 1099005865245966440)) (node (lf 96218878664843) (lf 15638257831) (lf 105565330604086) (lf 7305793435686459179020))) (node (node (lf 9195012228) (lf 65424767508519) (lf 16980549861) (lf 105012756185100)) (node (lf 5570453523) (lf 126457663250566) (lf 3277083) (lf 882810542673657912)) (node (lf 221199) (lf 990912328639266970) (lf 3228021) (lf 7231790284410349322248)) (node (lf 59927477723149) (lf 16846266603) (lf 7084333445201925619756) (lf 909808493555843092))) (node (node (lf 11476885643) (lf 12416639157) (lf 16846119099) (lf 860278798225293332)) (node (lf 810733704834072708) (lf 128657491869899) (lf 3359023) (lf 909834883244310596)) (node (lf 270365) (lf 876645) (lf 8043555114444149587984) (lf 891787497708158984)) (node (lf 16174669997) (lf 1135039063399416036) (lf 6863008549512073887796) (lf 101159096746020)))) (node (node (node (node (lf 2483134469) (lf 1099008059235991612) (lf 2483134469) (lf 2483134469)) (lf 102816485367955) (lf 1657395039200723052) (lf 666607518017028104)) (node (lf 3154255887) (lf 68723839311917) (lf 1007727) (lf 111063492804644)) (node (lf 6107389979) (lf 16040714439) (lf 3211591) (lf 1044946177043005514)) (node (lf 100067236438150) (lf 7852564517) (lf 138550008840236) (lf 8707529812508821061644))) (node (node (lf 11208302727) (lf 64325524299797) (lf 16443662515) (lf 1044909887320743944)) (node (lf 1187983) (lf 70922862567481) (lf 3457291) (lf 990883183862710310)) (node (lf 86322065875085) (lf 1622166) (lf 3162467) (lf 630578717038575624)) (node (lf 1053944578930204810) (lf 1071984270166769830) (lf 119859250413626) (lf 8560280119092047478796))) (node (node (lf 1812045835) (lf 101717107957927) (lf 16443580601) (lf 891789698409218060)) (node (lf 12013707411) (lf 860231) (lf 3522847) (lf 107764957872188)) (node (lf 86441664369572614215221262) (lf 1810525) (lf 3252619) (lf 74770817515528)) (node (lf 129753983303820) (lf 16040943787) (lf 8043591158634331406380) (lf 7453367392674450538516))) (node (node (lf 1946263563) (lf 33539064487979) (lf 70926889558077) (lf 882810540257738772)) (node (lf 810733704834072708) (lf 6241738821) (lf 3227955) (lf 990899676537126980)) (node (lf 532513) (lf 1594336947366314084) (lf 102265050841116) (lf 1098953083654209544)) (node (lf 16174817453) (lf 1135037413930598572) (lf 9297996781644673400884) (lf 891820483057057828))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1099008059235991588) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 131954281660560) (lf 16175194347) (lf 105565330604086)) (node (lf 86321394720907) (lf 1126004372998078634) (lf 68726792364093) (lf 990873288258060308)) (node (lf 12282159239) (lf 7315480589) (lf 3178813) (lf 1098986074036666436)) (node (lf 12953329809) (lf 1990887) (lf 6862963500321660567580) (lf 8560181037701221892104))) (node (node (node (lf 10000343173) (lf 8707908145663846449220) (lf 10000343173) (lf 10000343173)) (lf 1089973376620322962) (lf 16175177961) (lf 828737104602660872)) (node (lf 13892706443) (lf 95507501207548606221221916) (lf 2056383) (lf 129755190755364)) (node (lf 14698373275) (lf 16107815056) (lf 3359055) (lf 1098989367538212938)) (node (lf 1400875) (lf 16443613413) (lf 102266661453876) (lf 765688906493804556))) (node (node (lf 13355901063) (lf 134702591025301) (lf 13724936101522781798452) (lf 105012755988492)) (node (lf 1187981) (lf 1867973) (lf 3440913) (lf 882810541734133802)) (node (lf 720662262378037388) (lf 121510733439131) (lf 3285391) (lf 8117197971152999383048)) (node (lf 59926403964965) (lf 1925227) (lf 1785946) (lf 1098959680723779604))) (node (node (lf 80396297311661228071944203) (lf 855784546461073558) (lf 16376463544) (lf 1044940126306500620)) (node (lf 14161240211) (lf 7046995977) (lf 3309861) (lf 120952655151164)) (node (lf 1269911) (lf 14832853149) (lf 3359103) (lf 1098953083654012936)) (node (lf 11745452199) (lf 8389533805) (lf 138550008840236) (lf 8707773011286746021908)))) (node (node (node (node (lf 1138823) (lf 7305793459875714990136) (lf 1138823) (lf 1138823)) (lf 32439284424723) (lf 16040943823) (lf 119860592590926)) (node (lf 95118293082253) (lf 35738222026781) (lf 139105067245789) (lf 105014769303588)) (node (lf 172041) (lf 7315628045) (lf 3408193) (lf 990900776048754758)) (node (lf 1315106070263595045) (lf 7315726437) (lf 95669054717996) (lf 8707908112678497615880))) (node (node (lf 13221666949) (lf 33538661834773) (lf 7852679251) (lf 882780300131205128)) (node (lf 1187857) (lf 532543) (lf 8658067521) (lf 860288695038050342)) (node (lf 33537319477269) (lf 1522279352254488594) (lf 3293523) (lf 1062970465587028060)) (node (lf 10994736874783114616842) (lf 6912794663) (lf 119858847760436) (lf 7453313345080875483148))) (node (node (lf 79174032212100) (lf 134152768102548) (lf 1675407238955302964) (lf 765688908842614796)) (node (lf 5570207763) (lf 15302434948) (lf 3424531) (lf 882810542271004722)) (node (lf 990879889489035404) (lf 138003407855819) (lf 3506545) (lf 666607514057605128)) (node (lf 33538124849165) (lf 8255266859) (lf 6641611587432091074604) (lf 7231952420594004721684))) (node (node (lf 13624254603) (lf 4362543157) (lf 16980599019) (lf 1098983321835044876)) (node (lf 10182836931262867980292) (lf 7181262859) (lf 3244331) (lf 891820491177246788)) (node (lf 1564823) (lf 778319) (lf 85771570872336) (lf 8117396129536604045320)) (node (lf 8781505959233624260750) (lf 110016824881924623630630956) (lf 98967723868206) (lf 1062942977795899428)))) (node (node (node (node (lf 1089541) (lf 891820483057057852) (lf 1089541) (lf 1089541)) (lf 11289920813158069854226) (lf 16040714415) (lf 107764958093380)) (node (lf 774704907479523466) (lf 35738221977629) (lf 139105000128732) (lf 107764957872164)) (node (lf 1269787) (lf 13893198023) (lf 3522881) (lf 1098987168514957382)) (node (lf 30239724199943) (lf 7315693637) (lf 105564659515436) (lf 7231790286609372577804))) (node (node (lf 4765048839) (lf 64324987412501) (lf 7718199347) (lf 945830694914506760)) (node (lf 1224996691971784712) (lf 1564859) (lf 3219847) (lf 909832139229970470)) (node (lf 51131384569877) (lf 14161600663) (lf 3342685) (lf 1099005860212703327)) (node (lf 837765199746654346) (lf 16040911047) (lf 138550679928886) (lf 8560172032700990390284))) (node (node (lf 9664798854) (lf 30239992635415) (lf 16980549813) (lf 76972189777932)) (node (lf 82814444134824463330082835) (lf 581701) (lf 3490077) (lf 882806688410271800)) (node (lf 778267) (lf 1126020867820241050) (lf 3277173) (lf 8117233999950018412552)) (node (lf 11611234445) (lf 15906726091) (lf 6715425585324827770924) (lf 1044916484390223892))) (node (node (lf 13624369291) (lf 12953526455) (lf 9298289549712696230074) (lf 860280997248581652)) (node (lf 85771907383428) (lf 119860593516682) (lf 3506479) (lf 945863686705791044)) (node (lf 2214830097) (lf 942181) (lf 94568469331996) (lf 990866690986704904)) (node (lf 12953444497) (lf 9298240007368016167084) (lf 7084369478396991160372) (lf 1062950674377408548)))) (node (node (node (node (lf 2483200005) (lf 8560181070686570725444) (lf 2483200005) (lf 2483200005)) (lf 837769598330101906) (lf 16175194349) (lf 105012487553032)) (node (lf 5301739535) (lf 68723839311901) (lf 974959) (lf 111057050353700)) (node (lf 85232590957988797898440714) (lf 1071970524325265550) (lf 3342663) (lf 1044946171204460618)) (node (lf 126456052433063) (lf 6778560549) (lf 98967723868206) (lf 765688905285795852))) (node (node (lf 13355786375) (lf 64324987297813) (lf 16846315731) (lf 1062954524547579912)) (node (lf 9731940489) (lf 11806492703664705601568) (lf 3244301) (lf 1044940128051331110)) (node (lf 121506572230797) (lf 1794139) (lf 3342691) (lf 630578718649188360)) (node (lf 1053944579064422538) (lf 1621357445551800420) (lf 131953878499386) (lf 8707908114877520871436))) (node (node (lf 2885787659) (lf 101717107859607) (lf 1999080) (lf 909832137485139980)) (node (lf 14161191059) (lf 581641) (lf 3178789) (lf 107758515421244)) (node (lf 1319067) (lf 6241869853) (lf 3449251) (lf 882780298319003656)) (node (lf 25841409253391) (lf 16846250187) (lf 6863008545114027376684) (lf 8560172037099036901396))) (node (node (lf 1946296333) (lf 138001260109995) (lf 70926889492541) (lf 882786897200971796)) (node (lf 98966516703364) (lf 7315480645) (lf 3277107) (lf 1044942878508122180)) (node (lf 4362346513) (lf 1892581) (lf 105563585773596) (lf 7305793433487435923464)) (node (lf 16174653585) (lf 1135039063399366828) (lf 105565196386356) (lf 1044942872669356068))))))
set_option maxRecDepth 524288 in
private def p13274 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x142445086ad0862228a452c3a5058d228e43d822908952286346887b0452121c00f819309ca142444a844a913f0adc15c889d81d2110c113489787ae0fd244ac2b7057210b4217822701d21ae2243c4870ce913be2138202890f1a3443d8229056e0ae4358888d090e1ab412280dd0d86089c1ce842d112a22443468017004613bc3594895890e1ab415b82b901ba089c216868d10f60914361839d0d6208a43608483112a13942848446912b1a34361839d0d62223443d8229031d21fe1e5887f0d55121e358888d110e121a277c3a1059500060008003036213bc10c488d8d1a07040e881c31129121e346862300321ac443d8229112e22340eb81db0d561b0413e83990796064c26f84e509da13ec282884d03620a9c15486b7000a04ac23c848704321aec21b86b906860daa44bc64b112e226e15b82b50b71225e358827d0d56225c360889983b2143a44bc30d0d660e9442c488585760ad4442488d856e0ad42f1888d10fb0adc15d887c912b1b04355850f856e0aec2874893887a088242cc30d10b21aca43fc2b705760f1c1e481bf00f21ada25fc4bf09c521f603681b690f70ae443f887d0d5a21ec2d248918326112c28484e490fb1a3415c82b510fa21fc15c85a4911f1b040e9864a911b09f4355487f85720ad413d887e91170e9442c487f90fe0ad444186ae91130e94166488785760ad406488858856081a441c26d0b51220615c82b504f521f6115887c90ff21ec356868d045a1ac243ec27b0d5d21ee15b82b90442212421e86750d8608fc346487185720aec01e819c90cb100c20e4441888212aa431c01f0319213e1d5882c89af06141b9412189d2133a073c121028d038e07380e302e511ae15b812302e505de26a846a827705dc26584d70275212e0d9828a8993132405a484981ba087a40ac10b06791d5e112826289e3001c278456d804e055400a456b839e1d922b4c0290591052e0928367029513361f384cc8a5b04940a544c9899212f2294c52d0a5111ae2a4841c862711ac05b42ed85da101418941e3880a078a2b3c3e1037d159623883650931133604e84030999143e1ec81b8891712bc15f848b0a66143a269c02d059111ae26984c6868311ac17683408ac72054132431581460c521adc47506b502360ca825a8113023404480148ac300ac049455f876a06822aec3a9058d05e60bc855789620afa2a8c4cb0a290d6623883588a17142c2a8454d8192015a0aac039007605ca09dc1550275152e0ae84a2899b02d420e84cd0aa1151e0748443044914fe1d388628a770e544274539873a212228cc2b70ead145e1e8886481ff007c07f42c1873a212a157c2af0581078e15981e284b70ac412d41e5856607921a0c36d06810c4e1b783128977146425d450b8a32145a27cc51909f1133628c84cc82bb14ec0ae44d78a76135a265c53b099513a628584e88a03142c28040078a72001a260c539098114be29c852e80cf1534033453d8a9a152a06bc55f01ad14ce2b285628a5b159429944d58ad21352293c5690a4d047e2a3811e8a13151c2ab45058a8e142226ec5470a0912fe2ae84be86fb15841be44b38ac212ca26dc5610a59128e2b684a289b315ac25144d58ace128a1bec53d06f9133e29f837c82bb136c0ae44bd89b2057225dc4dd02b9047e26a811e81af133c06b4067897a019a003c4bb000d12ce259800690ab0e5442a431186de0c4218ac36f06290a1e15b8286909b0f444384777873221320f7c2bb03dd098615c826084cb0ae413242678572099a142c2b70509098e15c8262859f00bc16744d38abe134a281c55f0a051d5e0d982848e8f048c0a3473f89a21562052c0a9014a0052143c473050d0b3601482cc880f1024203838a826b04d439f813702721cea39fc75702661d1a09ac7530e7e04d43bb404f804e013a144c2b7051113ce28584f290f3037c19a43b9877212aa43bc3b5033d0a2e15b828a90eb0adc239828a882b0f8c03c81bc88231054208838a90e7017c0d8487180ca06c2268c53909a121be1c2838708ed026e1d083b501350b1615a818b058921b620182b3013a078a435c39500322152434c09b0955219e0f7807301560be2432c065035d13ee2b084fa90c70e2c22883f489eb15a427a409b88de11b41c54097812e002c04d4861856a0b120aac1550169217e03782fa90bb11b4228849490b70adc23a84aa90b300bc165414f888603a4111414d829a057c0a748578726064242ac23b03a2064a429c0c10125214623984aa909f1204226484d803a074c0c9484b8476070c0c945458aba1512424c23b108f120c226484581920c9a421c025107521060648052907f003c00580528a4314842b084de907b003c005883b8182014241cc14501ed20de06780ee81ff0e7411f819281f3042c19d405981fe003407c405780b2002402b4835876a097c419c045034503d640980f490630f8c03c82f89027036c06c81728a830914409451b8ac2148225ac4b50a3513b62b084ec896f12dc2a0482f81be03da27fc01301ed12e625c84fe8a3b12dc28e44fd874a0b2a167c3ab059d13ae2b084ea89df13f42ae84ee8993153426443ff820a042400a43fb87fe0e041fd4815820e040c00a42bf855e0afa409c0dd087a088a408c813102a0c344084813860e0c04409482d805a0b3a07ec02b01f9) (ReplayFast.packedGroup 6 0xf44102420b81321a9c44f86910ce60e241c186a1085e08a4105844d06af11e4392420b8aa600ac35f868f094e05ac10283d10d3a01bc2778357028a188a102c19f06fa0eb4352842703b60fe204cc3890d7e1a3c44f86a1085e08a40cf83cb0d2a120c0e5844d0aa615541be8545075e0fbc17f869b08361a740638317064d008644f82b70572087c4248221001a032c009843d0d521a8434b8673004210b434a823d0132081439286a68133129c23c8495089a076c2ac809909a204ac41b420580420adc15a823d0906066c2fe86010ab20a3c35941a5806606941cd8696834b00cc15b82b90d5210f411082450ce607fc08886928067082c019839f073a1aec3838243048a043636a81110cf900ce01983bf034a227c15d82b5040a2214394810d09b21682086c2b705721cd421e81ff044e1b6c0068011021a014431d45a18c9603fa2a0c0250d5513ae0068013012508164428688834b00cc0d280c70c89069608881a5004600cc44f80c70cc61914329820503fe19ba102c23f09d507fe15b82b9087a090c11041a580660efc44f820b0dfe196437b867d003e07fc0d2820509d7064426cc42f019e137c25bc4db0659081610586bb0e0e090c36a810d017e18b20ffc229047e1aea0d2c1ff0e06069436e41ff85760ad421384b6834b007c44f86f7056e0ae40e8819309ce1394268850903361c1c21e8227001a004c41b812b0125066e217884680670efc15b82b90a821b0c4248387085a0e241c182290482136437f86590e0e1b5436e86bf0d8e070c0c784df09ca138c2848545034a18b401986dd03861c1c15d82b5033608140ed85390e05066e20d84270e621c0a019c19f006613ac15b82b9033607fc2d0826d0bbe111e14884468b43067c15b82b9056a17842f181a9833206a41be41ff83fe0f120cdc19f05760ad40cd826d0b41069605f86bf0d8e1b7438382bb056a06940ed82070e06106c398c48307960fba26cc2b9056e2124114802309b2156c274819089b30ae415b884904521b0c216854109b2214a392c3830712216235fc2b705761afa26cc89f0572150406e82b7109208a43618389085a129c0b5844b09b20d5c398885f05fa1c9242cc1db07f9214e225866e877f0b8c1df460d804a1832420c03f00a11bbe0eb887c89c3031c04943bf84160adc15c83bf0452212435d823f0cf90efe32c83bf031e070443e86ee896f076c10243d9856e0aec1ec86be877f067c1d684e1096e19641df841b018e20ee15d82b5040d17c632686b70cbd096e13e86c6833f096c2f8819e8d2303340678691113e1a82030c05f00c21b1c35b86f2907320e41c983910d2d20e637f839f0d49069615d82b50401067e12d819f03491c461c283f48ddf1b1c0e186dc8d870adc15c80dd044d1b0644185a48d770adc15c870711261b3a0d2c1a50d761bfc388887105b618ea35fc06d037d1aee35d86bf10e218b235fc1a510e20b6431846bb834a0b8417386ee8d73031c10346b7856e0aec356c3e300f206fa0cfc25b05720aec356837f033d1ace26880ee8d630e1417c46ad8d5a096a357c36f0146057203ec4df09ce12cc268807d01dd14be29784e68d5b0ae415d82cb0012067233ac00709cd069615c82bb077601240d245f185720aec43b44ef87ae217a12dc4ef0d66096c33a85f111161afa355c0510d1b003c049464b83820802277c4ef0d760c2418586c10c960aec15a842903b6031c102462383b60262277c4ef02df05bc19e44ef84b619d42f886bf11161acc277803f05ca188a277c5f10d7e0ecc16a83170d6e1a3412d867501be222c27786b28d1b05bc19d4613807e21022f8c25b0cea121c17186b289df0c0432584d9805620e2243c02f0591100e1a1885e84b71ac442988a30d72137c27d84e50a1221ec114868d003e139c26880ef1076216436186ab0d8221fc271854509de121c30982b7055a0aec147829f07de12c443186af04861ab410984350866040412d85030be2100c26c4863890e0adc15c826d0c09214e45186b909be13ec272850910f608a4346801f09ce1344077883b10b21b0c0958487056e0ae4358828f0266086432586ad048610f43578227021a003400988530c452166243887b04522254226829f0d611aae346801f114621ec11486ab0d761ae427384d101de121c15b84930d62182e147829f0c1520ee346838d073e1acc166810f0c451aae451868d003e21ec11486b90d56139a35cc68d10f608a427788628d57134445380ee890f121c358460d807e20ea243c89b0d1a121c35f839310f608a427786ab003e064c27384d1114603bc35c86c3052a183235cc68d090e1afc1c9887b045213bc355801f0326139428484e709a203ac15b82b5088a2254126889f0d7220dc099844d0a72192c14a86c103b6178a355c48710f619d4355824708bd1aae44d887b111a091435684ef0d620ad413e84590b2e1aac0eb81d90c962164360488d890e1182277c88d0d61121e34682bb056a121c0e0888f0d56071c27786c0911f0704346887d0a1e223a243c8a1090d229e09b86b091431a341cf86b3071a0b1a243c8a10d86121c306c87b056a115c30644878d1a21ec1148487003e064c27384d1114603bc15b82b50c120a5435848958862225435648a3819e033435c889f0d592286346887b0452121c00f819309ca)) (q (ReplayFast.packedGroup 6 0x1fe22ffc3b70a0d0abe25882ae883b12c420e45fd81ba03da2fdc2db0f71118622b84608bef115c23145f5844e09322f9c3db06320bd22f7c025012517b61e983f4875f03a419a4037806e0eba028c02500a1178e004868c8bbf0c043f045d38ba60b8c17487728ba7206417287788b9b06241b9459b86fe166a2d0c00f037d166e1c084188b130f6c17c406980d601a40b9458787ba06ea2acc07502e515561d883c48a8b0e1c1c484188a5f04641a0405380a60aaa294c3d307ed1436252849488270f4c1fc43a988260ea2283c33b0672042416a44f190060b6c3ff42ed87fe0cf2056c0ad02e5041619e81050671047608e852905d913be00880ac89c7042c1334105820a0cd2270c2e705c21ff226cc8110f621eb417f87ae875f0ebc16944d582160992267c82b0f7e0c0441344bd81c60cd225cc4b90f120b5c3c244b985ca0b7c41044b78a8e099a253c04903410156005800f00a900fe01f820a830306040a3447f8b3611ee1f685cc88f300fc16a40cd8862033410c42a58b860a942bf425d8b3a15dc14f859680fb0e0c1bf825d00fa004411340678042019a0cdc23d033511a615d8866881f0ec4207444b856e21420d6c2471101006e00d81ac86830acc35742ed81460bb208ec11d068105e614d8178829706140a5443586860bea219c3b10955034e1da80d2818b004c00680c50286024a207c3d307420e2a1ecc3b705a90f1e2548109067a0efe021817280cf019c32c43a9881e0e2a1cdc3e9095a10721c6c18b06e50df603b834b05f506f603681bc86d3060c43042ef803e08fc177403d807a210a1abc14500b10cfe03d81dc865b13ec10a4225887a0374122822481430e7c05042ef885e0bbc41b4329887a0892177c73f0899078e05181e285170da426b425788ea049c145421183a603fa105c3b305a9081611d81cf0325005e00b82c6835b08f40998836832310a41fc413787ae0be2016c3e305f5005e0168029005e0eac1d483a5002d034e0f381a080bb0dec178404b81a601742594017826e005c17487590e9e1d6c39d842f00961ddc27285090a721d4a025c23b0ea5005e1c680170096043c0d687650e7a06443ae41ad847e06b429884e910ad06b621780cf0659064611e819b02661564268883680fb09740d1404b8096043c3a6404b819e0e3400b807d100e012c11c881c8097201c3c9804b032101f600b82e90ece01f406787670eee139c26880ef02661df203ec2390ef9012e025807c826f0e0c00681370fd21fac3e2879b085e0ca407c81ad0eee139428485390fad06b6114823504461f2a09bc199026e043c3c74199821e1d2209bc0cf021e1e443b1842f03a60cb429780fe825f0e041bf831705aa003c17c40a18046064a000c00106ee063c26f84ed09f60282000c215000212e4272818c80cf1944033822d0ca9019e033865481430854109837b000a06c2033c023073e019c0c984df033e0adc15c812f04fa0284302824704a2194a097c64d0be20bfc44c866a825b004c04a40d185fe19aa031c0c7012d00ce0d2802100661b3436e867b0caa008c1cf8233019a064427384d100c61bb407782ff02561b8c03784e1004a0b94314406380460e7c366867b0466064426f83d90d8a018c050c19f056e0ae415d85f90bf617bc10881a880c70924126845d05c61ba2019c1a5004205940b580630cb21944322814700460e7c11680670326137c27480330492093422e82e30ccd00ce06680330b16034413e80a10c99034615b85a68143067c15b82bb056a084414785ed0332065c26784b3078e016c0df40678382070c0e8864d0a1e19aa031c1a50042019c03180210d9e08b415b86ef040a1b1a031c67d003e1b3c11686170492093409b80d10e060e640e8819109be139427184ed09f61514097850504d203340cf82ad04fa0f2c0968219042606b40d8847f08f610cc12b81e103be018c251815d02ea0282068c0cd003e067c15b82b905760f6436381c304fa076c06885df0ba61bcc0cb806509e2213209bc67d056e05940b5847904161c0c1ec84930d8e1bec0a481c304fa04dc0ed85868417007c1168617073207440c884df09ca138c27684fb0a0a1514096812f8dde1b1a096c0cd033e0ab413e83cb035a06c410c82a90556084c1f781e103be018c2198435096204bc12b854a80cf0cfc124824d00ce117417186d2823f001410c40d183b60e9c1eb83fc814309f428282a702fa12bc15785150a1a057426a80d100c611a408f406784520e7c011820b06ae06440668229033e0ab415c82bb056a137c27384d101de04bc096839b051e181c2f98257042206640cb837d09660f1c17780a10d7e019c30a84bc87370adc2dd4357856e0d5a105c2b7041619dc1abc27d0b750cfe15b83570cf208b42fd827d067d0d5e15b816502d60ad411c85fb0bfe0a3c148858b0c060da40a4433f8cee082e35b83d90d060bfc34541a58d2e0694323420584fa169a0d2c2e505ae187c306869a80a713ec2834033856e0ae415a85f50bee0a3c2c44021856e0ae401986970c8e0084354843d044e003400880c705ca014c30f4099852a1822010c033113e0694323802104521a5c04c82b70572089c06586a1085e112c21784b70aa5026644f86a1085e08a41c483830d7e1a3c04c86a704160d5c226855309b60cbc19f885f0d3a) (ReplayFast.packedGroup 6 0xaa416a42898266001e0e7800684af0e1c1c183c4829f0ed41e2412788b2114c1c5411f88620e5424183cb089a154c27684fb023d01e6093847504ae0a2403c814f06b50ab625683e710c90aae1f3841c8553011c1df413b80fe04ea03cc07907c606ea153c40107d617f2135c7fb046e1fc2131c09101160ffa12dc471092909661db84aa846710c4119425582d612aa129c4ad0999083613a820c8173007405c4183830614b20bfc17f055d090625683e9091108d603785608293058c0a44233846a10fa117c3a107e908b6116877305c22062116c2db05b21de2115c4db0aa6181a10cc21b0491085643681a703b9084e1b6833082430e641e48121032504c621481dc821b04c4086420f84f20b12106c21b04c50816102823b0219081610287c704621f02102c22f047a1fca0ffc491095504de18b813683d70c34180872083c309bc13585b483bf0f4c25340ad80d202b20eac43b066906de1c9839110020e3c3ff41b188a211541c5411f84fa047c0d84017802e0b220d5c04d0ae106a61ef834905f5063e21c8334831b01cc18d82f682ef0d24311412f825e0c5c165800900161ac416a415d862e0b520a8c343066904c611a823b047e1f22086c10d046608e4405410d8fb608b43e640df8aa202ca06ec3810712116a067c38307e9032e0f581a081730e741024027804e037a059c0b302a202e2042c2b1020212ea038c37f070e116a033c439097901860db80710ab1012e033864680371e940e187a8803307543d04007803a064c25f808480070fac23d40018dba033c15b82bb041a0adc000827d0d9e000c38381ff044a0432001c0cf000209f436780210d2e007415c82b7113a1bdc0d4822903820b0427384d1003619f406e8672800306a434b82b705720004367889d00421bdc00e8003048207fc107867d0e0e139c268801a80070ae415b80010d9e227437b86970042007403081a90452033c0e0819f0c2e0ab436a818d09be139c27284ed098214140d581b103c2077c1e78003032e095412980070096032c113843d0e0e0064098815d09460af423e82a880330aac04282a708fa05fc2a54003856e0ae42d94001835208a406781c10d2e067c0bb80030daa09440c783750001000e0bb81a9019e070434b82bb056a000c2a1820f003a006432c80330c5a076c05f82470e06081c38383cb08360fba107c1a90452033c0e0869703260b0441c845d0e0d000e0d48229019e070434b84fb041e0dd41bd8193000608620bbc1a90452033c0e08697033e137c27d821302ee1b52109c251065a000c109417789be05dc107c4fb09da06a411480cf038221cc0d88033000a091c217821882ef137c27d81a90452067c1bd83cd079e0f2c10a8259056a0adc2dc87030c2e0ab40bb84290b7d05de258817683531a5c15b81a9041e1b7411685a6841f06a406782b705761b7413e820d8d8e1ab40ec81d70de619d438141a9819e070434b82b705721b3c35d80211092088400e867d085a08fc21f40cf8d2e0ae42ca86770352096c030801d041e19f410686cf0d7608fc06785d6841b067c15c8233082a08342eb420f8d2e096c00e80610cee06a42ca819f056e0ae442486cf082a08342eb823504561c1c0d686d4841b083c10681970809105615c82bb0b9e08342e8425b8b2a1964010887d04b61b3a0d4c1a90d9e1b742ca827d0d8e143c20a8702835308a42ca8697033e0adc15d82b5004200742c7867d0d86091436e842d07121c1c0dc839d031a1b1c26f84e50a12178422381a90ba9178611482b9056a111c2f0458f857208a42c980cf85720adc44e86f70d2e067c010801d00c2033c15d818d09be12cc0cb858e8b2b0adc2ca86778dba1a5c0e881c30e06143c363425b84b61b7201fc317007d105615b841510fa1bcc33ac3070cb119ce15b82b9043e09143618707085a10fa217c4310e0d0cbe067842f065d132604e84c88cc709e4430464b804a192a329c07305f113fe1d383f487570eac163435b824e0d6a1e8c00b09fd0bc60ed864880cb0dbc1b6806507a20bc2326c86b0dbd0cae1b6842f0655192e037801481bf037c00a43ef89060e541f7432d84a2063400084df06f60cb22a3c45108aa0ea2278c2b9095500b603c802c8787012432543c187860f041c5412d801a04b2270c54709c213c2325c3bb05a9151e3b1875f05b21d8221fc39d112110e621f84aa86d310e425542bf853a0afa18fc0f101e60292133c27906d1042e08584d50676099c13a854685e70bcc18f4645870a0e24322450786fe0e0c28381050c8b0cd400882d487ef0dfc1c283f6829305a40a4462387be0bd230fc3d507ed12de085881501f20c7425b460987660f12253c3d50955101633a818c873f0a442be40998afe02642e142ef873a0bba0cdc39503350e461cf839087b305143044315880a0c5218ec3bb094d073618e83d8838b07140e3c1c703aa072c0e8879e838f07343d181c70f4d07360e981cc88330ec420c45bd823604642de441d883a0aba30ac457092907360e681d50fd917f620e85568a171d0c16c8748883b142c20e4397830e2182125c24f0bfa092a1c8c397072220121c9c39307320e7c4134609805620ba303c42f089918061d083c48887115c22f43c787b217fc2218347078d110e1ec85ff00220cd21d7c443075d07163d98809038a))) (q (q (ReplayFast.packedGroup 6 0x100c1a18389031a0cd406280e2838b0e1c3f182e5038906b60ed81ac870f22941c385690eb50e1e17487ea8447009442041c58a9a1d6a04ac025012906b621483fb0516088a0cac3d7068610d42f98013031d01460288541007200ec1524171832a067c2f18041008a0a9205fc0c7107610ac22f8241035a02fc0cf8195095205c415a834906d102fe1208387035a071423082b7056a023c04c80bf059e0e3a1c3c241011e01620e2c45d070e032400c808f059e00041728625056e0ae415a81c505ca115c04c8628870f0aec15a845d070d0f86202820883d307a420c43cb8b0603b607685ac879305d429743c183e60062151c3a70c3e14a4255402d868600b20bfc17f05460a7c2d4417f8af20a642bf40df81be05fa1c3c349040d0da60eb842c83a7123c1b481d281b303641c342ab8782117a12ac3a1074e117a0b7c33902de095425542a18756229422f4255868a019a0ddc4ab054211d20a5c401055500260048187056a0f2207dc009030e0ad405e881304f203ea004c32303d609e40fd802b03ee00340058009056a0c9402c814b051609540dd833883d707ec2cc41bb84b20b540dd83f7003503460f580d10cbd05761d9815c846f0d9c26b40cd846e03321b5c429063d0d4e17282d70f0d0cce214809a863b0c7427141bb87c206ea11cc33306d5018611c8061047211aa135c21f021e0efa12ac8790a8a063a125c2e505c61d8a10fc41b049501de03b821f04a901d603a825507c209aa1a5c5bd0b050126024801485f7166c2aa421f86a60bea070c0e1082e151410f42f786960bda1bac421060e208a116c75f05d21ffa0e7c4e10796073c1164329857211f2159c17b0565092e3c28781060e1d0210fc21f06e904762ed85cf0bba04742ec40b182f602c2017c02f049506862f181a0823f072c08f41c9856a072215fc4af057d088e0ed8062844310f419440e5844608840728874879b00ac09680fa863f157404d428d801a00bc2fa421f856e087a0d0c4eb0c95030e06181a0838f0c7c09340fd8116024400a40bb81fa02ec1e64163851a15f2093c16902c6051a04dc09b024e11ec22e854d0926071c0ffc5cd064d071e2a3844f07f9049e04d845708ba153422781268137153404d81c708a6117a0e3c3f308be0d441e281ff0766071a227c00105ca0b8c31d43f587420d441c281ff07e9071e00082e505ae18c20b2c0990ba5026e0ec838d08be059424b809b06e61734252844e82cb0dcc0b281c6889f058c21644498b96160c15185ac885b07bc10342b385661322210c301061a20aa147c5a70af20a3c2d444058402108c0f743f9855205cc15880a700290fbe21e826087c70f8c3a482e30e810f8e17282e90f6d06f643e83ef03790f3627580fc869310ac23242f580d2024a16cc26103890a861e6842107150786150842d0ed107160f086c08033006408983f883470eac23340c38022030a00cc465114a0064162842b070a082416c83230b9a031c0d184d9038a101440a41a3848220c417c82f507c6003c1a481a284070f9c2ce40198032080c1fcc467058a10a410485cd09260fea101c01902270e84213838507f1006623282c5048210ac10482d9018e173400c84630956123c10181130ef615ac3a54083810602042b7441781c2088a1f4c2e90efd0b6623183a30aa9074e219838a8157105c05581ee8187003c09482d8803300640e983e90fed02ee05d80c310250f8e1048201017a07ba00cc1d307c600621bbc44f06ee11221cfc1e90b0d0a8617282d70ed5090615a82bb04010816150839b093a09020e9c7ab0fea074c406420387d611fa100c201064a080a093c37f024d077e1b48204838f077c117401b838e006a102c47709550436102810c8473059c11c40e181c20e7a1e4c81301f50efe1df83c9060e0c343ee447d876e0bd20a8c43507120542141c28300cd0f6e2a28368876f0f6c1db447b81ba13fa23cc4f104f511d6247845e834713c40d1437f86fe1c4222cc28908bd114e1c2822e889b127424543cf870a0f3a223c3170d6211e21dcc3b90b850e161c28381078911062dd85c10522172a144c3a703be0fe2067c389019d08e60b08146846308e4144411f8462047a21cc34307020bec0098383066910be00781a0885b0b7c407442188720cea1cfc0e502e502661cf860b01310e7e2c2839f0afd0ffe1ff833a8837106c3a282ff0e95106e18683010f191056172863e880b0f0c26a43fd88be123425542f780ee0bda0e4c471095503ce07880f3002907162cb826d0b25012e0258032824f077c09340298052184a0d8c1b10929006e0e2801b0392073c3f743ef87c212aa1f4c1cf0f610f8e0e881d30f550f4e1d5845e879f0e841fc43cd87660cf20cec2d903390f2e1e5850b05ce17ea1dcc26d0b6d068e1dc81a287971ed43db82e10e810f262ef87e6877f1e5c3ce82ff0f31096612c82d4876f0f7c255438f800218a417386e8845b08b41c788168727077c0ff83fc872311cc30a42a5828604fc0b9429d854a0a6c14e8584871f206c1738774812b01bc04a4387818602ec0b9432986520884081826486eb1104111435188421552141c35104a909ae14181be821b043413587c286b71094198c3a10c110cb61b2837286370d141a384ab05520732052c0a503dd0b66022804102e50af609e81728563) (ReplayFast.packedGroup 6 0x1b7a00ec01d065603dc11d86de816f0c1c014403786de00da050c307061a1bd201fc2e10e1900a6003803f0e0a00a438a80a10c820b7439983a5016d00a6003803f0e0a02840148640816f001c01f82cd0e090286003803f0e0a0ba44528732807f001c17183010e661c8c16b803f0e29026e2a68640807f00fc172864080f31b2403286f4800f01e42ae81ad000e026c18082fd0cc9026e32d83050df9001e0038255021a107c20940798aba01e437a809b0e160b8c1ad871e813701e42ae82d70de902161ea80be80f3001c03c405f86de0db419085e4800f05540e081ad01e607642ae80070c9e196c17886570852028419384df0a36019416b8661062e1972003c55d000e1b7c17282e305ae0c0431586eb0dc200fc372400781e605540d681390aba05bc00e81d9000e10a4193809b049e017c09683010db20444342405f86e208ec1eb837d062e051c02f867f05ae1a0202fc1330b15001e07580b909be136c00e81d90656001c09681870df1001e05c84df09b60cac27284dd0a1213b411d801d073a07040a9815902b60b941718233087e0ddc1bd808500be21cc05b8295022a0c4c0034085810a1b2a05bc4ed003a12840ab815302b2056c02f81af10e60a541488007016e131c26180d709ea12cc0f2819704e105be34c82e50a9a188209cc1ad01e6064c2ae81d902721a6432d801d025904e60e0819502de064409c82fd0cc1065633283010e35064e0d680f30aba10a4193831703261bf416b870e832707040b781910272196c16b865c82df05bc0c8c6df0616195a0b7c36d090a0d8c29b84e9014219241858698814308ec05c80a10cb504b636486f50dbe04b41604155864a157404d85cd064a055423340f381e61ce40b781ad0ce105be0b787270a9a190c0c8870903260b6c38b41938a9a190c0798739026e0c5c007820b05ce1cda0c8c0f30aba1ce20b7c0f30e720c042ae8708825b148403240f3825a1c2417280f2825b04b42698670825b04b44528736825b03cc17083070e2e04bc39340f38a9a190a033c423064a0dc405681f500ce05b419b816e815b04b404b823701e5019e03480ad01e613bc03340ad86ce0d1c2f180ac831f063c1718352831f063c16f82dd0f05063e1f4881e82f303d4105406183e601840be83250b9216640bc85130a7a063c2e583250b920c8c1cd84010b89063e0be83250b920a2c2c1829b054e0c8c2e24179857e05e42e5828b0b05018600485c08003000403040c58002031206cc00101b1061e000819480a3000402841758002074a0b9c0010375055600083f4829b000417a40c38002030a093c0010549049600083f88243000422c411d80020eda08dc00108f9046600083da80cf0004033411780020962089c00106350436000839281f7000415840f580020aa2056c001015903ce000818e80d3000403440e7800210ca070c0010ad90376000815481a3000443440cd800203d205fc001095502f600081728147000409e80f302820aa2025c239067500ce01982df05ae1dca019c81705ca1dd2011c04b0fa2008c45287d68047012c3e8802309a61e52011c04b0fa2028c3a980230fb20c1c01987d48147012c2b487d080970b940254085800210941fa407984aa01e2025c54d0ea5008e01187d70a9a1d4c2ae82e70fa100ce09782e10fa5008e2a6855d0ea61f44213833105b61f4a010c6b903b9000600080210346008c01982c9000100ce4408001056e0ae416383830519008e1d5800080432294000c02101460004011824106660b8c36d402384d2028c23240218482008400082b7057602f4042804a804307040518001033e033401081a50066008c05f86550cce1944335866f03ba08ec1d68431034e04842f840cd80020adc15d80bd80f60cfc35680d0814702f40518001110e0b9430c40bd817a000444382d7061a18c41ad8414817b0b9400040a380f6021605f803280a7120c0e5827d00a6033203cc3d7032101d6064883f088d018612f819c801304741cb80fb001207dc15a8187064a0c8c05e827701c2031c06481fb021a16442d585a500ea018400d855d0226073a030c5a50202167c0d3806103c615e427b817507920d042d3811b00f216ba03ac59f0b56028c1b782d101ce0c542bc852b02ea13e404281e3022e04640d382850b4d002615a81fb064a0024151832303ee0f6c0c38277018e116c06e80710b3601d400d81ea80eb06e403a807905620412004c0bd00120c8c06380c903f6061c19282b507560cb4144847d04d5047613c839681cf05341ae8181024a049c030874701ce0c9414583fb0036047408681d501ba17fc0ef415188720b2c005800d02a103de1cc853109b613a42a981e90325036e07b82ff060e036c3db8199090e1e6a0ccc5690331036e07b82ff09a6036c01587df004a076a06dc0f705fe134c06d87df0a9a076e087878281b703dc17f84d30002036c0ed41e987da181a0edc0f706060bfc412830709a61ef207bc0f70f760f941ba848707ca03dc3dd83750fca15a4087878a81ef031c2698823061220a407b87e50e3a043c028878a81ef1c7401580db828a03dc06cc0db01b213aa0b5c16b03b5032e1ee81e88083010406540a7814e0bca141c141017e0af20edc15f050502ee05f80ba82ff05fc2e185b1052e16120c6c09b07f5038e13c8206818b)) (q (ReplayFast.packedGroup 6 0xc9402380430bc6049c26b4027884602fa012c02505ca0b8c3c74025904e0ba43c2401f849608b200ec28f003a15fc14985b8803b0a5c0b140158746039c1e24005800a0aca003c32508ae00541e6832508aa11442038015017e11d40038149012d001e22a8451080e005405f8325080e0344003844b037a11d4416818f07760e341f0401588aa11440fe81f5080e11942258457096e09ea003c03d04460ef2002c015003a007c00281110c4d001600f8007002a001422e863c800f0b8c0034015802a1834012801f0a9a18ca00fc2e5000f009400a8005000e213c3784007800e005400f860d0c5d007e00382e90e020ecc02e401d802a0014014801d0052005400f814107a200540a080270009007e014801500f600141b68153006a01bc035806d07a20514043802d01160d541678699003e1bd436486df0a4a070c279805f051615d42f585e904a6145a01ac005006e009e1678005002a00ac417803b0df208a412282470da21b5c01a80150056035421b80270a62140410b825101b2012435a403b8176005201bc035002a0514051803e806b009401a8004805b0014012801500d20cdc01a4029804a005401686810052088c01682e50c3900b617282e30052009400a8005005a18f431983b3009e05740e6863505fe1904213803b019e00da027c00f0ac2011c008802b027a0504092402d802a20f42f7802d009d00e6207803700760dfa01bc40f074602141c54029818e0052012c029019220fc00a802505a20bb2014c00705ae0b7c317401d909e19fa00ac01505ae00a200bc371062e0bdc0bb8038802b019401b83710052007400282e300a201d4389801506ca005c1868714802b00a4032803706e20b8c02880750e26007400285f3061a005438a4037805200dc02982e30e59014e014830b003900de0328005006e109c0294065805200740028301061a0c2c391871b09260b8c00b871e807f135c02c403981ea045a01bc029003a0c34185872e8053001c00e80290dfa00fc380803700721bf202ec42b000a0e8c1e240398856001401c805387460f5c44b853f091a039a01fc0290dfa007417482dd0c5e1bc41878705006e04dc2e6883e8077123405f4039861e1c12014c00500521c141d38493007217b40c68465002b124c00a4039805210a43824029803a00a419280a1007218bc41f803b0632162201dc325107e06a405f403985d210ac3804029803a00a401c88450c5d00e6174870100720bdc0bb837105be039c07d86f080730c1c37a4029803a028418b86f105be00a201bc3050de900d616786f0805315343174027886e0354109401d800e007200bc3a7084a17b400ac425010a08ba003c3ab000b005c0028007114a15a433482e90c35001e2698005800a0b9400a40058052001400b800701e60db432d87050dfa120418186f5004e137c29a8363025608d404b867f038202da013c0170cb603cc0038705000a1bf418186f5090200a41b6803506c604ac11a80970cfe009c0e080370ab500d607980070e0a005429b84e9007d009e07984b5000e1c1400286fd06061bd4240801506de0db433f80270de20c5c307825b0c21009e1b7803505a60de429d823f0d3100560148005002e001c079836d002a196c38286fd0c5e120418186f5012a06840e0812b004e0d8c33f8537006f13a405b402786da04ac09e814106c6037429a851b09b6007c19580270df100b601d80390505005600a8029000a001c079802d0e5e18e401b86870d460bfc38d806f046a04f40a0849b0dce0384241823b01e2180a01bc007000a1cbc01480f305fe1c6c0378095088e0704387803d0d7a00dc28f84e901fe1a8a016c0070612026a00ac005002900a60028017005200b201fc64d0d3100b6063865a8053031c00ac017000e19b41848664800b00a401f80150cfe0014060802c800b00fc34c80050052025c0e080f3007e005433f80ff09be146c00f85ef005b043c317401f80de01b403c4015802a0f64014401581e6001c01f8705072a00a437c832b09b6154c00a867f0dbe120c303822906ad0056079803f0df20cac26d8553000e1c140cd86de800b00fc07980070e0a0e54014836d028a19fc36f8483047a001437c822b065d001601f80f300521b7c0a2867f000e1c1411e812b015a001436480530da20244045808f027e050c06280e90dea0054032817101ea148c35a86f10a3a00da002c23d09060dbc1b68699003e215417784df09ce139437c851b09a2142401680ef0a721bd4002805c815b03cc003803f0e0a1b7c24180b9039602b436440b98516179a056c029018e03cc003803f0e0a1b7c24181450cfe04ac036839f0d320bbc05686f880c7075c03140b781fe1a62028c2e505ae18f4319831707660bdc07d403f807e0144172863505c618f416b8633062e057417b837101e90146172800705fe190201fc02901820142014c017003b196c172854d0c35005e014830d005202dc00e8017007e02e406b812f0e1e0b74396888905be18e206bc30f005102e6187871a807f054445285690e3e0ba431a4017803a02dc01480f3002e1c64195853109d2121c34282110d3d005e00e812f114a15a400b872b007e18da00ec0b70dea00a40798699061e1bf400e86f9068602e41d786d0817303cc34c8029016e1bd400e86f9061e1bf401686c9023e) (q (ReplayFast.packedGroup 6 0x1e0158001885210ac2a68001000e0f4c00440018642001c418842903ba002c006800104f20802005c40d00160be41ef80be801710342a688310016004c052842b07860b240c7400d8a9a0032000c001069100360078018800320c4000800d081a11a41ef8026801b003441880070852008a006c1fd0586108c00a80070236047405f82f902ee002c0398055030603342bb8031026900060238017058607e4000811d00ca003200bc04704f60ca4278834f01f1003e418800e802b001c214801b064220c2007c0070261003632980bc801300ec00a4005801a118c01b801700ce003c13c854d001a125424d846d08de0aac019850d08be00ac0028009003a075c0d4821e803b02ac0144017801e003400b828b0049005e007800d00ce09d424a839108da0a3427e845e801f003400b849508de11b4239846308be0aac007802b04f60014085400d801a0074010838c803b115422b828b007211cc163801d006900e601c8021093100d62a685d28043114422a8035080e0082000c161000100f6214837e80770ba410f4039801a019c232401780ce005a010c3a9005100260048020805b00240164037801201ba019c00901c500c600481aa805f00242b94005829e0034002402b80120822014c009064d0096017824e8047077410040218026002c05281b50411007e10380098012005e232800d08c50026030818900120c8c00b8029017e007c13d84b7102a0c741408178803f06241b98325002e095c191803d005202fc01d887908ba01aa00bc18906e60a8403080c700120c8c064832508be063c08c8017003e044c19b83c703aa21e4322850702e6018c0c0804a803f0f8c03380af01f209ec1238031036e007c2e983ff00b608c41df401581b6133a008c3e7009d003e21580038012000a006c42b001a1174162400d8022003410380c9001e0e8c1a883c5002a0e1401c83b3004611c401083b9075612e41f385c88043003410383a3078a0ecc06480208047010c02e85cc8043117445281e080230e8c1e283b306a2216c012400f88ba00341d1854d06a2053c1e28015070a095c00c826104ca0ecc0b081070206003c0088457043609144308477040e02240188563014e00e40ff817704d5004622e83a3029e0f141308015044211cc038400f88ba0e8c0a782650206041c0b082610a9a006400a800d001e088413f8861040e1574008400f859e11741d1814f04ca05842a68019002a003410c886109fa002c2ae85670041003622e83a3001a003c2a6814f00320f04130826503e205b40f7805f036a06cc2b18225114a00c2007c41103da0fba006c45d0a9a00640f883a30782053c006802d064d003622e854d003207c41d183c50766095c0a7800f0442089c22b800d008613f4011400f88ba153400c81f10746053c015845d0a9a003c1d183c5076600cc087803680670b3c0f0402b87460f141d9845d00a6092422b82cf0086008e01982370131004604481dc801f00e43b888a50ed20c2417f876f0eda229400b81e0800b118c0078051001e0e8424d800507020a2c03e824d106a10ac00881f303ce07740158371029900462af85a10041003e1d0850d000a0e0c1c0801108c6008c2af800f085606fc01040238742126c1b888350742079c0ee8383000a143400883b500820a2c0118069017a1434094847108f100461da828b03e207242af88770186004402282c30ead01460f8827310ed008e1d0800d002600442af80d303e6024c0ee4005876a11cc1d083810361000e00285cb0b92000c16281f100ce168c2b9817b00a1000e2b985c9004600141fd80030b32099c040805700de1d2c05984c509960f34299854f0eb21d942d6823f0409008e107858301da01640028449004500160c585c90516198c02c82c500ce09dc03a859910ba15940f885a3079600142b9807f0b050016011857302f6027405a84c309ea21b40d380e5050e01dc080834b000901de2c68605052617e203ac2c500ce0a2c0c5866300b217240e0808307d6025c1e5879c80cf01d40338429079e048203ac42906d60fea016c02d015501be02685728073109c01c40038006080a036c06d06ba135a036c06d0b060d842e5406d86ba1734037818b0b060d7c2e3857300da01fc10780570796016402687550e760c2404b875900ce2182037c35d0b060d7c037857300fe17042e4804d01be09a413785f70b5901be2e3857300fe0cb40af8161064201341ac85c505d6027c05884c30a4e0c44168833c80db0eac2ae825a80d70ebc126406787e20c7a000c1670001019608e807680c705a40b5405f86d2082202ec3a302e9014e13482d880a30ab4129854900f613d410a404f889a17f2024c12304361462023c40d0812102c2178588807300e422880ce808721bc073403f853a097201ec33b06720424105403b868a0d340bc8338806f00f43e7803f006e00ea01fc03d114a1f3a01ec2e50a9a1d4201dc3ab038900de2228466806b123c05f402d83660822014c32300520c941d886010196031c00d859880530c940f982fa804b0ce421d8104800f10ac269854d031e10ac014802508be001c038832105a9009621584d308520c9422f84650886090c3068279064200d4033833b02ce00b413185d3004a007c0e88598805b018c016403589ae0dcc04b815f03ae00b614281648053) (ReplayFast.packedGroup 3 0x42e0817d001600342e0800b053216b40048005000e1104001800e801700142e54009805e17040be8005001600242ab8515002200542c240118b8205f4004800d801601b40084009801217040be8005001605fc04c803f0366004c00b829f0af60f9c1368101083a0abc0a5849f0a221604281808d0019005e002817f013200fc00481b3002600bc2e0800b0b0a0ee403f804d01bd0056036813a8027086c10681670509003e0008008800706140918519109601240d9821d094a000c23581ef008a20cc07e803d03b9000e05480fd038d00060008002801b0004016400b80021722004c001003d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13274 : (runProg 6 (evenMask 217) (s13274,get4 s13274 0) p13274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4225 u20 20) u42 42) u84 84) u106 106)
  have u81 := (R (R (R (R Z4226 u20 20) u42 42) u84 84) u106 106)
  have u33 := (R (R (R (R Z4227 u20 20) u42 42) u84 84) u106 106)
  have u97 := (R (R (R (R Z4228 u20 20) u42 42) u84 84) u106 106)
  have u12 := (R (R (R (R (R Z4930 u20 20) u42 42) u76 76) u84 84) u106 106)
  have u36 := (R (R (R (R (R Z5270 u20 20) u42 42) u84 84) u100 100) u106 106)
  have u38 := (R (R (R (R (R Z5278 u20 20) u42 42) u84 84) u102 102) u106 106)
  have u43 := (R u44 (R u36 (R u12 Z2251 12) 36) 44)
  have u48 := (R u44 (R u36 (R u12 Z2260 12) 36) 44)
  have u60 := (R u44 (R u36 (R u12 Z2262 12) 36) 44)
  have u107 := (R (R (R (R (R Z5292 u20 20) u42 42) u43 43) u84 84) u106 106)
  have u112 := (R (R (R (R (R Z5294 u20 20) u42 42) u48 48) u84 84) u106 106)
  have u124 := (R (R (R (R (R Z5296 u20 20) u42 42) u60 60) u84 84) u106 106)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u123 := (R u127 (R u124 (R u107 Z3050 107) 124) 127)
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have good : Claims4 f s13274 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7255 u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u88 (R Z1229 u84 84) 88),(R u63 Z2814 63),Z5541⟩,⟨(R u38 Z263 38),Z1492,Z3194,Z6135⟩,⟨(R u15 (R u12 Z518 12) 15),(R u38 Z1931 38),Z3561,Z6559⟩,⟨(R u79 Z786 79),(R u113 Z2526 113),(R (R Z5065 u20 20) u84 84),Z6840⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7739,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1283 u81 81),(R u88 Z2892 88),(R Z5963 u82 82)⟩,⟨(R u15 Z314 15),Z1518,(R u63 Z3244 63),(R Z6210 u82 82)⟩,⟨(R u79 Z645 79),(R u112 (R u104 Z2064 104) 112),Z3661,Z6622⟩,⟨(R (R Z966 u81 81) u84 84),(R u113 Z2568 113),(R (R Z5211 u20 20) u84 84),(R Z6905 u82 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1317,(R u113 Z2956 113),Z6023⟩,⟨(R u104 Z392 104),(R Z1631 u24 24),Z3378,Z6286⟩,⟨Z708,Z2319,Z3794,Z6721⟩,⟨Z1076,(R u124 Z2678 124),(R (R (R (R Z5261 u20 20) u42 42) u84 84) u106 106),(R Z7040 u82 82)⟩⟩,⟨⟨(R u1 Z201 1),(R Z1389 u123 123),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z6071⟩,⟨(R u65 Z446 65),(R u36 Z1828 36),Z3489,(R Z6499 u94 94)⟩,⟨(R u79 Z743 79),(R u38 Z2368 38),Z3866,(R Z6755 u82 82)⟩,⟨Z1142,(R u113 Z2744 113),Z5341,Z7135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7442 u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u88 (R Z1234 u84 84) 88),(R u127 Z2837 127),(R (R Z5656 u42 42) u106 106)⟩,⟨Z276,(R Z1496 u94 94),Z3199,Z6158⟩,⟨(R u107 (R u79 Z556 79) 107),(R u38 Z1941 38),Z3602,Z6567⟩,⟨(R u112 (R u79 Z793 79) 112),(R u113 Z2534 113),Z5102,Z6854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7812,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1288,(R u104 (R u88 Z2901 88) 104),(R Z5986 u94 94)⟩,⟨(R u79 Z343 79),Z1522,(R u127 Z3261 127),(R Z6230 u82 82)⟩,⟨Z669,Z2083,Z3682,Z6662⟩,⟨Z1038,(R u113 Z2573 113),(R (R Z5224 u20 20) u84 84),Z6944⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1335 u82 82) u94 94),(R (R Z2988 u42 42) u60 60),(R Z6035 u82 82)⟩,⟨(R u104 (R u88 Z398 88) 104),(R (R (R (R Z1760 u97 97) u100 100) u102 102) u106 106),Z3395,Z6311⟩,⟨(R Z720 u94 94),Z2329,Z3826,Z6728⟩,⟨Z1084,(R u49 Z2706 49),(R (R (R (R Z5295 u20 20) u42 42) u84 84) u106 106),(R Z7096 u94 94)⟩⟩,⟨⟨(R u65 Z221 65),Z1394,(R u63 Z3127 63),Z6091⟩,⟨(R u65 Z452 65),(R u44 (R u36 Z1838 36) 44),Z3496,(R Z6522 u94 94)⟩,⟨(R u79 Z748 79),(R u112 Z2390 112),Z3881,Z6819⟩,⟨(R u88 Z1159 88),Z2768,Z5409,Z7170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7644,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1248,(R u127 Z2847 127),(R (R Z5822 u42 42) u106 106)⟩,⟨Z290,Z1504,Z3211,(R Z6182 u82 82)⟩,⟨(R u44 (R u12 Z581 12) 44),(R Z1999 u40 40),Z3616,Z6590⟩,⟨(R (R Z888 u17 17) u20 20),(R u49 Z2544 49),(R (R Z5194 u20 20) u84 84),Z6882⟩⟩,⟨⟨(R Z87 u82 82),Z1295,(R u49 Z2921 49),Z5994⟩,⟨(R Z375 u40 40),(R u63 (R u15 Z1572 15) 63),(R u63 Z3273 63),(R Z6250 u94 94)⟩,⟨Z685,(R (R Z2109 u33 33) u43 43),Z3706,Z6698⟩,⟨(R Z1048 u17 17),(R u113 Z2621 113),(R (R Z5234 u20 20) u84 84),Z6980⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1343,(R u124 Z2992 124),Z6050⟩,⟨(R u1 Z423 1),Z1765,Z3418,Z6411⟩,⟨(R u15 Z728 15),Z2340,Z3832,Z6736⟩,⟨Z1094,(R u49 Z2719 49),Z5314,(R Z7118 u94 94)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1416 u20 20) u60 60),(R u127 Z3153 127),Z6099⟩,⟨Z491,(R Z1897 u33 33),Z3524,Z6535⟩,⟨(R u79 Z754 79),(R u112 (R u104 Z2495 104) 112),(R (R Z4768 u20 20) u84 84),Z6827⟩,⟨(R u88 Z1210 88),Z2794,(R (R Z5447 u42 42) u106 106),(R (R Z7216 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7694 u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1260 u17 17),Z2855,Z5954⟩,⟨(R Z298 u102 102),Z1513,(R (R Z3227 u94 94) u128 128),(R Z6195 u82 82)⟩,⟨(R u15 Z621 15),(R u104 Z2006 104),Z3620,Z6607⟩,⟨Z935,(R u49 Z2548 49),(R (R (R (R Z5201 u20 20) u42 42) u84 84) u106 106),Z6893⟩⟩,⟨⟨(R u65 Z115 65),Z1305,(R u113 Z2943 113),Z6015⟩,⟨(R (R Z379 u24 24) u40 40),(R u127 (R u79 Z1598 79) 127),Z3324,Z6270⟩,⟨Z691,(R (R (R (R u107 Z2236 107) u108 108) u111 111) u123 123),Z3756,Z6711⟩,⟨(R Z1071 u81 81),(R u113 Z2633 113),(R (R Z5247 u20 20) u84 84),Z7006⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z1356,(R u124 Z3006 124),Z6062⟩,⟨(R u65 Z434 65),(R u36 Z1821 36),Z3464,Z6463⟩,⟨(R u15 Z737 15),(R Z2345 u111 111),Z3848,Z6746⟩,⟨(R u88 Z1106 88),(R u113 Z2733 113),Z5328,(R Z7126 u94 94)⟩⟩,⟨⟨(R u65 Z239 65),(R u124 Z1433 124),Z3177,Z6118⟩,⟨(R (R Z508 u76 76) u106 106),(R (R Z1920 u97 97) u102 102),Z3543,Z6547⟩,⟨(R u15 Z761 15),(R u49 Z2515 49),(R (R Z5059 u20 20) u84 84),(R Z6836 u94 94)⟩,⟨(R u88 Z1217 88),(R Z2802 u102 102),(R (R Z5514 u42 42) u106 106),(R (R Z7246 u82 82) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7262 u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u88 (R Z1230 u84 84) 88),(R u63 Z2815 63),(R (R Z5571 u42 42) u106 106)⟩,⟨(R u38 Z267 38),Z1493,Z3195,Z6138⟩,⟨(R u79 Z550 79),(R u38 Z1932 38),Z3575,Z6562⟩,⟨(R u79 Z787 79),(R u113 Z2527 113),(R (R (R (R Z5066 u20 20) u42 42) u84 84) u106 106),Z6845⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7745,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1285 u81 81),(R u104 (R u88 Z2895 88) 104),Z5966⟩,⟨(R u15 Z320 15),Z1519,(R u63 Z3247 63),(R Z6219 u82 82)⟩,⟨(R u79 Z647 79),(R u112 (R u104 Z2065 104) 112),Z3663,Z6623⟩,⟨(R (R Z967 u81 81) u84 84),(R u113 Z2569 113),(R (R (R (R Z5215 u20 20) u42 42) u84 84) u106 106),(R (R Z6906 u82 82) u94 94)⟩⟩,⟨⟨(R u65 Z127 65),Z1318,(R u113 Z2958 113),Z6027⟩,⟨(R u88 Z393 88),(R u88 Z1649 88),Z3392,Z6290⟩,⟨Z712,Z2326,Z3810,Z6722⟩,⟨Z1081,(R u124 Z2684 124),(R (R Z5267 u20 20) u84 84),(R (R Z7042 u82 82) u94 94)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1390 u123 123),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),Z6078⟩,⟨(R u65 Z447 65),(R u44 (R u36 Z1832 36) 44),Z3491,(R Z6502 u94 94)⟩,⟨(R u79 Z744 79),(R (R Z2371 u42 42) u48 48),Z3874,(R Z6761 u82 82)⟩,⟨(R Z1153 u24 24),(R u113 Z2745 113),Z5352,Z7136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7587 u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1235,(R u127 Z2840 127),(R (R Z5692 u42 42) u106 106)⟩,⟨Z281,(R Z1497 u94 94),Z3201,Z6162⟩,⟨(R u107 (R u79 Z557 79) 107),(R u38 Z1942 38),Z3613,Z6571⟩,⟨(R u112 (R u79 Z794 79) 112),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z5108 u42 42) u106 106),Z6860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7815,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1290,(R u104 (R u88 Z2904 88) 104),(R Z5987 u94 94)⟩,⟨(R u79 Z346 79),Z1525,(R (R u127 (R (R Z3263 u111 111) u123 123) 127) u128 128),Z6234⟩,⟨Z671,(R (R (R Z2104 u33 33) u42 42) u43 43),Z3688,Z6663⟩,⟨(R Z1044 u17 17),(R u113 Z2575 113),(R (R Z5227 u20 20) u84 84),(R Z6971 u94 94)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1336 u82 82) u94 94),(R (R Z2989 u42 42) u60 60),Z6038⟩,⟨Z406,(R (R (R Z1761 u97 97) u100 100) u102 102),Z3397,Z6339⟩,⟨(R Z721 u94 94),Z2330,Z3829,Z6729⟩,⟨Z1085,(R u49 Z2707 49),(R (R (R (R Z5297 u20 20) u42 42) u84 84) u106 106),Z7104⟩⟩,⟨⟨(R u65 Z225 65),(R u12 Z1397 12),(R u63 Z3140 63),Z6094⟩,⟨Z459,Z1871,Z3498,(R Z6523 u94 94)⟩,⟨(R u79 Z749 79),(R (R Z2399 u102 102) u106 106),Z3883,Z6820⟩,⟨(R u88 Z1161 88),(R u38 Z2769 38),Z5411,Z7171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7650,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1256 u17 17),(R u127 Z2849 127),Z5891⟩,⟨(R Z295 u102 102),Z1506,Z3220,(R Z6186 u82 82)⟩,⟨(R u44 (R u12 Z585 12) 44),(R Z2001 u40 40),Z3617,Z6591⟩,⟨(R Z889 u17 17),(R u49 Z2545 49),(R (R Z5195 u20 20) u84 84),Z6883⟩⟩,⟨⟨(R u1 Z91 1),Z1296,(R u49 Z2927 49),Z5995⟩,⟨(R (R Z376 u24 24) u40 40),(R u63 (R u15 Z1573 15) 63),Z3317,Z6254⟩,⟨Z688,(R u107 Z2122 107),Z3735,Z6703⟩,⟨Z1051,(R u113 Z2623 113),(R (R Z5235 u20 20) u84 84),(R Z6990 u94 94)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1349,(R u124 Z2995 124),Z6054⟩,⟨(R u1 Z424 1),(R (R Z1791 u33 33) u43 43),Z3434,Z6438⟩,⟨(R u15 Z730 15),Z2341,Z3842,(R Z6737 u94 94)⟩,⟨Z1095,(R u113 Z2727 113),Z5315,(R Z7119 u94 94)⟩⟩,⟨⟨(R u65 Z233 65),Z1421,(R u127 Z3154 127),(R Z6102 u82 82)⟩,⟨Z502,Z1912,Z3525,Z6538⟩,⟨(R (R u79 Z757 79) u111 111),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R (R (R (R Z4777 u20 20) u42 42) u84 84) u106 106),(R Z6829 u94 94)⟩,⟨(R u88 Z1211 88),Z2797,(R (R Z5457 u42 42) u106 106),(R Z7226 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7702 u94 94),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1262,Z2859,Z5955⟩,⟨(R Z299 u102 102),Z1514,(R (R Z3229 u94 94) u128 128),(R Z6198 u82 82)⟩,⟨(R u15 Z622 15),(R u104 Z2007 104),Z3642,Z6615⟩,⟨(R (R Z938 u17 17) u20 20),(R u49 Z2549 49),(R (R Z5205 u20 20) u84 84),Z6898⟩⟩,⟨⟨(R u65 Z116 65),Z1306,(R u113 Z2946 113),Z6018⟩,⟨(R u88 Z382 88),(R u127 (R u79 Z1599 79) 127),Z3325,Z6278⟩,⟨Z695,(R (R (R (R u107 Z2238 107) u108 108) u111 111) u123 123),Z3763,Z6713⟩,⟨(R Z1072 u81 81),(R u113 Z2636 113),(R (R (R (R Z5251 u20 20) u42 42) u84 84) u106 106),Z7013⟩⟩,⟨⟨Z194,Z1366,(R Z3016 u106 106),Z6063⟩,⟨(R u65 Z437 65),(R u36 Z1822 36),Z3465,Z6482⟩,⟨(R u15 Z739 15),(R Z2347 u111 111),Z3849,Z6747⟩,⟨(R u88 Z1118 88),(R u113 Z2738 113),Z5332,(R Z7127 u94 94)⟩⟩,⟨⟨Z247,(R (R Z1441 u76 76) u84 84),Z3186,(R Z6126 u94 94)⟩,⟨(R (R Z509 u76 76) u106 106),(R (R Z1922 u97 97) u102 102),Z3553,Z6554⟩,⟨(R u15 (R u12 Z763 12) 15),(R u49 Z2518 49),(R (R Z5060 u20 20) u84 84),(R Z6837 u94 94)⟩,⟨(R u88 Z1222 88),(R Z2803 u102 102),(R (R Z5525 u42 42) u106 106),(R (R Z7247 u82 82) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7290 u82 82),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u88 Z1232 88),(R u63 Z2826 63),(R (R Z5591 u42 42) u106 106)⟩,⟨Z268,(R Z1494 u94 94),Z3196,Z6139⟩,⟨(R u107 (R u79 Z551 79) 107),(R u38 Z1933 38),Z3585,Z6563⟩,⟨(R u112 (R u79 Z788 79) 112),(R u113 Z2530 113),(R (R Z5072 u20 20) u84 84),Z6846⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7763,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1286 u81 81),(R u104 Z2897 104),Z5982⟩,⟨(R u79 Z340 79),Z1520,(R u127 Z3254 127),(R Z6222 u82 82)⟩,⟨(R u79 Z648 79),(R u112 (R u104 Z2076 104) 112),Z3670,Z6626⟩,⟨(R Z969 u81 81),(R u113 Z2570 113),(R (R Z5222 u20 20) u84 84),(R Z6915 u82 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1324,Z2965,Z6030⟩,⟨(R u104 Z394 104),(R (R Z1655 u94 94) u128 128),Z3393,(R Z6306 u94 94)⟩,⟨Z715,Z2327,Z3813,Z6723⟩,⟨Z1082,(R (R Z2696 u84 84) u100 100),(R (R (R (R Z5285 u20 20) u42 42) u84 84) u106 106),(R Z7050 u82 82)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1392 u123 123),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),Z6087⟩,⟨(R u65 Z449 65),(R u44 (R u36 Z1833 36) 44),Z3493,(R Z6503 u94 94)⟩,⟨(R u79 Z745 79),(R u112 Z2377 112),Z3875,(R Z6762 u82 82)⟩,⟨(R Z1154 u24 24),Z2753,Z5392,Z7149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7641 u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1236,(R u127 Z2841 127),(R (R Z5737 u42 42) u106 106)⟩,⟨Z285,Z1501,Z3208,(R Z6170 u82 82)⟩,⟨(R u12 Z579 12),(R u38 Z1943 38),Z3614,Z6579⟩,⟨(R (R Z885 u17 17) u20 20),Z2541,(R (R Z5120 u42 42) u106 106),Z6861⟩⟩,⟨⟨(R u65 Z68 65),Z1293,Z2912,Z5990⟩,⟨Z349,Z1553,(R u63 Z3266 63),Z6242⟩,⟨Z677,(R (R (R Z2107 u33 33) u42 42) u43 43),Z3697,Z6691⟩,⟨(R Z1045 u17 17),(R u49 Z2598 49),(R (R (R (R Z5228 u20 20) u42 42) u84 84) u106 106),Z6972⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1339 u82 82) u94 94),(R Z2990 u42 42),Z6042⟩,⟨(R u1 Z414 1),(R (R (R Z1762 u97 97) u100 100) u106 106),Z3399,(R Z6406 u94 94)⟩,⟨(R Z722 u94 94),Z2331,Z3830,Z6730⟩,⟨Z1086,(R u49 Z2713 49),(R (R Z5311 u20 20) u84 84),Z7106⟩⟩,⟨⟨(R u65 Z226 65),(R u12 Z1400 12),(R u127 Z3151 127),Z6095⟩,⟨(R u12 Z471 12),(R u38 Z1873 38),Z3517,(R Z6526 u94 94)⟩,⟨(R u79 Z751 79),(R u63 (R u15 Z2417 15) 63),Z3885,Z6821⟩,⟨(R u88 Z1162 88),(R u38 Z2773 38),Z5420,(R (R Z7191 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z7665,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R Z1257 u17 17),(R u127 Z2850 127),Z5895⟩,⟨(R Z296 u102 102),Z1510,(R (R Z3225 u94 94) u128 128),(R (R Z6190 u82 82) u94 94)⟩,⟨(R u12 Z586 12),(R Z2002 u40 40),Z3618,Z6595⟩,⟨Z917,(R u49 Z2546 49),(R (R Z5196 u20 20) u84 84),(R Z6890 u94 94)⟩⟩,⟨⟨(R u1 Z92 1),Z1297,(R u49 Z2930 49),Z5999⟩,⟨(R (R Z377 u24 24) u40 40),(R u127 (R u79 Z1589 79) 127),Z3318,Z6255⟩,⟨Z689,(R (R Z2134 u97 97) u106 106),Z3742,Z6706⟩,⟨Z1052,(R u113 Z2624 113),(R (R Z5236 u20 20) u84 84),Z6992⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z1350,(R u124 Z3002 124),(R Z6058 u94 94)⟩,⟨(R u1 Z426 1),(R (R Z1814 u97 97) u100 100),Z3446,Z6454⟩,⟨(R u15 Z732 15),(R Z2343 u111 111),Z3845,Z6738⟩,⟨Z1096,(R u113 Z2731 113),Z5316,(R Z7120 u94 94)⟩⟩,⟨⟨(R u65 Z237 65),(R u124 Z1424 124),(R u127 Z3166 127),Z6106⟩,⟨(R Z506 u76 76),(R (R Z1918 u97 97) u102 102),Z3536,Z6539⟩,⟨(R u15 (R u12 Z759 12) 15),(R u49 Z2510 49),Z4794,(R Z6830 u94 94)⟩,⟨(R u88 Z1212 88),(R Z2800 u102 102),Z5509,(R (R Z7227 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7732 u94 94),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1267,(R (R Z2883 u24 24) u40 40),Z5959⟩,⟨(R u15 Z308 15),Z1515,(R u63 Z3238 63),(R Z6202 u82 82)⟩,⟨(R u15 Z634 15),(R u104 Z2009 104),Z3644,Z6618⟩,⟨(R (R Z964 u81 81) u84 84),(R u49 Z2550 49),(R (R Z5207 u20 20) u84 84),Z6899⟩⟩,⟨⟨(R u65 Z117 65),Z1307,(R u113 Z2947 113),Z6019⟩,⟨(R u104 (R u88 Z389 88) 104),Z1619,Z3366,Z6279⟩,⟨Z702,(R (R (R (R u107 Z2240 107) u108 108) u111 111) u123 123),Z3765,(R Z6714 u82 82)⟩,⟨(R Z1074 u81 81),(R Z2645 u123 123),(R (R Z5253 u20 20) u84 84),Z7031⟩⟩,⟨⟨(R u1 Z199 1),Z1369,(R u124 Z3112 124),Z6067⟩,⟨(R u65 Z440 65),(R u44 (R u36 Z1826 36) 44),Z3467,(R Z6494 u94 94)⟩,⟨(R u15 Z741 15),Z2348,Z3854,(R (R Z6753 u82 82) u94 94)⟩,⟨(R (R Z1127 u82 82) u94 94),(R u113 Z2739 113),Z5335,Z7129⟩⟩,⟨⟨(R u38 Z256 38),Z1452,Z3190,Z6130⟩,⟨(R Z510 u106 106),(R u38 Z1929 38),Z3557,Z6555⟩,⟨(R u15 (R u12 Z764 12) 15),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z5061 u20 20) u84 84),(R Z6838 u94 94)⟩,⟨(R u88 Z1223 88),(R Z2804 u102 102),Z5531,(R Z7248 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z7292 u82 82),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u88 (R Z1233 u84 84) 88),(R u127 Z2834 127),(R (R Z5601 u42 42) u106 106)⟩,⟨Z275,(R Z1495 u94 94),Z3197,Z6155⟩,⟨(R u79 Z555 79),(R u38 Z1934 38),Z3598,Z6566⟩,⟨(R u79 Z792 79),(R u113 Z2531 113),Z5076,Z6853⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7766,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1287 u81 81),(R u88 Z2898 88),Z5983⟩,⟨(R u79 Z341 79),Z1521,(R u127 Z3256 127),(R Z6226 u82 82)⟩,⟨(R u79 Z660 79),(R u104 (R (R Z2079 u100 100) u102 102) 104),Z3680,Z6627⟩,⟨Z1023,(R u113 Z2572 113),(R (R Z5223 u20 20) u84 84),(R Z6935 u94 94)⟩⟩,⟨⟨(R u65 Z129 65),Z1330,(R Z2987 u60 60),(R Z6034 u82 82)⟩,⟨(R u104 (R u88 Z395 88) 104),(R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106),Z3394,Z6310⟩,⟨(R Z718 u94 94),Z2328,Z3823,Z6727⟩,⟨Z1083,Z2700,(R (R (R (R Z5293 u20 20) u42 42) u84 84) u106 106),(R Z7052 u82 82)⟩⟩,⟨⟨Z218,(R Z1393 u123 123),(R (R u124 (R Z3123 u108 108) 124) u128 128),Z6090⟩,⟨(R u65 Z450 65),(R u36 Z1834 36),Z3495,(R Z6519 u94 94)⟩,⟨(R u79 Z747 79),(R u112 Z2378 112),Z3880,(R Z6763 u82 82)⟩,⟨(R u88 Z1156 88),(R u38 Z2767 38),(R (R Z5402 u42 42) u106 106),Z7150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7643,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1247,(R u127 Z2846 127),(R (R Z5818 u42 42) u106 106)⟩,⟨Z287,Z1503,Z3209,(R Z6174 u82 82)⟩,⟨(R u44 (R u12 Z580 12) 44),(R u38 Z1944 38),Z3615,Z6587⟩,⟨(R (R Z886 u17 17) u20 20),(R u49 Z2542 49),(R (R Z5193 u20 20) u84 84),Z6881⟩⟩,⟨⟨(R u65 Z70 65),Z1294,(R u49 Z2920 49),Z5991⟩,⟨Z353,(R u63 (R u15 Z1563 15) 63),(R u63 Z3268 63),Z6246⟩,⟨Z683,(R (R Z2108 u33 33) u42 42),Z3704,Z6695⟩,⟨(R Z1046 u17 17),(R u49 Z2610 49),(R (R Z5230 u20 20) u84 84),Z6974⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z2991 u42 42) u60 60),Z6043⟩,⟨(R u1 Z415 1),(R (R (R Z1763 u97 97) u102 102) u106 106),Z3405,Z6410⟩,⟨(R Z723 u94 94),Z2338,Z3831,(R Z6731 u82 82)⟩,⟨Z1093,(R u49 Z2718 49),Z5313,Z7108⟩⟩,⟨⟨(R u65 Z227 65),(R u12 Z1406 12),(R u127 Z3152 127),Z6098⟩,⟨(R Z484 u42 42),(R u38 Z1881 38),Z3521,Z6534⟩,⟨(R u79 Z752 79),(R u63 (R u15 Z2421 15) 63),(R (R Z4761 u42 42) u106 106),Z6825⟩,⟨Z1181,Z2775,(R (R Z5424 u42 42) u106 106),(R Z7200 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7688 u94 94),Z35,Z35⟩,(R Z1259 u17 17),(R u127 Z2852 127),Z5915⟩,⟨(R Z297 u102 102),Z1512,(R (R Z3226 u94 94) u128 128),(R Z6194 u82 82)⟩,⟨Z618,(R u104 Z2004 104),Z3619,Z6599⟩,⟨Z934,(R u49 Z2547 49),(R (R Z5197 u20 20) u84 84),Z6891⟩⟩,⟨⟨(R u1 Z104 1),Z1298,(R u49 Z2932 49),Z6007⟩,⟨(R (R Z378 u24 24) u40 40),(R u127 (R u79 Z1595 79) 127),Z3320,Z6262⟩,⟨Z690,(R u107 Z2230 107),Z3749,Z6707⟩,⟨(R Z1070 u81 81),(R u113 Z2632 113),(R (R Z5246 u20 20) u84 84),Z6998⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z1355,(R u124 Z3004 124),(R Z6059 u94 94)⟩,⟨Z429,(R u44 (R u36 Z1820 36) 44),Z3456,Z6455⟩,⟨(R u15 Z734 15),(R Z2344 u111 111),Z3847,Z6744⟩,⟨(R u88 Z1105 88),(R u113 Z2732 113),Z5327,(R Z7125 u94 94)⟩⟩,⟨⟨(R u65 Z238 65),(R u124 Z1427 124),Z3175,Z6110⟩,⟨(R (R Z507 u76 76) u106 106),(R (R Z1919 u97 97) u102 102),Z3542,Z6546⟩,⟨(R u15 Z760 15),(R u49 Z2511 49),(R (R Z5057 u20 20) u84 84),(R Z6835 u94 94)⟩,⟨(R u88 Z1216 88),Z2801,Z5510,(R Z7236 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7738,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1282 u81 81),(R u104 Z2888 104),(R Z5962 u82 82)⟩,⟨(R u15 Z309 15),Z1516,(R u63 Z3241 63),(R Z6203 u82 82)⟩,⟨Z643,(R Z2029 u111 111),Z3651,Z6619⟩,⟨(R (R Z965 u81 81) u84 84),(R u49 Z2551 49),(R (R Z5208 u20 20) u84 84),(R Z6902 u82 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1308,(R u113 Z2955 113),Z6022⟩,⟨(R u88 Z391 88),(R Z1630 u24 24),Z3375,Z6282⟩,⟨Z706,Z2295,Z3774,(R Z6720 u94 94)⟩,⟨(R Z1075 u81 81),(R (R Z2669 u20 20) u60 60),(R (R Z5255 u20 20) u84 84),Z7034⟩⟩,⟨⟨(R u1 Z200 1),Z1375,(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),Z6070⟩,⟨(R u65 Z441 65),(R u44 (R u36 Z1827 36) 44),Z3488,(R Z6495 u94 94)⟩,⟨(R u79 Z742 79),(R u38 Z2357 38),Z3861,(R Z6754 u82 82)⟩,⟨Z1141,(R u113 Z2743 113),Z5340,Z7134⟩⟩,⟨⟨(R u38 Z262 38),Z1491,Z3192,Z6131⟩,⟨(R (R Z511 u76 76) u106 106),(R u38 Z1930 38),Z3559,Z6558⟩,⟨(R u15 Z766 15),(R u113 Z2525 113),(R (R Z5062 u20 20) u84 84),Z6839⟩,⟨(R u88 Z1224 88),(R Z2805 u102 102),(R (R Z5535 u42 42) u106 106),(R Z7254 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13274 ok13274)
