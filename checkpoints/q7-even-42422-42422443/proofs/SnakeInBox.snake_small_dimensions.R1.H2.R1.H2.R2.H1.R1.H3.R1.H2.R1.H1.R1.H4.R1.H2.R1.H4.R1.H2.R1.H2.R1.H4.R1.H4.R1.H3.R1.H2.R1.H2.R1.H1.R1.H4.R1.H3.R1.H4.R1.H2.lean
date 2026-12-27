import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s30173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 7674755362948341383224) (lf 57349)) (node (lf 10805813393) (lf 1117024659922944112) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 123159664394326) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 1044943978019749958) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3342681) (lf 7969930299621600002122) (lf 5033271307)) (node (lf 4094009357) (lf 9150548910053085855760) (lf 4094009357) (lf 4094009357)) (node (lf 132506252353681) (lf 1004421473286946824) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880275) (lf 6936642381429482881036) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570224147) (lf 878307490117713936) (lf 5570224147) (lf 5570224147)) (node (lf 31339772698647) (lf 8855220876281263800364) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777879) (lf 1004418175557320724) (lf 1777879) (lf 1777879)) (node (lf 9187586568371679461560) (lf 9003001976861882023948) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361555) (lf 119859854393396) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 1135009369000722484) (lf 68723839311917) (lf 68723839311917)) (node (lf 9445746397716005126304) (lf 1004423675128807474) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658034801) (lf 7674692302657953431590) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335443) (lf 3506487) (lf 7674728343549600366652) (lf 1335443)) (node (lf 1315106070263595012) (lf 8855211853688846254096) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1712331) (lf 8265123242996786741326) (lf 1712331) (lf 1712331)) (node (lf 2072811) (lf 1044957722653294666) (lf 2072811) (lf 2072811))) (node (node (lf 9887652997286160605194) (lf 3195235) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 855780147877691534) (lf 7084333436405832597532) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564352197) (lf 860290892316508172) (lf 14564352197) (lf 14564352197)) (node (lf 139104933028069) (lf 7674611223571009454092) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1243022085866012676) (lf 89620667072540) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1515577) (lf 105564659515436) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1004411579695415334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 6936804515414115024916) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 1135007172595253302) (lf 51129237020685) (lf 51129237020685)) (node (lf 864795044787617948) (lf 1008923970718318644) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990887) (lf 1044940129259290680) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 7453331375972059414570) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 7969930291925018607676) (lf 10000375941)) (node (lf 15637880969) (lf 927820693310439440) (lf 15637880969) (lf 15637880969)) (node (lf 1810573) (lf 122604673818632) (lf 1810573) (lf 1810573)) (node (lf 7449960527) (lf 1098992666073096272) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723147) (lf 3342709) (lf 5301723147) (lf 5301723147)) (node (lf 1369155862459154448) (lf 9297996768450533867548) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 14832672917) (lf 1004418175020449804) (lf 14832672917) (lf 14832672917)) (node (lf 16577650871) (lf 9002839847275296391180) (lf 16577650871) (lf 16577650871))) (node (node (lf 1761431) (lf 1135014318951071772) (lf 1761431) (lf 1761431)) (node (lf 33539064487979) (lf 8855419034664868462636) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843421) (lf 1004403883382341674) (lf 1843421) (lf 1843421)) (node (lf 141304224522429) (lf 7305793440084505690132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414157133615939732) (lf 1008911880586788928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 105565599039546) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908965) (lf 1044957721713770556) (lf 1908965) (lf 1908965)) (node (lf 3178765) (lf 7969822200036403380274) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 7969930296323065118788) (lf 13355901063)) (node (lf 129205167038635) (lf 9150449830861283524624) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125265038) (lf 860285394489851912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194321) (lf 8117197971152999383048) (lf 16175194321) (lf 16175194321))) (node (node (lf 1140957193) (lf 3359103) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864371) (lf 8265105201110486532124) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151174) (lf 1004400583371014164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 7969885229540465754124) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563844233) (lf 107214061076526) (lf 14563844233) (lf 14563844233)) (node (lf 9224227823600260169882) (lf 8265006131814288850990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 1044957720505810986) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 7969930269934786052116) (lf 2105535) (lf 2105535))) (node (node (lf 1269903) (lf 1080977171206242382) (lf 1269903) (lf 1269903)) (node (lf 178127595151426) (lf 8855365002464456196160) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040911047) (lf 1004421477313478724) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 9003056040948131495986) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155659) (lf 3326257) (lf 9002920936257845018680) (lf 155659)) (node (lf 1581217) (lf 1135043458626453624) (lf 1581217) (lf 1581217)) (node (lf 50033081278475) (lf 123159932829786) (lf 50033081278475) (lf 50033081278475)) (node (lf 13355992209000575352874) (lf 936859785985917002) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 11476770955) (lf 3178845) (lf 9002956974950468698186) (lf 11476770955)) (node (lf 12684992653) (lf 9298167898639304491024) (lf 12684992653) (lf 12684992653)) (node (lf 12470512453668972421186) (lf 1098983321566609416) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 7748299120674179547148) (lf 16309182643) (lf 16309182643))) (node (node (lf 82814444134824463330082835) (lf 963859940119330832) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855654) (lf 837764092583641132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843417) (lf 1098983322371915796) (lf 1843417) (lf 1843417)) (node (lf 8389615707) (lf 7305676346494193844244) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 138549404860468) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1135012667535654964) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 1099000916571226162) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 9002920926362240368678) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 9002893916859104002108) (lf 1409359877)) (node (lf 1324114369164197927) (lf 6715398548333900709904) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1810635) (lf 9298239990318203011150) (lf 1810635) (lf 1810635)) (node (lf 1974501) (lf 945870283775557712) (lf 1974501) (lf 1974501))) (node (node (lf 95118293049483) (lf 3211625) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 837755296490618908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482323) (lf 882782499154460684) (lf 16443482323) (lf 16443482323)) (node (lf 2023543) (lf 9002776796880513089548) (lf 2023543) (lf 2023543))) (node (node (lf 1220755) (lf 878304192388087836) (lf 1220755) (lf 1220755)) (node (lf 66524816023605) (lf 9298023798844391161900) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057755) (lf 1004418176765280294) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084797) (lf 7748461254658811691028) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736280084) (lf 927848738104918074) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135011022429847708) (lf 1135039055815114804) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925315) (lf 882810542942093372) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 9002857878166480322602) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 9002956967253887303740) (lf 1006706695)) (node (lf 127555698213000) (lf 1134986279256490000) (lf 127555698213000) (lf 127555698213000)) (node (lf 61028331806795) (lf 122608834625599) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194319) (lf 1044957723190165586) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3424633) (lf 9731956871) (lf 9731956871)) (node (lf 11289920813158069854226) (lf 9298023790048298139676) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 990910679371776148) (lf 1004423672578670604) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 66528440393785) (lf 7674692288364302270476) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429642887) (lf 837764099630121004) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 9150593961442522431532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304989) (lf 1004410480452206634) (lf 15101304989) (lf 15101304989)) (node (lf 16980353213) (lf 7453376399873705295892) (lf 16980353213) (lf 16980353213))) (node (node (lf 270363) (lf 1135012670153392192) (lf 270363) (lf 270363)) (node (lf 1153027620231151776) (lf 131953878499386) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876165) (lf 1004411581708681284) (lf 1876165) (lf 1876165)) (node (lf 3293453) (lf 9002857882564526833714) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188959098322862084) (lf 3293521) (lf 8117540277710028996676) (lf 1188959098322862084)) (node (lf 8633913991695816810658) (lf 119856431841296) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750412305) (lf 860290892048072712) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731804368) (lf 9002812823478508863496) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (node (lf 64324987412501) (lf 9150566931048665137180) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 1004406080929234964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 7748542315054057996300) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14564139169) (lf 927848737299611694) (lf 14564139169) (lf 14564139169)) (node (lf 35738222026781) (lf 113261375242286) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313305) (lf 1004403883919212594) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056383) (lf 8117540251321749930004) (lf 2056383) (lf 2056383))) (node (node (lf 1564823) (lf 981902379597906006) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 9150548936441364922432) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 1044942878508122180) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 8560136028093227171896) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 9002947957855609290808) (lf 1597573)) (node (lf 15101075617) (lf 9150287701274697891856) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 131956428636256) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925291) (lf 1004418179181199434) (lf 1925291) (lf 1925291))) (node (node (lf 13624369291) (lf 3375457) (lf 7969939310119389642832) (lf 13624369291)) (node (lf 7449468971) (lf 6420241642551826022428) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 1004384090159480844) (lf 14698602707) (lf 14698602707)) (node (lf 68727329300533) (lf 6789149493632830849036) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1008900880973856812) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 1004400584578973734) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255135803) (lf 6789203541226405904404) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 13087719478) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472891) (lf 15033172020) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 1004410481391730744) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 6936777505910978658346) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 106501) (lf 3375425) (lf 7969885255928744820796) (lf 106501)) (node (lf 11745419399) (lf 8264925050528321617936) (lf 11745419399) (lf 11745419399)) (node (lf 1712325) (lf 8855446079352376918102) (lf 1712325) (lf 1712325)) (node (lf 2072805) (lf 972891875097378896) (lf 2072805) (lf 2072805))) (node (node (lf 10537279629) (lf 3506539) (lf 10537279629) (lf 10537279629)) (node (lf 4362461201) (lf 981870486713958428) (lf 4362461201) (lf 4362461201)) (node (lf 16443400341) (lf 909832137485139980) (lf 16443400341) (lf 16443400341)) (node (lf 16712130803) (lf 9002812825677532119052) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 10537312389) (lf 10537312389)) (node (lf 1515703) (lf 123156845821996) (lf 1515703) (lf 1515703)) (node (lf 1567320846489067610) (lf 1004423674323501094) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 14020102025499227619388) (lf 7231970434992514236436) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 86322065875085) (lf 1080966176089964602) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 8855301946572114755638) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 891817742196850748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 8117504234619358806058) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 9003002003250161090620) (lf 4764917767)) (node (lf 32438747504683) (lf 8855256889685120040976) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435743043599) (lf 860264503768612872) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 1044957723592818776) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3187075) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 123155772080156) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269854576788) (lf 1098983321835044876) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66528306077753) (lf 8560136003903971360780) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14563860629) (lf 13087637548) (lf 14563860629) (lf 14563860629)) (node (lf 103916399648923) (lf 837765192095268910) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353181) (lf 1004413778987139114) (lf 16980353181) (lf 16980353181)) (node (lf 1007727) (lf 8117459186528457113620) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 15033983072) (lf 188431) (lf 188431)) (node (lf 581699) (lf 113262583201856) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 936856487451033668) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 7748542335944778924082) (lf 3277077) (lf 3277077)))) (node (node (node (lf 145136608681990) (lf 3277139) (lf 9002920943954426413126) (lf 145136608681990)) (node (lf 1417261) (lf 138548129792016) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756624) (lf 1004410478170505224) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852679219) (lf 7674692286165279014920) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674566190327676371080) (lf 878287698908119056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864341) (lf 9298239962830412316700) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1004411578487455764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 7969930265536739541004) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972878685320429716) (lf 1116999921649516590) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723570860085) (lf 8855364992568851546158) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095537232) (lf 1004410480989077554) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1958111) (lf 6936741474914936373286) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 1135024766928781398) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 9298239982621621616704) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098150) (lf 1098986069003329604) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3309861) (lf 7969876246530466807864) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 8560262128882793775160) (lf 1597575)) (node (lf 160532187676676) (lf 7084324422609508073488) (lf 160532187676676) (lf 160532187676676)) (node (lf 13893197963) (lf 138554572243056) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 990902975072010314) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 3490145) (lf 8560262142076933308496) (lf 24740957921293)) (node (lf 96218744414351) (lf 8264916049926136627228) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 860285394758287372) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781798452) (lf 7969741114352389636108) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7748434236364146507923) (lf 1116999919636250640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9150404810258172526636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104575551798932480008470554) (lf 1004406082137194534) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598971) (lf 7674647256766074994708) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069837) (lf 1008913531129298998) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557073053) (lf 981897974504865844) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990885) (lf 1004418177973239864) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 7748461266753439596586) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 565253) (lf 3522881) (lf 7748542341442337062972) (lf 565253)) (node (lf 8486322024707295297670) (lf 819734300642934800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712269) (lf 9298276025712291807322) (lf 1712269) (lf 1712269)) (node (lf 1135039063198040236) (lf 1004423677142073424) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 6346382602072256233604) (lf 3178869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583834157) (lf 7084369465202851627036) (lf 7583834157) (lf 7583834157)) (node (lf 16443449541) (lf 936825694683004940) (lf 16443449541) (lf 16443449541)) (node (lf 16577880279) (lf 7674674273965792755724) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 1080971123422527516) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 8043708252224643252268) (lf 16711688377) (lf 16711688377)) (node (lf 1810651) (lf 1099000915765919782) (lf 1810651) (lf 1810651)) (node (lf 16980599029) (lf 7969840197942238478356) (lf 16980599029) (lf 16980599029))) (node (node (lf 103914386137229) (lf 1135014320964337722) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 136351656640566) (lf 1564855) (lf 1564855)) (node (lf 860261) (lf 1004418178241675324) (lf 860261) (lf 860261)) (node (lf 3227913) (lf 7231952437086679138354) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 7969885260326791331908) (lf 13355786375)) (node (lf 102816082665643) (lf 105562780467216) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858300615) (lf 860278797419986952) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 1099000919389798492) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 1089973376418857106) (lf 7896134290838605381660) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106587159) (lf 1004393986301149204) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950943320) (lf 7969876222341210996748) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10805747849) (lf 1080958479508570156) (lf 10805747849) (lf 10805747849)) (node (lf 7010609527555859234970) (lf 7084369475098456277038) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 1004418177033715754) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 7969903248337021779988) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 16913031292) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 131954281152576) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 945863686705791044) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 9002947954557074407474) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122437) (lf 3490135) (lf 9002947965552190685254) (lf 1122437)) (node (lf 4094009387) (lf 9298086833846011674640) (lf 4094009387) (lf 4094009387)) (node (lf 132505178595473) (lf 1004413776705437704) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 7969930263337716285448) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155217544) (lf 107212047810576) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7852171285) (lf 6862972516317008347180) (lf 7852171285) (lf 7852171285)) (node (lf 189122443157590) (lf 936830091722743828) (lf 189122443157590) (lf 189122443157590)) (node (lf 136904835801273) (lf 8117513225325939146764) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 105564055535668) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 9298239972726016966702) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709622460577) (lf 936846585403932722) (lf 123709622460577) (lf 123709622460577)) (node (lf 8658067577) (lf 6936804525309719674918) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346513) (lf 1080987066810892384) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 131955220676686) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145189) (lf 1004417079401119814) (lf 16175145189) (lf 16175145189)) (node (lf 3309863) (lf 7748524324844804292664) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 7748542339243313807416) (lf 90117)) (node (lf 12953329821) (lf 1117024662070427760) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 131955757547606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 1044957722384859206) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033517067) (lf 3359067) (lf 9002947967751213940810) (lf 5033517067)) (node (lf 103915460059277) (lf 9150566924451595370512) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080987069898670224) (lf 1004423672310235144) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880243) (lf 7305577262904345001996) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422773267) (lf 10939924496) (lf 3422773267) (lf 3422773267)) (node (lf 65424767508519) (lf 9150368781461153497132) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 1004421474092253204) (lf 15101272279) (lf 15101272279)) (node (lf 9445854497302006923448) (lf 7453232284685629177876) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537361547) (lf 123158389325876) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 12885426228) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397715736690848) (lf 1044940128856637490) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 8658034785) (lf 8117414160427787976742) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597587) (lf 3522871) (lf 7748515319844572790844) (lf 1597587)) (node (lf 1368103) (lf 9150359758868735950864) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 9150593980134220103758) (lf 14832722117) (lf 14832722117)) (node (lf 16980467885) (lf 1098989367538212938) (lf 16980467885) (lf 16980467885))) (node (node (lf 9887652997285959254020) (lf 3309923) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 95667980976156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443449555) (lf 846753702135431180) (lf 16443449555) (lf 16443449555)) (node (lf 16980582645) (lf 7748398199865981878284) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836931262867980292) (lf 107212853116956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 7896071249239915102252) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 1004413778718703654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 7305739396888977145876) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 1135014320695902262) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730668) (lf 1008926169741606964) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892547) (lf 1044957721445335096) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 7674692304856976687146) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 8117504244514963456060) (lf 13221666949)) (node (lf 12349390984) (lf 963849490866274320) (lf 12349390984) (lf 12349390984)) (node (lf 990906280788394124) (lf 122605479125012) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7449731119) (lf 1099000918584492112) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3252619) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 16443482261) (lf 972854491702034444) (lf 16443482261) (lf 16443482261)) (node (lf 9150697582724241866934) (lf 7231970430594467725324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 94568939159596) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 9150566939844758159404) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980386013) (lf 860290894329774122) (lf 16980386013) (lf 16980386013)) (node (lf 16980549853) (lf 7748515297854340235284) (lf 16980549853) (lf 16980549853))) (node (node (lf 8117414157133615939724) (lf 1080969474624847936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 7896071256936496496698) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443580645) (lf 1099000917242314812) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 9002839868166017318962) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 8117504248913009967172) (lf 13356032135)) (node (lf 102816082649227) (lf 9298023783451228373008) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1004400582565707784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 6567707497755597504520) (lf 17248952553) (lf 17248952553))) (node (node (lf 44531361882121) (lf 3383707) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074931) (lf 9298122869240100470812) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038939215151126) (lf 860288693830090772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955257345633878072) (lf 8117459182130410602508) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14564139157) (lf 878307492130979886) (lf 14564139157) (lf 14564139157)) (node (lf 1548349) (lf 8855301942174068244526) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 1098983323848310826) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 8117504222524730900500) (lf 2056439) (lf 2056439))) (node (node (lf 1564827) (lf 1080977173353726030) (lf 1564827) (lf 1564827)) (node (lf 178125514752004) (lf 8043744292016778559552) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040911015) (lf 990899682979577924) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 7674692312553558081592) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162419) (lf 7748569360841078079544) (lf 9518817189505810874372)) (node (lf 1843361) (lf 702640710196887568) (lf 1843361) (lf 1843361)) (node (lf 12175328519692063694914) (lf 131956025983066) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1958123) (lf 936859779543466058) (lf 1958123) (lf 1958123))) (node (node (lf 13624254603) (lf 3244381) (lf 8117540281008563880010) (lf 13624254603)) (node (lf 103365704237196) (lf 9150666003643397701648) (lf 103365704237196) (lf 103365704237196)) (node (lf 12470404365078690807826) (lf 1099000913752653832) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9224480056519836713138) (lf 7969660049559096819724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 864785690750517292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040025) (lf 1099000914557960212) (lf 2040025) (lf 2040025)) (node (lf 8389615675) (lf 7674611227969055965204) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 138551552344116) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 13825065012) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 860290895269298232) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 7748569350945473429542) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 73733) (lf 3506491) (lf 7453376421863937851452) (lf 73733)) (node (lf 1324114368627269638) (lf 7084333429808762830864) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14832722061) (lf 8265123247394833252438) (lf 14832722061) (lf 14832722061)) (node (lf 2072817) (lf 945870277333106768) (lf 2072817) (lf 2072817))) (node (node (lf 10537246859) (lf 3309929) (lf 10537246859) (lf 10537246859)) (node (lf 4362461229) (lf 864776894657495068) (lf 4362461229) (lf 4362461229)) (node (lf 14832787605) (lf 1004410478438940684) (lf 14832787605) (lf 14832787605)) (node (lf 8121147479) (lf 6789203536828359393292) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 864780749122306076) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 113261241024556) (lf 12953526455) (lf 12953526455)) (node (lf 53332555816989) (lf 972882534013272102) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727731888189) (lf 7969822183543728963604) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 85837127663781805736280076) (lf 963877535123947578) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898615964) (lf 102266795671606) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1925283) (lf 882808887433527356) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 9002902914162754109482) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 8117540273311982485564) (lf 1543577607)) (node (lf 127555698213000) (lf 7084369458605781860368) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535523139599) (lf 122609103093823) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194287) (lf 1098993765584617535) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3449251) (lf 11745239183) (lf 11745239183)) (node (lf 11289920815357093109778) (lf 113260167282716) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1098999269854691476) (lf 1044940126306500620) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 70926621122665) (lf 7748479264659274694668) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429905047) (lf 878304193461829676) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 9298167914032467279916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072797) (lf 891817740988891178) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345000124) (lf 7674737328758622568468) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270359) (lf 13826023502) (lf 270359) (lf 270359)) (node (lf 1153027620231119008) (lf 136351925076026) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 909834889686761540) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 7969876243231931924530) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188959098322862084) (lf 3342673) (lf 9002983993249698086980) (lf 1188959098322862084)) (node (lf 8633859947400709554314) (lf 123154966773776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434513) (lf 1004406080123928584) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 7969822176946659196936) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 3506559) (lf 88520417976457) (lf 88520417976457)) (node (lf 4094107701) (lf 9298140883638609985564) (lf 4094107701) (lf 4094107701)) (node (lf 8191327264458147414166) (lf 882810540257738772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283625) (lf 7969903243938975268876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14564139145) (lf 963877534318641198) (lf 14564139145) (lf 14564139145)) (node (lf 68723839311931) (lf 123156980039726) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555800609) (lf 860290894866645042) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023663) (lf 9002983966861419020308) (lf 2023663) (lf 2023663))) (node (node (lf 1826967) (lf 1008923977362178134) (lf 1826967) (lf 1826967)) (node (lf 1613957) (lf 8855446067257749012544) (lf 1613957) (lf 1613957)) (node (lf 13282196226605860044900) (lf 1044942872669577284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195173) (lf 9002857885863061717048) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 7969939296925250109496) (lf 1138823)) (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 136354475212896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 972888576092618815) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3408225) (lf 8117513262709334491216) (lf 13624500363)) (node (lf 3154436111) (lf 774704901304713244) (lf 3154436111) (lf 3154436111)) (node (lf 16309215443) (lf 1004393985764278284) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 6936723446222775697420) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 1135001672419278892) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978123) (lf 860288695038050342) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 6936777493816350752788) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 927848737836482614) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 16107044916) (lf 103916399599773) (lf 103916399599773)) (node (lf 13060808272824844976194) (lf 1004411580903374904) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050817) (lf 6936804527508742930474) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 8560181066288524214332) (lf 4630618117)) (node (lf 15503581351) (lf 8855220860888101011472) (lf 15503581351) (lf 15503581351)) (node (lf 14027366541) (lf 9150593984532266614870) (lf 14027366541) (lf 14027366541)) (node (lf 16980418733) (lf 1004421478118785104) (lf 16980418733) (lf 16980418733))) (node (node (lf 11611021453) (lf 3285391) (lf 11611021453) (lf 11611021453)) (node (lf 7583834159) (lf 1008892084880834588) (lf 7583834159) (lf 7583834159)) (node (lf 14832836805) (lf 909804096918732812) (lf 14832836805) (lf 14832836805)) (node (lf 16712130791) (lf 6936804511016068513804) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 981891931620196380) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 131952938975276) (lf 16711622839) (lf 16711622839)) (node (lf 1567305453124927516) (lf 1044940128051331110) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672658288700) (lf 7305757411287486660628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186381) (lf 1080971125435793466) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 113261912113206) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1004411581171810364) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 9002956957358282653738) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 9003056046445689634876) (lf 4765048839)) (node (lf 25841543503883) (lf 9150404794865009737744) (lf 25841543503883) (lf 25841543503883)) (node (lf 100949364644900102929465358) (lf 1004379691844468744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 1099000919121363032) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 837769598262853778) (lf 131951865233436) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 1098955282677751820) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 9002857861673805905932) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416376969) (lf 981891932693938220) (lf 12416376969) (lf 12416376969)) (node (lf 138001394393267) (lf 864786790262145070) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 936853737262678058) (lf 1826911) (lf 1826911)) (node (lf 1007679) (lf 9002902902068126203924) (lf 1007679) (lf 1007679))) (node (node (lf 86441664369572614215221262) (lf 16107462768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 117660629778496) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 936856481008582724) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 9002920932959310135346) (lf 3293461) (lf 3293461)))) (node (node (node (lf 145136608681988) (lf 3293523) (lf 7748569368537659473990) (lf 145136608681988)) (node (lf 368683) (lf 7896134284241535614992) (lf 368683) (lf 368683)) (node (lf 15101206735) (lf 891817738707189768) (lf 15101206735) (lf 15101206735)) (node (lf 7986896979) (lf 8117414143935113560072) (lf 7986896979) (lf 7986896979))) (node (node (lf 936828446616682632) (lf 774708755769425936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094074901) (lf 9298275991627431346204) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 909808493555867668) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 8117504218126684389388) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972878684649324680) (lf 107214597963828) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 33539064438813) (lf 8855401021365870575662) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095537184) (lf 891817741525762098) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 6789203551122010554406) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 1008926176385433690) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 117661569302606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 1099000917779185732) (lf 16175145191) (lf 16175145191)) (node (lf 3326245) (lf 9002893914660080746552) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 9002983986652628320312) (lf 1204363)) (node (lf 160535408967724) (lf 94567664025616) (lf 160535408967724) (lf 160535408967724)) (node (lf 14698504331) (lf 138555109113976) (lf 14698504331) (lf 14698504331)) (node (lf 16980517099) (lf 1004423676739420234) (lf 16980517099) (lf 16980517099))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 9002983999846767853648) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 8855211860285916020764) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 801717705861644300) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250566708) (lf 6789167508031340363788) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1220629) (lf 1134996725959720976) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 7084387488397454164012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 882810541465698342) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 7748434233061047418900) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129505521685) (lf 1080963977066709046) (lf 51129505521685) (lf 51129505521685)) (node (lf 139101174472877) (lf 1008919572671742004) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876163) (lf 972882535221231672) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 7969822195638356869162) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 7969903270327254335548) (lf 9463472261)) (node (lf 12416508041) (lf 837748699420852240) (lf 12416508041) (lf 12416508041)) (node (lf 1810629) (lf 9150666047623862812768) (lf 1810629) (lf 1810629)) (node (lf 1957999) (lf 1044949475577888848) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 7583670289) (lf 100066027552796) (lf 7583670289) (lf 7583670289)) (node (lf 14564237461) (lf 1004417075508805644) (lf 14564237461) (lf 14564237461)) (node (lf 16577880247) (lf 7748461250260765179916) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237139) (lf 1116982328255512604) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 8265105209906579554348) (lf 16711688377) (lf 16711688377)) (node (lf 16980353243) (lf 860285396771553322) (lf 16980353243) (lf 16980353243)) (node (lf 16980598973) (lf 8117414150532183326740) (lf 16980598973) (lf 16980598973))) (node (node (lf 121508719730837) (lf 12886237248) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 138550679928886) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1004421476776607804) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 7305739413381651562546) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 9002902928456405270596) (lf 11208351879)) (node (lf 96218878664843) (lf 7896071233846752313360) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297862) (lf 1004393985495842824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584161873) (lf 1099005867393450088) (lf 7584161873) (lf 7584161873))) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 8043708243428550230044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426915254343) (lf 860280997248581652) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950943288) (lf 7453376395475658784780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416458901) (lf 1116987276527599660) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150620029098) (lf 102266258800686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 1004421475568648234) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 8117477200926966628372) (lf 2105591) (lf 2105591))) (node (node (lf 1564833) (lf 963883583041880142) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 136352327729216) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 945863680263340100) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 9002956961756329164850) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1187977) (lf 3539287) (lf 9002956972751445442630) (lf 1187977)) (node (lf 3020251149) (lf 8043744265628499492880) (lf 3020251149) (lf 3020251149)) (node (lf 16175079633) (lf 936853734980976648) (lf 16175079633) (lf 16175079633)) (node (lf 16846332147) (lf 8117504215927661133832) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 819744752043212816) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 7084333445201925619756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 189124053770326) (lf 936853735786283028) (lf 189124053770326) (lf 189124053770326)) (node (lf 9445854497302812360920) (lf 9002956940865608237068) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959660571) (lf 1597492) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 12214255668) (lf 35738221977629) (lf 35738221977629)) (node (lf 9445746397716005191888) (lf 1004417078058942514) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8658067569) (lf 7453313359374526644262) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830161) (lf 1080987068958376032) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 136353267253326) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712016101) (lf 1004418178912763974) (lf 16712016101) (lf 16712016101)) (node (lf 3326247) (lf 7969885253729721565240) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 7969903268128231079992) (lf 155653)) (node (lf 15100813469) (lf 1135039058432458864) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 136353804124246) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 1098987173548294214) (lf 8255266891) (lf 8255266891))) (node (node (lf 9597722763) (lf 3391835) (lf 7969939306820854759498) (lf 9597722763)) (node (lf 12684992683) (lf 8855446040869469945872) (lf 12684992683) (lf 12684992683)) (node (lf 1728595) (lf 1044940126038065160) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 7453151215494289850380) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570256915) (lf 13087408144) (lf 5570256915) (lf 5570256915)) (node (lf 30239992635415) (lf 9297942734051098345516) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 1004423673115541524) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 7674593213570546450452) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550643867) (lf 131952334995508) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 963875879145439284) (lf 33538661785629) (lf 33538661785629)) (node (lf 843877) (lf 1044957721042681906) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 9002857875967457067046) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7969876248729490063420) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 9297933711458680799248) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663173) (lf 9298167932724164952142) (lf 1663173) (lf 1663173)) (node (lf 1925293) (lf 1099000918181838922) (lf 1925293) (lf 1925293))) (node (node (lf 9887652997286160605188) (lf 3342691) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664260750) (lf 8855220867485170778140) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564352149) (lf 1004406080392364044) (lf 14564352149) (lf 14564352149)) (node (lf 16712114405) (lf 7969759128750899150860) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243022086335799300) (lf 878301993364799516) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 66524279136309) (lf 8855301941074556616748) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 1004417077253636134) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 7453313349478921994260) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 864793393975787578) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 1080983764853276724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892515) (lf 1098983324787834936) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 8117414162626811232298) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882786900221427845) (lf 3293509) (lf 8560226102284798001212) (lf 882786900221427845)) (node (lf 15570763942) (lf 1008885487811067920) (lf 15570763942) (lf 15570763942)) (node (lf 1695823) (lf 122606687084582) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1004421478253002834) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3375481) (lf 5301985295) (lf 5301985295)) (node (lf 32439284441139) (lf 8043645193033766928412) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443285653) (lf 1004421473555382284) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 7305757406889440149516) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 107213926858796) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 9298140892434703007788) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304989) (lf 882810541734133802) (lf 15101304989) (lf 15101304989)) (node (lf 16980549821) (lf 7969876226739257507860) (lf 16980549821) (lf 16980549821))) (node (node (lf 8117414155484147122316) (lf 1080971125838446656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 9298023806540972556346) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 891820491177246788) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 7674692309255023198258) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 7969939303522319876164) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 113259361976336) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 860288693024784392) (lf 1712209) (lf 1712209)) (node (lf 16175145169) (lf 9002677715489687502856) (lf 16175145169) (lf 16175145169))) (node (node (lf 2214731789) (lf 3408255) (lf 2214731789) (lf 2214731789)) (node (lf 3557187605) (lf 8265123215508996046876) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215052822) (lf 1004403881905946644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 9002902897670079692812) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416458889) (lf 11678277678) (lf 12416458889) (lf 12416458889)) (node (lf 35738222026805) (lf 9150449847353957941294) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 1099000916034355242) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 9002947938064399990804) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 1117005970372755534) (lf 1826971) (lf 1826971)) (node (lf 1459221259480481796) (lf 8265105220901695832128) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 990899676537126980) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 7969840217733447778360) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 7969930289725995352120) (lf 1138821)) (node (lf 12953329809) (lf 7084252365015470014480) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 136354072559706) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056427) (lf 1004417079669555274) (lf 2056427) (lf 2056427))) (node (node (lf 11476787339) (lf 3277149) (lf 9002983996548232970314) (lf 11476787339)) (node (lf 1433647) (lf 9298239956233342550032) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 860268902083624972) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007157) (lf 8117234002149041668108) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 981874338628845584) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 11543150636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950553) (lf 1004396186532397094) (lf 16711950553) (lf 16711950553)) (node (lf 8255332443) (lf 7748398204264028389396) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627467) (lf 878304194132918326) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187757) (lf 14362001460) (lf 106115557187757) (lf 106115557187757)) (node (lf 942183) (lf 1004406083345154104) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 7969930279830390702118) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 7674737350748855124028) (lf 4630585349)) (node (lf 1324114369164140550) (lf 95667175669776) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1663117) (lf 9150566962934502342742) (lf 1663117) (lf 1663117)) (node (lf 16980517037) (lf 1004418179583852624) (lf 16980517037) (lf 16980517037))) (node (node (lf 9731940485) (lf 3342697) (lf 9731940485) (lf 9731940485)) (node (lf 3154485265) (lf 10469408796) (lf 3154485265) (lf 3154485265)) (node (lf 16443400389) (lf 891817738975625228) (lf 16443400389) (lf 16443400389)) (node (lf 8121147447) (lf 6936777489418304241676) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286293) (lf 13087506460) (lf 1286293) (lf 1286293)) (node (lf 12953526455) (lf 117659287601196) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 1004421475300212774) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558109) (lf 8117396136133673811988) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127663780156267462668) (lf 981891933633462330) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 105565330604086) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1004410481660166204) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 7748542331546732412970) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 8560262131081817030716) (lf 2617319431)) (node (lf 15570763912) (lf 100065222246416) (lf 15570763912) (lf 15570763912)) (node (lf 61028331806791) (lf 122609640030271) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 1099000918718709842) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3506553) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 117658213859356) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098997070428668052) (lf 1044912086343999500) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 70926621122617) (lf 7969840193544191967244) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10134659209) (lf 864785697394393132) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550600218) (lf 9150666019036560490540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810589) (lf 1004411579963850794) (lf 1810589) (lf 1810589)) (node (lf 1056887) (lf 7748524305053594992660) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 14362894422) (lf 270351) (lf 270351)) (node (lf 1597507) (lf 138550948364346) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 909834883244310596) (lf 7449944167) (lf 7449944167)) (node (lf 3391763) (lf 9002893911361545863218) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1188959098322862084) (lf 3162451) (lf 7748542346939895201862) (lf 1188959098322862084)) (node (lf 8633913990596238000266) (lf 131951059927056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192721) (lf 882810539452432392) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255348851) (lf 7231970428395444469768) (lf 8255348851) (lf 8255348851))) (node (node (lf 114908697043081) (lf 3539327) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639445) (lf 9150593952646429409308) (lf 3825639445) (lf 3825639445)) (node (lf 9076798002144061571222) (lf 882786897200971796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283577) (lf 9002920912068589207564) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 828750302433935496) (lf 1008913530592428078) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064504365) (lf 131953073193006) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555735073) (lf 1004406082942500914) (lf 53332555735073) (lf 53332555735073)) (node (lf 2023647) (lf 9003001981259928535060) (lf 2023647) (lf 2023647))) (node (node (lf 1564815) (lf 1080981571400237142) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 9298167925027583557696) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621357445551800420) (lf 1044957722250641476) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227941) (lf 7305793459875714990136) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 9002956965054864048184) (lf 1204359)) (node (lf 1400995) (lf 6420241635954756255760) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 138553498501216) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 972888576562495562) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 9002956978249003581520) (lf 7453250302387237781643)) (node (lf 7449468967) (lf 94568469331996) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 860280996711710732) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389300) (lf 7453232280287582666764) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013756563) (lf 1080953530431176720) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 7084369473998944649260) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398212635) (lf 1004403883113906214) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 7231925398996240449556) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069845) (lf 963877534855512118) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021037) (lf 16643981364) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892581) (lf 1004413779926663224) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 7305739408983605051434) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 172037) (lf 3440961) (lf 9002902924058358759484) (lf 172037)) (node (lf 12282290311) (lf 9150368766067990708240) (lf 12282290311) (lf 12282290311)) (node (lf 1810641) (lf 9150593986731289870426) (lf 1810641) (lf 1810641)) (node (lf 1876141) (lf 990906280049344592) (lf 1876141) (lf 1876141))) (node (node (lf 10537246853) (lf 3457393) (lf 10537246853) (lf 10537246853)) (node (lf 7583686673) (lf 1080949679992504348) (lf 7583686673) (lf 7583686673)) (node (lf 16443482329) (lf 1004413776973873164) (lf 16443482329) (lf 16443482329)) (node (lf 16712130775) (lf 7305739392490930634764) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 1008913529384468508) (lf 5838659603) (lf 5838659603)) (node (lf 16711622839) (lf 136350985551916) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1044957720237375526) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227422780) (lf 7453331363877431509012) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 88521223348365) (lf 1116999922454822970) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 123157516910646) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 936853738470637628) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 9002983978956046925866) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 7453376426261984362564) (lf 9597689991)) (node (lf 10994736874783114616842) (lf 102264245534736) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 100949364644900102929432590) (lf 860268901815189512) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 1044956072647655516) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3375485) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322978) (lf 136349911810076) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587207) (lf 1099000914021089292) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621024345) (lf 7305793435686459179020) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14563860617) (lf 1008900885470511148) (lf 14563860617) (lf 14563860617)) (node (lf 103916399583387) (lf 11677368366) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 936842187357421610) (lf 794719) (lf 794719)) (node (lf 909375) (lf 7674755343157132083220) (lf 909375) (lf 909375))) (node (node (lf 1319067) (lf 16107724912) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 119859653066816) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1004417079266902084) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 7969930286427460468786) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9731907719) (lf 3342675) (lf 7969930297422576746566) (lf 9731907719)) (node (lf 4094009387) (lf 8855364976076177129488) (lf 4094009387) (lf 4094009387)) (node (lf 16174948559) (lf 1004411577682149384) (lf 16174948559) (lf 16174948559)) (node (lf 8255332435) (lf 8560136001704948105224) (lf 8255332435) (lf 8255332435))) (node (node (lf 936836693155233932) (lf 878297594512916496) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7852236853) (lf 783720896652492844) (lf 7852236853) (lf 7852236853)) (node (lf 66526963769431) (lf 909808494965243924) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185305) (lf 9002947933666353479692) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 972878685320429704) (lf 102265520603188) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723570860077) (lf 8855446057362144362542) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095471648) (lf 1004411580500721714) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 6936777503711955402790) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346525) (lf 1117012567442522202) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 119860592590926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 1004413780866187334) (lf 16712016103) (lf 16712016103)) (node (lf 3162407) (lf 7453376419664914595896) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3408183) (lf 9003002001051137835064) (lf 1335435)) (node (lf 160535408902148) (lf 8043555114444149587984) (lf 160535408902148) (lf 160535408902148)) (node (lf 8634058124478159274122) (lf 8043744299713359953998) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974507) (lf 1044946177043005514) (lf 1974507) (lf 1974507))) (node (node (lf 9887580933094851559428) (lf 3539297) (lf 9003002014245277368400) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 9297933718055750565916) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 1004400582834143244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 6936741460621285212172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243008891726479364) (lf 774708756574732316) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 102266124582956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 882796792805621798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 7969795161945964691476) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129505521677) (lf 1080971125167358006) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472861) (lf 1080977167783411764) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876131) (lf 1004421476508172344) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 7231970447087142141994) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 8560199080687033729084) (lf 10000343173)) (node (lf 15637880999) (lf 864770297587728400) (lf 15637880999) (lf 15637880999)) (node (lf 14832672909) (lf 9298240000213807661152) (lf 14832672909) (lf 14832672909)) (node (lf 7584211023) (lf 1044949469739343952) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3277173) (lf 5301739535) (lf 5301739535)) (node (lf 7583834129) (lf 7084387479601361141788) (lf 7583834129) (lf 7583834129)) (node (lf 16443449493) (lf 945860934504169484) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 7969822179145682452492) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237127) (lf 1116999920441557020) (lf 1237127) (lf 1237127)) (node (lf 2039993) (lf 8855401020266358947884) (lf 2039993) (lf 2039993)) (node (lf 14832853149) (lf 1004400584847409194) (lf 14832853149) (lf 14832853149)) (node (lf 17249050869) (lf 8560136008302017871892) (lf 17249050869) (lf 17249050869))) (node (node (lf 6936696433977169445004) (lf 13087801408) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 8265105215404137693238) (lf 1581121) (lf 1581121)) (node (lf 958565) (lf 1004423675799896124) (lf 958565) (lf 958565)) (node (lf 3293449) (lf 7674674294856513683506) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 7748542345840383574084) (lf 13355835527)) (node (lf 129204361732267) (lf 8265006115321614434320) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191291231262545068174) (lf 860280996443275272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323209296) (lf 6936606350433440595976) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1140973581) (lf 3506557) (lf 1140973581) (lf 1140973581)) (node (lf 3825639475) (lf 9150512887853136592924) (lf 3825639475) (lf 3825639475)) (node (lf 48934106488855) (lf 1004396185324437524) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950812216) (lf 7674737324360576057356) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14563942549) (lf 1116999921515298860) (lf 14563942549) (lf 14563942549)) (node (lf 9224227824150620029082) (lf 105564793733166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 1004423674591936554) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 9002920916466635718676) (lf 2105583) (lf 2105583))) (node (node (lf 1826977) (lf 1008919577168183374) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 138551351017536) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1004418178778546244) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 9002983983354093436978) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3211609) (lf 9003002008747719229510) (lf 1138699)) (node (lf 499757) (lf 8265105194513416765456) (lf 499757) (lf 499757)) (node (lf 15101206673) (lf 1004417075240370184) (lf 15101206673) (lf 15101206673)) (node (lf 16443662547) (lf 6272559594774731063308) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 837759150552727568) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 95669054717996) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297302) (lf 936830092729516052) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445854497302812360888) (lf 8117540246923703418892) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107144219) (lf 113262784528436) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 864793387331960884) (lf 68723839311925) (lf 68723839311925)) (node (lf 8302034753247350751392) (lf 1004418177570586674) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 8658067553) (lf 7674674288259443916838) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092321) (lf 1117015865977405536) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 138552290541646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712081641) (lf 1004421477447696454) (lf 16712081641) (lf 16712081641)) (node (lf 3162411) (lf 8117459206319666413624) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155655) (lf 3244337) (lf 8117477220718175928376) (lf 155655)) (node (lf 1319057) (lf 1135039060579942512) (lf 1319057) (lf 1319057)) (node (lf 58829979639883) (lf 138552827412566) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 1099000917913403462) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 3490139) (lf 8117513259410799607882) (lf 10403029131)) (node (lf 11611234445) (lf 9150593946049359642640) (lf 11611234445) (lf 11611234445)) (node (lf 50033618214931) (lf 1044957718224109576) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 7674512144379207122956) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 927831143100301328) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 819749693805723692) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950553) (lf 1044957719029415956) (lf 16711950553) (lf 16711950553)) (node (lf 2056315) (lf 7969741118750436147220) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 131954482479156) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 1080969471201902644) (lf 68723570810925) (lf 68723570810925)) (node (lf 876645) (lf 1098983324385181746) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 7969903258232626429990) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 872488965) (lf 3391803) (lf 8117450201319434911804) (lf 872488965)) (node (lf 1324087980348203014) (lf 783705503489703952) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 13624713357) (lf 9150666037728258162766) (lf 13624713357) (lf 13624713357)) (node (lf 16980517093) (lf 945870276460675135) (lf 16980517093) (lf 16980517093))) (node (node (lf 9731940491) (lf 3178857) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664227982) (lf 9297942725255005323292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832787653) (lf 882810539720867852) (lf 14832787653) (lf 14832787653)) (node (lf 1135043461982863588) (lf 8560054939110678544396) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537312403) (lf 837759151358033948) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023607) (lf 9150449846254446313516) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 945860936248999974) (lf 1810525) (lf 1810525)) (node (lf 68727732084829) (lf 7674674278363839266836) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85835946946058649289785356) (lf 13087752250) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9298023808194401632412) (lf 1080987063388209204) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990891) (lf 1099000916973879352) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 8560136020396645777450) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3342661) (lf 9002947960054632546364) (lf 1105927)) (node (lf 15570616456) (lf 1080943082922737680) (lf 15570616456) (lf 15570616456)) (node (lf 44535523139655) (lf 122608700391487) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 1004423677276291154) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3408249) (lf 9731956875) (lf 9731956875)) (node (lf 32439284424723) (lf 8855301932278463594524) (lf 32439284424723) (lf 32439284424723)) (node (lf 1098999269854691524) (lf 990868890211549196) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 66528440393833) (lf 7453331359479384997900) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 819749701120606252) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 8855446056262632734764) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980386013) (lf 882798991828877354) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 9002893894868871446548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615890572) (lf 1116998271643877440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 123157785346106) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2007269) (lf 891820484734795844) (lf 2007269) (lf 2007269)) (node (lf 3260685) (lf 8117414167024857743410) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3211601) (lf 9002956971651933814852) (lf 1122313)) (node (lf 6862972516324592599178) (lf 117657408552976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 1004403881100640264) (lf 62128917192783) (lf 62128917192783)) (node (lf 17248952529) (lf 6936741458422261956616) (lf 17248952529) (lf 17248952529))) (node (node (lf 5435957261) (lf 3441023) (lf 5435957261) (lf 5435957261)) (node (lf 7852171315) (lf 8855419025868775440412) (lf 7852171315) (lf 7852171315)) (node (lf 119311441649815) (lf 860290892853379092) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 7674755338759085572108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14563942537) (lf 13087653934) (lf 14563942537) (lf 14563942537)) (node (lf 35738222026797) (lf 9298023799943902789678) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555800657) (lf 860288695843356722) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056415) (lf 9002956945263654748180) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 1135020368882270286) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 8855401031261475225664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 1004423676336767044) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 8117414170323392626744) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 8117504242315940200504) (lf 1335429)) (node (lf 15100813457) (lf 85771570872336) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 138553095848026) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925323) (lf 945866978798223434) (lf 1925323) (lf 1925323))) (node (node (lf 11476885643) (lf 3318163) (lf 9003002010946742485066) (lf 11476885643)) (node (lf 3154468903) (lf 9298275985030361579536) (lf 3154468903) (lf 3154468903)) (node (lf 12470512453668770955282) (lf 666609717040283660) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867061) (lf 9002677717688710758412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 981891930814890000) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 981879282806980652) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398278219) (lf 860285396503117862) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266907) (lf 7969759133148945661972) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698111115) (lf 864791194952532022) (lf 14698111115) (lf 14698111115)) (node (lf 106115557187741) (lf 14630469684) (lf 106115557187741) (lf 106115557187741)) (node (lf 843843) (lf 882810542673657912) (lf 843843) (lf 843843)) (node (lf 17249050865) (lf 8117504232420335550502) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 7748524327043827548220) (lf 1409392645)) (node (lf 12282355879) (lf 7895990169053459496976) (lf 12282355879) (lf 12282355879)) (node (lf 14832771269) (lf 9298140915524447191126) (lf 14832771269) (lf 14832771269)) (node (lf 1974445) (lf 972891874627551295) (lf 1974445) (lf 1974445))) (node (node (lf 95118293082253) (lf 3457387) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583686701) (lf 963856087936040988) (lf 7583686701) (lf 7583686701)) (node (lf 14161584277) (lf 1004411577950584844) (lf 14161584277) (lf 14161584277)) (node (lf 7986667575) (lf 7969795157547918180364) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220741) (lf 927848736091652124) (lf 1220741) (lf 1220741)) (node (lf 136902151184567) (lf 119858310889516) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 990896932522786854) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 9002839851673342902292) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736230924) (lf 1008913531397734458) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 7896071254737473241142) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 891816085010505788) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 7969930282029413957674) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 9002983988851651575868) (lf 4764803079)) (node (lf 1400875) (lf 7896026197850478526480) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 127558314950719) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 1004423677678944344) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3539321) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 119857237147676) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269451923604) (lf 1044957718492545036) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528306077785) (lf 8117414146134136815628) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416376981) (lf 11544059948) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648939) (lf 9298276000423524368428) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353181) (lf 909820589593149482) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 7969885233938512265236) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 14631329882) (lf 221207) (lf 221207)) (node (lf 565315) (lf 8265105217603160948794) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1004413780731969604) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 9002902918560800620594) (lf 3178773) (lf 3178773)))) (node (node (node (lf 145136138895364) (lf 3227987) (lf 7969903275824812474438) (lf 145136138895364)) (node (lf 8633913991695749628042) (lf 136349106503696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052884099088) (lf 882780300131205128) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679251) (lf 7305757404690416893960) (lf 7852679251) (lf 7852679251))) (node (node (lf 720655664502898824) (lf 734172510832263184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204085) (lf 9150666010240467468316) (lf 7852204085) (lf 7852204085)) (node (lf 9076798002144061472918) (lf 1004410478975811604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238745) (lf 7748569336651822268428) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972865490509791368) (lf 1080971124630487086) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 33539064504349) (lf 138550143057966) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313249) (lf 882810542271004722) (lf 70925010313249) (lf 70925010313249)) (node (lf 2023615) (lf 9003056024455457079316) (lf 2023615) (lf 2023615))) (node (node (lf 1826959) (lf 1117010368419266646) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511682) (lf 9150666030031676768320) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361843598311524) (lf 1098986074036666436) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260709) (lf 7748515317645549535288) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 8117540271112959230008) (lf 1335431)) (node (lf 1466531) (lf 774698304234946576) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 136355548954736) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 1004421477716131914) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3473761) (lf 8117540284307098763344) (lf 1155085)) (node (lf 61026049810471) (lf 8043555121041219354652) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309248211) (lf 765688908842614796) (lf 16309248211) (lf 16309248211)) (node (lf 13724918087124272316468) (lf 7674593209172499939340) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161436819) (lf 1080971122617221136) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 100067101294636) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072694859) (lf 860290894061338662) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 7305712375291212873748) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025421) (lf 981891933365026870) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021021) (lf 16912449588) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 1004417078461595704) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 7674674290458467172394) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 7674755365147364638780) (lf 4630683653)) (node (lf 15503646887) (lf 9297942718657935556624) (lf 15503646887) (lf 15503646887)) (node (lf 14832771213) (lf 9298167939321234718810) (lf 14832771213) (lf 14832771213)) (node (lf 2072749) (lf 990906273606893648) (lf 2072749) (lf 2072749))) (node (node (lf 11611119757) (lf 3482023) (lf 11611119757) (lf 11611119757)) (node (lf 4362444817) (lf 1134992876326256668) (lf 4362444817) (lf 4362444817)) (node (lf 14832836757) (lf 936853735249412108) (lf 14832836757) (lf 14832836757)) (node (lf 16712130743) (lf 7453313345080875483148) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175943) (lf 1080953531236483100) (lf 3691175943) (lf 3691175943)) (node (lf 1581241) (lf 138550008840236) (lf 1581241) (lf 1581241)) (node (lf 15101305051) (lf 1098983323579875366) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025498824769596) (lf 7674692292762348781588) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 103914654638221) (lf 1135009371618508858) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 131953610063926) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 936852082962071612) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 6936804531906789441586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 7748524331441874059332) (lf 11208302727)) (node (lf 10994736881380184383498) (lf 7896044212248988041232) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 100949364644899552838074382) (lf 1004384089891045384) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855513644349823500462) (lf 1044957723861254236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3391869) (lf 13892968591) (lf 13892968591)) (node (lf 1089971177395601554) (lf 138548935098396) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 65426915254355) (lf 860278798225293332) (lf 65426915254355) (lf 65426915254355)) (node (lf 66527500640313) (lf 7748515293456293724172) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139159) (lf 1008913530458210348) (lf 14564139159) (lf 14564139159)) (node (lf 138001260109979) (lf 1080959575597154350) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 1004417077522071594) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 7748542319452104507412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319063) (lf 16644595832) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 123158187999296) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 945863679390810175) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 8117504239017405317170) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3424599) (lf 8117504250012521594950) (lf 1122439)) (node (lf 3020251149) (lf 9150512881256066826256) (lf 3020251149) (lf 3020251149)) (node (lf 14027448465) (lf 909832137216704520) (lf 14027448465) (lf 14027448465)) (node (lf 7718199347) (lf 7969876220142187741192) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155233928) (lf 89619861766160) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524299797) (lf 6715398563727063498796) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248956297302) (lf 1004413777510744084) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956185273) (lf 7969939272735994298380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 972878685320413320) (lf 107214866432052) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 68723570860061) (lf 9150666020136072118318) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471083827036192) (lf 936853737799548978) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105473) (lf 9002812839971183280166) (lf 2105473) (lf 2105473))) (node (node (lf 6509830173) (lf 1135026965952036954) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 123159127523406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 936857586962661446) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 7674737348549831868472) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 7305793462074738245692) (lf 1597579)) (node (lf 160535408967684) (lf 8264916043329066860560) (lf 160535408967684) (lf 160535408967684)) (node (lf 14027415749) (lf 8265105228598277226574) (lf 14027415749) (lf 14027415749)) (node (lf 16175161517) (lf 1044946171204460618) (lf 16175161517) (lf 16175161517))) (node (node (lf 9887652990688889487364) (lf 3162467) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 6862972507520915324956) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832836819) (lf 1004403881369075724) (lf 14832836819) (lf 14832836819)) (node (lf 16712114419) (lf 7305676342096147333132) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243022086335799314) (lf 878296495806578716) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 9076653868811560468630) (lf 9297996777246626889772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 1004410480183771174) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 9002812830075578630164) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 1116999922186387510) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905906333) (lf 981902372551442484) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925351) (lf 1004423675531460664) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 7305757423382114566186) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 7748569363040101335100) (lf 13221568645)) (node (lf 15637733513) (lf 9664102416) (lf 15637733513) (lf 15637733513)) (node (lf 1613965) (lf 9298276029010826690656) (lf 1613965) (lf 1613965)) (node (lf 7584210991) (lf 1044957723055947856) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3309941) (lf 3154239499) (lf 3154239499)) (node (lf 1369129474180087824) (lf 102265050841116) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 16443482309) (lf 945832893937762316) (lf 16443482309) (lf 16443482309)) (node (lf 16577781943) (lf 8117396131735627300876) (lf 16577781943) (lf 16577781943))) (node (node (lf 1499287) (lf 1134996726765027356) (lf 1499287) (lf 1499287)) (node (lf 1531963) (lf 8265123224305089069100) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 860288695306485802) (lf 14832853149) (lf 14832853149)) (node (lf 17249050813) (lf 9002857866071852417044) (lf 17249050813) (lf 17249050813))) (node (node (lf 8117288054694580748428) (lf 981890282822516800) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362575929) (lf 9150566945342316298294) (lf 4362575929) (lf 4362575929)) (node (lf 827461) (lf 1044940129527726140) (lf 827461) (lf 827461)) (node (lf 3326217) (lf 7748461271151486107698) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 7969903274725300846660) (lf 11208417415)) (node (lf 102815948431499) (lf 8855301925681393827856) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 1004396184519131144) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194345) (lf 7969624018563054534664) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143082815497) (lf 3539325) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638579221) (lf 8043744272225569259548) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 860285395295158292) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643491687329514818043960) (lf 7748524300655548481548) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416360585) (lf 1135001675037114412) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150619963546) (lf 7896071250339426730030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 1044940128319766570) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 7748569341049868779540) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 1008919579315667022) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 7896134310629814681664) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 972885284470063172) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 9003001997752602951730) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3277145) (lf 7748569370736682729546) (lf 2885787659)) (node (lf 368653) (lf 8855401004873196158992) (lf 368653) (lf 368653)) (node (lf 16174948497) (lf 1004418174752014344) (lf 16174948497) (lf 16174948497)) (node (lf 16443662515) (lf 6789068428839538032652) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 864780748316999696) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 8264925065921484406828) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 1004417076045676564) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 9002983962463372509196) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389979) (lf 117660831105076) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 12482723892) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005191840) (lf 1004421476105519154) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067521) (lf 7969822193439333613606) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319069) (lf 1135030264486920288) (lf 1319069) (lf 1319069)) (node (lf 1035941177349128326) (lf 119861129461846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 1004423676470984774) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195179) (lf 9002902921859335503928) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p30173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46060fb889d03521f7641d87dca2ff081c0b6517d8e320d6a2bbc5550aed45ee32386450b6145e61dc813f063144ae44a88c9919623221f3c3cf006e048489583e6a2ef0f741eb84cc8153060c05481bc86bb0edc1ae517583aa077c0b64805905e20128b9c1dd03d605b28b8d16b22df07fc0ef81c08bcb17942f18774a2db09641ad516b83fe05b25b2c2b516c945a638c835ca1e31e3c87851678f260f1a8b2c5d1009e458e2f7806f22c322ac3dec88f0f79457e1038174a2bb04fc18e515b87b217741ff51599dca3bb42238ef486bf0edc1af5157876e1c641af5155830a070a8a9c619012609b28a8c7790d1e1cca8a7c201015e03d2153c3bb054d45361da82030785452e2db85eea2930a8c8a3c6530c9e16c28a2c4d509f5450e03f825687971e7c1e551418b6e0f9a89fc7630eb21c0a89ec14109d944ee1db867b0cfe0d8289cc1d503be05ba89bc08304ad44d633e84c8908b223c422513383aa077c0ba513181fe00d417c90e1225f436c09047d3911e1f4a896c5c70e8a1a9a895c8470fab20bc3ea51298f3e08441e45127873a44963c983c8a2471dfc1e051218aaa1e1c2368574a23f08341e4511d81f21f3a88dc7130f1a1dd2405c3d90ac6158420141778106095207cc8d1101503ce07c81d901e505ce0b981d702ed0f9608b849c86170ec4185406b805a0f9403591198b6620fa88bc02d07c9445601290b3059e0c6a889c025030207c2888c893221f23643ec510d828205d2389c7150e2616c2885c3b50795117e2b180d708bd442638d84970a41441e41b889991362262085c0410216009287ac13f04120cb40ba417f8e2205fc1a550f3876e1c84878c6450ee93dfe2ae85450afd071e344811705ad07160e281d5038d22a617480fd02451fd62dc821e8f6f175c02983f48f5f08743d3c06d0f4b1fac2d9c8d30f6d06d687985b30b3a16642e3901b036a39ac01587af200a0f4c8788f7f0ba601342e48ff1220e1e943fa822d05fa1e9c10f82f905ce3cac8558fc08f4f1fac3d387b7115243d2878c5c921e143ee027806ea1e306d4735802b0b8e406c2d9859d0b323fc487d90f1043a087c13882f905ea0b9c7958fe51f82043c16c82d7069e052c7cd90ed1d7a06e40ba82090c620eaa878c1b51cd63fc401587af200a0f4c2d990f0a20f20f41f350fb836a39ac7f8802b0f5e40141e985b321f60f947fd9103907e013c3d387b700dd43ee2cd859500c6100287ac5d3009a1c16115806d056a17b2380c7050eb61c023d7c7af079e440a3d7d10321ea21143d787f10b8e406c2d9859d0b32087c21682f905ea0b9c75e8f2b1fca3f04876810f05b20d3c7cd50f58b660f92874c849107906d62e48ff1036a43ec2e3901b0b6643a442287af0fe243d475e80891f364416139821ca1eb16cc2e3901b21f617247f890e9108a1ebc3f881b5003616742cc91051f36087410f828105ce3f9487a8fc0a20b21143d787f10b9243b47f850e9879e0f940198ebd010e43a287dd0fb220717247f850fb80720f3c2e3901b0b6643ec01e8f2b05f2439c87fc8450f5e1fc410f50fb807243ec2e3901b0b6616742cd802507d221143d787f1043e0be417390ff1e55440617a8279044143fe0878fc087d30f3c1f450fd841205c23e8c1ff02e11eae42187ab0fa2047287dd0fb036b172401c8ff0836302e40d881b503e143ee87d90fc836f06dc07580b8a1fb00542e3901b0b6616742cc821d043e0bd41738fe51f820b641a782731f3543ee02380591ff61fa43d287f500ae3dfc2e8822b21f60a3c7cd50fb80b23fec2e880571efe1fa43d287f5008e08ac146859d0b2e18d413550f18fe21ebc42283e48ffb43c43fe50f9908a1ebc3f8821ca1ef1b040a5831aa1eb0d3c16c50f38b82406242ac85521e3234441e50ef81c239aa876c03304f643ae2df821ca1d30f3c8738f2b1b3636741f28033005a3af4735808502b305640a681f0a1cf16ec01b83e8a1cb198c32f8774a1c703fc09150e18b7a0be411050df8d82052c27650dd8246436e3f790d991661f4286bc85511a21f0286ac6e50dd61dd2869c1d903ae0a9c3b5831ca1a3192c15350cf811202e22c1c55d0b0543362ff86f58dd21bd43ba50cb82b604360a781f08217043408581f0a18343043fa445f8caa117a152c3bb054943262b1865508c53ede10b8fb68ff7158c22f47b38f661fea428c88f10a1431e45c90c591a22152424c7a51091430e00085d30455430646888a690af23443fe484b9096215a438c7ab10e142fe2e883f2a17b1e9c45448118f562042425c7a7109542ee42c88c310dd1fde3fb88d31019200e42e8802a173234c3fb42a187760a8242ec7af10b942de3fb88d30ffd203e46887f49003203c4618800a16b174c2f750b3828e050c01250b1827a04ec01243c9876a0f22857c5c10cd142b641288e311a942ae08782d6a1531d843ae825b0549429e109829904cd3ede087867f05ad271610980190b4608e248bc2130b420b3411c49019202245c7db496fa14e0bac16e8fc492c73ab41738ed2922f0bbc16e8fc892030bac85448f591ea271448082b512c523d647a896f0562245a7dbcfb721530bd41718fc29f6f3edc1738feaa14f3ef41718fe291eb0acc15e88f4a14b1d843af90a380b6017c0f850a185660af451a43e3879e0f8a84fc1fd0781) (ReplayFast.packedGroup 6 0x5f438481d309b2146a917c13f02e148b607b824d019217cc11c85b10d762392915c885112548a63ed8836a44f477c1f451978f3a465a912c765238d488e0ec83c8a4431e7488f434d82f60d320c0c1810306009290fc18903e10d361bb834ca24b0834892521d830a455a90dc6b90ee9486638e835d242f1a0c3ba52158406484e3ce83c8a423080c8aa520f8bde483685e87eaa41720dc44c8576a3f706148fd52098e420d7a903c7a30fd20882902c259238e07848ab510586ee4412901c52f0efa15d2900c793232d47fe8cb91fd84b21d643ae835f03c2471a8fdc259238e47e63b2835e869b1c2c1a651f78c2209a28f4c64b019619a48f480f6a3eb09fc75050f18f3643c28f9c79d0cd147c639a91ef917a20ca8f6c23f02d947ae0958127004947a611f90d0a3cf228c43b84e4826302d409881bea3231e442a39190a3cb0a84153864f04d9478e2df91e1807243fe87f83e0a3bf1fcc42351dd80f6081c8e891db83ce05b28ecc20b0afd475e3ce91c4a3ab1c8c29251c584124712882c70b0a5e1df488251d38196474603d91cf840e03ba8e6c13f0635472e3cf82112389472638e818905a20d828e3c2590549471619b910aa3871f7446f514f8196453a8e0c1d903ce05ba8dfc20701e946f68828574a377082c2c050f1840a43c28dcc5dd08b546de0c38522a36b1d14268512183ee44828d9c1ff025a06fa8d8c419012946be0c887230a4546b606582a4a24344848d5d111035546a6065916ca34f441c2ba5191841e11f42c0516d8c960a928aec65505494526284857ea2831c2c39a512390e2210a88bc38d05b1445605e87b0a20b1cd4880c8bd11250f2e1da83caa1e315242c050e1825205c2869c1d3114942fe2dd919aa13f02ac01248ed8c960a8a475c82d113923a608b868905b1239e1dd9190836301040d848e587724452471c3b922b923861dd914880d70f3c03548d9805a450238ac71521e1235e1dd916c91a70eb489148d1879e445a0bbc60702ed232e0ed90d291870f4485f48b7806a4382454c5bd220106de01d81b6913700dc454488f8b724412209c3d3082515d62aa857487df0f441f743f587a20fd2186c3b10619103e1e9840e861f0ec4187430987620c221a4c3af0691221e1d6909e87830eb41e0483b806e0f8a1f0c3cf07c112361ea848c87e30f441f843f387a20fca1fbc3d107ed12261ea848889170f5424545198aae1462229c55b08a51f7e41d87de907320ec41c482d907620b2411c83b1045074e44d81d28fb7226c3ed48639136218a417c89b110d002e417800a901320bc40447f3905e1fca3e5c82f0f951efe41787be902b20bc40a47ad911e1eb2434c88f10d11f2644787c890e7223c439489f916e227a45ac8b711692066465881890ef232c43b410991b2042245ec8d911ad221646c8884904f2364413481791b2205a450c8e311411ec647187b09107238c441486191c62182412c8e31049206e471881a916722cc45e488d9166223243fc8b310fd222e461888a90b3230c42c48079186201a3e2c8c30f8921f6469887c90cf234c43347e791a21f9a3d1c8d10f4521b6468886c8eaf23a43ab48b191da1d5a457c8e50ead229647587569147239c3ab48a191c21d5a304c8b10c11227e45786088b2722842c947e7913e164a3f2c8a50b251f8e451859283a71f940e947df8fce074a3e6c7e303a51ec63ef81d282131f34084400b8f62002a3d6c7ad00151ea63d4800a8f471e8c00547d983ee15542ba889311b21f640bd81a911ae1c2c399889111c62094174834a868f0ebc1a3434b875e0d2a1a6c3af0699146e2ab851a89c3156427044e38ab2138a272c55909c9115e2ad845688ab156c22a440d87a61032208c3d30821102e1e9840a891f0f5424745738aaa15ca2b8c5550ae146260fe9188a2fb0edc8be5167876a459a1e5c211079544f62b0913ca2d30edc8b4512183f6448289bc607226d0f9634483e4a1cf0f3c8734f7f840a3dfa0bfc3af02fd1ede1e887b6a213157c88450d187764342151c3bb05450aa61dd82a888c7158c2314267842a099a135c21504d509a610a82688a3b157c28e441d87b61072855c217215511762b1845c88b7158c22d44618ac6118218ec3b906390c7e1dc831e86c30edc1b0435b876e0d6a1acc3b706b108e6109823884db085413650a7811a429a169c21705a50b5e10b82d6893b0f7424e440187b21002278c56109e113be2b084ee89db1584276431987720c6218dc3b9063542a606790a885b7085c16d42d5842e0b5216cc21705b109be10a826e88070f6420143ff87b20ffa1fdc3d907f50ff61ec83fc89d3158427444eb8ac213aa1e2c3b507890f1e1da83c687870ed41e1457f8aba15fa292c55f0a4914862af85208a3f157c28f45238abe148a2bec55d0af915ee2ae857a8b0315742c0518f87b2463a8c5c3352315454e10a9152a24f080c89350df8ac2437a0e3c217038d43de1dc90f6a34b192c33447e18fc2074a8d1c0ff07cd46862d086a690f3226c43c481f9196207a8cfc05b03e1467610380f6a3371a5c1f48845117d466607e83e6a32f08241e451958fa622fa8c9c61b0c4e16c28c8c775053e07c28c7c0630bce100a8c6c0d3019e00928c5c3b90d6e04fc18d51898aaa1e2c2b951878776032c868518583ea0da48c1c17b0351)) (q (ReplayFast.packedGroup 6 0x87444782711a5e34ea9abc2e71add4d561db83b907764d4e16a82d30b42005411c5351876e0ee46f78d131add4d3e044826ea69b01fc04f534ba64a0ee41dd85cb0ba208e402b8c72a69300ac8815347876e0eec9a2c619012609ba9a1c8470f7e01ba9a0c02b05ce1fd22c9c5930bdd4cfe90685eca67b181c207533b888e38d42878e2899f738d40d08cfaa65b16d4174932ca6730fd42468871109d4cde2dc920f0fe94cd62de82e7043d4cce13f821c8f4b1e9403753318f4a08728b2c5b50d9e4592997c55b018a074a86dc0fd05ca436a996c67126214cae03f8107043a4ca63d687f0a64f1dcc3b084650cd207b42308ccb195a32c4223865b14e94c961dc83bb2647179c0318238a64300d417690daa63f167c0098238a63b0204983531ba44e08821f7c5d107dd4c6602c8400a62f020c3038410a62b020405153118d9e1a5a985c1930e4a0e9a983c7f10f92028a982c3b707720b6e08b868905b54bde10c91f798b2027a400c003000a095c40082ca9a6f10e43344d33876e0eec9824d2f876e0eec8fb4d2788fe03d268dc1b90741345e25d817496af2e1c1588b569a2719fc16a4d0f86d22e0266bc07f014531663e287ec956f345c9838d0f156e0b9c69b82dd1a260b9466b815f18b200ac69387f1043a16fc2628d1a9a2f4c1c6878ab705ce34dc1718d17076e0ed413892f89a4f4c1c6878ab705ca335c16e8d1302be316401588451a4e0f8c68d4d27a60e343c55b82e519ae0b9c9884ab79a4e34cc1208c59005634bc0b18cd725ee44bc6998d271a5e2adc68d824118b200ac10f85bd097234da697cab71a36349c6998241260e343c0f483b703b60ed40b7930b0fde22cc26284c1025a34dc69785bd0ce21a64392872f074a345a985cab71a36349c699824118b200ac10f85bd26212ade6938d3304823164015930a95532aac554836b156d4c3e3678b949a6734cc12353058112099a699cd331a4e057c66b92f7006a436e09090db0fe934ae2e8804f07e9349e8f18d1b261e2e5469584a1097212ec6938d3719ae03fc9825313806a4c0a695cd1303d2076c69581710da64c462628d36a61f07a43b081db0ede142c0b884c50dfd4c362e8914aa61716fc87f53098da62e52983c3b707720b5416992750cfe03ec66b8d3705f24c1601a85bd260744bc10f530184421a5c97fc8b30fdd4bf6279816ea5f719c434b52f98e8a0e8a97bc3b7077203ec07e82d31a1d4bd637e81630df54bce1be88d2a4f707640f0927aa5e34bc45c1836b16fd4bc61b8837d17814bbe1b581390d5e0b14191830b11a64bb640d8830a5d74bac9768bf708d629aa976c46d08ce2992975ca6d17f211a460852e980724b9e87c83e0893716841ff849aa5cb085410982a28937126c27852178d0e485a971c6ad058a0c9418452e19e4e0be48085247804a463492352df806a0862240c79b041e12042c052dd854a0a9c12e82330b614b6e3ad84eea5b3083c240879b0b0549b629487090efa07dc901838924d94b5e058820103854b5610483c2a5a701bc3d2821ea5a3013488cc02d00de44641f152cf83221c8c29052cd8f1a1a8c37f526f8efa49ba965c7970dfd4b2606380c900494b1e0bd92c58e160d2a961c39522ad495e1089256a5831df42948574a57f1e5c2a0857ea57b0e641e452bb8eba429415352b9841a4ace19c92b2a56f14bc0d54829903e20a295ac827115d44068808736a5671e64885410b8112085408552b188ce2b4a8d5c1f702fa14ac8d58572a55f068c0d28e8aa55b1aac95088cd113221e42bb81cb09c52a769558b450a562a72955c5290a5e2a5a954d2a909ea30342948c1aa5532b342978c06a54f0ebc385863d11414a960a584f0a5471c248de52a18d561b728aac1c322aa060c136529f876e06140f850af830a0d7a61dca6f182e11ac5fd47218eb21c7439090af0b61309e096816e94ef29dc61d8a8b08d2309a53bca7708da11ac6114a77950e119c53b529d8caa035c230529b94de4a6c60b51b1830603448d8525d8272497294dc46d182509262ff8248a53349d44805297904e20ca94ac089252548e691c83e8a5271844135521d872e4872948ca6f08d22fea947c18522d1294e1918a52a51b04e435781d310420c2a945c129025e0092944c03b01714a1e24884eca50b171c3535283809a08b2930c65524c14a06150927f83ce0c7a926d24d035149f605b839322a949ee05b81bca4f30b140bf5277858a0d2a93ac10f05a549ce0a584eea4e30504277526f8ae649b688087329eff14247bf526b904622c28dec77d237949a68c682a6a4cf0f741ed851ea4cb02dc931c12d0389498606b82a6a4bf19fc896509f8a9a077c09e813b236604c484f525d8d5e0c2a92dc8910ae94386870817502e604bc85850e180ee01e485890e10049495620a925490cb1f7c432525982721abc86952578f3e160292ac7590eba148c929c1e10ff54946195910b24871d6c3ae9242a49f470c0d5524d8fb620aa8a4c5372291492e2a09148a493010405c47d98a5e1f62923c25b0549164e85e8592a48b0cc4920c22f05460a843b59240a48708bc153924183ce0c7291fc5e700c610028ffc38d23fd48f612c915d81ae457291dc09f0f96211a91cc5ef246f42f441f522da45a090a90cc3b7243148d68808572a467078407b5231905e) (ReplayFast.packedGroup 6 0x4d925b8c3b70772344a55bca75194e2adc6754b6981fe44ba55bcab70f5e351255bc1e9006a0b0c9828dd9156e09c410e87ef11661fc43e987e910da215c07f828f02ee372c5b482f90cde438c34c848f0a5a10ac6f14b6985864d4255bcd331a8a09cc898935094eb0edc1dc9274938b0edc1dd934e90971b4434b47af876e0eec308934e83d32adc9aa81e88be30204287841083d317c442585b90f5e07a49ac8d6e83d310c40f447af83d217c401c80311ade10cc64c41e9956e07a4138931f0be229d413981e98be22adc3d785f1109616e40f48ab7138a00c45b488530fe6086c6349355087e32624e2c84b138a16e410e87eb217a1d824e2c5f1156e4c944e24a75a6aa34ea4e2d3551ae51ebe9aa8d768be3315421f85f08ec3174463d45f198aa212c0f48ab7264a1dcc0f6876103b60eec1da8431084a118407a86690be232b465b8cb1264e196c2238be105622dc22f8c1ed03b6315421880f5084a10ec6328c51109616e455b932507720eec4e2821303c61ebc0338057047600fc9a58239043a167c3f487f10fd643143e490bd14ea025401285f100fe4d3466b80e71bee382467d86070222104499d840e8be31dcc0f487610cd2212c6a98d3f01ce196c2f84a7598aa10c421d8c6518a22adc1db83bb263e0a14137807d013e028c0738c5c8f5f1dcc0f4876118aa10c433481ed03b603d42128c6518a2212c2dc8ab7264a0edc1dd8a7501c208743f887c9269a027c3d7807d26cd317671a81a51b691ebe6328c51109616e455b9325192a352c62e8d53009e038c3d74c6598aa0f7c6714c55956e31546328271263e321613f8273192931de653827b1a893196628884b0b722adc9928c65043a1fc43de884511a243ec6e24c6598a2319462a8c51109616e43f8884507d21fac85e87f10f922adc425934b0b72329c63693690476027c0518d8f01ce374421a8de3034233ac0b08ddf0dae17ba62acc51109616e455b932518aa31dc6e285d1043a1fac85e84391ba231ee32d85ec98ef3154628884b0b72489c632c84b0b7207a455b8c69044131566288c55109616e41f488470fe62adc628884b0b7207a463487f498ab4db455b4c5198a200e46714c5198a2212c2dc8b6910a61fcc10d4b69956e212c015934b006200e4000932518aa3714653842d0872372c5b48dd098ab2adc425802b269600c40009325087e10c42128cad196e2da46584c51805600e416e82e718a2315463684c51911314655b823b1b1e31942628da496d3111c1f9484b909631445b4484b83d22adc425823b1b420b746c14c5183d200e40188de9087e332a5b4cb6903d208643f88c77108a332c628843f18f531de0f48c771abe01fc0188b690fe21f24422809f01ce38ec218934918f70fa46f44c7796d22adc1dc83bb1096015c11c859f03d208ec6d083b7263e0a1413782871b7e01f466582eb006208643f887c9013e028c07381a51c7610d472a4b6983d22adc138827318ed212e0f48ab7264a38043b981ed07760ed4642802b1096314421f842d087231a46f484631c3a38ec468844716d22f4442387f305560882628c1e9087e4d22425c1e9190a332c6288587109531460f48ccb18f632140158ab718a218049b18d5f0c0e38742128c691bd208848ef88d0a6c731ec01583b7077609bc03e91f781c247dc10e4c7b83d22adc138827b18ef4c7c6af484b83d22adc9928e01009e16149a48431084a38ec70e84470102212c1f94c5183d2332c642802b043a07a455b93251c021fa43f890c5108a23446f48431084a38ec70e84470102103a5b1cb63005a009c6534b6398da00cc6284a51855a0adc5b145f187720ed42f88a5f064e2942639c7c1218a103a53ac1ed0ee611846398c7b18ee196c073844714e9359e33480f50cb6039c53a484b9096103a68bc2b5057a2d72671cab704e24c7c13f827326da10fc64a4c65a6aa319467182e51acd3196176936a98ab00d40158c5498c303fc09041e9956e08fc0f481db047a05b455b823d047e31842de8d1726c631b4632803905de43fa9b1c02b1a2e31842de8ab707720eec2ef8239008e4d8c177821f0fe21ef4422806d11a203840748ca7087237429b1c02b1a2e31842de8ab7047a363c9b190f911a14d0e11f81749a2f2adc25d81db047e08f40f4817498c32adc11e81e903b608fc68b8c61156e08f411f93711bdd318655b83b9047a08fc01c85bf268631946448fb718c20b7487f53438b7e0ee455b83bb0072177c11c804726854dc60f481db26df12f40ba536d84e209cc98f8d44a6d70b749aa8cdea6d301fc0408d45268e372a9b3c61104dd4d9633285fea6c709c4139931f1a7d4d863df90faa6bb215c12b535b942e2bd41588b0a9b074d546c1531f876e0ee41dd8269263e099a9a4c5b90b7e37a2995c6fd1c0b1b445ca4db1897a1c0a6c5c5a70d4d31a699283b7076a4d546348dc51ade4d5c1e882e305ca0b746f78da919d6363c3a2823b074a0e8c63684b1037209c4142802b009e3764653932b1a8931a61db83b500724d6c9ae82e305ba38146c58c69074609c49734c6980724c946344d8b80724c943a28c699b62362c1f49349047631a2702c039264a38146d2823b19124d7e0279343a6860fa29aed3551b0e4ba41db83b504e234bc69d827925f235aa9adc03926aa0b9c6c19359a44e))) (q (q (ReplayFast.packedGroup 6 0x16ec1f488470fe62fa411082ef098e058c6d150b5805e00cc6838ded18bb2ebc71084af1c92143c2ae855f097639446048567086238fa619c55d0abe2b9427a8ae8985f03fc08e4be98ac2157c1ee83e51b0a12bc6f680330b760b9c98d4be58c5e4baa5f1cc5d108d2ebe5d7842d199d2f7e2af8563179f024c30c841c978719fc16c4baf8abe158c210860f084a38fc20e8ded00fa024c0198d6107c6211c3e5827b1bc52e860d0811d21b22e1642183e2967b114422790d2967715842af83e5095636141748d0696471e8c02383fc8f5712dc259849f096a341c6f68e491cb600dc87380ff0f55030e06080c30f452b8e2b0855f264d2b869688c8694af0d3c1d04711a32a1a6203ac71114ae10d42148e3f1c4229cc71f81ef0ac207742b180f100ea0ff4701844717e5295e22087118e22368c2ae856115c2341c52b82ed17412abe07e8d8494af079455791b3016229cc52b4aaf8e222b846838e571b460bb45574ae19cae15842af812d15c22b342958bfe955f15842af8b9f0a562aba570cda30aba15845d08ae1097a0bbc72d4ae18ebe15742b081dd0eda1c0c61983291503442c5f24a57887238fa527c0ef09051c4652787110ac207942af8a57087210d431591b31cae2a04617852b15c52a062b0855f0a5214bc56f4a578e22293c52b855d0ac229f42ae856103ca18bc21c84351676333c8d9809915c129ee27c887d90fa20fa527ca4f0e2129ce2ae85630ac2299c600846917e5295e38887710ebe11fc3344a4f8ee21d7c3344a438f8a1ee2388c5611646300c19b8c4f167a1e1c3b881ef0ac2154c2af8563067a0cc45de8a43056a0af45af8bdf17c62fa45c28baf054e471c31e86ad04461c445e14a438ac2290c1598a5a94871dc40f785610aa6157c2b18a73148629ec5178a4f150218f415391c70d5a088c52b8711a5c61c449354b3d83de15742b08b3d17ca0af453e8bbd8166474259ec5630aba158460f863d0abe30ac3af81dd0aa60cb419d83c9071a2e845de8c3306c62f3c35687810e224ad493c4b238aba15845918b3b18620ae419b8be4964715845918b3d216a38fc21c827f199d42d623290b496474c2c2b08b231c7e4c7c15c833703de158452d93318872474298fc56116592c8e15d82bd066e2c8a85ace3f0ac2158c85a856118054c36026806aa61715842b190b588ce2fca652c1fd0f161c24294837d25e647bc3994c95804e038413f933100e50bde2b08563199e16dc17b8cc5194a325436b8c9f00720fa442387bf02be314c881930a992b333c2db8c9521690446088849c994b0bdc6628ccf0b6e324401b83e9107e42f46528cd50d9e42d2652cc91199e329436280370b6e0fa441f90bd2169329664880370b6e0fa442387d519224cec090930d194a44b433f82e519394c361798c9085ef333c2db931f194a4c34648803707d2211c3ea933b05ee335425a8cc90346047217bd33b194a0bdc090533b8ac2157c07d80ff01fa330464e868909394c369868ccea64f0f741f2531f807216dc1f4883d108e20fc43687f3217a42d4362930d19224c7c66a932585f2087a98fc55f0ac644b425a85a10b4e19f433f8cc91982327465e850f196a107421080131976202c3b08caea61b00e42db83e9108e1efc9865305a60a32ba986c5610ac6058462990fb261701bc657804d260b463c64952f980b20ff285ac5b70ac2158c9868caf231e42d464952b19992395c6f3827f0b6e4ba2952c77d0e6d43c623d90f0a507082419d910aa3bf084c1224ac58a4e14a42908ac4a33344ac36e512fa5622b2a891c7950e054476198831c9cc703f433882e9024244741654e558b6e120c32c8e3b87c2387691b85ec9c030cfc1364df780a608aa6f1c0e7013d377e17382f91cc537662c8848e9ac718446b14d4b8502352a6dfc0ff0342143c66b848f10da1f026d2c311054d36863ea811c9b0f0ba41654d83891a001c1fa4d778c0e01fc13d841110be35ce3f9821c9ad70bd414082209ac70d3c1364d5f85ee067c87147178e2e14726a5c2f3033e43741104d3fa41a087269dc081013d34ce0b4815703e134261a782d899f7174402783f299cf174c9414ce398ba21d266fc6c12549334601c82209997448c1f44c8d80720f8a3d7c9c50f5e323466591e305c60b946734ccb8b7e00e466f8d6b05e643fa64cc16f048205c2646c7af0b7e00e44e28ccb1932323407e82e52605332e3d785bf007227141448b7121fe332c66f82f91b0d1ebe4e28d6f194e33ac3d780fd05ca0a245b88def0ce233425b8c3b7076a4be23d7cd6f19d60b946d48b710f5e351413c92de96e335bc67580fd05ca00d489747f796e21fa410f85890b0a0b243fb822896e3203c07c8b7099b7351414781e899a300d42de821f076e0ed43f887ef0fa622cc091930b0d31332e17382e51a1132f60838677091d32c61b58b0a995b20e44674c95915621141f04c8983720a241d04c6985d216ec8cc4c5d8faa0482628c50f091d2dc6114858d05912ade407822a938b0b0c4e285bf0b7a4d424e2ca75156e271462e8ab714ea27146469305197a00e462849c596e22712632c7f3043d2dc66328b710072489c10e827104e634cc6b14c6585f247824e2c3b707720b542d389c519b600e413992e698bb2dc46684c55908a439a628c2f916d32da410f4be18b82) (ReplayFast.packedGroup 6 0x15742b085530abe158c227451580ea37cc6f086cf188e1db43af86fb0aba15842a9855f0ac631c40138b451a3e463c6e4844f97f6304c6068c0508a2113c2b585690a2a144c26e84db21a52d166f08df30d9e16d42e98b44975f17ac03a855d0ac616dc01983e9107a21245f48baf0da21b3c6ce8c370ba6057c640804d00d603640718e551c6530de03a8c331c2e057c6408cfb088e38cc02785d10b6e15742b18e5501b201aa5d7c0330b6e0fa441f90bd175e452a619c5610ac634b48c78dfc97d301d45f485d30ba22baa5f4c0751ca600cc2db83e9107e42f442387bf22961b5c6d384c7022216845f4815f184743ec6454be98ac2158c1fd8e06975f16dc2c685d30ba22bac26380330ac2157c2b183dd07ca0fa442188b30d2e2ebc8c782e71ae92ebe1738d1095d715842b18d39231e381a56ec55d0ac6101c611852b025a2b72088c5610abe0442573c5eb00ea39642da8ae515ce2bac6f383e9107e42f45d78e47094a393c367914a975f17ac03a8e5915ce2bac24284c71bce16d41f4883f217a2ebc36881631b3d2ebe03a8ae50b6a17ba575c0751cb216d43af876d095e12ec72386fb1c9e1b3c57285610ac62bac26a8dff231e08846988c83168b01348b14aeb8ac23012573cae50002001401980271bce320c25784bb0442391c7278dff0cde135499c4ae58ac2158c2e985d115b734c48c78dfe952f058463f48058c2218e2304c45310c618222f5c09700ea07740f288051a0a33dc0df808104fe2a5c2568cef0b6e00cc1f4883d108e1f2c3f980a3034a33a42f58285111e337254bcd05012e07740f281bf0b8e15742af85631a02143c5758ce10cfe2a5c2dc8b4519d2069456d8ae5156218dc31782eb0d4e2b9c67284670de633fc21884c8968b00c41428d7719b92a5e2ae855f152e2cfc0d292ab19d21d145a24aeb958a21d443787f310b217c42c38adf80620872562c50f197917ae3a2886d218a0ea42f58d010a1e17c465e860719c20d3c66e45eb8e8a171c3b3856103ca157c1ee83e5095a19f41b08cef225a085430885b700660fa436285b10c7220fc2e58659217a17aa402c075098a12c425e8ac515be01fc4028e4f1c8e386c6f383d50c0e16dc01983e9107a211c42b886d15d62e846c081070cee123400587e709aa011c2e5880b1bfd201603a84c509622b1456f8805175e373a402c607175e377428785f110be216c4028871197a35c45758ba0975f16dc01983e9108e1fcc4474ba18cfe2cee08782d895d70cfc13d914295bf1d9c0f28d491aa235646ae85b70066143c1f4883d107e431443690bd0be232f42c58d3d0cfe043c16c835f225a1b148a54ac58962131404b80750b7200c413f8ac5050a4ac4973855f1bba373c2878b2e958b131425884bd04fe025c3b3875f0aba15840ee81e50abe070c59d8de11bba373c6f38dad0a1e069456f8ae518661a8c5588aeb07920df45624b3b806216e41f480310b7243e2591c5bf19a12b862ae85611802119c6014a43948601b2557c0530bae0fca388c66f0e22438a45bc55f0ac6111c2878ada8f5321c43d447aba2561b8236cc8770f9919d602c880a844315842b192f880eb088466787ab116e1a341108ccf175e388403a8c4f0aba154c2af8563155e394428584a3097a12d47248d071cae03fc01b850f07c630346048bf5107a10e4355878310da38fc36c848f0892231433a88a0955f0f7c1108ccf0ac2157c5578d07006e2b841ee83e51b0a03f441d88470faa0b940904ae189e611042644aaf916e2ebc710807503d615843b68563098612c472b8e490a1e135401c8e0307c6463c41e8d3510da32f46c28fb7063a057c57048b78442333c45b85271cb60884667843f1bda16ec557803907d2211c3f9821f05de0b9c6d18d8502c62b8c2634aaf9bda396c2b0855f1a0e133c01b90e707ba0f944238d850faa03f41748120916f110472b47ab887e37b2110c221116e37b401987ab1cae15842af8aaf1c920f741f284b11b0a341c07e8ba0955f1eac04b81e5236622dc6f68033175e388472b807503d615843b685630a1e2abc25e8e5109aa380c8c783e3107a21b465e8d851f6e19fc18e8335225a30cc0d28dc0955f395c5d78e210a1e025c0f291b30abe341c0d08ace916f01d40f5856103ba158c25684b9098a3924728816f09aa4be470147ab916e130c683802f0e86171c5d78e2100ea07ac0ee84a9096a3924728817102de03fc26a8e0300b20f8c405883d108e168442b87d50d4e047419d8193033e37041d583a504e20a1419f91371ac108861108e570f56396c5d78e21010201d43af876d0abe130425584b71bda392472886fb006616ec1f4883d155e121c5918c0d0aba157c34784f50a9630da591c55d0abe2e5427a8ba2955f158c2b0807509aa380c5d78e2107a62c8a3d5ce5b0ac2157c683802f0f560f741f284a7167636146f680fd17c6439a3d5ce5b1a0e2abc138802f087637b426690e70f56211c0c9819f0faa37042a58c5d22e60cdc1d54aaf9a0e00bc72d8baf1c4202042b0855f17d2211c21d84350faa1f2c6f68e3f013e16ec0718c8718ba13348bb83e516762abc1f34c5d893e05ac7248da301fe0bc40904be9a1ce22de21d8dec8443396c5d78e21010242d413f82211a0e068405187c90fe222da110d0b504fe149c72d8c5d1bda)) (q (ReplayFast.packedGroup 6 0x2efe71984571bf92ebe0f5876d1f6e057c18e4b41897a2b6243dc4c515b120465a0887b15b201d426285b9096207ac3b685cd1bba347c5d7831d1b223edc6b88677020e0bfc164880d102242e43f7822d0002087a5d7c15f18e200ac02692d290f72b642588103168221ec660843f1bb921ee2b18561231e2d040818baf10f632aa5d7c42d087e373c6e484410872379c6ea8b478a1e115a5a2c4d518592d0603a8ae78b72478217bc2f7195521ee56c81030abe158c257843b084a10fc6608cc910f632d4657850f088e2e6256cc10300ea324432085b9087e33bc01c83e9107e42f421c8cff153716e463d408b8abe158c045841c952f111c5fc48d985ee10ec65548bb8872383243dc2f710f332ac2188cba90cb10e471c4863834a028a3eec7dd1161217691b914a8adf15bc54d48558c560eaa2b7c55d0abe2d1c2958b40820700c403a85b901b6157c2b1827f0bd61fc43e488450c1e1084212841d07d201f46f18dd481b7036c2b781028fc7064c051456f80ea130c25b843b006216e42b786cb87d21b1e42387f30bd700c42dc93328adf00c42dc85cd1be6378413f86cf241e08722b6c4351ba915ae2238aae8a27174c026822a89c316e410e4407908621fc8a243f38c2209b20cec6070fcd040e06d8cf7020610d467f844719fe025c03a877103de1d7c0ee85631acd040e06d810301b633c403a85b70ac615848c78cd9086a088467f8c5701c64c32081c43b19dd036e04b80750ac207740f285630bd6036c6828cf7037e342c2da856b19de00cc1f488470f7e13440818cf1231e088466c8c57026b013403741039a16341467785b500660fa441e90c50102025c0ee81e5037e13cc1f984110c0a180c20683d30ac2157c228813517fe16d401983e9107a0fb408187a2826b12142674103826a19042da803307d220fc85e8843111a310c2b085530abe34041ee83e519c2040c0ce86ab22950676271887b10ee1f7c451819d0ade14ca1f9c6410b6a00cc1f488431166211c3e5883d109202041e98c430ac2154c2af850f0a2634041ee83e519c219c42b686c70d961f9c3018407114a21e43f184e109c601441f947e38aba15842b18c1f0a562b62320c5610ac6174c2e88cd9231e33c22b6c6710aba077434987250e5e14a42968ce915da028c13892b3075515ae68580750ebe15743b6856b1a061bec367856d0c132b542958c128adb157c606456b894234042878431012e07bc0ee855f19fe115c67882210ada315a22bc55f0ac6111c5fa40db8bd62b9c06d845709761d7c3b686fb01bd14562188e2c88af2b9c2f580db08ae12bc03a84bb0a2a1b3c722850f012e07bc0ee855f0ac62fd42b58dfd044232042188e330adb03c40718a688ad7111c2188e328a2b15742af8e531c9a143c60485610abe13d45ff4487890e1b443678d9c890f394c36b8da688af01d4712845701be1b443678d9502c6385a22bc75f0eda4bd206fc55d0abe3034609852b025a2b5206dcae70bd601d428a84a50ad60f3c2db803301b6037c7088e250cde0fa441e87e708a715842b185d30ba2348c8c78df481bf00cc03a85b7079e12942b0856308a6037c46c88470f7e43ec6fd918f25a234a2229c0330be2073642a83e881bf129454b40db95ce17ac28a856b00ea12942c581cd1c22393404086030c0a2a5c25280e101b600cc2db83e9108e1f2c06f883f217a31342a9809d0332452c03586c70d96012c86940db8b6e012406d41cd8b222b9c2f585150ad600cc03a85b70aa60fa441e884710da1f2c3f18c4b1c4a2d1463c81cd091e00240038101020a115c320848701be114c06dc0db00d5114e432845281bf00cc0ce80df0139121e04b84650885115e2af856317e9073601985b707d220f442485610ac6073467d8df5231e4b4469141cd8e1e312c01985b707d220f442383cf09e6154c0e68609090e15b4061807f08ad18262ae8561180115b62b08563090e22ec0058df5009a463c6914457812e18220e6c6410a221c3c01985b707d2210c45988470f9620f443688490b2214a434986c70d962284452889110c6073422b856d09be2b720e6c1cd018221742bb456d90c6074c2b68452968b058428a46098c82110c232860895bb16442c58d829177121c1f687a290bb00cc295846901391f8e57385eb0a2a15ac01980750b6e0fa441e886d0b22143c24780070fc621740b08c8a90bb211c3df803300dd1f8e2c885eb15ce14542b5803300ea16dc1f4883d10da143c247800702c21f8c3af876d0abe058c37e8c0c8fc716dc1f488470f7e1b440b1806f18cd15ae03a8dcf1be615ac36881631b211ea61e985f110ba1f8a2e6c5610ac6174c2e885939a3e463c6e4456b9be612946ee866f00ea16d462384f30aa6164c6b8810f0b9a162c30086071a921ea42b588ba8f531dc40f786930d2e1cbc1778dad1b220d3c14282d31b4a09a22e6c50f0cde16d41e985f110b6217445988710fc61a4c244848f0b9a173c2e887270e5a04d48f345938cde2b1443688b905ce1a5a2b4c3d3158a041c3d4451595ce17ac03a875f0eda1bec5d78dcf1be6378436785150ad2347c2c98d1f03d615843b6855f13ea131c1f28d71063e057c5df82ff1b21164e2e986cf0b6a0f4c2878ddd02222b7433585928ad742f42f745699be637843678c470ac2158c8c78dc9089f) (ReplayFast.packedGroup 6 0x9407d810f050613922e7caeb0ebe1db42f482f90b9e4cac40045cf95d60be401a85b5043e1fbc459931102d630ca2c7c5b50fd2163c2e6c0352649163e45c8d210b6a114c2d085e915b216340af884b1001163617382ef09ca200418890aa88a7313c40086751a4201242f485b908a614441778ad915d613146e48039097a30cc36b923888a7313c40086750ebe1db42f48ae71b92114c56c84c5186d114e22984e515c6311c01a85b916d1114e33a8d2100ae1dc40f781eb0eda0b0c2298801063608e415285b905ba163457585cd01fa4c4a141cbdf1bea0f4c16180890b1e0a0c07c87e70596180470045cd8b720b0c02485e902062b6417e84b10112311c33b858f03720a0c03d92888b1f02245ef8df507a61d9c0f28db306ba09f410d87e90fce1804143826c8b1b20043af876d0bd21a3499544538cea3132025c5b91536483410f40498bd2172c2e985d1009222a433a858d15b2114c272804b02be2002229c5e90b96174c2e88049115219d42c68ad908a6313c4008c7905d62bac6d9867f10c916362e985d1009222a42298d210a230bb411d880080970b742294049809213cc03381eb03ba05d402484f300ce07ac0ee804b023605ba025c5e90b1d01262e885d30bd230cc5a088bb0ba2174c0248aeb1866202c2e6802d08a631242e785850b1a154c17483e9107a211c43687d50f7e13945718c4701fe012a272c5610ac6312a024c5d30ba230cc2518c47096a2b942c68b4102c6190407f880b0b9a00b42c283e9107a21b42478511091a211c3df87d51892173c2a980490239012e246848f023a05f4024c07300de07cc02580490db213925a0c5d10ba630cc2f4880118f22bac5f48b4098bb3edc6884be980ce2fa2405c5d10ba6202c4008c5d18f30bbc229480b8bd222ec2e885d31016317625c8aea90170be4229c5d10ba617a4229880b186605ac45488bb0ba2174c4058c3318ba17342c28029043e1fc43e98c610942311a62ecc5d006e31e2624c5610ac631248c78c4498f3161487f4c5d8ba2174c4058c3308a617a445dc16315b121ee97f821e901717442e9887b15d613cc405487b917631742e985d1115216142f4802b043e1fc43e987bd00de001c621887a98bb114c2e885d3189f0884626c23b1a41310e01a8120985b36cc8c78d18917717342c291e088a7174c2e888bb188e20042f48c4315b2040c17e85850b1a47842e6842708a613145758c2d1172230443687f3043e0014247850f087a2b9245dc5e918862b642e985d1100222ec61986d70b0a163425884af15d6173401c919a989735d48c78d10988707ac0ee88bb023605c245dc8bb17d2310a623c5610ac634a48c78dfa9887310c2f484e09887174c2e888010ebe1db42f48c37a6562baa5f4c11b22e522ee5f48ae30ba208846fd81610c8200d407f85d31002161409090d90fa6210c45f8c2d15d612e445d4c2d8b0a16344254be997d2190401a8be90c8217448b9822121b635d25f4c5e9177f058412648a98ac2158c63a918f18b5202e34685d10ba61d7c3b685e90df64c3c61948018ac2158c6c9918f1a291f96216858f033a138403a877103de15842b18aeb0b6a1f943088287011209ac21c843f1002463c15348019bf2372401c83e9246e2a6a3f2c07515d62b64400807515d616d46918d211a2234341e986710c0e1f943f993410442316a400c5b50ac2158c8c78df51aea35341e986710c0e1f943f9934102be31d22c7c19d09c22b6408180750b96163c2c285d30ba22bac17e842d08a620046908d111016011c009805918b600ac9a087e90fe21ef4422806d01b222a468680830f46041c69484af11770fa42e648a980821d9c0f28611050e09b486781b906b9200602080750ece07bc2b081dd03ca158c8c788010c220a1c044826d06ba06e48678439047603da400c5d11aea0b9c21684530b1a162c3b381e506c2353404188bb1b660d0413c82571002215c3f488a8917715742af828903720ea43a48ae504e62c3c588852b15250bf62b085632609067603a819d0ba613842e88aeb0b962b642b0856302be2efc1fd8d20833b01d456c84e102062fa466a88bb1a7210b47128ae31c9a0f542dc815f191600ac026806f0f6a16cc40787eb0456339c10e828d05fa09c485592950cd606746b248bb885a38945718e4d07aa01d42dc8223062222ec57590ab1aca19ac303823b0fce322c3da802b21f52fa627088d904762efe56c85630ac2463c5718bbf02c610fc22084c6977f2b64081807518a632bc015816322ca331245dc28711764a5246ccad902be091a45dc0890082043c10b8311215616b4118802490cb1d7c3b688ba89c301d42708865102122ee6d8912c90cb10fc2208de700722b942dc83e9107e42f454d88649023040c46c8cc889c3204403a85b915b2040c43d82f7085a13845df8dcf00720fa441f90bd085a114c54d88ba89c301d42dc84b10ebe1db46ee803907d2211c3f984bd09c2057c3818d9905ba0bac6be925f1b711386258807509c22fa413e8db897d312c427082710082171c0f781dd0e8a06e44478d590c22433c31c847f01ed2efe081887b05ee10e4287887b00ea16e42ae85610abe158c5a08c0917fe2fd45df918f07fa08840238be91bc238cc640846900d52fa62b38dd51a4a4b4463e4bbf8a1e2efc26a85671bf1)))) (q (q (q (ReplayFast.packedGroup 6 0x358609f911c9abf0ddc9634d5983ee480a443c78b110d2b9e2398ae69a6b0a1c94a405180a234d26a5c27d04e63e9a694c1d503c203d24dbcd291a9626dc1b4893e9a970dac1c189269a5326944e483771255349613e82731f45348e2db88d09a2b16fc5724d0d8b760fa2683c41901a21172673c039043d3376360927299af17642ed877499a3080c95e4c878a7a321a667c6ad0615324e04480850549321e2488c7898fb10fc0794c7b981229a42348bf498f3061c2904c2783fe309a62ec5a30b3617fa628c1df03ae06fa24dc015028a126a309c6130839313e30585c10b6131362f083fe989708d418e4c49989203a40738e5e989339e40708ef0988f0aec15e8b20988b311417282f91fb131167b282e71e3130de61b82e705ca3d4a61bcf1705f23f3a616c1e503c6301690b82d897d3158c06681f0975f14ac2b946d589ea1b525d2c669048e191c11c4b699ec60be484e4b47873644925a0c64d0b612b9e29b841524aa16040ea81d90a461d943fd4455817a11ac31e84548f3f08443cf857e95cb00e498d4add811209b2432c78d0df5202e3cc9282878f080c1e347e582fa1c323a9c1f703511c460fd846925811c360fb81aa8db307bc0ee8d268dab1e0c95046cb806a0be438846898ce20b2233ac55d0abe3024567852f181d13863a283aa889f03fc62840df8bd2138422780df023601440f581dd047605c2339c0ff01fa35f2320c51b0ea61ec22c6c32d02e112762b0855f08af19f424e444f8236163406fc5e909c212e406f85c70b72128c6ee80ff006a113c6558d4b1b5a1d1422b859305da0b946c88d710de6173e33f86a68b2700d486e821e88af068425a8de6889f037c25c803d085a373c21c8dd50946377425a84570a1e379a06fc59301be17a422786410ce6164c2db80370b9d19ce0b08ad88c8316dc2f48c53020600bc2e7d2270899164e06f85b70072164c3658c9e8b2700e406f85b700a20fa442387f3089e17ac11d8c52889f00e42db803d07d2211c3f98049107e42f42f6821d009e0aec035444d85da087a06fc5e909c200dc01e85b707d220fc85e88470fe6014402485ef0bda1b1432c821f01be0bb417991031b1a08ec63540df8b8e44b43a282890b4e18e2045c7e70c02022a06dc2e505e635b2028c0511a5a17a406d8ad901be16e422691e11a3d11362f480db020610fc64940df81be34e417781631a29037e0f5876d02c6345418e82dd18b9036e01e80df1a3e00e42db83e9107a113469880db1a52014469684b51a7219bc2148d23108e1f5486280f90ee207bc2208435192634946af8081088e346420786010c0e3434142844f054e09a2227c675067e0d3c6c38d10889b00f406f8d1f007216dc1f488470f9620f443690c501b634a433a844d089e348c287848f0b22102c22384391a49113e06d8d2901be347c01c85b707d220f4862886d108e1f2c216844d8cea324c0d083e51a462f7c686827b19ad0f962878dd90be1037e21880db1a52014469684b31a6200f46928b47084a348a06dc0511a5a128468f85b70942347c2b0855f07ba0f9468886750946036c69c4051807a17a40288d1f089e15842b1810315b2324c25784271a52348c26a8bf3088e10cc6924051807a13cc024875f0eda17a42db803900a22b642268d29095612c469886fb0b26037a226c3d109aa0fa441e884910da2b741fa87e7009e19bc33b8c5b1a722ebc6884051807216dc01e8c4507a201242ae85610aa6158c1f4883d108e210c424886d0faa22cc43f86411a6219d42e78d2909aa12342458bf318020fd4339870d0186014408e91450daa05f40fb81d30f622294448844d0ae9173e2b0855f07ba0f9425485ce8ceb15842af80ff01fa34a49938d108c8300e401e85b707d2211c3ea883d109201242ae85610abe19045ff8c0107ea14ac003811c8c8300f42db85610abe135469483dd07ca34441f3c0fd05ca0f9a2e7cd11265a34e2227c4f302361d7c2ae856103ba07943b6855f0bd2173c698844f1a46109c64981bf03422b345688acf09ea14a43048ad70d461bea2e7c03d09e61d7c2b0876d0bd212fc37d8593180a129c26a8d28889f00f4622811b0ac207740f28d31089e34e42e784ad192606fc69481a109aa2b32227c4f30ebe1db42f4868d0d9e1bec22745cf884e348c2b0855f087a34c425682fd1a51164e69c86cf1a59163e12c92c285fb13542878bfe846f07ac0ee92fc81b70ba41f3403d807a22a42f485b901b62bac11b810305fa1f941264237805608dc17c930281b717a4270803d115200ac06d90db09c9036e01e88a9046e4c84400858f0de600ac2dc930305e6497c06d458f807a046c2c6c1eb03ba05ba288c3970e95114e2b085630b2508de07f80fd0b1a311c34484e481b715842b18c2c807b08842dc803d1bf217a421c843108420bf46e480db005e1b2a01ec2210cb61d7c23285e90ee219a4690803d08a6167c2af851102062b6417e84b10986022c6238dff1bea143c5d2823704763edc40082dd09c914461108d21006a1444024804a8b1b15842af80fb01fe127462342838372492201ec4530b462bac141822100790a0e2b0855f0cde19c462383e509c900f6690805715d616d422985a50b4616842cf80490bd2163c2e7810315b20bf401e81110b1a022c6238df507aa1f9c3038d4d0112) (ReplayFast.packedGroup 6 0x4a0e02e83fea5031104240523388fa03ca8c4c2c524b92e965d280170eba47148c48a5ea387179411c518980f646240659282a3131d748e28ba523ce005a86ec62b07452e9686e87730eca1dc43b5807b174a43949974ba588fe1d74325820700f61dcc3b287710ed643945d250dd8eba471400b90dd0c964bd286ec75d238a005c15682ab14b142b60ea9232988f0f741eb84c68043008c01091c922f52c661c2838b171125768569140905320a41a349578e1214b40be91c2914714e4967472b8026034c8f2470383ee05ec62388eb068d191610a8213042e4a0200bc01721ba17f43b5875d067a142c3814017966a1d7400b84e38416492a00bcb1921ba005c3b586450c8e4cac8cc895d0cbe01ec9978b31165a2c841d686ab0f06155431d8951129e2c5c8bd832709c620d444a88a30c56221c8c4872b166d005e32386490ed6124c0a0850112ae13bc8bd801707fd4cbe198824ca6572cc44a8894f09ea16c42498b2c92bb25749959302a65b07d41bd83c0a6074c0c590532ba3ae437686e8b32a64b084c121532183f611a42bb52558652495298fc5a10b4e195a8e1c1a922a3470c8a8531b831a09aa988c1e701ed4c3e23f80f2a6174aac51245738ef215ca86ec95d23324372982cb190db915ce0fb85728dbb182c31c4573871214bc34786dd0ae549366af837702f649322ecc5d90bfd2d063288b4089271404249495d92ba192c599528d92ae16c2928c2112565444e858911289c72324271868d254146561188064a2c70c8c946495da332465406591632505052627684e902920ffa4abc3dd07b213a2465c32b24a208bc46548779662119c595474d92b625742d846e392aa255c2d844e38d5e04e43b2876b10ee207c271468b842a084c40944e389c6497424282c30d15124e249913c8dbf1b8c3a686de96bb2d7415592f496bb2d741568a58a6072bf41588a1aa5fb061c0df52dd8d1e1e0c96e52f596ba0adc51652e98282140494352dd8ae21b7644a8893119222f436e874f22a14b4e046826aa58f1c240be87332587470c0d452c18e160d2291ad23522812e9607b80c917494afe1a78268a57b1e0c2bb414b82960c7a58cc62916314a9691a92a4a2031e0c34791009633466458c51018a5e35641c49100a18343048f25181a30215d295dc22f04894ade19786fca56b22f49524e9b84fe09cc74d52b180b21172956c2af057628d23fcc7f91bed4a5629b857a96332c6494a807b14bd4a5694a8b32a55714bc1c190fea54715042bd5295a5464a5452f52a3a32a4a5603d8b18a34f077c18f4b258f16469c4434b1996322c9452f4c478f0e15da592cb250b82091c14f928296332ccc58c8c47057a286a623cb19188e286286dc5090a8615fa58cd0db08fa436c232876516422cc458c8a9503fa18c421c8421086a2cdc8678523070636e4597528d86f643e286dcb250b82091c14f919c964b4a34519ca33142a288486d8b24a51b16542cb8657019a4a0e998919ca4e710e48ce526b822a07c292ac37b21fd0fde2eb83f6956f2adc3f44df78bae37da923c1f5246f0e0c46952278a9a46ca907c20f08fa03d26efc03103924d3262cc0310006072662c821c835f377c73282e51cd106b60d681c9035d1f762aa87dd1b3d482e46a87308fb31df43ec4ba787fe034c1504b9d973a291c2348ba69497292c1928a3ca4070ae415d8a60a3f72ddc1568a8a946728cc15c82bb055e28aa52fca5f05720aec52c41b3810e06ca8f3d1e705720abc5ae51e796da0aac5ec514383220d82860c0cf2285144e2e98513218217b28ccc75d23891b861e08cad0dc1458634791990aed139e0f091610541018603084e70801466e15b8a4694bf29b415b8bd894a31e2c8d54a3394a2297c1558a32a16f0b146674b19840202c40504b158ef21a3c36e4851962a2c641918b26836706cc05c422ba16e08aa3fcc7f910a21eda87cc1fd21f146566238a1aa2c7311c03d8a1a918b20f442483f4861b03a403541cb918a233c40d8839061a072c1e0516186aa023c8f2515b86aa09b258ac32506522c528a5c5410f3d450e04482a0a2570e4416c40a1814244760f380eea20f032c8ce50ffa312441c44350f98f16482c44350e3a2c201b286ecb2105662bf262ac04f00d5288e15e8a22942b285415a82b31431285657d82bd14291eae3d58576814b08bc6b040a18b2e16543b990cf01de2fa406586568007029400180a0916b01648ad4897a25615da409c0cb0541197644b88b50cb90b2e19f82cb18aa204a86dc2b116012ca634783291fd52c7e14d865696372c6c1be8365163d2c6e58d83711651433e0ea81e101dd430e01688470f7e01ca85ac05907fd427e2e985ed114e22ac407884521860fa272dc67101fa0b2a70ece1d07d1395e0af81c49cab048c728c009014539260fb8db88e0b348c026883d108e20fc40787bf217a1c1271fc01304d5388614d82689c0716dc91c4e018a0e4afa6f6d2e5248d378e8a392dc9bb315649464dc189ea4ab2390c7650e4123962d688e4909716d44254db98a524a8a6d2c5bf25d1368e01a90da9b3f07dc95b4d8783ae427a3ecc3710fb1313e2ec8c4e985b04546164baf83ee2eba3f2c52b0fc9113601a844c9b0b00cc1f44d8387664cba6bbc0d32575359e1c991fa826315340984c4b8f3a442a0a3c1471895)) (q (ReplayFast.packedGroup 6 0x147428f876524a547560c891d4a78b14ec38b53c38a0215642aa850918011c6e38d871f0b614f0632487faa77f16ec6c253bd8aae155460453bb8bb217fc2ee8460a773176c35c85b089fb21fc27e53b78342216c9dac88d0a6522fe3cb857a839b00cc0e693aa90e721cc45f53b38ab6155c0418607082535ce6b988528a7f155c2aa853f0a923022684c10f1a114ec617c9378a757156c2ab93aaa75f155c2ac866f091121ae03687bf10d50fbe2ad855907dd29ee2ac855514f620ea9d6c87f09f14eae040840ca753068429953a78aae156407f848a87e3013c1f842c98cee0b229d2c793078901c62828070a7471e1c2ba4b9b88da11ac5cd4b2583fa2c929d0c69d0d422d029cec3b90d6e1dd2031c06327394e7e105857c9d5309fc1398ea8a147428c11c4f1585f20b9c78a539d8bce0ffa9cdcb37161a1a3c59a44ef8d7a13ba9ccc64b21a24e641515301a42e0b52342c5bd26011a0634286810ee94e66067826ca52f11ec33446798cf619e43ba4d9d8e320d821a4d2970691366e28592cc8d6736746cd81f08d6317042ff46338d661ac42d846238c4618ca9cbc79523261ac434e86fca72b0cd44715393867a09129c8c6b70149483e3c381fb08da15da1cec39d244101ce0df80970f5d01c635a84ee800301cc0008070a1e3335c2ff4f7f8c1e10723cfd1cb0f3d2d366228a268f3f2d343cf920f1efd2fbe9788bee94ff44e40df479f8a922d340f08205037e29fc3cf8f7f9efe43c45bb4a7f969a1524102847d0afa05840794a2794fe289a3cfc79f02c60f2a2f0d23f054e19542f0450d8f2e14342bf538f8256049c1dd918d03e2060c8f54c5d98ba09327bfcb4d0a923dfc8e5812d23661d743c881c503c20614152828507454e369728025231a015c15342a984260aa28cac0772329115e268845709912fbe5ee83651799092610985a50b3a09225a6d1cb016e02c4878938a95172a2c15b8b4c964f2c9c9018beea337466c5868b2106fa2cda8cdd19b17060e045cb519b86f20e1c5ee4a3da3362e1c15d8a3ca3370ae48cd538ba716297c590538ba716297c50d538b857a297c599494f929e254401252838b424a0a9c4c5950b3e18e202ec40100ba1fea658cb1b161232c458953878c1a18e29c2c39b24014e0e05b81c4a703037c03a537f841614343cb8582a6fb17f49aac7950cd10496070827f26a9047e0928005023d2c7e026932904311b2e2de86ca8c2b185458f4b678f062d9a86dc20b21b5388630a8e2089371ae424d537b805a34329bcc02b0fe9124e35c8492a51f0e5c94752318aae48c2626c05918994d3e97f869a908314c44458840a67b0684091800901394c6e43387c28cbb1e1c32e8574963f178c58f487790ee2cca8afd11d22bd4c3688e816ea587020c99e528da16245fa8cfc66f0d3145a602687a780561e9c10f50c3a18623428b0c07f04f64bda850c5bf17e13e4e60b8327176d1b860fa86e09bbf05f429587529a2f16fc9864ccf8d5a0c225f8c27b1bbd2fb68be931b22d12fae12c818507260d7a5f3d2c30e6923ae6ac88eb06992bc60b5857e958f171c2e74a858926140494648978f06458236ac78309ea225c36a48b183be079c04a90b0905b29845788389158d208e1d786ad064a0b144588823105a073e66781cf0695298653082bd15092de62348bd096eb32b458a4b73842a0a2a531ca63071228f2413c8271abd2db6029822c92bb25741a64ac986de0dc45644b678f0a2fb25b0c38912ad2d7e281817096af0bcc7b24a61950a0ac45bc4a3783fa15da050c0a10c5e2e92050c0a10eba47145b64a2d946e298a050c0a10eba471451646338c6616c2529c24d048a01dc11c4a4b8ee61dc49a7919f04711eae3c186ab09ea1eaa51cca391496298251cca5306520c9c51c4a5394a62e52563cac7056a2a82542cbf1056a2d9a370c6ad064e1b821fbc05307ed284e509837d0706282a509ca1306f62922523c915056623fa513ca47144d29fe5ab82bd056a2d4a523ca47056628f251bca3705662a3252dc65f1f2528be53f8a5b145d28c65428a3094ff29fc15a82b117cd2a165ba82bd16c129fe5af82bd16e528c65188a8494b7296c1598a7e96ef28b45b6cd1716d92dd65f582b116e928b65368a59056628b25b2d37916ca2fbc1588b7696cb42845b25379a6f22a2a5b0c2b516c128c651882b314b94de68508a60a6ef3a641478ea496db2db41588bd8a6eb070c25b81bca6e700c47454bed8ef22fb2050c07b01414dc61b78bc0a46b14bc91a526b8ee61dc4089926aa6db097c04a47898f120f029b5c78507814d9e1718fd8a6cb3f141739046a6c719fc16b5359819a1172370c7850dc101960648064a6ab1e9c10c534f80be470a24ac49509d94d2e5cb8b910a522e3a9a4c61504dd4d062e285d88bc317841fd511d83ae4472472c14711c92b061b2837b06fa2b02988c1d726214ce64eb89d109ea27325dcc32917714cc63c28789182d4cae05980f2a45313d45e94f938b821762050cba5016602827bccf79051e3e4a594c37d1651069e0fa837b265a48a40d340a1840e4744064930f014217649954af195e20acc1bd837d154d2bc61bd837d15e14cae3b987650ee21d7499551c38ee61d943b8875d23854cbe1b083a4a657093412383312385021e043808503e14bd608a835105a5) (ReplayFast.packedGroup 6 0x3f22171cf3f05c63c7a50ac22f054d271635b939491470cdc96a473787121a3c39b486382f60ddc0d548078f324a523ffc1f70a564e8c915851a8fef4264120900c8fdb44d435347e395522b045648abc8e9f0204431470f876e0ed464445858502345228cc39b079114162b0921a88b308040588d26881f124445143718fb22e521a5c37722810d1e0bd8346868316f46b542c98b7e3612163c74f06950afe2348d5885530dc40e742778a361464387840e820f041c16442758bea17ec2d8422b9efe110a114c5a50b3a17fa113cf151f9a0b947a34225a0624104223903a81530854154409b86520df434782fa800f0edc1dd83b50452001c6978d4519b609d457d8af906ca2bd2003c229076e0eec0038cdb0c220a1c1378ca7044e026c17a82e326a1026e018801b03d209c410c87e90fe21f241638d6f0136057c636804d0249026e1dd83b719b64d146e5808107a609c41b181e903b60ee41da8ceb0152067c07e809b0f460ac41128ab8844f001c66d8287194e09c401882291b1e0bac10c87f10f920edc1dd8cdb268a372c040809f0452363c1df83b70776336c308826f003607a411183b9076a039c15a8dd1058e35bc17f8bb10cca0912003c27104520edc1dd83b5045635149a28611050e372c1378ca707a6020411380071b1e0efc1758b52844f00c41388363076e076c1dd83b519d602a4179819f04322a8454f836b04ee2a9c15e862d1549001e6538031003607a41638d6f05c60afc10c87f70fd2001c4078226858f0edc1dc82d2857f329c1db83bb05c62d440f4803105c60b1c58f815f18d909de3f688070fe21f2415f8369013508ae1b183b70776093c1458097138a35bc1a082e316a108a60f48da90a0a351466d822918da013413b82710512329c5b1858a845336a42828cdb1a8a0ee41dd83b50fc608a41398afb15ee09046c78327160617f403d8a15160108a62828cdb1a8a07a43b981ed04e20a24653845926d200c46e5822b02ee014c3ff88571b8a42e43f488b50bba08743fd85850b7a2f841148def26a21bc417f8d8e8fc736a46f4827704e20a2465380310bd61fc43e48637194e4da41db83b50fc60e9213bcda9145236a42828cdb0776351413b8b711bde28ac67582f915e928ae1db83b907762bd493a935694530edc1da8ca71a361eba282c2851a5d11669a3809718ee00c49b481e90456014c6e284590482363a115cd4503d2336c1154459a68e336c0f483b707721dbc1dd88b50bba016422c84011ba201ec5158b5901ce28a417f83271ade28d416d850522792d662168ca6945707a41dc83bb076a2d6451582ff01ce27146b7431f827e0ee43ba831f06ae30b220fc0f525d50b2e2b0856307f5012e9e98de7087e107c6f3804b084a386a025c2cb1906107c6f382211bfe15842b1804b0b7a396421884ad097238e47238e4f0f5b111c26a8bf28097332404082cb1906107c6f38031009608743f887c91a0a1eb45ef8e589a0b02041108dff1a0a12ec2578e4f1c8e135404f80d914e610c471c4bdfa7a22b6e17c93128f5b1fc41108dff07a22b6c9e887ad00a64f549c0441f999200c402585bf25cd0b2e664803100960b2c72c85bd1a62386c10e87f1108a107c1f48de6883f2f7c6ae841f17e2038c71c4d81a4762342698c2cb1cb216f466480810062012c8fb42cb999200c402580e11a6237fc1e88dbd1c3602049e98de7013e0b2c6c053d3809636926decbdf1aba2fc42df84251bcd34c61658031009615842b1918f1a6236f470d8bdf1aba0a3c2c54dbd809636f46d28de69b7b02041e980e1059600c4025809f1b031f043d193d115b7131468242cb8ac2158c026804f15b501ae26a8d2a80970b2c6c0804b19064f4c6f385bf0ee207bc2b085631a6a0a9c8c78dff009e10e403580e91c71012e2b1804b1bfe158497c404b809636f49c0807500924f4c6f385bf191a20f441f880f217a37dc15785ec9b7b09fc6648dbd1c724f4c6f3842d1c36111c646883d10922abc9eac23f1a6136f62ae85631b7a33240768665090536f602585c304e209ec1408d5d1b7a1d143328804a7a710fc165404b809636061398d5c8097012c165c27f1991012e21f808927aa09c46f3804b1ac63602025c04b1cb24f449e9827105f20b2c1f9404ba7aa3964138877103de0774682804b00ea09fc6648089037234d492482a7087208fc07b487b8b7a21ec8cf404b84e217a40818cc9011201241f9843f08720d3c6f38e391b0200e4173804aa7ab09f46de53d181fe03f49e853d38ce219bc9e8cd8115c6391a9e7c7710ebe10c433452a58efa4a92905c66f091d162e03f822b8b16161c2c2822b04a9162e10e8ab70fd2162c42b8254956f2adc10e41cf864a0b1438587790d1e073c90550fd866e43f20e7c81b104a073a937c52f03ee49ba9e6c6a50d3e16c28bdd17b0cd10fee2ee83fa8317063c0c5524fa49e1cca9e5c20d0785083e107857ca3df1ccc8f7936aa78f07b4230529586760f12929c5dd263114d665686da882b11949e193c7082a4a5423293c3278e1054929875b0a6a4a1c0eb857ca4a7156c2ac8bf3082a2b9c9e3418b8316009220ac55b0aaa2fdc9e384150922494a9e4c75d0c92176412086fea4a715642aa8c00882b4f1c20a8465278e14e492951f1a3e20f029e3d3bd278611942a0939ea4a7))) (q (q (ReplayFast.packedGroup 6 0x8964c68da507b20f6c15b82b9055624144ea8967154e11fc06589cb044a11641bf892c931b0f644c685bf1b4a26a415b8e5f18aa3b824c6c99d13660d8c4d689510166263448249ad812e0adc15c890513aa02c496c892d14a227424cec0230032007c008899d125a26b405b80b1129e0adc48249ad867e007c2d48da5135209c4139826d1d4926a613f8da4933b064c19f8993077a008c00c801f0022253c1d382b90c5627524c9c2711b49263615b82bd12a218bc4ea4987914626f21dfc363077e26f44bfc7990789254e42b91369273272c9ac8904925f0f741eb906507b6417c4bd85ad0046264416b8fcb05ce0b94162906b1e8a26cc28784c320d11e5e3cb91d8925343a41f4490f8bae2db2467c32706462e5244ec7111395218e293852f0a52218a415c4750e211f7e26b851a8e230f641ed8da88e1b11dc9ac43c381660a2a0e7c1cf078626f2292c92912820aa449243c3841a4acc8eb833700f631721a5c32d057e0d3c1e1431b974a46b20e7c9bd0e1a073c18d854d06950b8e51482e286970cdc48291d712723714497846b1246149c1a589410e924e921a5c3cb126a0f74104910b25660f0c3ad893d06c60c9496e84f309ea44f4498431b839e26f4482831b06960cdc4ce434b8b5a008c4928209065a312c1a591ff05b20afa1a5c9390576247a18dc793224e24941048d5c839f26f4386890f130e47fc4828dc5039e02f44f389a910160c6c4be82a913c9073e6e2898723fe241429381cf0637149c2d6802310160b6415f8993133e268c4b9898d0ef21a3c38583770e66237444c85390a82265c3888998857f0824196813f17620c6a0e7cdc5057e47fc1ed83dd039e05e40be817b135a14943ac91c4857f0f641ee85550ab2156c4ef89db0a0637a20e7d1ff03e637143ef889d119e202c1a58133027220ac66f880b12fe0ddc4a981cf12fa0afc4c1495393fa0afc4f2482b87b20f744dc8977136a26ac19286ad162a13cc275434b8b5a166c35388cf07621ec40e987d7104220ac1a589b912ee26d41c483250d5a2c540d484f3023645da1a5c34b1316282419290b68697237c6af82c5172a1de41a547df876247fc0f98dc50fbe04cc09c895292ff202c09c813322520d8c4f1897f1356073c4f749e387b20f7428184ea92a7337c4f183d907ba472c8e2895313d5337e1ec83dd13e2254c8e249e387b20f748eb91c513c61d6c278897f0fb226aa4a9c75b09e1252e1ed83dd02fa05ec4a991d5129526ce1ed83dd134e47544e7490f9c0226f2478c99919be27aa386c70d1209218e4788d8f121d1c364de88630e1926be4d789fd0f0e280a4d7c7810f0627ea4cec2030786080c625859b0b520e6431c486390c6449c4c3c59b0b52475c31c48638732228a386c9bd130e007c00880b91c36472c8ff80971b8a38e4431870d133a4e144dc499d9ab2224c88789af1b3e1f944d9470d9b8a38e4465817b1c8e1c341b78def0a561f9489087d7104a49e4317899c9bdf0f6c1ee938513ee471438bc7590a391c36386852b13161c5c4c0470d8e1a26be1b188a28e1b05ec0f9870d221e224c2ba87772389218e46581f323fe025c4d78999270a27fc6f788630fae20946af82c5130538e631789e313f611ac4ef49e388d211b44f14e1b803e00444c380b923fe232c49289291c36202c49e4e1ba70a25041548922940f0f6c1ee92670a3a07843b282a492bb0ddc4ae471787b60f7438b49b3935a05e49334987930e475c2cd85a91c35261e71c88cb07ae0f6c8ff8637088618bc232899d127226cc503898705521f64501925113f5391e8828d589c73371432c83d707b6110c8e584829c3718e4700c793238937be8ff8dee9bff37fc296852f13e537fe49a8529126537be4658def126a248c49489250a520aa4499893d24ce07549594def8a5a14bc4f989af1332260c93382a903aa4acc4fe4de9828213aa6f3c20b1c0137463518c469b970f6c1ee93c49b8b19541ec83db01ae118a6dec3d907b619242314da98c92116a6c7c18724cd362e06b90c89adf05ec0fb878309ea2ebc44a889111262324412910f02fe06a416f82e9254135ae19a922e9a1f07fc94f47e387061f8a560c7e31582343a6aec32d221535160ff92fc9a63404417590469a4f48fc93092f886931c2c1a44d1b8b8e2dc2682c32921fd33ae196917899b706349b64cc98a0244f2653c52f03ee46f2644c591091131363248c4c990714bc91b8383256a20ca63bc60b0c1a1dd2636c2ef05d6413a5f0c6350c4a16c25efc299243e0fca5d8c75b22152dc68a385b10c220a925b1cf6101ce3a2a5acc6b7259925763be852f12b92d4e13f8ecc8d6b165c6c544958d6a1252350c69d0d4216c25a8c39922992c9e6499288963f11b43ec4a8b83fe4e3c0b84a23964e2a2c9018a2296071d941514b01a41a17aa564c61115912bee1429292946b169c51a4af78b6e427a57ac75b0ed619a2564c3f304d202341534abd81ce09fc018808125ed0956019807f013e1f043e58857108e095455cc58707d12aa606582a6954f033432484790ff52a960fb852b0ae92a86308828715b92a7e0fd92bc8d8314249cf414b8d82052a42ec85d1a4528d612e88e08a87150c3c8857e8bef17dc319484fa75a213a084c1090fc128ae337868494530b9c17a82f91e250b8e17182e505e6) (ReplayFast.packedGroup 6 0x1ff2224c78b03ee460459282ed18c107463c583ad03ee05f42ab83d907ba116419d81d10a3640bc26c85170f62112492d451b8c82111c92d41d186760f641ee81d108a2145c817445987060dec4c541d183a21e2c1d681f702fa155c1eb83d9067611242289181164a407c17691e2835705f41e683d707b227f44f589ff0e12101c1d681f507060cec22c87db105e48c40d481ab0a36114401780ff203e030c41e82c888b30e0c3bf88dd0e69112e2ab81d30fc2229444287de88930cec1ec83dd088e1124225902f03a6135c4524407900e26f219dc3d907b60f7481584d5207106b627989ac813713cc4d684f30b5a166c0d686c5013645dc3a386a6813706b40dd809b126213d44d9409b92f6130c0d680190b46026c1de81cf067608e419b85ad00460b5c1eb83d907ba101c3698f731f723aac7dd8fbf00a6175c16484d51189101e2d6802305ae3f0c348832513290cee011811b06c613cc2d683db07ba0cb487a82bf05b244ac30389f123aa27a44ab81f300f6242a04dc1bb02360d8c29389bd06521e140fa83c1106a20dc40c87db013611643a084f50a8a14f44fb41ad92f60d8c29383db07ba101c190833b023606ec19b89bd035a0cd449e881b106e1f6c8c28459136a47544fa481b910e491c99689fd14121ddc86d41ad83760cdc4de811b0642149c19e81ac8e830f6c1ee918508b226ac8ea89e88a8b0d8c293874121b614ec49a89f308b307d40be81a8835b0d8c4f7893d133e07d492e882110361f6c41881ad03524614979827f129626d41ca8a088677101c19084f30b5a166c8bb87470d4e11648c5881d06760d8c4de853d13d227dc4cb925d103620c4443924713e61514499481d92f6101c27991770d1a1d1c2d6859b0d4e11648c5832106c60cec4de8925107227c440e925c9073149c65287fd11b6237c40f883924ba491c4f585451261249629389a3194a1ff44cc88df0a8a20e49238924903b149c40e881b117a20c444387fd0a8227fa3fec7090efe1cca29ec3db07ba475429e83a488b313cc8bb85ad0b361d1c353802308b1101e4bd836309e616b401183db07ba153420382d705b2475430389ef16b21adc3fe8d6b040e082448589bd07560af431789ec8ffb27a44f88709126205f4293811b09861bfc965877713d607dc5f346078b5a008c16c834f067e0f6430384c30ffa278c5148a4304ae3ad41768e8294870f641ed8f4905da3fd2514cf9505da3c224f1c3d707b23fb41768f408ffb13543fe83d707b60f741768e891e863d5c12b8f0c8c0f16b401182d9069e0cfc1eb83db07ba181c4f184d521123bec7d9825720cd278e1eb83d907b641c4772905b04ae3eaa303c3d707b20f6c4f185bd05de3fd475a8f951fda02046c2827b0c0e4d7441e49e389aa0bbc3fec3d707b60f748018ebb1f323fbc12bc08104f6181c12b87fd1919101e4bd83d907ba101c52184c30d220bbc514469187b20f747ed84d51f9d101e2a584f312f615344f789e30986462c4ca83d707b20f744f8880b137a0c8c7e18fb91d563eec7df8691080e36124f1c9e322ee1d1c4f8868d2316265449881f7101626f41918c8294870f641ee89e505da28a67dd84d51f7d27961ec83dd1e36135478b49e38a8227aa4d9c54112691906441855909aa137432049ad87b20f746f4498d807216fc4c6499d82be13224c6cccb1589261e2df8ce6930306141ac495381fe164a497c2eb164523d60188081240d215e86285f08fc71e6488f45b38fc62b022c5c80b1379138627083d707ba162a270c4e107ae0f742d9854b0e8a131a2d9c5ad0b360f5c1ee85b3098e1a343538de713b227441b1892d03ee14bc95245b386c601a42d6859b07ae0f7429c8541125e1a9c266811b02be16cc491898b1302260c3be8ddf22222eba2d9c5ad00460f5c1ed85b305de0b747ee908d20d60b64646833f069e20f44a98fb48b6716b401183d707b623d47f882d9191a0cfc1a7883d10ae16ca497c5410a720d8c2d6802307ae0f6c1ee8da520be4194497868d09863d144c382e505da3f2c22c8ff0930f248c4c589811306145c937492f87ba0f5c034906b099a057c7f882ef12f523d67e082e7203516ce80291371f3513861eb84e11b4a40922c5c54d0ae704b426444e192f60bac1798da500d20f5c7f8815f1e89116619a82d6877f211464643398062162a112c1cf04d501a61ee83d7044a41941ed905f00d2372c4e7850f0a9641a2034c97b00d2275c11285ad0b360f5c4ec86a70d1e41aa034c3dd07ae089483283db20be16b4011897b00d23fc419c8333137a0b5c4c88fcb058a26cc28790690a9615342a089d9125a4aac4e8406980d20c84126406987ae08940348ff1066624ba034c5fd077e202c4de845900d20ae44ea445987ae089473b80d901d223d48308dc51bce120a1dfc32102e501a611283d706420efc81284591db239dc01583d920b2013c0dc880b00d216cc3f5821d0b7a41ac14484e088b30f5c1128e7700560f6482c804f07b6417c13f80e107330204521809e844b08940e78967137a008c00c801f00220e644a782ad055e24144ea862b2572083496c847f13b2275c62589d101e60c844bd8573016224b21ccc225039e259c4de8459071a0e641cd897b134e24b44ec8987120a0ad48eb89d4930f02cc079846508fa1f644e84459930e)) (q (ReplayFast.packedGroup 6 0x61485783590eb20b5c19683c683970df41c08944832f04b40cb41ad835a26f419b89bd041216a42cd8c4b0c7106b62d6859b0d4e09dc01183d707b60f741de81ad0396149c267832f025a37fc1d591d505b224044bd41cb81360cec155896d12c234144b841ad974a16b42cd86a704ee072c19d82b703590cee04d85ad0b3616a42d186e3128a34143a641cb803e16a41eb83db07ba149c267812d1bfe47541368a06835b026c0d68b95130623e487f80cb142a0c9c4b941ad813606b487f8329064624644cf80cb142906b63bf809b13fa244c0d6832901962aa450a8b150446072c4cc432f87ae0f742638163099d09de1eb83dd0a121504263422580f645fa0e8c501135906b61ec83dd0d561ab447841ab87b20f6c38641a986ee460a0cbc54d099d026e27989ad013505f689389bc813705f4279809b03521e5c4e8417d8aca4ce40be892d03560d8c0cb8807137a0dec0d6898a8357026c27983d707ba06ac0d684c709921a3408d89d90a5607dc3be92c6835b026c2798dd0835706b40d5878b0b1506b604d84f3188d06ae351809b09e60f5c1ee84c9139e06ac29789d88357046c34683db07ba4754933851d174205e4383918b0ea61f5c3ed882511ba1ccc4c589b924ee268a0d4d33907ba13cc04d83d7098e16b42cd820b0a1a150c353417d813613cc1eb83dd0ae5026e220809a82130f641ed846508ce4d644e5409d83be05c204dc109035602742a0855909a6026c16193392316152c2a685391322276449689cf076204e43be817d0bfa06b20bec17d03ee119423a847f154a272c0d48904835b04240d5854b13b214e44e787090a9a24b40be854109a64ce40cb81f70efa026c161918b132204e404e87950a4e1c444e5873511ba46946c18966835715044e8409d8a82275404e89d0832f0d8c1c18406813b1504084809b058606ac3c3855909a64ce48c5854b0a9a14e44c889d9125a273c1d886af1ab207dc3848891013a065c45041ab87b20f6c232846708da24e20d4d1151121065e31f863b0eaa1d442ac852709e60f641ed817d0ffe13643d880bb08c6152c4f389690a2e073a05fc2bd056a073c4de880b12e102763c384670c7a229444c8aa4813706b44e680bf013615342a58940813702fc04d81a9013a153449a819709ea24f204ec1ab089200cc19d80810a9a24d427a893d07c6201c42389bd0f96028c15b809c835315244964197900e26f41be8922817f150405f8109013613d436283d907ba152c4ff81970352130c4c1868f2092135481a41a989e616b42cd86a722ed065e27a8389130504260d689cc817f15040d6852709e60f6c1ee80bf021227ac4f481f723aa14ec4d589f10e16357c3be8377249a209408d88d522ee1a343994109817e026c1ec83dd03a2042422481970352135417a82f31dca130c74141a985ea0bcc77d84c31d11065e00f85a907ae0f740cb84d51dae3454138837f04f2073c1358ea2832f007c2d483d707b23b5468a827904e20dfc1128e9e82130f5c1ec83db07ba06a40cf8109032e161482e84d520a9065e1ed83dd032e13547ab82f5098642220cbc3d907b63d2417a84c320e104260cf85ad00460f5c1ec83db07ba042426a8197098627947a082810b7e2b941bd82eb05ae0b644de82771e45065e26a83d707b2065c82d82f5050200c45154197810216b401183d900660f8c41e8847108643143f988b30822161c2c881970d220a04572892f06f63ffc16b832d1379065e85f83890d2504261eb83d907ba0cbc261810920f6415c17a85848213067c0cb81f70ab2136c26e81090efa0e241c58d1501020f5c1ee8dd720ce00c439483410d0a1fa42c890c5167a104a084c3d707ba042483382f5006216f49a78340821302042ac83cd07ba00cc1f1883d108643144598411081a161c2c883ed08a21a4c3d18e4b02110cbe0cf85ad00460f5c1ed83dd13ca3d0c1408d1506f60bac16b82d9137a3ca413bd1d5065e27d20d4c3d907ba0cec04081ab00660f8c41e8843218a21b44598411081a161c2c886030c0a06a48178447086a40fa0d4c1f70ab2149c26a84d7091e36bc07f810503523ccc3eb84c3114240d43be869283570f5c1ec83dd0355074629c89f28357408c26a901e817f026c0d580bf13fa277c6e2896d100e26f441582b313f502fe0d581ad0136074405f89db1b8a25ac1ed827712162a9c15989ec84ef3714158896a817f026c0d681ab03a24ce405f89cb1b8a259a05fc1f70a4e13cc15880bf06f611644be8277019a23e213bc6a307b20f6c22e8dbd08c611943b5863b10ca17a432e89d4817f112c05d80bf08921e2c0fb817d0a4e0f641ed82ab0566146c44182772302119422e89ca84ef149c13b444987b20f7476284d51d9509de0be802f013e1f043e387c3218a4364433827708de112228dc8910fae2a943f2851b1bbd112e225833b0f160eb40fb817d0aae0aac15987e10f62443c44887e51bbe2a94040851b805e027c98d846e88970f641ee84d909ba40ba0e8c9bd100e4ce20d5c1ad0136149c2a581ab03a2073c4de844b100e27ba225d1970a7a151428d80bd100e07dc0be8971140626bc50483b30c861c2422584d90ffd15163f193388a7b119c234851b2442201c501451b900e24620e8c1d11399145e1c1878b03ee05f48c085750236224c8bb88bd0d1a) (ReplayFast.packedGroup 6 0xf04190807b048504ce10b821302660c144a3833106310e7e034835b07ba25321b5c307042e085404d917d12920d6e31b809a860f085c10a809b22fa0d6c1b5830713490dae10b8215013645f4034836b055a23f21adc09b06b6449404d806905560abc31589c286d7449404d435b84e201a400e800f01720a5c47782b5126e18ac04d429786e60f6204dc01d001e0dac1388411052e0d0c04d852706b612042ce85ab06d609c431c435b852e026c1f688a306b624ac29789c086b70dac183c2ab00d10a5e208836b070a0dac451817980d20aac15688fe8137026c1b588a300d205e415589a482f310441b58069042a09447d2844107b1026e1b580690556112410b821506b2061404b88a312560fb404d89bf0a5a0e7c4c781d502f20d6c3ac8707082201a41d98213088210e42c08fc71f4a3e0c4e08307052e1df43ee444988220f641b5441187da0dac13888a3042e08541c0838b0822260449543ed86d601a445182ab13910f0e994937886d7228c10b821508920f0c4af83ed06d60e0c1ac818512390fb61e183ed067a16bc2ce89430d4e135c23e43ed8426090c1e1844900d201ec1eec2b111e50f0e22488a300d2085c109821516e6123c12191df09b60f741e1807b07da17f41e689b7085a10e41ad835926fe1d940f087fb25d63df41478f9687db477c2ce85a50c5e17fa1eec8a3073e0f721e1c4db08920f0c1be832313410f0e451844909b626241f683c309b1136e2318449091e136c16e8213048601a4158807b11ed136e0348213042a3de2247c5af0b3a123c4c483cd127e0dec26b847d067a1a9a23ec0690426085423e448f96e602dc24744d785ce118a247c32116e6136424784d7016618bc47b82bd1309135e2318b7305ce491c41988bd0efe135c398448f89b20cf449080690b5e167410982150d4e123c49d44d986fa0e0c49044d7842e0854383870b06b602cc31788fd057a26c2224c44909b20cf426b44d9914601a4109824323be135c2fe89c300f60ad447f44d7914625e44e480690b5e16741098215138e1a9c247c68f08fb3e141478fa888c701a410b8213042a3e441478f7488b310546db4449914625341ee88a3129a27241e1892b071225e21b5c36b12990f761e689b6873f085c109821506b60d643b191a6870b02c41ec436f842e084c675434381720f62034c96504260854409806885730d944a140bb81760ae44a48385124d0ae61b6836f123902ee4a1897506e62482054c75d244501c60a0807080d3259405483dd00d21164241406992ca118c034868b089211f42348459122901a62318965091e085c10982150d164b9447682a10ed618ec3ae8765122a02ec0f081e70c8a0d848e2878711fe01a415c88f280d323fc0fe88fd11f6155426b8343073e246c47b806906462c9487c852909e613621cfc1fd07620e7c47b88ef06460b140bd9163164a3764279852b12121366943890c86870ec410b8213042a3f147d183431f01135e1b183cd0895123e4b2848f13764664972448f92ca0af422c89d288fb02a4109821511da2782231c3dd12ca11644fc868b25ca24443ae82bd238a27021a1c343068a0c1418390d288b3084c10a88ec88a336741d0444987ba2594054845108922442228c3dd12ca02a4236846b13b9112e47f88fd06d223ba224c467120d0dae1b589488827104c48e83691291104e1b3837f124d10464a689c906ea2692203c95913860d9c4d843ed92f226241b589748153035c32a80a887bb2594972821504260a840ec875d24950f6e0c3822a87b308541ebc27304fe3a721e6c0b716e50f1e29687fc8787085c10a8393130102be0578b72861708541e142c7858e0c2a04dc19101350e460c283a303890d0633086670cf10cee60a8ad10a5a3022197c39703810cb62e985b90bdd0c7e3b5875d0df50c46173868482133b2482181a11e6d02fe0fb81f503e6297204dc217042a1c8c1b0406991f623fc47b891b11fa4bbc484402380221a7c3528de2803f082c2a3850c80330b1438140118022042404d807b0a1601a2008c1090d8a008c00c801f0022241418880bf056e2754317894e8623162c08441d188fa4caa0e7c7950bfa1bf20cbc7650e9505f635b831c8213275c08481d11399042608481970046006400f8011120a05f431b894e82fb05f4156896682fb0adc0e74109832e06ac0be862b13a204244ea417d832e06ac0be89d083571e4486d417d832e1e0c1038dcb013616b4011801f0b520f5c2d1897b139e05f4496852b24aa073c4de8793168e25441358385235635bc04b89a70a9606ac115839117da455c025847f22ce0b5c18a83110cae0c7a0bec97b07ae0f74096854f099e1a340be827783fa0ca436a421190da22e48cf41cb842214620cbc9d9032e275c0e886ab139906b61be8329110d065e0cb897b013609c4270850913a21df42d6859b0d4e275c0e588cd118e226445e81ad08ca09dc4829321241e22744ea427788ca1df41eb83d907b64d6405984430c5e149c2a68737225d06b63be809b07ae0f7451b85711ab22a7c4de852710c6133c197812d279606b41c685248397026c58a832106520c944de8991035b16b401182bf222e4b520cbc59b0b5a1a9c1eb83dd035a072c1c48387032e247a0e5c01f0b52072c0e7826b137a0d8c2d68023128a0dd41c589771246))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5607f93128ea7090417b475185ee1d44165843f084a10c47038df51bf21d4c6fe8567059637e40f7855d03ba157c2b1875505f233c42578dfb0a1e31ec12080f08eab15742af8755095e37ec2878ba28eab32bc293855d03ba079467881bf03422b423a9c5bd059610fc65784bb094233c46fd82f90342254a3a8c7511c0e37242de875323c20be40b18cf08ea7381c2de8dc907c2211c3f980390a4e131c57193351ae91d4616582f68b270024905456f983615842b784f5180d15be2ae8c14883f0be499d931285ef01d42dc877103de0a9c3a6841f0ade0bdc2c98caa85ef01d41f088470fe617ac17b456f8ade1dc43af8d368adf01d40f78771054e1d3420f84391a6a10b42b78dd51aae09cc6d2456f83de15740ee856325d6196c07b80b3016208842b782730ac6354454b8d4c883f10fc9e780750b72107c2c9c27f0b25107e21881ef0aba07742b1841f1975164e03a8103006206842f582f90fe2164c3e48e508e9b01d42dc855d0ac61d346f993cf087e335408181a104fe316406c80e70906390a3a6c3e10072211c3f985eb111e335469a8d648e834bac2418e328e6f31ac9688dac8e670b748f1473183d607740ba46a59bc236943528d3504fe3312355c1fd09ea1aac2fb47299afa13546ba47218aba158c97547138e26394a38dce170a1e3912389c2e71afd1c4617c8e4c8e1b1c0c68582e719c11c0e17c82e51b1104462688111098d1b8e2b0855f0a1e2d1236ac04d009e00f2352c2731ab51a8e5718d708d431874314844a8d271fdc73c4691876a1e74340463381a2035428644eb8c660514275465d8b861bc42e742b1956614b45d1417980d2197415882b502f226148eb89788cbb23dc0bcc90302f2475c03482b113750dbe10b8213066245e2156c2f91e2105e648182ad00d205e415a836f13350ab632e800f00d205e415a82ad140225641cd838d140a0aa44d8465d901605e232bc0b7244d02760ff91b3025a0272248c49109d519561058af080e7078c0ed80728c8b118c0b746438b8218e230cc20101621534135c181037d024e049861904d5190606a80248c7f16e4015863b809e03a487187608c6713a466e86b905ad18b62de82ef10964bfc10d46238ebe1d7411181e903e2429409f8463192608e230bc76b0eba1bf2303c5df0426101a2fbc32916ea4bca008c011151516ce0088b708b63004468d45af80221a822d6c01117c116ae00892688b5300442fb45a5802228d213ac01104e9168e00893cc8b370044311458b80221c6a2c2c0112771062e008818a8aeb00448bd457380224e320c0c011030115c600893968a9f0044319454780224e3a2a2c0112741150e008928c8a7b0044458453b80222d02292c011189d146e0088dec8a3300449644517802247aa286c0112515042e008810a89ff00448a344e180221c8226ec0111b0d136e00890e089b3004491644d78022464a24ac01111c1123e008911a89030044389447d802242ca231c011216100960088024889700442d842c7906a20c440f8825058d112695691fa882709cc8fa441180220eec64991132511101e00890d50c2e4f32188c67106210fb62a086c087bb1d9433441d383ee074a1e3c383078d0f661de85b2879b0e54902434b84120d2a1d9c0d3232904ce2d78132873f00e4875439d89fe12521c2c64b14290dae2dc844c86b7105467e4345882a374a1a1c4151c790c6620a8e36861710546bc4307882a3552182c41519710ae620a8e0a852f10547154291882a3902140c4151c6109e6008828d00d24632128c02f2679074e3be9234839700c48b041338d762392057c3b11bb1026e3c18dc0803b178c525400f813618ac0078133015e00741288958803b00740998385001d04ce007809b224e04ca0bcc06902f20ac415a89c282f3291c034413386b605e403488f3056a256200ec00f003a02c40998465003a003c04d85511a524b5a099c1330396074c128c00f013601a489382b31299074e03482af0397007400780b10266007410b8215013645f40e581d3224a101a0e5c133001e007410b8215013645f40e5839d04a2252415c894c84a3085414082791d41074e23f801c839701a410a8959136209441408ea082670c2c00e40bb819a1fea00ec01d026602ec1b383650c5e250a05dc0bb02660074317894d06da25e2099c217042a026c8be88fd02660a5c4d24133803a4854007401d801e026c893801c8177026c893800e803b0074034828d01760d9451340bb803a085c10a809b22fa01a415888fc803b003c10b8215013645f44d2897906da0f344a6400f8266026c8c880bb03a60074007835b0686247205dc217042a026c8be81d3124e04cc3c880bb12420d940e5892a83a70d6c1488217042a026c8be801d001e074c18288f308960d0a182c1332322026a148c13322520a4214bc2b100d10a4603482b101b20d6c10b8215013645f44d2801d001e02e414b894c83a744a4099c35b026609cc03481330522085c10a809b22fa084c4a489550aaa074c4799125129a104c3c58463068a01ec1218331067a251c4a1882312b5074e03482b111462532099c09b24020c1c04d8069026625544e0862d056627e2099c307073e0c2c183836b073e155410b8215013645f403483b30426253448e841303fa1e2c0bd8f711f220a4c09981d3106e) (ReplayFast.packedGroup 6 0x339416e8ce104ef1d142e741b98136478c0cdc19b19ca0bac674419b85da0bcc6c6411d81820b2c6e4809b1b2616fc01c83e9108e1fcc22691e119e20bbc25e8e06820f0bfc08340df8ac2158c2ee84028183026c0ee81eb02e204b406f8111023a07bc3b882a70ebe077404d910b0eda07ac18e80c1033617fc2d081b9013607ac2ae81dd0ac605c4094807b05ae120c9758a2705ba35ea0dcc55d0ac601ec24192eb1b2d066e0f78771054e1d7c0ee809b22161db4966819b0cea02c45bb419d9bc21ccc6bf419b83361db404d875f0dfe4b340f78771054e077488581eb063a149c2ae81e50abe19d49a591e7037e13147db82dd1b4a35c20cdc76d01364b343af86ff0a4e07740f28c9f04fe19d46d281bf098a364208ec09b03d607749a1411181361cc2060c5c30221026e0608223013600f4062c23d00e9030e6b882e519dd026e04d80c104261dc43af876d023a046c0af80c3018a01d437d8103033606e40978129033a065401591650e9a33541188c93004906e608d80c10186026c0ce87128337149c3b3875f0aba15842af8b9526962e345c88b8f0e9613d42958cc503722ab20cacc8b05ce318a088c5270b321714088411d813607ac0ee816f0476030204dc16b01820314061809b0976128456c843f0a4e07bc2ae81dd03ca158c0df8675086218ac07892eb1c8638b465d81a10cea1c94365409b8182031403a80c30a4e04742db809b1916066c08d8195099e2b8c631419b818a22ea04dc0c50182030c45d80750b6e0f8442387f30a4e046c2678ae301364ec46c4409b890a01d40608223007a16dc1f0883d109233ec695802d009e0f44190855f0ac603f43d1807d032a026c7bf8e248137088c01e80490aba157c20484471812026c42e419587c2210c45988470faa0ba4338889b0d32064c3928674823b031403a80c1044600f40618df318e2013c03a811d05f222ea08ec02b0f4a1fd2062c23d0181030e111823d2701030617b8321018a01d416580c3065e09dc25e84b9094633bc68f8dc918e2377401a80ff00a60f4487d87b50f76212440787a321b21edc557890f01820474621819503360b940574277865e09dc06182f703d607746f084c502dd0cbe062824100e909de06180c500ea0b2c17b824109e607ac2ae856103ba157c0b78c27096213146ee8dc909aa2ffc600852b1599030e17b80c500ea07ac0ee85bf07c200e441e884710921efc13b80c309e609040b784b121f61e2a06fc62b0ce9030e1ef82f70a4e030c0b580df1339030e13b85bf07c220f442482f7018a01d43788321018634b406f92d10f15030e2df83e1108e1efc01c868d097a128c06190fb18b5030e2df83e1108e1f5441e884900720f3c2ae85530abe1edc55792d11882315c63f832f01fe137c0c981950336030c3e688c90dbe182213bc0c500ea0b2c69082771bfa05ac1f342778b7e0f8442387d507be13cc13b815f07cf4b4463a42778a4e15842af84c908ae33c457180fb04ee310a197cc57185e31fa13bccf105ca35d206fc5bf15c612c46bf83e71a05031617b8797018a12e408d868d03d6077413b873701bd09de0f5855d0ac207742af8563171e30245ff833d066e05bc03d8c0d17aa31ec13b40df85ee031425684b9065e037c6fd84250efa1452197c4250e35037e28782f70f2e031406f867f02360cbc26a84251be90cbe293855d0ac207740f28c010a5214ac19e83310ade2b3419782d481bf12b425c80350236037c2ae85610abe19cc6d18d7f0f221ca46ba8bff18021edc2958da110a51e460f581dd0e6f08840b740c58f2e046c17b80df0642149c2b0855f0ac61cdc264845715c603ec00a83fd0f2200d42dc83e123c620f442382e51092203c3ea8d75023a014c4878df711861edc0ca819b018a02ba39bc79705ee037c379816b1b461ec48f192d105e6318c92f87368f630bdc37984a30f2e16e46ee879101fe19fc98982f3225a36b23cbc5e911b118263048c0c8f23368c6b8478b9902316c63f872189aa1eda17ec6110e8a0a1431c42f785ee1c8417e81ef03ba1e2c21c815f01ed19d62ae855f067619d4295852915ad1e2e0f781dd048203ba3a8c0310d091a960718d80861b37cc4d48cd485fb1a9439082fd0ea2149c2ae856309064bac0b1815f1c86375426385bb15c60c348f046a58e420bf417b877103de15742b0855f0c560a9c0b185fd0d4a04b4954833a861b16f41738d711a2235ec631805306191c8617e82f70a4e13443c8878b099e12143c387210c5615742af934a8e4307bc29384d10f2205ac0ee80f70e411e460f7855d03ba158c21c816b0cca293a3c5c2fd0a4e133c24287871c8637543a9c5bd23c10bf63a8852703de15742b081dd0abe158c21f842508621d4c17e870d264e132c0b580f10f1631ec72182f919fd1e2e3c3850f1c4a0be467b47878abe158438693270e22340217ec4af09761df42b0855f1c6638b417e8e0c8ea710c421287510ac2157c3a984af09761df47198e2d1c1a13542878b9e8efb15742b0877d088e385c708856709aa30023bec55d0abe158c5fb8bf50ace1c6a3a9c52703ca10fc0ee81bf086210943a885630ea6342c7218e250ec233523a9c5bd0ea51d860d0844715951d4e3a9843f03ba07bc21880f103d615742af856302de12843b092eb0c564d2a3b0ce2d19fe)) (q (ReplayFast.packedGroup 6 0x4d4041804b098608dc09a8083009612d42618dbb05e6340a09ac083009604d46e1827d1b4a10ec6f9413585ea0be467480fd02be0bd417c8ce90106012c09a84c11b5904d617a8c6b26f6211c3df802b0ac2158c0918d19231e43ec6d94123805604d2090c0830096121425484ab0f0d047e04184bf009503f604580fd1b4e047c17a8d8c823f1d7c0ee910b0116047c6a08083009603f46d382f919ca06ec3a484290876040c1d28d951b22327c19f8256823f022c07e8da705f233940888d69069e020c02581bb0ebe07748858285074103f60f581dd013603f2088c2e50586020c02581110e1a047c2208c90823f020c02584bf135233ba088c2e70106012c261810309820c32081c0830882012a07ec171010612d4025408b8222040c041804b095603f419082ef1c9a34e4575811f011613542608df30b7e00e41f4884710861efc43f90fb191613ec243823f00e9047e04184b700950446041804b096a0c840f581dd013605c207ec3210106012c0f5876d04460c7407e81030952044417682dd15b2340c6808ce10cfe0b5c25f801519de037c2df803919e224a439041118106012c25a810385da0bbc68540fd86421db40f58223063a026c16e82ef05d636246e19275069e35941398083009613046d28df28137020c261804a81170bbc7294083813607ac0ee80fd0116046c090809b023e020c03a80fd2702022c6d18d69023616e42af8561264e366407f931303361db40f58223063a19fc16a834f1a820f5401a811118ce36441f08221107a211c6c9880f0fe6014c6fb821d04a6002a045c11f01361db40f5808301fa4e04111831d00ea16e40248ad9020613142588fb7193e36446cc8d69079e0f844c68677107a022c6ca411f81361db40f5808301fa4e04111831d00ea012408f8ad90422131425e8fb7033a1b5c5ca82dd1ae200e4701411f81361db40f5808301fa4e04111831d00ea16e422682ed26261fc407d87d3093a19cc33f827681fb020c03a85b90a4e047c07e812302360bb46d184cf23c21a8a091c0fd023e044404185270ac2157c56c822d05de0b7464581231b1108b6041807501fa047c3b6809b0ebe1bf415840fd823e020c03a85b90222026c6c88c671b4e00e41f088470fe603f456c822d266a35a2116c5270ac2157c091d32702c2131a07ec08300ea16e404d811f1b220f8442387d50072149c08d80fd099e2b8c6b4411f8106026c29381dd03ca0bc456c812301060bc456c80750b720bb41b587f10fa6047c0d0822d087e107a178c2f10442020c3b6809b0ebe1bf403a84bb090e2e54041876d01361d7c37e84bb095e046c0818075090e0bdc177822c85ef026c0f781eb03ba07946c98c9f1b321acc21386e31b290bc6041876d01361d7c37e811100ea319c64582ef1c0908b621f8cd4824710fc64f81bf0342048c2188d96824715742b18ad10cea18ac8974121897205c207ec09b01fa048416f82e91b4d0446041812315b201d404d8111097608b46c88d23005a4b444239361100108b6041812315b2084408884bb045a0bc4177808302462b6408884bb045a01d46f98d23005a4b44423936115d50bc6041807505632e5436891e31be504460338110845b019c04d81eb03ba4dba108c08301361d7c3b68db10df9048e0ee81eb00ce026c060c11b02d9020e0608083094212ec25c82cb013608446c98e0719e237ec1788035024621ea108c22d0182020c25084bb0a4e07740f28563087e10942188211037e330470887611c5908b60608083094212ec68082118246020c2188425087e030425d84b90596026c1088ce519e2342c6488cff19ee0bbc2de84470a1e02048cf90c70819084629381e50182020c25d81dd087e06fc218842509720b2c10881a10d96381c71288b71c85084666a8cb50cde16f417c8211089d048e0608083097612e404d852703ba079417b81bf056216f41168da719aa03fc01a82ed034210940918e25023a1f3a17bc43f01050ac60608083097612e404d82b11b4e342c17687548563149c0f280c1010612ec0ee81bf045a03fc56d422d8182020c25d82cb0aba157c2b18cf1084a10c467b8cff0a1e111c11688b6823b431443683e4810703040418161023a31c40608083097a37cc2528ddd013636442ae855f025a00ac177887b03730ac42978529156104760dc80c1010612f408e85bf00720f8442387bf23c20bbc0b08c2283730304041809b0372058463341b98182020c25e809b1b4e16ec46888470f7e00b487d811c8107047429381b9099e2b8c04182f7065e1c0c197803715c61d4c6c483e301fa2f8a197c09b15c608fc6728d0b19c233642dd82ff07c220f4407890e85ef07ac04d81dd02d908b62978c208107026c29381b9099e2b8c08e83d10abe158c6c88cef1be635c417880fd05ee08b4638804f1cc6048419f87cf0f4601f47bf8dcf0102020c6558aa11a9108b607e809b1b220bc408e823f1a3e175c02982ff0d12203485c822c837306e401c82f7806a33ba014c029006e00b462b402999de00a463841b9837233bc06084a31bba03fc04d8d91023a0f441769173188608fc3e790d91a3e203c3f780531bee4b7c3d1828d04a609c403e92931a9106e60dc91e284ef310c07d82d70ce506e60dc80c10dde170c04d82f705da0b9413b8d6885ef030437785c30136) (ReplayFast.packedGroup 6 0x120a186c207019601aa17dc263031a47e415242e1841605045af410785c2041a02fc05f00b601aa016c02d0d490bde1aa808f07e50bc6047806a85971adc95b42b18e160ddc9374277850a4afa12bc29b269100a6014869084a700a4303423780520d02116c029080d08860149300842300a420841f180522f7a0f7c02918ed07ae0148d0e802300a400841e580521bd20eec0291a6506c60148c04833b00a487841958052151a043c029010d05660148680826b00a433c41238052428a090c0292739047e0148158822300a466b410d8052485a085c0290215040e014921881fb00a447340df805206c206dc0290e29031601485e4818700a424740c18052439204dc02921e5022e01490cc810700a4865407580520432037c0290ee901ae01481f080a305ec385924e809707fc62881708093111c027886b08dd00260048005013d00f601482130e721cf431085e5089500a60628083009610ec01e82211b9200a4041804b0ac62e2c0288dd5088e10a46e7403d807a012406d80c518e1012601491e30106012c129856d0052478c12980491be616f403580830096038c2208caa80d700a43d39169009e114a024c09b00920c848b94049818a00f4060804901b6058c6774049809200ac081803d0052020c025842904a632ac6e783d3010212d424f8df31bba16f407f806b00ea1b541e1406b8106012c2148dcf07a600a41658dc9009e09fc47a404980de040c62980290592211c3f9827f164500f601e804900d603146f040498106012c02487f1011610ec6f0408b8052261a024ce3319021ef40248075059637f4027802b0052020c025806d01c633148f1843d1bc10126014855d0ac6012436a93790b721e9c3f580d9217a17b432c8740807b030c01e406f84a631c201ec0830096022c34680fd18e200e401e84ab18fe19bc03786c501bd00f634680fd18e2315c266848518d200f207ec0290106012c26084a718ae31fc01a866f01fe03f424684d518ea0b2c03a80490d9e4cda07ec0ff0052338a045c0830096322c26184bf18ae31c42df80830096322c254808b18fd030e041804b03d61d7c0ee876d0186037c0ce86fa818707bc0ee80c3012e03bc0708029147d030e07e80c30106012c062811f088e044465584231969047e041804b10f210f421b8dd48223020c025843d0856373a07ec0290ac62e2a06fc0290aba15845c68b9109ea2e52061c2cb0052030c8f18dc8818b00a48f140c38106012c0f581dd098205ba060c1eb03ba0304041804b03de07ac0ee81e519ca030c25b86b2818707ac0ee84f302e9022e01491a280df00a463890bf191500f62b0855f18c64c9c63f402981fa00f40b1802880a3020c21a804a8053014401e80fd018616f40b580db011600a49af806e818700f4041804b0966030c685803500a200f407e806f0b7e05ac9af808a80a300f42b08563018a463c165822100a201d456c808b009216e401a80db0e0a01ba06dc0830966012a062c0c3045a33c2045c0c319160be462b406f818637cc17c8cee80d7020c217804a807b04d408f8121007a07ac0ee816f0106012c260806b18e23774015806f228a4d84440406f805601bc9b0885280df030c6f986cf00ea03f4390823d1a3d01ae0f581dd02de046c06180db06c6044404580390b7e0fa441e8843109221fc0378e4d05f6322c26a806b228a205c02784f90f06231c1fa85d50db501be2df803907d2210c43f883d109203f41088c7f0f16451436780c4807b07ac0ee811f02de020c02584c1026a030c088806f007a06546b892d109c901be6f98c8b25a22baa01ec1eb03ba05bc041804b098200f46388dc908a6048c3df88ad059608da01ec5bd01fa00e41f4883f217a01bc12b92d1007a01d406f823d1a41095e4548c7501be08de03a86cf065901be01c83e9108e1fcc3df80db0026040c0378c531b4a43b41388d6318bd01be023803900dd04d608f81351a063204041804b0982378411b92d1186508de041804b0982378464082118056440c1f1411f8422047c07e8563046e2b6445a823d19e2336402985d704a633bc01c88c507c5094e041843b009508de0af80fc842303f40af811f1a06030c2b1878715b2135445a8cf0823f0484061811b026a08442668563116a030c09087110106012c2b0843d085e047c11b84d517e629cc36c8ae0846f030c116c2f91c0d047e061811e8423030c08d8121099a1dc43af821108ca19a42ae856300f64baa108c0c30aba158c9e7807b0906047a09ac0c305f2394a08fc2f91c85030e2e381350222047c6b881031956036c041804b018601d42dc80490e8e173c3628b010bdd06ee2a683aa826b030c9c080750b72012409a803501b6020c025874707d2369441f90bd065a17b43628659158e040c06d8111193a09ec69e819b8b8e0bf2061c0fd0482036c041804b01fa12fc26187470cba030c2df81030222327464a8c62826b036c041804b0e8e130c07e811115b2197467040db81b604d4041804b03760bcc0cd84bf1b5906ee041804b088220420cdc039026a020c02587430b8e036c03a85b9009204446b685cf0d8a48e206dc1350106012c07e819b0376036a0cdc1350106012c25f84c30ac6066c45a80fd02d604846818cf11a0233bc01c85bf07d220f44248721047a33620ddc54b0cb90676261816e8337))) (q (q (ReplayFast.packedGroup 6 0x130425785bd0d26403c80584d50cde143c2448875087e1fcc75c803126650396218900081bb001411f8241116a037407284251e49039625d84af020a06640728425200506662128ff4820b109480240e5887e16f42128f7b1d6e1c84018827f1ae5037600282410b7a072406e80e5098210fc75f40e59cfe10f479640dd88ca001411f8241116a149c06e80e5020e12bc7fc81052025041e29384651e563c8c082c567088e2fdc107846e81cb12ec2508f2881bb16f40e480050482037425d843f1cfd037629385bd0392001412088b5087e3ad475e8009888e119424f4005820a002425784c5098212ec11f88b5086210fc002810705de037483a907303ae3b7206ec2ef0b7a03747788eef1de61b4c26a866f0a1e1a5c439848881bb0bbc2de803104fe020410f87e90fe21fbc40790c50f9222cc9d5849d01460374072821b212642447138f8b03321b4c6fb890f0ea21a6c14a8303060219b439690d284370bbc2de8031043e1fa4436880f04fe19bc43d86850ef21b4c7c68e2f212e37dc487850f03321c9c14a92590911041e21b909d21363bd483c850f09aa00c413f84de800b1014002810704fe072407381010b0e127422387c120f6215c83e41079dfe3c0477d9159091e10aa080c27f05fd00162de82ef039200143698ee11dfa3bdc223850f020e217c43a8100820f3a6417785bd0f6620543f98df7020e086c14693771d5e09f413b8b52800b001476f8ef71df2111c2b38bfb26fe2fda002c5bd0cde1a5c45c88c110da1fcc10f80052416123428784d31dfa1eb47714105801212bc25d88b5020a16f4177831105261094837906d0da619bc34b88c10fe6087c018843f1db50c460828009095e12ec21282ef086210fc773908103ae41fa149c3d1020a0bbc2de8009095e130425d823f082a109421f8293211642147098f871dd619bc02985d7006209fc073831085270bbc2de86d307aa230414987f31d2a00c410f43d58b7a1a5c34d92fb0cd619bc7e890871dd21cbc073903917e234247d642939172230442487f30e42087c0188ee883af19bc369827f0ea1041600484c5098222d40eb8105084a423a0ebc42520e1041600484af098a04142129088820b002426284bb020a10948464105801213140828431084a420a082c4d50012131411f8567084a121c7c440098862075c25c84a1001210940828f671eae16f40e4843f1d11072613f81c8820b22d411f81d7097212cc250800900f612ac212835b087e296c082827104fe09cc7478e831d1a3a1473e82ef088e143c56492cf173104161ea8293020a3d247ae8f0319e63a142de82ef0cde014c2eb80e700620c463a8821b03962adc43d86cd0d921fa414a87270eae227c3f341058a1e04147a98e8f088e0bfe0e48587090904162de82ef0392086c74187e9088e0412149cf6d1d1a3d6c2de81c8820b431443681018b261032004c1d7047e22d47a58f0507a2014c2eb8009084a3d52004c4a11ebe12e47b2866f05de16f42598f6319f20d6c21f8e87006209fc47a87a90d0a2adc00481050202180c30286cd0d920a4c07290d283af0bfc18881d71ec23d7c26a843b1ec610fc2128e871eaa00c413f850f09bf137c10e87e9218a21b464485f089bf143c2c385890be242ec24441d7887601ec18882ff03ad129e2b384d5090f213c39041d7916a171421f842509be075c0bc84a704fe09cc7448e8b1cfa1eb4308848689bf3a347ad80e7088e2992253c17903ae129c2c3860103923a2474584870f5907260738031039212720ebce851eb23d5c073856709aa29ac0eb8a66894f111c2428e891d16127e3d6848f8ace075c5fb448581ce0204639849c86230bfc45a8f4b1e9a0c447a984bf1ea210fc2128e831e92039c018827f093a1f043e490c50fe2123c2f8446f879615f42bd81d90eba1e6c1538b7686230bfc346843b09950bfe03d88b5095a0bfc7a78f4b1ea612ac177930885ff129c256823f06223dac7b48f070b7a014c2eb843f16c63a2c9b9849f04fe087455b8c590fd21fc414681a5101e1f2479c890f093a0bfc7ac8f1d069e4d12188c43f095a01ec188827f1d0e3a3c21284ab0da63a142238bfa8623129c256848500f608fc18884ab08de039c74786d3166a18bc61d446f894e12b41208a1b14de1b4c7b6856714d618bc1e5846f16ed12ae2fe937f25d50c4678284371ec63a1c02985d70b7a0bbc3698031043a2adc18887ef051a0a3c78c88b31e161a6c39782771e6d002601884b9096612847b28f631ebe16f4177887b18b2087429687e90fe221b43e480092415127e7458bf11e1d09de3088276893b00c469d448f8b0e0872243c58509d111be0bc823f048200fc28484e304161d7426d801b0b55115e1f692ea88a72f5c4678bb4889f358435d861d0895113684d82e71fa910de84a84af1ec9099e13891e504ce10fc209442b9dda3bfc3d68ee4884f0be479b4423821a0b5a20fca4d08d22eca20dcb7914b110462c58522881300bc6df418d831a0092203c12d0c31100e20182ed05ba3c62201cf2705ca3ef21fac41b0a3d0f9e5c98b8b08ce2e421f2cb35165a13d459843e38a5e14a456743d3831a062401243cf8a1a132a0ebc57d0af6075c96d43c3885a2a9a1b5c1d923b50d061dc813f00d50cce15e82b7175218bc589432f86664902196c0d1018e) (ReplayFast.packedGroup 6 0xb7418991e31d850c4e212845f041d0b7617782dd1da619fc75642ff862610e404982ff019601ec8ce43138126474c17f42d185a2112a188c427208d0c0e2ff80c38a9e030a180c46303d50bfe4518a5e84a316642e38ed304a2258a14ac73d026909de08781c084a30be48558e80843709cc13e809322ba0f5c2168fa1043646a48b688ed03b2018c9098f9f04a2352c3328d25088e299415b8bd084a3196421f8f9d00721744076421b812609c418d827d07ae024c8ae8271087234949759129271503b62db8e1c812709dc04980ed04e2170410d820d244244941e493890dee17fa10dc27701b2024c139827d01da086c69a843f1f3a090411e8e671a2e3dc210dc27d04e20f5c14a91e70cbe4a4c3088ac9011e0662049c21b0872024a10dc27f04fa03b41388ca107ae4a4c308801b011a023c1348277043608349109125079201ac31c87590b320d7418982d6843709dc13e827f012610c47618ed123ce196423c821b01ea091c2e880631d89086e13e827f23ce19642188ec301da08ec74985d301eb16e471d40939146024c69a8b5d012609cc13e80ed1a4a3e9c21f8f9d23ce03d41238251060103d611d8f710ba62a6c1df88aa812709fc13e827107ae3b240499293011a03d489482ff174a47cc10d40f584fa09fc768827107ae4a4c04680931d8e3b240768b5d01b203cc07a823b04023a4c2e991e7154e2a6c18188a70f1e2124334856b189a3b12181c5d304e209f41eb827f0c2209a40498ec70cb62a6c45388ab10922114434856b1d8a4be464684711d8610ec2078ecf07c62dbc1558bdc860309cc13e8d251f4e399c31f8f9e85ff083407a4293a63e1492076c2ff01da09c4180829285ff01ec17f430184860a562ef800f252618442e08013011e09a422589170e3a0d72128c3c300c503b613e800f04e60f5c6a182930b8210fc7ce85bf05fe4f2c07682431cce177c8f3865f0cc60a54031923f26462a9c87b860f021a112a076c2ff279609f413983d7052608fc0768d2523ce3dc421f8f9d007216fc1288f9f085a3e84494856a85ff4b545ae429581b231547cf4293849a01ec13bc8a316b909461e188b4843f031411c421b8ff64baa0b3d1230e02171c2a7415582ce05540354199801e17cc2e086630206112a0bec18100d5050e087802480ab015495840e597860b540a180e4820f05e405c84630fa102764288b0716160c9c5ca400b8016286a004c18b0a4100160048321043618ac10f86b1000a0ed43c993a50e760442002c43b08621b0410d862b043e1ac42ed85c5047e0024190807b020e109421d843f0862027400288b525d609440cc817d04cf49c41f2425185da28e415b82bb170d087e10d862100f605e400483210b8a153c6cd421b80f6027411f85c50436087c36e86390c220a8c519421f800a002404e807b043605e4212843f086208fc2e2803f0c3a198c32f85fd0be608641f68077089e083c10f801b0b5609440f181ed1a5e0252128c43b087e10c408d813502b2132c0b381550332104c96982f0843f19ac212843b087e10c408d803f004a118c24c821f026a04342658119033207840c48266843f07b41db8d2f1c1232dc7148d531c6a099c204421b8b8a475c9c4880b0bfd08662f986a0841f114c948841f064e106a0ebc58b0a3904ee09d8118820f04fc072409d84e200241908005007e10c421f84250c5e189431b810700f601dc0cc809d095a046c0bc820f03ae05c40ea81d90436046410c8025050a025210dc67f04ea2b1a10cc28b02f2046c08c896f004a096c51341d782f2079c09f813b08c614f466d82d3050a096c4b78a26813b00fc002811b00120c8421f8425087609c43178107033201ec0bc820f013a075a107d0fd25aa0a1429e41d7800a10c421f800905da08fc45a8a27051a075c76e8e971dea00d410741d7887610c411f8005116a00bc0eb8f8f20ee4274107c0530bae16f455b41d7800a002417681a11559066621d843f086212e425082ed03ae06640d0909d2262424a0ebcef522623bba0ccc02f0332395486c87ef043106663e487f1043105f67789097210200bc0d0808105da4c1c10c41078c5e10c403d845681cb05f418e85db0bfd0026120800881bb29241998b888017002c59540a38ed2148a004c4250011002e2348b30801310ec0048005001600d408387f10f920394218843f201e3ae404081a104fe028a005c43b001208fc00288b50016037480382f9020e1fc43e987c9087e3adc073825081bb10fc06e41078b7a173206ec5bd006a0be410f87e9157a21242b58e9080173fd417c8abd087e3ad2004c23f084a001445a800901ba041c25c84ad08623df47fb9001201e4034805805307a200d428784d501fe122c43a800b010210fc75c41078862404206ec4bf085e4042004c43b116a00248048ff51ef6401c25c84ad200a129c8014009800a22d421f80dd097212b40048ff91ffa3ad401a827f01fe0204073809f023a1f02004c44702023af475d80091d7d03767ff820f1d81001645a8241047e001406e84310332109410d843d03ae3c947968f2f0972041a10dc8b50482001406e84250862066421d81d71e463c9473f820f888e04020ebc4bb098a12bc80d8fff202a4024004901c83333c9c262901081bb001412088b50bd2019c06e842501ca10c47938ff70976)) (q (ReplayFast.packedGroup 6 0x1a419e822680d3042c8e880c7085e01a406480850a2e0334065807b03b60084024827122be0eac1d087190486177c2e0829301150216085842f23ba0cf4042410b885e0084138810b047a2e9455491e6844f008402482710695042e103807b04e2089c121822303d210dc11880cb02160c6a21bc42f23cd089e03d836b24e506be61b822718aa06ba217c07b261e09c402480b110a9102609a815909990bf6308880505fa153c39f86fe810b00840248271010a0d2e2e086b127121cfc39d819c855f0a6c12142ab8ed61d7437f42738bba13ba04dc3b700de026c20442118e3a0d82049c54f0df5008621780210126475c5ae408584e234bc64240218042024c138808500f6202c51941b383de18e2034c069055e01a415589c282671c8c8a1408581260124138842f146608441388093085e28cc19b9389010a1124529842b04e618441a58268810b09c4049842f1466012410882712712024c2178049004228cc01d8337087e11040bc824500ae08e40d982bf010a0a0c0998025225a045c267442f80f60082215c5c70d6a18e220fc135250909ce75482730da23a6a13fc5bf044d008620f91d7004109ce139827f1d4d106620c87fa8043024c0108b5c884f2f745c1868f17b510165e38bb5080a2e42010c41f261e02c420f930f083e18ac20f8427012634d402482710752083423f8629014e02b485683dd23e603dc1b080210192085c01244278092107c138885483b7076c0f680ee87bb1d641ee441f849a0cdc20f42cb8f320b2a195c32b0499080610081be883f024c8f3441b86fe01ba20ac0d3082714340b742ff8f1a0482098c1c709d5024e04991d70262024c024827121b904c604982ff11da08cc8b681e10c960a3403483bb02621e3c6ce810d09ad04c604982ff11da08cc8b6804904e20eac0ec81e1051a01a435091c9026209e2207c60d08131c7422542ff812618ac04991d705fd0d5628286bd08950c763568325112d0bfe18e80930c960a34034804904e20eac1d1834f04c60d5403b807908c6145c17f8573048a4e4c08c816b09320124913854d087e44b4268431d8126475c18e44058552304a18ec0930c560934123829904620eec024827107560e8c1aa81dd063a0bfc0ff8405087e10ec53f4405816a01121ebc79b252d0f560ac84ce8003038400043d188664c421e4c15902310dfe35f86bb08950c4e14680690776098c1aa846300d506ce01d81b3238a082431143018dce1bb403742ff851a01a414c8263060106de56482a281bf1844225409384e2024c1ea880b2715024e17f828d00d201241388ba507aa4e2c1bf831311960f5c1928405048a0f2c1198231036e0f44308829901260f2434780df04231cfc8e241b787960a34034804904e200ec6498b27036e0e3c10884391542035c97583c2880b09c41c243d7976e0aec52643d580f60bfa1e8d15d25d6120c20943c984fe3b021e1c2731f2d0efe08c827885ff093413882ff070b0cdc9c5437f94de0aec60b433380de0d8408686c2863b0a3403483bb029e056c0ca806b06aa0e8218bc28d00d20eec39f86210c62056422542ffa3a6093419b82fe86272e4c15d8a3e85ff10e4138910727150b7639d873f00dd09f65d6832517b509de0ed81ed01ed0946128827720a61b4c82642778da21b5c82742519fd63fa43678fe484373b2407380e11ce1083e061863883e3088c0f4810d062e07bc2254199844607a4035847d024503d60f081d9038103b60768b19158503b61c0837f15ad037e53882bb1831024e1dd85c70b620a5431c404984fa024c138821b0c220bfc32580f51542012406f90d103c2066206fc6650cc617040448aa10c9618441dd800f0532177c11f84e10896030409a810d02061aec2d481d503be42b40c281912426037c21682e30c56110422f80dd0b0206e411e9043041e3f9a024c0f50872024c17f864b0cd21d6410d80f51542012486881e106ba07641388089230e1104123800f00764a2413b85aa81d73fac17c8f2080930bfc049864b0cd21d6410d80f50cb209f4138842d087e117c07580ed1cea411481e802b01d20124031903281db16e407690211cda00ac31d8063203d03b62dc803901da1744031902d1cde03a486140eb8532022455083bb001e00ec02b802503120d7408981f101d607ac05c40f581260bfc325821b0c2209c4128939921a207840cc82ff04a20b7413e827f1d263b442e98659086203d476142dd84fa09fc768825105fe024c86881e10436184413893990c9619a4764875b0eb20d742dc827d04fe0944749809305fe19641468af71d8610947638e930ba6192c32c828d001e17b428988a71cba212401f856b0b563b1408b8cc91a4d094604982ff0c96086c308827f04fa0eec00782510b82198c2ef844b026a04344b1827d04fe198c32583bb0b82184400785df089604d476985bd02b23b2c0868ead0cca478c761843b084a3b3c22f8ec7000a2b1472e887500563192128c2ff04a211fc049825104360a648df425184fa09fc04982ff0c960eec12884311d8608cc333800f0d42478c11b810d12c5094613e827f1da216e410d809305320bfc3258611001e19a476491f30eb61e543cd838504660b7472e802b01d218ec762923f150a094451f42dd812609f413f82ff0466086c14c838504763acc764800f0d42) (ReplayFast.packedGroup 6 0x14860aa852088cf119c3478a7681a30344320454b80b611822a3c365157d150e063853d819214320cbc75d032d14ee29e816e89db123c2764535947e11b45c842f585ea4d921abd2eb06210b666d2902080d701ac1ab82d88a47369481445219b4a409a28ac14109da06b63ad81ac8a27061c28f41ad8ec61dac0d6450f9b4a3f32282c5c70c6e10d43f642f585ea4d9a247c7630ed61dbc0d64311891e0c421c5c51722d50dce1b9838b179913f60fd8a0c878339b40708ec286e312cc5078a4d14b229bc51f8a7103ea1ab43c283710781086e10d80e701d2397227dc01f26050c9e1bf88e284fb09f419342f1811a0bc2193cb9516f60c9c5c144f5816a02ac231415182a2021c92441b1821e06c2133d0ef1d7903b6076826686ef2a541bb8b1c89df007c50d44b39426298c50640cb8966032a275c52d18690fee3a491b486e332b41b8435f8f3611ec951427384e6112c2c2835e80bb01741fd44e79b4a3fc21e1cc6d0785139620085e11c7d08b610a822c85fb18740ac82fc89c3044422544df90861b3c27e44d985ea3f8a26bc041147d0f0e7f282f520350b661e182d889ab108c0e3810f0995134e3b5927e897f14ec22d44b389662f741c48ac287b74dd42a683da89670df41bd8ad689574bc45f78b96891f0bd45ab4467891e119c544846b1849119e233846d14f1129e66d8024893f1cf439c841a893716548d0449585b24c7c0d8448f951a30f42348c288787044c1e1448d8ec6321a243c7190221121621a84ce89032e5c5bf88eb155911fe2e381ef0e7218e2048d3630cfe0454089809105a911f600f8da488f31e3437e4471a63e04d2237cb9d173629042338a4488af16e469f4453851e0ce2224c6ed0891099e1338b2088370ee420d419fa0863bcc0cf8f6285b73bf40cf8f6884bf085408b82db04be0092228c4ff054d09568108ec904aa3e8a227cfaf03963bc20bbc17710064c5a224c6e703de168a01ec6310079008e21e8022867309ec19c419583fe065210cc44904310fd697285aa8767165c2d2439d887a1252160c01f05810bde34382f6831f063c1fa42fb819e0bea186c3bb061904f609e83b2828b05141ce4449808205e221ec68b02f1031611180c4886f156492c41258ed64f22015c02b024910760fb8c8285e707fc53f426185e60bd4797418983120982047c08d011e047a107c20f25c110163cd92a287c7478c83043d987b24bc45ee43d5884e2f54561926d17b90f263bc91ee84fb09f41918bb886bf05642764261801e09841af43c3822a01aa010c02117ad0d2e556834b15a90e0e0fa8382874f0b4c24d82d487071dfc8f843718ef21a3c36d42d1880a3052130c26105a20d721aac15903ad0bf617e913c86972afc56b82a915750cae60d8ad506e22f2a020c62f0081032e5568b8307062e5a02fcb21166a0ca4586404188fe017c03d9325065617e4103919d01e6031c065836b0082187426c432b80be01ec12642838c8e185c2b88745001d017e23f805e841b2c84141818a835b0d54037405f835a088c0f48321003e0834103805f067a08ec11e8331233a03cc1ee8af50196087c991878f0f3602c4113834a841b06b43ce820d047608f419591e9215a00748f9405f844607a402b90ad00bd06b631591d708fe0cf4190801f074e090419880f3250217a45988b35162e2cdc5908b0d16ce1ab4347853503590e9e03d8246802f007c3ca801680770ee43c7803a83a70ddc0e94353a4d60b4a1a5ca95166e2cc49558b2086770f9411382fd8ec60d5217bc35305a9005e00b866885072a541bd8b0c84cf2cdc1c18a9484cb13cc88683e4844f13cc13341bb88a20eaa034c18100d103160f480c483172c8487c8b3082ab0cec1f18ad70a56303a051c1e3014502461db806a80d30f4c1d340498122062c20e403b8c36189c240841a8043304c5da86e115a1007e01d80210b8201a40bc804904e20994120823f0376498427382270bea202c0aa82a30ed61d749828745003e1bfc24192eb02c20f0c51e820f85da0bbc7b241558776184417e8155041d099601d80210b8201a40bc8271037609948e283370eba1e4c4028243054a08c4067850d06d5099601d806914bd089e1dd834a837700ec0108069009209c451983b510160d2a0a4c14903ce1fea01dd1d70075041e1bf91cc807709c40248107086e008401d916d11da07640f3823d23d900ee1388049037610ec17b803b236621520ddc271004201a40bc84370be61704308844b0cc60eec32f804905261d240dd41078c5604b41d5403b84e2012403480210cbe089c6498283087e041c22086630b8205e42f983c903c207640f383d502da08fc01d81b711da09942b943d58be617f41dd865f0cc6170411e8331036e0c6c04d43c987760a4c2d94227a3ae10da014c3b5005204d426740ad82c202b2083d1d7020d059608683c8820f008432f806902f20124138843719260a0c1ea810702ca089a21bc06916b910be0f3823d054d0a76047915a820f041c01d817282ab0a740aa43d59932079c23182a700f208f40b9426584ca0d3c225849902310c6e28086c3052704d41ea422782e608f486881d903ce3262085c185074502b60b18242814f17040d94069804201241388069076a4ae48eb834a811702b40538542810b170c09a86a680d301ec217810b03b6)))) (q (q (q (ReplayFast.packedGroup 6 0xa7c199406581ba06e403240d9a7060a2c07e821b014203641b840bf8c6e0a141448233046216b413583a505e6472414f84a680eb08f411d833108be056c03a40a18622157a03ac45b08ba016c8e14049890a0422021c01d008610ec0bc85c9064201242f484bb086208f431b8625067a053c9cf87a1095e04b409485ff14b613b42ee83f501424bac03a40a18c66118203acb65146228bc3d580bf09f9012602482850c6e007421f817902be058c03a40658566072a024c637003a10fc218843b02f201940878a7509760cf4198939f0f420b4c26a80a102be09640244065803a10fc2188425087612bc021828b02be058c9cf8247025201940c6861525d60bd4513813d0a3506be118851a831b4a7422d831f01410196031845f035d007600e8241066e007403d8065003a18dc0c685c702be05ac19e854d0fd9063600e815f04fe05e403285c7047618dc138816b067a01dc03c87ed0b9e4a142a082a7050a0e948e4818d04210a9e0658b7705b24984975427f80ca00740af827e81fb0f6412c80fc84ff00740b5833d0a09019600e807b066e01920deca3f17260ad45aa406596ee0cdc0de801d0476019414288130542057c0ec82a30eba498431b93930abe05ac198858325d6133462241bd803a08ec032828510260a840ec82a30eba4984241843515e1019600e823b24c206f414380650546204c3ae843902be05ac951827e837b007411d863704e20a2c12c840707b6453c0de875d19a24e4c15341bd82be06f2153c4ab054d0f6e03d823b27260cdc1ed4407803a08ec31b84352726395c145825904e2101c3ae807b0476498432a8482880f08ec9308aa9090644a41edc3d9054f148c2af8427054e1a3c53782bd182d0a9e5388bdd057a30620dec2a3054e0a1c0de43d5893642d20e5cef303963ec21e0c1011eb90efe1db82d2873b096c2034357804a034420c42558ab64a9a114ca61145902a68ae80a883a30e748e4840681530efc0318595174d008619b8b76803b0084284802103a2008400e80a9050a379c8a581db847a104a054c0211bce00848948b77003a17042ff85a10042296c11e817905461144217825b01a60f52010c021016600740108337050e08f419e841280cb0a8405482a280430cdc31b801d0b8217a4190806509e61be43d0822903b603cc8678465047a296c0ce843515521c1c0b48331244e157401090f904aa329c5614229803a019437c86370b8209c411e85ff14b62ddc2d085dd054e49841ce825b04b20d5c0ec92eb050a0f6c1ec82d880cb0cf41e0801d047a44742e085ff045201921e0c33d003a08f41e0828508272ddc2e085d905450f0600e86370b8209c41e080f3223a433c21a842125ae104c00785f5019610442904413801e007411e85c10bfe01962ee8065040e2ef40b780c70a190f0619e83c1003a18dc2e0849b0bfd0f062a98b77003a18dc145824f047a09c412c926107b2148c198848304360f042338412890b068c0d28e86883f1ce439e819c88270c4493a82f4805739ec7798f8f009a00aa1a9d35304420a7c1a9401d866e0072204c39d0932101e13c82a087fb13ac61f43c194922914505895d14750ace77980e11cf5007600e83c1051248cc5bb83c1003a158c1238231046616b41f68637050a0a24105842107fa0114159853a87fb058c02443c1803a07441e043d58416142420943c1803a0f0421c83ec878300745bb83c1001e082c145804504b6142432243c1801e091c145823104b61432159c3c1050a0a24210857904d60aca1e0c2850512152421482b3874a472413c84a684ab2f7460c82b316dd03f6513882d0965036632d8a6c803b03f41438255223a433c0ed8215048e18dc8e78207061a0cc419e808d019200743d0850d083e03640b740c3842a08cc14d80c284ab2ddc19e825486af120c2108d8a84ab18dc3d080fd04b20eec1438285042a09c4123823104660a6c2d68135021a0d5c255816305c6095451f43578776096c10a850d0811095668a83c081fb03f405b825484ff0d5c2af425581fa02cc21c8637051209c4065825522ba2dda12ad2eb05b108065bf8b8306d22ab20d7d23f21be4c8a0adc24706624c8a08bc3d5170503f607e90cf02b60a2c08b86f30e8a12d4896913b097a08041d2411781fa056c12a86370ac60366022911d219e076c06c84f3064205a42808561022e2fa400a83fd080e06bc5cb8b8317224aac55641af84fe06ba08bc0f30ac2045c24244fd83fa13f21dfd15d00c60e7494182a084ab058c0ad404f809e15a207ec63702f2056c0b1850104aa011407e865703c206045bb85e1027903f628587a102d2055c1d28b770c6a05e4123823104660bcc2d6840f0ed647240c680fc84ab09c42a980cb16ee0a348ae848304a90d8615081e103ce0efa0dec1e103b206f2179c233046216b48e4851a84ab4bac10d825482b7056c022828b2382473c31b856306620cf42668b77238244e4152876506c20e940ff82f3085214ea266cac7038e13322b6c4930b59056e0ad85638426091a0adc129025e15840ad441584f20a920adc63700eb2ddc024c129025e04b40ad83bb22ba105413c8231054a01d4145850d0c16012466d83a48a2b44f43b785148ac314648e74415854207640f380cf0829157e51f8b83057a2e4a2aec4ab24fa032a2a9c54d24c9) (ReplayFast.packedGroup 6 0x14e88c8fcc806b007c28780531e3e023c7ec85c5006a01ec002925302f209040ab80ef1f860b840ec841705da4f04050403580023ddc00f808f1fb239a4074804d084a3f4c04c80350731014e78f8035011e3f640008f771f9e014c00f8da51f9a060473480e900da1ed4424856b029906060478fd9000a10fc21284451d6204047e9400180023f842dc847d1f9a10c421f8fd91d6210940e48fd280030604758823f000239a20c0c01f087e143a0a8c15d02a105a635b847882a301ec0a84001803e143c070801f00021ee43e2849d029b10947e94099887e3ac2047c01f0862143a02cc01f0251015e018931d15bd012e025833700f60162025c07b0c52015c1e58a3300ae082c1e585c70b821c040258599086a18c42bf83ab01da1d6c12880a50299015e025807b087218a42e385c10b3a16642cb859508ca10d42418631084209341228057013205a411c80d722ba362c2728245044607a41268057011e050487e41698b3217042e385c9013216742688209057e228c59d83510c660d0204cc099257628ca04cc701075603b41288099029b067c5ca4099972a0d8c1d491af02d2053404c8a9514220aec577409981322a1c5478e49150502660f9809916862d246dc8b4e829b3afc1778f00812b0a3c14f404b80f6012c02cc6292715012e19b85c1049a10d43cf804b0c5216740ff807900ee060421c81c3037e0ba4318814d065a07ac1d1404b8c5216742cb83cb087210d42108211009609a4174832d0129012e2ce805905b6012a174c04b00ee145a02cc0591b16120a16dc14d032903360e280cd15290a563c785c30e72186c32f829509c109de28388be849311f47f84235889a0f8a112c77f0e69085e2e08302841b112c2438adc840f0ba472d420181da2a5459b8383164106ee10d84ee82db4c8c2a5823882532ccc50d846d166104560f082ea82130ec41d68bac81ef2b4c50782bd158503be1fc8212819b033495782da819b3ce476681a1209502ce59f852d169502c65868b37162e0aa458e408b8402022c1bd8546810f042427840838cfe045203dc07b010e02c404140878106433c913408380f6020c09f820701de0ee40438331044a0dbc28682350485020e03d80ef0166020a045d3711585020e0458083001e03bc10380cd2622467413b816f010e14f2045c083001e022c09781290a32085a066c43901dd031e12185df0d61022e0778083001e022c28484f3040e0c8419b804102da119407b80cd003e21da041c07b010603bc0638129025e4c9428c9272818f01ec06341578a0205040b840c7810605cc28580ef008209240454083866e03bc0ab870f040e053c0438129025e0104063801d07560e8404181bb061a2bec6ce41bb82ae03bc21c815f2159055e19b8041018e00740ab816b0419055e17b8041018e00740778097040e0eac3d787490e8a0fec2678157038e0c340438afb03750bde0f08217a4e603ba0bac17506e62b5c1ba8abe82eb0ddc59b40ef80f605d410391dd01de4c942a1417580f605d2106c3fb075505d619b8175025204bc0638041219e158410a8217001e00740dd4175840e4c340638041003a0cdc28484f3064203cc232816d803e0832078c7630eb211fa063c07b018d032697c90b50d7a3322063c0f1040e031c1e880c881e3081c063911d019305d425d816c818f031c0588431018e34a491340c781e204bc094820702be10c407b8519001e085406380c9028642b407980b3066e06ea041c3b7042e0d4428c808285eb4b3c8a9826d0e3e1472078c43101e205ac63e40f180f6470403d820701e10bce00f83e481e310fc21880f085d7079c08c80d08363026c0d8413199ba04c216cc22f24c1097e2db83e0817305e4012825f01710b5e1df84228567007c9ad42a796262c4454981d316110a7e5828a9115f2074c57f42898aaa15642ad8c1e820f041c193427f8f2a1a7c2ba42618862076e317801c8313006c0c4826e82b7056c159410783b6041a047c08f0a19097e0c081188427042454240e3a532038a0c6c18d163502ae05591b084230e3c90841f1887a0eca0a1c2170285037e10a80de83db05e402089d283bb1d6c18d40e58cfe0392014c79d00510666109819883b7085c0f841cb876210da0dccb4b167e14b454c416982d22bb4579852915d1067e07190ab1201065e0cb86dc831b0de41b68387178905a61fe852f0a5630e2024c049033d056e07480e71cc1045616b82d5022a455a091c27909fe0a92075cda51fe5038e071826101d504263ad848e81fb03f41778d3081fb136469840e385da0bac1778f3e81bb3b3c0718e7281b307b43b987fa817f3cec17c9050812b060c04a40a38b42028c1aa40a18a6a2e4a032c33d0055010e82090450d9e411a015c043003a1724032843b00560a14050803f02d6132c2048b768143076c123402b803a10ec21f843100ca0cc4021802b007e05ac03b828b07da132c12f82e3017e0282015c01d0086019421d9383087e10c421282470d62296c2ee845b07da4bac188802a817f289c930846e805700ac0248a0b156a0af455540658c6e0074218832100860cc411d843f084a10ec03a80d9050a0fb43d092eb07d6088c0f4817900ca07fc1c980bf06a62d32032c3ed044607a411d8331074a46bc0328c45038e0bdc97a84cb018a077428081690246)) (q (ReplayFast.packedGroup 6 0x4eec975404f8076004c0b9833700f6002c023c065271500ee01d8431008d002e00f800b1d1e10fc022cda51e8d002e31780451cca01040054045808a11f47478f470862004c023cf6f0b723d940e484251eb9011623e843f1e8d00ee21f8e8e8027004c23e8f468027004c7b28005088a10fc21283c11d1d004e23e84311e8d002e00f80e11435002612280c514a5001e0048441000d0026003804d096e001c21d80450432001c214865f0cca198c020817900121fec06c81e103ce05940684009800e150410c862b0c5e001c026843b0bfa197c332866300820024023801303d234bc3d7801f0016114c6a940138082013433186650cbe17f4003862f0c56086400484290b8204d408680730be601040bc91c500ee004c35c809b02e20e8c00f821b142d004e02e813d0565002629c854d011e007c25a84f3152a00241b1810306220a9a004cb3700122cfc5a19101161d00263848ca71661001e2e0865f0cca198c0208179010a001c0068013003618bc315821906ae002421f84250146013c00f800b152a02cc01d404f830646ca014c1c50016012454a4009809a001c009804102f2199400d800d0cbe0d5c10c861d010a17cc331802902b2063c0278415001202b4149404f979e02242214029808205e4332801b0026003432f83570c5618bc0208665076e0ed40b883a3011e36d2004c5c1047a041c11c4007843218ac034862f010a0134279865f0cc60024003802905260eac07683bb076e07a4697801f012a350a003c5f30c5e01a4004862b0c3a170432f86650cc601340208179000e110c030850d02c205740978163015a041c027823100b606647bf819101310186020861d0b8205e410940098c561874034862f010a17cc2e0865f0cca01340208179094210940eb8097013a00ec00f800b1b521fec03080d50011027600f8a9c812f18bc2e085f3084a01040bc804d0942075c3158069010a025c00f81b8812f18bc1f58425009a12e425d862b0c3a01a42f9865f0cca198c0208179238a140423183ab00ba002409e80cb017e0aca034c62f0cbe198c3158219025a01a421f81c5236647140854073811e3112004c04102f217cc2e0844b0cbe198c0048097087e01cc92487af052501ce21f804102f2112c28b807302b2043405c406980e60a4a004c009008205e428b85f30b82112c32f866303fe46cc13581e307d60a4a004c04102f217cc2e0844b009a002403484a509321284012804580f20112034c04102f217cc2e0844b0bfa197c331804d238a143404e876f0d761a0c0ee862b07d600940348118813b198c2f985c10cbe01040bc809b07420ea41da82dc801302742e08663008205e432f85f30b16106c225804d092e442417a800903c2078c1f5916d0526087c056409d8be602142e08663008205e4225865f0cca013404e84bb09420fac212801f152a012400580d90ff6043408a409d808205e4225822b0a1a14041498401278d02163328663237500ee0268041003e00ec0b5862f010a027421f815b142d0276042801f03190216026803b0df238d40208179010a05d40748b68807718bc04e8e350cbe198c02081790be600ec04280c102a245e4086821882a308bc159409d8cc6471404e40c19c6a05440608707003e198c1e283cb22160d8c39d8203010a18bc54a8b11194e2c4a04ed00f003e18bc2fe809c82a3403c00f8663009a1ba48e281510c5e02720a8c663238a176c2e0865f008205e41bf803b0c22187c0429241056503a60b1804c810b38d42e0865f0cc601340208179010a42742f98b6905ce0bbc7eb900f021e03a40d840858dde0212003c007025a05420c6cd1520c506063b28c790c2502ce54e80b2800f10fc23e800682eb171c14a841e814f1dcc3ae876b0cbe029a0b8c18d02e22e245898367170105c63928cb106ea0e045be416d83fe142c096833d02e201ec0bc84dc817302d405c4103801e0f4c0814157806209ec9a640e98eb60c5416b406da44a235a026c62f00da198c32f804d087e08642208159026a131a026c157009a09042fe8665008203a41af82f282af01b4331865f0b8201040bc82fd04310136317804c809f48fc94e816c809b1994202815700da1994331865f0b8201040bc82190c3a056402781ad009a13a2027c65f0cc601b410c8135021a18740ab85f30bfa19942e0804100ba36a4027843b003e05e419d800b0469013e0ab86650be6197c02e8da90cc601b410c8135021a05642fe8041009e0bcc263843f000a007c624800b089a113a027c2190cbe055c33186650be601746d4806d021a05642fe817500fa0224221800505e636a40c08ef120ea420473c90911faa425c013804e83030104047417582ae197c331806d043204d40ac929302ea10fc26341758cca17cc32f805d1b52198c0368219026a05640208443000a090c1188179079d055e2e0806d0cbe198c02081790be6183c2258159026a109421484c6829b07640f381708293007c10040e9989213ba04cc175075206ea047c01f001501b61dd83b50082014e31784fa809b177402e814904e500d62e393870dba0c042154001800200e401880991f9900060008f77006a3f842e9808f1fb2007c22b8a9a806b01ec0008f7700da39a40268053006a12ec7ee808f1fb213047ef856700da39a436080e914d501b623e81811f99) (ReplayFast.packedGroup 6 0x12c03e84c51b8d01f603e8159068901f60ac816700fa03e40ab816482cf05646f5807d07dd05862108dcc82b313140254037809600dc6478159098a32a20acc15902bb15642aa84f910fe056e4218c8c82b3330c0258037097a323a01bc3050096156c2ab8159195200dc2108cb302b6330c2518cbf274e21bc438885910862ae4205415b82b232a40b08cc70236012c2ac855509e6132433e883b108621fc44684f702ba1b14392928482b310c418240f98ab615641fb40d9884a4eac15c407d909a216421093ab1b99012e0b3815b02b203e402580d9195201f467693ab10b621c425293af1bb5059668e823f18dd056e07c81590b760734025807d01b205646478c8d107a21b49d784a5197d012e07c816702ca03640ac815b009605a40b585bb039a330c663816d199a19940c18c8c82db15642aa86cf09ee21f412f416b82b6012c2ab8555195237949d5885f10b61fcc44685310e4a16f40b585eb1bd505ae33288051a8e09ec56f416982b203640b380f9086a056e0b8830481f301f40b3816b02ca03640ac8cb30572373467a80f9086a386207cc169277e20f443693af1c1e211c3f9872500660ae4252804b1c2a056c70f8665100a43b46a7407d82ce05ac0b280d902b2155c2aa817300fa03e40ba415b8ab215540ad40f982b203640b2816b02ce05b42da807d039a05f40b9407d82e6156c2ab8555195232cc21a90e7198e20f442180f9218a22349d9840d081614cc64b807d0c02068c1368ca3067e0d3c1038c9a82db05cc0b68ca9196633342e08665086a439c6638183907a210c862888d2766057464b8725100905b62ab855502da05d66e6843521ce38640ba884282db05b40bec5570aaa10d49d593b71bc905d60d093b482e70c1415c8171868a05b62dd81cc82cf05ac06c81590862059c182416b82ca03640ac8421060a05ac212834482d705ac1a186c7277d05ae307816b000e190a0b5c72502d210a418c41698aae155442093be82cb03640ac816508620c1421281678572155c2aa843b27560c6442d8871111a4ebc2998297034212bc1ad416582ca264c1a2416582ce05640b48271084237349d5816510bd05a60b3827102b200cc2dd83e902ca211a0b3c0d904e2369465441658fe616f456f4161886a0c120adc4df1a1903660ad80d882bb155c2aa853081b310e4216843f060e0ae41a280d92765056e00f84391a6a0a1c2ad8557085a117c59c8aa1088246ba0acc291086237c421c842119a6388c2df81cc82af156c2ac83f082a3007c10e407780f605e403c80770205033600f82270199051e0a3800b05ca00020a3c2e7055904d601093191b5102ee05d82f0806b02ec01a412381760a52090c0bb042d047e05d820c823302ec11640f1817603c2088c0bb08e1043605d8448821702ec11b40db8176088205fc0bb033902ae05d811e80df02ec03740a78f3611ec29b91ba812b02ec14d825280d7007c57e8a1b056a2cca01ec0bb0079006e0358807003602ec05383350d6e02ac23c807b02f2036c1418094815717f405f40a7938a462c19a80a701562e8408586ef047e05ca085c3350d6e02fc2859122817f01ac403801a815701ac40383350d6e073c00d40a7a3160b344e2833500f605e405385e3017e182c2e3844a814f0cd4053810b00d6201c05581208217142c89f40ab8f2a006a053c0bb23160b3403589c5066a01ec0bc85df0b82029c22580df081e0794904823f226501ae405810b0176202c035813f138a462c19a86b700f605e43c6874505ba043432f80bf059e0b349c88147047e0e8424a80ab071501ae09f89c523160d3c8538e210222295c1d181ff00d60bfa088d18b0f3208246168340821b0cd40b482cb021705b41d5401b80f64e44519400d801a006a083c39300d9040e05d81ff02f9006e00d839c80e7082c0394101835e0fd2079c20f1a26100a062c0bb0222031412540ed8176170437586e50bea07bc2d781b281ab003c225826f0e3a0622056c0d50876035408180d5087e3a040568f3d020e03b400f846501e600a4222842502023cd2014c46517ca00a2083c43f1d0210c421280051e6e039479a40ad81da035421f8e811e76007c2188f3701ce196c0838f390ace02b4608410781aa109479a84311e6e10fc74084b9001616d40e4410388623cda076c0d501d310c41f640e5888a0402070c07b2715036600f885f0fe60e7a06ac47d1e61004e2238012819709640e840c38a5a1c2441988bd0449030603d92ea817f149430b406d84b20d640f0806c81770eec1da8052804b01dc03c802480070e1c1c480028173034422e40b3a6aa1be402640ad808218bc50d40a3809a059a035c76900d502761de80528137170c07240998776030a04bc43d024501ae343806a80bb177402e40958b8e127a029c07b00a5023e00386688113082c8a4405380a62dda042c323149901ce28484da80d32e445c583e708d2135a032c33d0e01018624082d080b7007c066404f8f12221c608404597ae11b45ec40218ca2116c2ee85e70176117c010804514660cdc122404588be194405d845b0bba00848f984fa804318bc328845b0176117c01085e70bba0912005c01f0016011201dc07b1435002e218800a80274b0c86b81568017002c03d8013066e011a009c00b0076004c7b2804f06d601ec2e285090a16))) (q (q (ReplayFast.packedGroup 6 0xd7c0318067007205349e08029803e00a201cc04d086217240078039095a09fc218804d00ce10fc21d861d06be10942e4800f00fe145409a80c8807310c40268067087e10ec02d80630c3a0d7c2e4800f099600e403f8331038e0bcc17180ef00d101fe57a80cc80cf057c262861d009a003c0518251003e2cd2031c04d0862411403184c5095e411c81f866f02be3f8c00f862c80c710c421d843f006f0714024803680bb12fc22e867d0cfe0452025c5c3009500ee5388a0f14d628fc52c8a6f0d1e107201cc04d063e02ca016c07b0709005e31b8016804f29bc60b82bd17b5005e03d87490c564e949c54003800610c412440038492000c80680e7087e3af2001c0271fe201ec0019019201a005c00f8ba50cb628848f9808f07ba1e6c3c78a1f084a01fc5128a950876005c80b91b70a522872013c0390006406464688470fe6009c4478f9a804f009c75e8003191a211c4049019201a34d4146865b0581009e0018c8d108e1fcc2f59018802f09c400b843109cd005e31789931fe210fc03d900d0006406432d8ebd01ce29b2001c0031cd601ec0bc847d1fe2001401f8007084a004c01080770c9a168c1554003849210fc001401380ba01da001cebd00ce099c0018f9b0026403421890a11fe1004e033824300063e6c75e802d1fe2004c7fd842500c60394802401380063e6c75e802d1fe2019c13380130209000e0409019009a019c0638081203217d401d828512fe01ec7f28611042a019c13380030b7e16f47f8901b098a10ec2d780168007019c0409019009a00ec03d8243050a25fc7f2821504ce007c75e802702a21fc43f787c91166022414d8615055615141148003144d02260da80df0cd61b147f2811920360f0c34a872f093a405c21490048077019c133803a810317a4033824c80ff4c2c50c405d88b61fec02e814501a101de2e29341237217fa03ac04d008205e403a861d014501d603a8795008205e4314810d0c3a024a03ac04102f2167c19e80a2803703fc00d402d80fe16fc13d802c8077007c01d403d841204fc2c6402b825a022200dc11d0f824c5200bc363270612ca004c00900561d0c3a29262801302ec01585c70e8a1ce439e87430c6e01ec0bc803d0d3a005c00d833d01da01dc00481270256025a01ec02b0e8a1d0c01e8331025a01da01ec02b0e8a1d0c05d921d0c6e01ec0bc803d00ea0314118808100ef45c48b780f500ed020627a819480eb00f401585c70e721cf403d817900ea002201ec0bb0056171c3a287390e7a1d0c03d8179016a00f40408075824602fa01ec73d085a18ac21c803d00ea044205ad21d00561d143a1863700f605e4062823101b245bc07a80b5020503660a78194818b430439581e7032a03d205dc02b0b8e1d1439e87430c6e01ec0bc8d3515421844947867f01be047c1198081048900ce01987cc815700cc45740a580662282046c163177d0206123815302be03d403b8246805718dc03d802b224e18ac519402b8c6e18ac01581ff0aa201ec0bc8185243a0e5c131808d038235dc28b402b81022e940db82330055027e0ff81bf18a2078403b91748057027c0ff8551005601ec0bc81b7054a08c40f081e7019e06541c581c100f21cfc20a80db062e04ea040c1ff0aa200ac03d81790c222a840409155053a06fc055873b0e7e093406282af0241027e0ff8551005601ec0bc813f2482029492186bb0d7e02ec046859b07e5023638c8510811331440ff816f037e078403b402b867a01ec315912700564e2a040c08d07e501f6020807d14d62f5c15b8b3080fb010401b852f166e29c415b8bdc806f007c54a4017887217f43178016806700dc9e180328097001c2ff4033806610e41404037809629ec03e8036809700cc0ae804b02ba056401bc037068901f621f8032809733b4219835a806f10e4019c081006e00cc9d590c5107a0b2403e40338066012c03e80370aae155470c8cf5034214cc4468843107500ce21a80328097027c0448081006601f41ef804b0ab2155426184b1097a147428f87630eb207540ef9287051211dc23a8a7d186203c415e81db1501027e9de80898096156c2ab8559013e02242588c1d0a0644f43ad84e28113012c04084c309621c5c044409f88e600ca040c4210067012c019835b098600cc1ad807d0096155c2ac8555010211642588297191a20f44368489091632f433580fb061644b47db8bc304ee12f486f92cf1855020618c807d006e155c2aa81a50a6622340ad40338096020414b84a9006e01f401985570aaa0c640d08533111a2e12040c037274e21bc42c888b0aae15549d582b908524ea418c407d80fa0364676803701f2020404f8de4810302042ad8557021611cc29b8bf48217155c2aa8539181103e629f808100fa156c2ab810b040a06fc0c380f8821701f42ab85551a8a302207cc47317e90366218808180fa00dc1a2835b010210ec18c809f8342156c2ab855515962b445738ace8103064c01b853f0632020444490c501b102062ab85550a6501f6025807d098a0d1203ec435006e03e402585c7098a00c403e86590cca042c30f81ed1bd6112c2dc85cb267e17aa03ec0f9009601f42628de502c20074138804b0aae155404093ab10be1f2c3a7809f1b56066c6a380a902ee014c15a83cb182103e62ad8555003e2cc42398b2a80fb) (ReplayFast.packedGroup 6 0xd941628009001e03dc996817b058e00bc09c81ab14ce120c97583a71f7900161de855f06524e2c04e801f045e0b6419892410486096495d800522f200a404d8a710d1e03aa01fc12f02360ef49c5809d0abe09f40208047057a1c1c3b28a4d0202043c02883bd004e1ab415e9331271602741d6932d1062029401f863d14aa48f45324047a6620ef4013812f02364e2c04e855f04fa010415e8a4d008e0b0c087927504f209645f582a101ee088c99692ed199d011e52683bd0abe4e2c04e804700a3283c00481070071011e1de8027271602740fa803f14aa007402d8a6916c229c201fc1f5007d01061de855f004e046c5368bb703f200b401582a91832002407b803f858a05ec1bd8323077a0274146802726621ab49b581a7106a20c4163881f104a04dc1848339068d005616182bd1f262edc99883bd004e02740bc855f038e0dec996802d106a00ac16a82d3103e05ec8c485a10b4e166400a8113005e300c1ff8086806b0b0c1b4817b077a0af496288251062491c01a802706522e4a01acb93013a0c8c9c88bb6805b0ef401680f7006a4e2c04e8179007b0cf402b403b815e00de0388c02805b02741de938b0726359c08382fb01a600b493d4035857a2e4c99883bd004e02749c5825901520af40fc8329265a20d4419881f117a003c9208bb7006a30641e68719072a1d7402d8083002d00d635683290d1e17dc1e384f318160074161813124ba300a019c81f006500be930915d0446093c4148cce80572f0415e8bc88053004c003800b8c6e4e2a000c78d0b5e0002003c0130c5e18ac00f8b0d1642014c3258007001600a48cd846500ea003c12284f3045e2c5c19183d7031500665c18bad05522f6a009d1d7005647143c991cb066e0824451880b003e004c0358b0d02522cc450d8b37166a035c16c915d03f602c458b8313063a01e41324013805647143c9877711460d8c8e583370412202c0bc8b51071a00d400982d921524574017824f007200f401d8c1917762f342368037003100f60508060807700e40fb817900762f245e58bab08da00dc18e403b82f200dc0e94039949a29bc51f8a55055229c2009c80b007206f401d803f0fb207dc297929b00261a3c154811b0562014427980e7007a293201acc1114d60b4415a82d916d500ae8e2879323960cdc451880b25d600d45a8838d005600e40de803b007e1f646088a6b056a2daa01fca0f15a60ad4551403b9792295415a8b5a80574bac19b8b510f260e340158777041205e414688cb215200bc16881f7006e15dc44a8891103e218401d8a7118322eec5fe8b97179a115419292e323121fe201dc1f700762edc5bd8bab163e293201dc57711221ab418e8b8b172609545bf403789e6136a01ad1cb25d6120c8e287930eb60cdc104880b003e01ac5868b3114362cdc59a939b119607ec58b8325063a404413283d5044d00b6097814280570cac6094021816e1534096809e803b0964099401b97b211ac52c400181b60002007c01d001e006c0048337025a07fc02c400f8c5e003a00ec00f0c5e003c00d80090015006e007862f001e18ac19b801b001e198400383d7001e006c3308667003a01bc383832100fa052200ec01d001e01040bc86290a9e00a200ec61d001d006e005800f805a18dc0078047006e131403d833d097244e421f843b005612b413885c7066e00d40bc801d064210942e786a70936104433d802106ba0f6400d815501ba00ea010c19b265d003e03d8035008e00dc212802d004218dc25684b9007e171c11d843b098a10fc19b801d067a00ac2e787a10d4e04441b080cb050a0f640074021807e171c262817900aa008402e856d0801011e19b807b008d00d619b826101c1007603d805f006a0074130843b09724e7a01ac1ab006a017e02f843b0862495c023405f866e00749c5405b872a235a02cc439086a0e440df40578a16015c8e380d3029a033c28640578c9e0aac32985a2809b1c2c47191790d520b0c41380aa80970a8426982a2802f005c3a54001828e0bbc00040498f3e2f5a005cba526fa00a2000c00b00020b7c0a34043947e021452c4039983229c415a8b6e806f007401640318bbe012c04a8052805f0e341cd834a805300a400f939b161a2cd459b879f23ae2cc4590805f0d5632945968b2f091a4ba2014c01f27362c3459b804114362a540f9838923ae2c8402f88d3106622f41e38b2f014e107459840138e1645440d4400f8052004c212843f0862172401f845f0c4a003c010828b0b5a124c98c8d0701aa02e2014c0130c5e10ec21880290d820302014c029000a004c138843b084a10fc21890451d9240dc2dc803100ae00bc0248591098a010c823868502be03f2017cec920862b7c02b87e90092431425785f1207d00a6009862f086210fc212843b04e212ec250801b0a12030200dc0ad20863b2481b8049207e00bc00d4013887610fc2188013097600e4014803707da0302014c039000a10ec21f8013097610c45d28041006e0f5c0144039802612e421d85c9007219240cb4039884a10c422d850100424c62009c0e9002600e421d843f0862057c0264013801e00e402c84250862172401f8005002601dc076812480b310ec21886c1007210ec21f8431009a1314128870100f6228c511404d806e01ec02c40398876109421f84310082)) (q (ReplayFast.packedGroup 5 0x6c12e825b0532157c12b8179003e16bc000808d00c9007e009855f001a00749c58053074a008c071401b802617ec0058005001a2f0407b817b14b207cc111801d175a04249c580530abe0b1400a825d006202641d280e2802b02a48ae807117a22f4c05e86af027200cc187400d801e004c029938b02f2015a005c33d048a004c029938b0bf600149308bd10036157c005812f01962f0409680f71bce2f5c3ec863717b9002e19e801300a64e2c0f8817904ea0034002800b178209648e482a1004a0daa005c013003e03dc2af8053000a49845e8801d175a2964005801502f607cc31e80bd0ef61c2c58f81cb17ae0b845e9401f8026157c029938b000a49845e8801b003a00ac3cf848301e5007600980532722004c002801f003a1594024401f8016004c0138781000a03dc00f8bc1075e002c002801300a60b645e8863d045e0cc4014804d17b9007e009938b003e014a00ec01300a64e2c00e801327160cc4010402b84b22c0c5f5401d803a007e12c9244803b004c07b855f000a2f5c0058a5917822c7c00ac02917b9002e002801317b100161de938b013a05e4002803d0016007c5368005077a157c04e8a5506ca0054054832f149a010c3c48835103e46240388a66802b002c52a83bd049e00745268043002a007e0fe81f514d61e7c5074015877a157c1628365001629b400a878914e220c40048825068e03da00ec09d27220012005c005077a157c04e81f9057a00b4015800b049e4e441b283bd176e0c8c16280151832002407b8347104a20c40d5804e802b0b14191836506924bca005c3bd0abe00b401582bd03f2001404e80a922ba0cbc5fc8bb7017a0c8c0058ad300123064977803680172edc162817b00750016002802d013a0ef400a822f000a0af40fc855f004e0ca4015836526d620c4412800b18320074025814b049e300c1a686ab15a61e7c608401d877a157c0138329000a07e415e800b18321a3c01583650e160f24293936b106220949c5809d002a08bc00682d9058623a401a817f25822b4c605824f0a260604151400b877a002a00ac005057a07e41de855f004e0ca404e828d176e00740158365058a0aa49b58c19106a20c4004800f103e209407b92e323120d1c00a87f9049e02a47dd401d805a00161de855f004e0ca4998938b013a001400f801714e20df401c8107003a03dc53480c3265900e600783bd004e00140e3855f013a4e2c194801f002e29c41be8a4d0d5a00fc9988ac716520e4c07b81f5265a030c2fb8a6909e614e42654017801e163c1ca871903aa078403691fd0122005a00fc3bd004e0014526855f06524cc404e8a550072) (ReplayFast.packedGroup 3 0x3d8007002600040138005003a2eb452c938b00a6157c13e800b17ae01140fd800309e60c7454f8bdd112a005c40f8bc1231214045e94003800a004c52c800b008a2f5c000801d04fa157c0078027175a014c0019229092600345e082d500320b145ee8fbd0012120c07b808b02f600ba006c00500260004013800b17ae003c00e827d000648a40a08a59008a4e2c029817904b2005c054813d0922004408b400b8026003c9c5805302f201cc85484e280030cf4000801300424e2a000c013000a00345e0800b044600745d6810914b2014c07b81f302f6000400a82c517050006009938b003a014c0058233001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30173 : (runProg 6 (evenMask 217) (s30173,get4 s30173 0) p30173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h76 h84 h88 h90 h100 h102 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z7660,(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4722,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),(R (R Z5775 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,Z6590,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3732,Z7798,(R u1 Z201 1)⟩,⟨(R u18 Z1093 18),Z4892,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2076,Z6012,Z2076,Z2076⟩,⟨(R u113 Z2952 113),Z6890,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4008,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1349,Z5324,Z1349,Z1349⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6148,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3121,Z7033,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z645 79),(R Z4404 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,(R Z5531 u90 90),Z1515,Z1515⟩,⟨Z2504,Z6436,Z2504,Z2504⟩,⟨(R u63 Z3269 63),Z7346,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,Z7690,(R u65 Z31 65)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4796,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5828,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6620,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R Z271 u38 38),Z3767,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1176 u88 88),Z5091,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2164 106),Z6058,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3002,Z6939,Z3002,Z3002⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4134 u90 90),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1394,(R (R Z5363 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2344,Z6260,Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z7107,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4466,Z689,Z689⟩,⟨(R Z1547 u90 90),(R Z5573 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2531 113),Z6482,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,Z7436,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7713,(R u65 Z66 65)⟩,⟨(R u84 Z1016 84),(R Z4818 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z5874,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u63 Z2820 63),Z6651,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3849,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z5137,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R u106 Z2180 106),Z6080,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3063 127),Z6981,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4188,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,Z5409,Z1452,Z1452⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6304,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3219,Z7128,Z3219,Z3219⟩⟩,⟨⟨Z720,Z4538,Z720,Z720⟩,⟨Z1629,(R (R Z5653 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6524,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3372,Z7573,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,Z7749,(R u65 Z129 65)⟩,⟨Z1058,Z4857,Z1058,Z1058⟩,⟨Z2028,Z5978,Z2028,Z2028⟩,⟨(R u118 Z2888 118),Z6727,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u24 Z365 24),Z3880,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1292,Z5179,Z1292,Z1292⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨Z3096,Z7004,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z606 76),(R Z4316 u90 90),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1499,Z5460,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6340,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z7153,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4638,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5729,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z6552,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,Z7631,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3551,Z7666,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4732,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1886,(R (R Z5779 u36 36) u100 100),Z1886,Z1886⟩,⟨(R Z2724 u54 54),Z6602,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u65 Z226 65),Z3742,Z7807,(R u65 Z226 65)⟩,⟨(R u118 Z1122 118),Z4900,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R Z2104 u42 42),Z6026,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),Z6895,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z429,Z4026,Z429,Z429⟩,⟨Z1363,(R Z5328 u90 90),Z1363,Z1363⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6166,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u63 Z3127 63),Z7073,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4418 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R Z5541 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2511 49),Z6448,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z7376,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,Z7696,(R u1 Z37 1)⟩,⟨(R (R Z939 u17 17) u20 20),Z4800,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5836,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z6630,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨Z281,Z3794,Z281,Z281⟩,⟨Z1181,(R Z5103 u90 90),Z1181,Z1181⟩,⟨(R u106 Z2168 106),Z6063,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3018,Z6945,Z3018,Z3018⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4144,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1407,Z5372,Z1407,Z1407⟩,⟨Z2351,Z6272,Z2351,Z2351⟩,⟨Z3184,Z7112,Z3184,Z3184⟩⟩,⟨⟨Z694,Z4484,Z694,Z694⟩,⟨(R Z1551 u90 90),(R Z5585 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2535 113),Z6494,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3323,Z7443,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,Z7722,(R u1 Z89 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4825 u90 90),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1980,Z5918,Z1980,Z1980⟩,⟨(R u127 Z2840 127),Z6664,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1259 u17 17),Z5147,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 Z2184 106),Z6088,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3075,Z6985,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z556 79),Z4266,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1469,Z5413,Z1469,Z1469⟩,⟨(R u102 Z2389 102),Z6312,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u118 Z3223 118),Z7137,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z726 15),Z4550,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),(R (R Z5669 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6536,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3378,Z7587,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3694,Z7759,(R (R Z162 u12 12) u20 20)⟩,⟨Z1071,(R (R Z4863 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2039,Z5986,Z2039,Z2039⟩,⟨(R Z2910 u88 88),Z6817,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u24 Z372 24),Z3884,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1298,Z5185,Z1298,Z1298⟩,⟨Z2236,Z6128,Z2236,Z2236⟩,⟨Z3105,Z7010,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z610 76),Z4340,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1503,(R (R Z5465 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2466,Z6404,Z2466,Z2466⟩,⟨(R u127 Z3256 127),Z7163,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4676,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5741,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,Z6558,Z2647,Z2647⟩,⟨Z3488,Z7640,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,Z7672,(R u65 Z23 65)⟩,⟨(R u79 Z794 79),Z4766,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),(R (R Z5783 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6608,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3758,Z7818,(R u65 Z238 65)⟩,⟨(R u24 Z1133 24),Z5073,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u106 Z2110 106),Z6032,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2983,Z6920,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z5336 u90 90),Z1369,Z1369⟩,⟨Z2302,Z6244,Z2302,Z2302⟩,⟨(R u63 Z3140 63),Z7095,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4432 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1530,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2518 49),Z6456,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),Z7412,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3614,Z7700,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u84 Z949 84),Z4809,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5857,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6635,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u102 Z288 102),Z3808,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1190 24),(R Z5110 u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2172 106),Z6070,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3045 127),Z6970,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4168,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5378 u36 36) u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6280,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3199 u54 54),Z7118,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z702,Z4502,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5605,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6498,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z7470,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z7729,(R u1 Z103 1)⟩,⟨Z1025,Z4835,Z1025,Z1025⟩,⟨Z1990,Z5954,Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6680,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,(R (R Z5153 u36 36) u100 100),Z1280,Z1280⟩,⟨(R u106 Z2188 106),Z6098,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3086,Z6989,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4276 u36 36) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1479,(R Z5419 u90 90),Z1479,Z1479⟩,⟨(R u102 Z2394 102),Z6320,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3238 63),Z7141,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4576 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5709 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6542,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,Z7606,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3703,Z7775,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1076,(R (R Z4867 u36 36) u100 100),Z1076,Z1076⟩,⟨(R (R Z2056 u36 36) u38 38),Z5992,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),Z6832,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z401,Z3980,Z401,Z401⟩,⟨Z1304,Z5191,Z1304,Z1304⟩,⟨Z2241,Z6136,Z2241,Z2241⟩,⟨Z3112,Z7017,Z3112,Z3112⟩⟩,⟨⟨(R u76 Z614 76),Z4364,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1507,Z5485,Z1507,Z1507⟩,⟨Z2475,Z6412,Z2475,Z2475⟩,⟨(R u127 Z3260 127),Z7296,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4692,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),Z5751,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6567,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3495,Z7647,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,Z7679,(R u65 Z27 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),Z4788,(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R u102 Z1901 102),(R (R Z5787 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),Z6615,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,Z3762,Z7824,Z261⟩,⟨Z1167,Z5084,Z1167,Z1167⟩,⟨(R u106 Z2119 106),Z6050,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2990 u42 42),Z6927,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,⟨Z1388,Z5350,Z1388,Z1388⟩,⟨Z2317,Z6252,Z2317,Z2317⟩,⟨(R u127 Z3154 127),Z7100,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z680,Z4456,Z680,Z680⟩,⟨Z1540,(R Z5561 u90 90),Z1540,Z1540⟩,⟨(R u113 Z2527 113),Z6472,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z7428,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3619,Z7706,(R u18 (R u1 Z45 1) 18)⟩,⟨Z969,(R Z4813 u90 90),Z969,Z969⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5868,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u118 Z2801 118),Z6640,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z294,Z3842,Z294,Z294⟩,⟨(R u24 Z1197 24),Z5116,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u106 Z2176 106),Z6075,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3056 127),Z6975,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4180,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1438 84),Z5392,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6292,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u118 Z3208 118),Z7123,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z714,Z4512,Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5615 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6512,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3353,Z7568,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,Z7736,(R u65 Z118 65)⟩,⟨Z1051,(R (R Z4849 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2004,Z5966,Z2004,Z2004⟩,⟨Z2859,Z6700,Z2859,Z2859⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨(R Z1286 u90 90),Z5166,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2193,Z6108,Z2193,Z2193⟩,⟨Z3092,Z6996,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z602 76),Z4302,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1494,Z5432,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6328,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z7147,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4588 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5714 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6546,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,Z7617,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3722,Z7781,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u18 Z1081 18),Z4882,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2066,Z6000,Z2066,Z2066⟩,⟨(R u113 Z2940 113),Z6864,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z405 u88 88),(R Z3996 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u18 Z1308 18),Z5315,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6141,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3117,Z7023,Z3117,Z3117⟩⟩,⟨⟨Z618,(R Z4378 u90 90),Z618,Z618⟩,⟨Z1511,Z5507,Z1511,Z1511⟩,⟨Z2498,Z6423,Z2498,Z2498⟩,⟨(R u63 Z3265 63),Z7332,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4710,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,(R (R Z5765 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u84 Z2686 84),Z6576,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3505,Z7654,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z7661,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4724,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,(R (R Z5776 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z6592,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,Z7802,(R u1 Z213 1)⟩,⟨Z1110,Z4896,Z1110,Z1110⟩,⟨(R Z2081 u100 100),Z6016,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2953 113),Z6892,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4010 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1350,Z5325,Z1350,Z1350⟩,⟨(R u76 Z2275 76),Z6152,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3122,Z7060,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z646 79),(R Z4408 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1516,Z1516⟩,⟨Z2505,Z6438,Z2505,Z2505⟩,⟨(R u63 Z3270 63),Z7349,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7691,(R u65 Z32 65)⟩,⟨Z917,Z4797,Z917,Z917⟩,⟨(R u102 Z1955 102),Z5833,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u118 Z2788 118),Z6627,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R Z272 u38 38),Z3773,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z5092 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2165 106),Z6059,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z3003 106),Z6940,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4136 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1395,Z5367,Z1395,Z1395⟩,⟨Z2345,Z6264,Z2345,Z2345⟩,⟨(R u127 Z3166 127),Z7109,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z4468,Z690,Z690⟩,⟨(R Z1548 u90 90),(R Z5577 u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2532 113),Z6484,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7437,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,Z7714,(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R Z4820 u90 90),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨(R u102 Z1972 102),Z5882,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z2826 63),Z6652,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3854,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,(R (R Z5138 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u106 Z2181 106),Z6083,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3068,Z6982,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),(R Z4258 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,Z5410,Z1464,Z1464⟩,⟨(R u106 Z2386 106),Z6306,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u118 Z3220 118),Z7131,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z721,Z4542,Z721,Z721⟩,⟨(R Z1653 u88 88),Z5657,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2569 113),Z6532,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3373,Z7577,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z7750,(R u65 Z130 65)⟩,⟨Z1063,Z4858,Z1063,Z1063⟩,⟨Z2029,Z5980,Z2029,Z2029⟩,⟨(R u118 Z2896 118),Z6735,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z366,Z3881,Z366,Z366⟩,⟨(R u18 Z1293 18),Z5182,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2212,Z6122,Z2212,Z2212⟩,⟨Z3097,Z7005,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z607 76),Z4328,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1500,Z5461,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6346,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z7154,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4640,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5738,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2633 113),Z6554,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,Z7636,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3553,Z7667,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4754 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1892 u38 38),(R (R Z5780 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6603,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3745,Z7808,(R u65 Z227 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4901,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2105 u42 42),Z6028,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2961,Z6896,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z4028,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z5329 u90 90),Z1364,Z1364⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6168,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u63 Z3128 63),Z7075,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4420 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2514 49),Z6450,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z7377,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3595,Z7697,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z940 u17 17) u20 20),Z4802,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u102 Z1959 102),Z5853,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6631,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u102 Z282 102),Z3799,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1184 24),(R Z5104 u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u106 Z2169 106),Z6064,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3024 63),Z6959,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4146,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 Z1425 84),(R (R Z5374 u36 36) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2352,Z6274,Z2352,Z2352⟩,⟨Z3187,Z7113,Z3187,Z3187⟩⟩,⟨⟨Z695,Z4492,Z695,Z695⟩,⟨(R Z1552 u90 90),(R (R Z5588 u36 36) u100 100),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2536 113),Z6495,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z7460,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,Z7723,(R u1 Z90 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4827,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1981,Z5922,Z1981,Z1981⟩,⟨(R u127 Z2841 127),Z6669,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1260 u17 17),(R (R Z5149 u36 36) u100 100),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u106 Z2185 106),Z6090,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3082,Z6986,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z557 79),Z4268,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5414,Z1470,Z1470⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6314,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3226,Z7138,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4560 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1657 u88 88),(R (R Z5670 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2594,Z6538,Z2594,Z2594⟩,⟨Z3380,Z7592,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3696,Z7762,(R (R Z163 u12 12) u36 36)⟩,⟨Z1072,(R (R Z4864 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2040,Z5988,Z2040,Z2040⟩,⟨Z2912,Z6824,Z2912,Z2912⟩⟩,⟨⟨Z390,Z3885,Z390,Z390⟩,⟨(R u18 Z1299 18),Z5186,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2237,Z6130,Z2237,Z2237⟩,⟨Z3108,Z7011,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z611 76),Z4348,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1504,(R (R Z5469 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2467,Z6406,Z2467,Z2467⟩,⟨(R u127 Z3257 127),Z7166,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4680,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5747,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2668 u36 36),Z6559,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3489,Z7642,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z7673,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R (R Z5784 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6609,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,Z7819,(R u65 Z239 65)⟩,⟨(R u24 Z1135 24),(R Z5074 u90 90),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 Z2112 106),Z6040,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),Z6921,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R Z5339 u90 90),Z1370,Z1370⟩,⟨Z2303,Z6246,Z2303,Z2303⟩,⟨(R u127 Z3151 127),Z7096,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,Z4440,Z671,Z671⟩,⟨Z1534,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1534,Z1534⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6460,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3294 127),Z7423,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7702,(R u1 Z42 1)⟩,⟨(R u84 Z950 84),Z4810,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1963 102),Z5858,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u118 Z2797 118),Z6636,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u102 Z289 102),Z3823,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1191 24),(R Z5111 u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2173 106),Z6071,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u127 Z3049 127),Z6971,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨(R u84 Z1429 84),(R (R Z5379 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6282,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3200,Z7119,Z3200,Z3200⟩⟩,⟨⟨Z705,Z4504,Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5609 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6500,Z2541,Z2541⟩,⟨Z3328,Z7478,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7731,(R u1 Z104 1)⟩,⟨Z1026,Z4836,Z1026,Z1026⟩,⟨Z2001,Z5956,Z2001,Z2001⟩,⟨(R u127 Z2850 127),Z6688,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R (R Z5154 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,Z6099,Z2189,Z2189⟩,⟨Z3087,Z6991,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z599 76),Z4296,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1480,(R Z5420 u90 90),Z1480,Z1480⟩,⟨Z2401,Z6322,Z2401,Z2401⟩,⟨(R u63 Z3240 63),Z7144,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4578 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5711 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6543,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,Z7611,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3704,Z7776,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u24 (R u18 Z1077 18) 24),Z4877,(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,⟨(R u102 Z2058 102),Z5994,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2926 49),Z6835,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3986,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u18 Z1305 18),Z5192,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2242,Z6137,Z2242,Z2242⟩,⟨Z3113,Z7018,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z615 76),(R Z4372 u90 90),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1508,Z5496,Z1508,Z1508⟩,⟨Z2477,Z6414,Z2477,Z2477⟩,⟨(R u127 Z3261 127),Z7320,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4696,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),(R (R Z5762 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2680 84),Z6568,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3496,Z7651,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,Z7681,(R u65 Z28 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z4789 u36 36) u100 100),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R u102 Z1906 102),(R (R Z5788 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u118 Z2781 118),Z6616,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z268,Z3763,Z7826,Z268⟩,⟨Z1168,Z5085,Z1168,Z1168⟩,⟨Z2125,Z6051,Z2125,Z2125⟩,⟨(R Z2991 u42 42),Z6934,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,⟨Z1390,Z5352,Z1390,Z1390⟩,⟨Z2318,Z6254,Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z7101,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z684,Z4458,Z684,Z684⟩,⟨Z1541,(R Z5562 u90 90),Z1541,Z1541⟩,⟨(R u113 Z2528 113),Z6474,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z7429,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7707,(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R Z4814 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5869,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨Z2806,Z6642,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨(R u24 Z1198 24),(R (R Z5117 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u106 Z2177 106),Z6076,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3057 127),Z6976,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4182,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),Z5404,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u106 Z2380 106),Z6298,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u118 Z3212 118),Z7124,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z716,(R (R Z4514 u36 36) u100 100),Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5616 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6516,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,Z7569,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,Z7740,(R u65 Z126 65)⟩,⟨Z1052,Z4853,Z1052,Z1052⟩,⟨Z2024,Z5968,Z2024,Z2024⟩,⟨(R u24 Z2878 24),Z6708,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨Z1287,Z5167,Z1287,Z1287⟩,⟨Z2197,Z6110,Z2197,Z2197⟩,⟨Z3093,Z7001,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z603 76),Z4306,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1495,(R (R Z5444 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6332,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7148,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4628,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5715 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6547,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z7622,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3724,Z7786,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u18 Z1082 18),Z4889,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u102 Z2070 102),Z6002,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2943 113),Z6865,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,⟨Z1311,Z5316,Z1311,Z1311⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6142,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3118,Z7026,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1512,Z1512⟩,⟨Z2501,Z6424,Z2501,Z2501⟩,⟨(R u63 Z3266 63),Z7335,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4712,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),(R (R Z5766 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u84 Z2688 84),Z6580,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3506,Z7655,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,Z7662,(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4726,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R (R Z5777 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2717 49),Z6598,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z7803,(R u65 Z221 65)⟩,⟨(R u118 Z1111 118),Z4898,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2083,Z6018,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6893,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4012 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1355,Z5326,Z1355,Z1355⟩,⟨(R u76 Z2278 76),Z6156,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3123,Z7061,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z647 79),(R Z4410 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,(R Z5536 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2509 49),Z6440,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z7352,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7692,(R u65 Z34 65)⟩,⟨Z934,Z4798,Z934,Z934⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5834,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6628,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R Z273 u38 38),Z3774,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1179 u88 88),Z5099,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2166 106),Z6060,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z3005 106),Z6941,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4140,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1398,Z5370,Z1398,Z1398⟩,⟨Z2347,Z6268,Z2347,Z2347⟩,⟨Z3177,Z7110,Z3177,Z3177⟩⟩,⟨⟨Z691,Z4470,Z691,Z691⟩,⟨(R Z1549 u90 90),(R Z5578 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2533 113),Z6490,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z7440,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3639,Z7715,(R Z87 u82 82)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R Z4822 u90 90),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z1977,Z5890,Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6656,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3858,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1236,Z5143,Z1236,Z1236⟩,⟨(R u106 Z2182 106),Z6084,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3071,Z6983,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),(R Z4260 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,Z5411,Z1465,Z1465⟩,⟨(R u106 Z2387 106),Z6310,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u118 Z3221 118),Z7132,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z722,Z4544,Z722,Z722⟩,⟨(R Z1654 u88 88),Z5662,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2570 113),Z6534,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z7581,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z7754,Z139⟩,⟨Z1064,(R (R Z4860 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2030,Z5982,Z2030,Z2030⟩,⟨(R u118 Z2897 118),Z6747,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u24 Z367 24),Z3882,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u18 Z1296 18),Z5183,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2214,Z6124,Z2214,Z2214⟩,⟨Z3099,Z7008,Z3099,Z3099⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4330 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1501,Z5462,Z1501,Z1501⟩,⟨Z2454,Z6348,Z2454,Z2454⟩,⟨(R u127 Z3254 127),Z7157,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4644,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5739,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z6555,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7638,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,Z7668,(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z4757,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),(R (R Z5781 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6604,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,Z7811,(R u65 Z232 65)⟩,⟨Z1129,Z4902,Z1129,Z1129⟩,⟨(R Z2107 u42 42),Z6030,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2965,Z6897,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z4030,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1366,Z1366⟩,⟨(R u76 Z2287 76),Z6236,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3136 63),Z7076,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4424,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1528,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1528,Z1528⟩,⟨(R u49 Z2515 49),Z6452,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z7378,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,Z7698,(R u1 Z39 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4803 u36 36) u100 100),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5855,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u118 Z2794 118),Z6632,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u102 Z286 102),Z3800,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1185 24),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u106 Z2170 106),Z6066,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3025 63),Z6960,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R Z4152 u36 36) u100 100),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u76 Z1426 76),(R (R Z5376 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2358,Z6276,Z2358,Z2358⟩,⟨Z3189,Z7114,Z3189,Z3189⟩⟩,⟨⟨Z696,Z4496,Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5598 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6496,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7462,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,Z7724,(R u1 Z91 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R Z4828 u36 36) u100 100),(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z1983,Z5930,Z1983,Z1983⟩,⟨(R u127 Z2846 127),Z6672,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R (R Z5151 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u106 Z2186 106),Z6091,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3084,Z6987,Z3084,Z3084⟩⟩,⟨⟨(R u76 Z593 76),Z4270,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1471,Z5415,Z1471,Z1471⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6316,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3233 63),Z7139,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4568 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1659,(R (R Z5671 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2595 49),Z6539,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3403,Z7596,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3697,Z7770,(R (R Z164 u20 20) u36 36)⟩,⟨Z1074,(R (R Z4865 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2050,Z5990,Z2050,Z2050⟩,⟨(R u49 Z2917 49),Z6829,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z392,Z3886,Z392,Z392⟩,⟨(R u18 Z1302 18),Z5188,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2238,Z6131,Z2238,Z2238⟩,⟨Z3110,Z7015,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z612 76),Z4356,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1505,(R (R Z5470 u36 36) u100 100),Z1505,Z1505⟩,⟨Z2469,Z6408,Z2469,Z2469⟩,⟨(R u127 Z3258 127),Z7169,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4684,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,Z5749,Z1783,Z1783⟩,⟨(R (R Z2670 u20 20) u36 36),Z6560,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3491,Z7643,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,Z7677,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4784,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),(R (R Z5785 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),Z6611,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3760,Z7822,Z244⟩,⟨(R u24 Z1136 24),(R (R Z5078 u36 36) u100 100),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u106 Z2113 106),Z6042,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2987,Z6924,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z449 65),Z4038,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z5341,Z1371,Z1371⟩,⟨Z2304,Z6248,Z2304,Z2304⟩,⟨(R u127 Z3152 127),Z7097,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z678,Z4448,Z678,Z678⟩,⟨Z1535,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1535,Z1535⟩,⟨(R u113 Z2525 113),Z6464,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z7425,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3616,Z7704,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u84 Z951 84),Z4811,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5864,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6638,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u102 Z291 102),Z3829,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1192 24),(R Z5112 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2174 106),Z6072,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3050 127),Z6973,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4176,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u76 Z1430 76),(R (R Z5380 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u106 Z2375 106),Z6284,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3201 u54 54),Z7120,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z708,Z4508,Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5613 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),Z6506,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7482,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,Z7733,(R u65 Z115 65)⟩,⟨(R Z1046 u17 17),(R (R Z4839 u36 36) u100 100),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2002,Z5958,Z2002,Z2002⟩,⟨(R u127 Z2852 127),Z6690,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R (R Z5155 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2191,Z6100,Z2191,Z2191⟩,⟨Z3088,Z6992,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z600 76),Z4298,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1481,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6323,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3245 63),Z7145,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4580 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5712 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),Z6544,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,Z7613,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3706,Z7777,(R u76 Z172 76)⟩,⟨(R u24 Z1078 24),Z4880,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2059 102),Z5996,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2929 49),Z6836,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3992,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u18 Z1306 18),(R Z5313 u90 90),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2248,Z6139,Z2248,Z2248⟩,⟨Z3114,Z7021,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z616 76),(R Z4374 u90 90),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1509,Z5503,Z1509,Z1509⟩,⟨Z2478,Z6416,Z2478,Z2478⟩,⟨(R u127 Z3263 127),Z7321,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4704,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),(R (R Z5763 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2682 84),Z6572,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3498,Z7652,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3574,Z7684,(R u65 Z29 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4794,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z1923,Z5823,Z1923,Z1923⟩,⟨(R u118 (R u102 Z2782 102) 118),Z6618,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R Z269 u38 38),Z3764,Z7829,(R Z269 u38 38)⟩,⟨Z1171,Z5087,Z1171,Z1171⟩,⟨Z2135,Z6052,Z2135,Z2135⟩,⟨Z2992,Z6935,Z2992,Z2992⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4126,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1392,(R (R Z5353 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2342,Z6255,Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z7102,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z686,Z4460,Z686,Z686⟩,⟨Z1542,(R Z5563 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2529 113),Z6476,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),Z7434,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7709,(R u65 Z63 65)⟩,⟨(R u84 Z1005 84),(R Z4815 u90 90),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u102 Z1968 102),Z5870,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2814 63),Z6643,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1202 24),Z5127,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2178 106),Z6078,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3061 127),Z6977,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4184,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5405,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u106 Z2381 106),Z6300,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u118 Z3214 118),Z7125,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z718,(R (R Z4516 u36 36) u100 100),Z718,Z718⟩,⟨Z1606,Z5639,Z1606,Z1606⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6520,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3357,Z7571,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,Z7742,(R u65 Z127 65)⟩,⟨Z1053,Z4855,Z1053,Z1053⟩,⟨Z2025,Z5970,Z2025,Z2025⟩,⟨(R Z2880 u54 54),Z6720,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u24 Z356 24),Z3878,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u18 Z1290 18),Z5170,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2198,Z6112,Z2198,Z2198⟩,⟨Z3094,Z7002,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z604 76),Z4308,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1496,(R (R Z5454 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6336,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),Z7151,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4634,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5716 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6548,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,Z7626,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3726,Z7793,Z194⟩,⟨(R u24 (R u18 Z1087 18) 24),Z4890,(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩,⟨(R u102 Z2071 102),Z6004,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2946 113),Z6886,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4002,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z5317 u36 36) u100 100),Z1341,Z1341⟩,⟨(R (R Z2267 u12 12) u36 36),Z6143,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3119,Z7027,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z622 15),(R Z4392 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,(R Z5521 u90 90),Z1513,Z1513⟩,⟨Z2502,Z6428,Z2502,Z2502⟩,⟨(R u63 Z3267 63),Z7336,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4716,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),(R (R Z5767 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2691 84),Z6584,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3517,Z7656,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7663,(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4728,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1885,(R (R Z5778 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u49 Z2719 49),Z6600,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3739,Z7804,(R u65 Z225 65)⟩,⟨(R u118 Z1112 118),Z4899,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2096,Z6020,Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z6894,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4018,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,(R Z5327 u90 90),Z1356,Z1356⟩,⟨(R u106 Z2280 106),Z6160,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3124,Z7063,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R Z4412 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R Z5539 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2510 49),Z6446,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z7372,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7693,(R u1 Z36 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z4799 u90 90),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u102 Z1957 102),Z5835,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u118 Z2790 118),Z6629,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u102 Z277 102),Z3793,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1180 u88 88),Z5101,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2167 106),Z6062,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3013 u90 90),Z6943,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z486 76),Z4142,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1401,Z5371,Z1401,Z1401⟩,⟨Z2348,Z6270,Z2348,Z2348⟩,⟨Z3183,Z7111,Z3183,Z3183⟩⟩,⟨⟨Z692,(R (R Z4476 u36 36) u100 100),Z692,Z692⟩,⟨Z1550,(R Z5581 u90 90),Z1550,Z1550⟩,⟨(R u113 Z2534 113),Z6492,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7441,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z7717,Z88⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R Z4823 u90 90),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z1978,Z5914,Z1978,Z1978⟩,⟨(R u127 Z2837 127),Z6660,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3859,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1247,Z5145,Z1247,Z1247⟩,⟨(R u106 Z2183 106),Z6087,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3073,Z6984,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),Z4262,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1468,Z5412,Z1468,Z1468⟩,⟨(R u102 Z2388 102),Z6311,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3222,Z7136,Z3222,Z3222⟩⟩,⟨⟨Z723,Z4546,Z723,Z723⟩,⟨Z1655,(R (R Z5668 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6535,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3376,Z7584,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z7758,Z141⟩,⟨Z1070,(R (R Z4862 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2038,Z5984,Z2038,Z2038⟩,⟨(R u118 Z2899 118),Z6782,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u24 Z369 24),Z3883,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u18 Z1297 18),Z5184,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2224,Z6126,Z2224,Z2224⟩,⟨Z3101,Z7009,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4332 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1502,Z5463,Z1502,Z1502⟩,⟨Z2465,Z6402,Z2465,Z2465⟩,⟨(R u127 Z3255 127),Z7162,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4648,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5740,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2636 113),Z6556,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,Z7639,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z7669,(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R (R Z4758 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),(R (R Z5782 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6607,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,Z7814,(R u65 Z237 65)⟩,⟨(R u24 Z1130 24),Z4903,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2108 u42 42),Z6031,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2978,Z6900,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1367,(R Z5335 u90 90),Z1367,Z1367⟩,⟨Z2300,Z6242,Z2300,Z2300⟩,⟨(R u63 Z3138 63),Z7077,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4426,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1529,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2516 49),Z6454,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3292 127),Z7379,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7699,(R u1 Z40 1)⟩,⟨(R u84 Z948 84),Z4807,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1961 102),Z5856,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6633,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨Z287,Z3806,Z287,Z287⟩,⟨(R u24 Z1186 24),(R Z5109 u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u106 Z2171 106),Z6068,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3037 63),Z6966,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4160,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1427,(R (R Z5377 u36 36) u100 100),Z1427,Z1427⟩,⟨Z2364,Z6278,Z2364,Z2364⟩,⟨Z3196,Z7117,Z3196,Z3196⟩⟩,⟨⟨Z697,Z4500,Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5602,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6497,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,Z7469,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7726,(R u1 Z92 1)⟩,⟨Z1023,Z4832,Z1023,Z1023⟩,⟨Z1989,Z5942,Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6676,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,(R (R Z5152 u36 36) u100 100),Z1277,Z1277⟩,⟨(R u106 Z2187 106),Z6092,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3085,Z6988,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4274 u36 36) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1478,Z5417,Z1478,Z1478⟩,⟨(R u106 Z2393 106),Z6319,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3237 63),Z7140,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4572 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5694,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),Z6540,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,Z7604,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3701,Z7771,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1075,(R (R Z4866 u36 36) u100 100),Z1075,Z1075⟩,⟨(R (R Z2053 u36 36) u38 38),Z5991,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),Z6830,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3978,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u18 Z1303 18),Z5190,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2240,Z6132,Z2240,Z2240⟩,⟨Z3111,Z7016,Z3111,Z3111⟩⟩,⟨⟨(R u76 Z613 76),Z4360,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1506,(R (R Z5472 u36 36) u100 100),Z1506,Z1506⟩,⟨Z2470,Z6410,Z2470,Z2470⟩,⟨(R u127 Z3259 127),Z7171,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4688,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u36 36),Z5750,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6566,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3493,Z7646,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,Z7678,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4785 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1900 102),(R (R Z5786 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),Z6612,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3761,Z7823,Z247⟩,⟨Z1142,Z5083,Z1142,Z1142⟩,⟨(R u106 Z2115 106),Z6043,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2989 u42 42),Z6925,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4040,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z5342 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2312,Z6250,Z2312,Z2312⟩,⟨(R u127 Z3153 127),Z7098,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z679,Z4452,Z679,Z679⟩,⟨Z1536,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2526 113),Z6468,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),Z7427,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7705,(R u1 Z44 1)⟩,⟨(R u84 Z952 84),Z4812,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1965 102),Z5865,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6639,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u102 Z293 102),Z3830,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1196 24),(R Z5114 u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u106 Z2175 106),Z6074,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3051 127),Z6974,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4178,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5381 u36 36) u100 100),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u102 Z2376 102),Z6290,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3203 u54 54),Z7121,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z711,Z4510,Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5614 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z6507,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z7567,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,Z7735,(R u65 Z117 65)⟩,⟨(R Z1048 u17 17),Z4843,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2003,Z5960,Z2003,Z2003⟩,⟨Z2855,Z6692,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R (R Z5156 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2192,Z6106,Z2192,Z2192⟩,⟨Z3091,Z6995,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z601 76),Z4300,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1492,(R Z5428 u90 90),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6324,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z7146,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4584 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5713 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6545,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,Z7614,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3719,Z7778,(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 Z1079 24),Z4881,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2060 102),Z5998,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2932 49),Z6843,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z404 u88 88),(R Z3994 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1307,Z5314,Z1307,Z1307⟩,⟨(R (R Z2263 u36 36) u42 42),Z6140,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3115,Z7022,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z617 76),(R Z4376 u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1510,Z5506,Z1510,Z1510⟩,⟨Z2479,Z6422,Z2479,Z2479⟩,⟨Z3264,Z7331,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z762 15),Z4708,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1791,(R (R Z5764 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2684,Z6574,Z2684,Z2684⟩,⟨Z3500,Z7653,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,Z7688,(R u65 Z30 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4795,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u102 Z1951 102),Z5824,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u118 Z2783 118),Z6619,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R Z270 u38 38),Z3765,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1174,Z5090,Z1174,Z1174⟩,⟨(R u106 Z2163 106),Z6056,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u106 Z2994 106),Z6937,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4128,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1393,Z5362,Z1393,Z1393⟩,⟨Z2343,Z6256,Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z7106,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4464,Z688,Z688⟩,⟨Z1546,(R Z5572 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2530 113),Z6480,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),Z7435,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7712,(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5871,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u63 Z2815 63),Z6644,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3848,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R Z5128 u36 36) u100 100),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R u106 Z2179 106),Z6079,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3062 127),Z6978,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4186,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,Z5408,Z1447,Z1447⟩,⟨(R u102 Z2383 102),Z6302,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u118 Z3218 118),Z7127,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z719,Z4534,Z719,Z719⟩,⟨(R u24 Z1617 24),Z5645,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6522,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3359,Z7572,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,Z7743,(R u65 Z128 65)⟩,⟨Z1057,Z4856,Z1057,Z1057⟩,⟨Z2027,Z5972,Z2027,Z2027⟩,⟨(R u118 Z2886 118),Z6726,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z364,Z3879,Z364,Z364⟩,⟨Z1291,Z5178,Z1291,Z1291⟩,⟨Z2204,Z6118,Z2204,Z2204⟩,⟨Z3095,Z7003,Z3095,Z3095⟩⟩,⟨⟨(R u76 Z605 76),Z4310,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1497,Z5458,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6338,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z7152,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4636,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z5726,Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6550,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,Z7629,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3729,Z7797,(R u1 Z200 1)⟩,⟨(R u24 (R u18 Z1088 18) 24),Z4891,(R u24 (R u18 Z1088 18) 24),(R u24 (R u18 Z1088 18) 24)⟩,⟨(R u102 Z2072 102),Z6008,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2947 113),Z6889,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4006,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,Z5323,Z1343,Z1343⟩,⟨(R u106 Z2271 106),Z6144,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3120,Z7030,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z634 15),(R Z4400 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1514,Z1514⟩,⟨Z2503,Z6432,Z2503,Z2503⟩,⟨(R u63 Z3268 63),Z7338,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4720,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1814 u100 100),(R (R Z5774 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2694 u100 100),Z6588,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3519,Z7659,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30173 ok30173)
