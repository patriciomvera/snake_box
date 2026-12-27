import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s28439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 8707809049979369701414) (lf 57349)) (node (lf 1564833) (lf 810727101253877776) (lf 1564833) (lf 1564833)) (node (lf 13490512009) (lf 123157785346106) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 909834889686761540) (lf 16040943819) (lf 16040943819))) (node (node (lf 40134926082057) (lf 3342691) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959808043) (lf 7084369463003828371480) (lf 3959808043) (lf 3959808043)) (node (lf 1728709) (lf 12818571300) (lf 1728709) (lf 1728709)) (node (lf 16577880275) (lf 630578717038575624) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 1135014318682636312) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7852171285) (lf 117658213859356) (lf 7852171285) (lf 7852171285)) (node (lf 1810525) (lf 1004413776973873164) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 9002677717688710758412) (lf 16846119099) (lf 16846119099))) (node (node (lf 7896026202252887867526) (lf 1008913531129298998) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565599989916) (lf 1117015860944044072) (lf 105565599989916) (lf 105565599989916)) (node (lf 7315726437) (lf 115461539381284) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 8560090972305744085012) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597575) (lf 3293509) (lf 7305793456577180106802) (lf 1597575)) (node (lf 4362346521) (lf 9150404794865009737744) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519691862294538) (lf 9298086860234290741312) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554573168868) (lf 1098986069003329604) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5033271307) (lf 3178869) (lf 5033271307) (lf 5033271307)) (node (lf 164933992218636) (lf 109961363914776) (lf 164933992218636) (lf 164933992218636)) (node (lf 1098999269451923604) (lf 860278797419986952) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549875) (lf 9002677715489687502856) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570224147) (lf 1080971123422527516) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974220062870) (lf 810743593928343592) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980386013) (lf 105013292859412) (lf 16980386013) (lf 16980386013)) (node (lf 16980599005) (lf 8707610877302113878028) (lf 16980599005) (lf 16980599005))) (node (node (lf 3959660571) (lf 13423108168) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320480) (lf 9150512897748741242926) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1099008067021611204) (lf 860280998456541222) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326217) (lf 8707908119275567382548) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 9003074065242245660740) (lf 4630814725)) (node (lf 417827) (lf 6715317487938654404632) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 9298167929425630068808) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 990902975072010314) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 16174817455) (lf 9150593950447406153752) (lf 16174817455) (lf 16174817455)) (node (lf 1761433) (lf 990866691188293640) (lf 1761433) (lf 1761433)) (node (lf 16712130743) (lf 7305676339897124077576) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 117660831105064) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8120606761) (lf 1008906378532012072) (lf 8120606761) (lf 8120606761)) (node (lf 1585337444088922204) (lf 1004411578487455764) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105591) (lf 8707754992490189996044) (lf 2105591) (lf 2105591))) (node (node (lf 51129505521677) (lf 16644595832) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940559313576148996) (lf 109963242962996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 1062954526560845862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 882803388063301668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531652258) (lf 1080947480969150488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131956429406408) (lf 138553498501216) (lf 131956429406408) (lf 131956429406408)) (node (lf 17248952553) (lf 1098993765584724050) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301723143) (lf 1008913528579162128) (lf 5301723143) (lf 5301723143)) (node (lf 102816619602099) (lf 7084360458003596869660) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 122604942032908) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 8560235080896750436360) (lf 16712114409) (lf 16712114409))) (node (node (lf 12147990677) (lf 878301994975412276) (lf 12147990677) (lf 12147990677)) (node (lf 16845856939) (lf 927851479636181032) (lf 16845856939) (lf 16845856939)) (node (lf 106994141370981130044981282) (lf 105014500835364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 882786895388770324) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 1117024662070427760) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 7084387493895012302902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 1062972119015325738) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211559) (lf 1062960569982205988) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 9003074048749571244070) (lf 155655)) (node (lf 1564827) (lf 900799095143464976) (lf 1564827) (lf 1564827)) (node (lf 13490495625) (lf 9298167921729048674362) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 945863680263340100) (lf 15772246187) (lf 15772246187))) (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 837765199679471754) (lf 8264961083723387158552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443482323) (lf 122609640030271) (lf 16443482323) (lf 16443482323)) (node (lf 16309182643) (lf 7305541231908302716936) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 878300893853155356) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573461) (lf 136349911810076) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057693) (lf 990868890009985036) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084829) (lf 882782497342259212) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 2214797333) (lf 1116999922186387510) (lf 2214797333) (lf 2214797333)) (node (lf 138550948823196) (lf 6715425586424339398702) (lf 138550948823196) (lf 138550948823196)) (node (lf 7852630117) (lf 120952655151140) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 8560172037099036901396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3227975) (lf 8560181060790966075442) (lf 1597587)) (node (lf 6510092321) (lf 9150449830861283524624) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173398212802) (lf 9298276011418640646208) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584210991) (lf 1004418178912763974) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033385995) (lf 3252619) (lf 5033385995) (lf 5033385995)) (node (lf 11142328850567594852366) (lf 9298059816646293913624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672326) (lf 1004396184519131144) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114405) (lf 882780298319003656) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 98966985670696) (lf 10134659219) (lf 10134659219)) (node (lf 3691421721) (lf 819754091852234792) (lf 3691421721) (lf 3691421721)) (node (lf 1135030266232520860) (lf 747678908379611156) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549853) (lf 8560054939110678544396) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361547) (lf 1080973874818842696) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 7379517383576880857140) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 882810541465698342) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 990883183660941348) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 8560280150977884684358) (lf 10000375941)) (node (lf 3557105701) (lf 8043483061248158040088) (lf 3557105701) (lf 3557105701)) (node (lf 16040714383) (lf 123159127523406) (lf 16040714383) (lf 16040714383)) (node (lf 1657395039200723052) (lf 1062960569982378058) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720901) (lf 89619861667856) (lf 86321394720901) (lf 86321394720901)) (node (lf 16107700398) (lf 810733698323644444) (lf 16107700398) (lf 16107700398)) (node (lf 16711868617) (lf 1044957718224109576) (lf 16711868617) (lf 16711868617)) (node (lf 16577781943) (lf 7305712368694143107080) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331460) (lf 136352529055784) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8120705049) (lf 900822184887795752) (lf 8120705049) (lf 8120705049)) (node (lf 1585337444088922144) (lf 945837291984273428) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056439) (lf 8117513225325939146764) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875818004) (lf 1117005970372755534) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 47834058006599) (lf 9298059832039456702516) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 1098969576328912934) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 1098976173398310948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 13355835527) (lf 13355835527)) (node (lf 2751782949) (lf 7600842268271616311320) (lf 2751782949) (lf 2751782949)) (node (lf 1080987069697294480) (lf 8265105228598277226574) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1990771) (lf 1062970465587028060) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 878287699444989976) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 8855247889082935050268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398212635) (lf 765688908842614796) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 8707854069482969071624) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 927848737702264884) (lf 5838675991) (lf 5838675991)) (node (lf 138001260044443) (lf 1135017065582231592) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 122606955348004) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 990873288056274964) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 6641512492847125954576) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 8043645207327418089526) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449416) (lf 1004410480989077554) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162411) (lf 1062964968028782628) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 8707746001783609655338) (lf 1106053)) (node (lf 1826967) (lf 6715425569931664982032) (lf 1826967) (lf 1826967)) (node (lf 15638012041) (lf 113262583201856) (lf 15638012041) (lf 15638012041)) (node (lf 13429788193594314408036) (lf 1004423676336767044) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 7379562404179991855128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810629) (lf 630578720997998600) (lf 1810629) (lf 1810629)) (node (lf 13724936103172250681444) (lf 8707493781512778776584) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731940489) (lf 878304192388087836) (lf 9731940489) (lf 9731940489)) (node (lf 3691405351) (lf 8043744272225569259548) (lf 3691405351) (lf 3691405351)) (node (lf 1567320846287716380) (lf 1044912086343999500) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329366109) (lf 990868890009763852) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893333) (lf 13087752250) (lf 10268893333) (lf 10268893333)) (node (lf 516155) (lf 9150449847353957941294) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 127558314950692) (lf 7852564517) (lf 7852564517)) (node (lf 3260675) (lf 9002902902068126203924) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 9003056040948131495986) (lf 1409359877)) (node (lf 15100813469) (lf 9150485859658302554128) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 131954818023496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 1044957722384859206) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 16040452267) (lf 123155503644696) (lf 16040452267) (lf 16040452267)) (node (lf 16577650887) (lf 891817738707189768) (lf 16577650887) (lf 16577650887)) (node (lf 16980549813) (lf 1044909887320260616) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 107214866432040) (lf 12013723795) (lf 12013723795)) (node (lf 8120705079) (lf 927840484519739432) (lf 8120705079) (lf 8120705079)) (node (lf 778327) (lf 1004396185324437524) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 8560090967907697573900) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 14362894422) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 102266661453876) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1004413778718703654) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 882798990016725028) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3227987) (lf 8707908148962381332554) (lf 1105927)) (node (lf 30239321546759) (lf 783709901133512728) (lf 30239321546759) (lf 30239321546759)) (node (lf 13893181585) (lf 123159664394326) (lf 13893181585) (lf 13893181585)) (node (lf 16175194349) (lf 1099000918181838922) (lf 16175194349) (lf 16175194349))) (node (node (lf 85771571798154) (lf 819744752043212816) (lf 85771571798154) (lf 85771571798154)) (node (lf 16107700368) (lf 10469310492) (lf 16107700368) (lf 16107700368)) (node (lf 1843353) (lf 1098983321566609416) (lf 1843353) (lf 1843353)) (node (lf 66528440393833) (lf 8117450172732132589576) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312403) (lf 900827139535339566) (lf 10537312403) (lf 10537312403)) (node (lf 11584834533905444192282) (lf 900825483422728232) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 843877) (lf 1044916484390510612) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 8560280119092047478796) (lf 2023663) (lf 2023663))) (node (node (lf 10537361549) (lf 1117010368419266646) (lf 10537361549) (lf 10537361549)) (node (lf 98531217785703672605851654) (lf 131953475846196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820872) (lf 882798991828877354) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 1098986069003108388) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046766631) (lf 6715425574329711493144) (lf 7046766631) (lf 7046766631)) (node (lf 12470512453668972421186) (lf 8265123247394833252438) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896979) (lf 1062977062656868447) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222791) (lf 10939990040) (lf 11745222791) (lf 11745222791)) (node (lf 3557187621) (lf 105563585773596) (lf 3557187621) (lf 3557187621)) (node (lf 138003407855819) (lf 882810539720867852) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 666609713080860684) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893319) (lf 1008905279020490804) (lf 10268893319) (lf 10268893319)) (node (lf 16980123835) (lf 15033172008) (lf 16980123835) (lf 16980123835)) (node (lf 1892547) (lf 107758515421220) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 8707610881700160389140) (lf 17249050873) (lf 17249050873))) (node (node (lf 778267) (lf 83572547584016) (lf 778267) (lf 778267)) (node (lf 13490512069) (lf 123157516910646) (lf 13490512069) (lf 13490512069)) (node (lf 7449960523) (lf 1004423675128807474) (lf 7449960523) (lf 7449960523)) (node (lf 3506477) (lf 1098999263142838308) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 8707854088174666743850) (lf 1597573)) (node (lf 2214830097) (lf 8043591143241168617488) (lf 2214830097) (lf 2214830097)) (node (lf 50033081278475) (lf 131954281152576) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135039063399416036) (lf 1062957277017636932) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 900803498022609030) (lf 3457393) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7315169293) (lf 8265006119719660945432) (lf 7315169293) (lf 7315169293)) (node (lf 1613973) (lf 1004384089891045384) (lf 1613973) (lf 1613973)) (node (lf 13724936103172250566708) (lf 7231790284410349322248) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1319057) (lf 963877533110681628) (lf 1319057) (lf 1319057)) (node (lf 135801968320663) (lf 9150593952646429409308) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 1062972117002059788) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824900700) (lf 6272640659568023879692) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10268876937) (lf 13087801408) (lf 10268876937) (lf 10268876937)) (node (lf 1564859) (lf 123156980039726) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 129757338239012) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 9002956945263654748180) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 8707755023276515573828) (lf 2483134469)) (node (lf 15101075617) (lf 9150593946049359642640) (lf 15101075617) (lf 15101075617)) (node (lf 61028197523471) (lf 8043744296414825070664) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943791) (lf 1098987168514957382) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 3473789) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 9150512885654113337368) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 1004413776705437704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 8117315064743311228936) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 109964249595944) (lf 14161436819) (lf 14161436819)) (node (lf 4362510377) (lf 1135006070465789992) (lf 4362510377) (lf 4362510377)) (node (lf 1827031) (lf 882786897200971796) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 8560172032700990390284) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 15033720928) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 105565196386356) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 990883183862710310) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 990885382684229668) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 9003074072938827055186) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 900803493189976088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16175079625) (lf 136354072559706) (lf 16175079625) (lf 16175079625)) (node (lf 16175177961) (lf 1044957723190165586) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301739535) (lf 10939924496) (lf 5301739535) (lf 5301739535)) (node (lf 63225878437907) (lf 1116978477548240924) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101141145) (lf 666609717040283660) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259515496) (lf 7748524298456525225992) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 99516071190661) (lf 1008913530592428078) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824107) (lf 1008911876090232872) (lf 12550824107) (lf 12550824107)) (node (lf 942183) (lf 1062930883168428052) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 9003056020057410568204) (lf 1958079) (lf 1958079))) (node (node (lf 10805813389) (lf 1117012567442522202) (lf 10805813389) (lf 10805813389)) (node (lf 8486466157489772093634) (lf 8043744285419708792884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803303) (lf 1004418177033715754) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 1098987168514752548) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852209159) (lf 3514795) (lf 40133852209159) (lf 40133852209159)) (node (lf 57727112224777) (lf 8264952076524132401176) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698602707) (lf 8855446081551400173658) (lf 14698602707) (lf 14698602707)) (node (lf 7718199347) (lf 1099008064269221996) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 963877532842246168) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 8043681221830785957916) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191345281055680184474) (lf 891789698409218060) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 7748299120674179547148) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 837769597188259894) (lf 14429642899) (lf 14429642899)) (node (lf 12953493661) (lf 1080977167783411752) (lf 12953493661) (lf 12953493661)) (node (lf 1925283) (lf 122608834625572) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 8707628896098669903892) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 6641530507245635469328) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646791) (lf 105565599039546) (lf 1646791) (lf 1646791)) (node (lf 16040960235) (lf 1099000916571226162) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 8560054953404329705510) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 8560280133385698639910) (lf 90117)) (node (lf 1826977) (lf 819734300642836496) (lf 1826977) (lf 1826977)) (node (lf 128106595147913) (lf 131953878499386) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787))) (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3959775243) (lf 7379517368183718068248) (lf 3959775243) (lf 3959775243)) (node (lf 2007251) (lf 122606687084582) (lf 2007251) (lf 2007251)) (node (lf 16577880243) (lf 6124949611188743929864) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784716) (lf 107212853018652) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 119857237147676) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057755) (lf 945860934504169484) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 747674506507878412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1253401) (lf 1080963977066709046) (lf 1253401) (lf 1253401)) (node (lf 138551351525556) (lf 1117024657037197352) (lf 138551351525556) (lf 138551351525556)) (node (lf 7852597349) (lf 115455096930340) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 8707664924895688933396) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3342661) (lf 8560172053591711318066) (lf 1204363)) (node (lf 6509830169) (lf 7379535378184181071888) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 9150593972437638709312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1099000917779185732) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 3195253) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 8265042148516679974936) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 747672311309844488) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 747672307484622856) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422773267) (lf 1116999920441557020) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 900815587817930792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 81370236092436) (lf 15101304989) (lf 15101304989)) (node (lf 17249050869) (lf 9002758782482003574796) (lf 17249050869) (lf 17249050869))) (node (node (lf 6107144219) (lf 13423370312) (lf 6107144219) (lf 6107144219)) (node (lf 1581217) (lf 9150593962542034059310) (lf 1581217) (lf 1581217)) (node (lf 1892455) (lf 1004396186532397094) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 9003056024455457079316) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 8560199086184591867974) (lf 9463472261)) (node (lf 1368227) (lf 7084252369413516525592) (lf 1368227) (lf 1368227)) (node (lf 13893197967) (lf 9298276015816687157320) (lf 13893197967) (lf 13893197967)) (node (lf 62129856946281) (lf 1004423676739420234) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946296333) (lf 3441023) (lf 1946296333) (lf 1946296333)) (node (lf 16174669969) (lf 9298167903037351002136) (lf 16174669969) (lf 16174669969)) (node (lf 15101255881) (lf 1004423672310235144) (lf 15101255881) (lf 15101255881)) (node (lf 16577880279) (lf 8560054936911655288840) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931263069331474) (lf 119859854393384) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8120606745) (lf 1080963973643681832) (lf 8120606745) (lf 8120606745)) (node (lf 1585320401457348640) (lf 909808494965243924) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105583) (lf 8117477196528920117260) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 16913031292) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 8043681235024925491252) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 1062940778773078054) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 891810587452260388) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (node (lf 1035923583015338118) (lf 1116976278524985368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123159128375440) (lf 136355548954736) (lf 123159128375440) (lf 123159128375440)) (node (lf 17248952553) (lf 1099000918718709842) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301985295) (lf 1080971122617221136) (lf 5301985295) (lf 5301985295)) (node (lf 133602945179827) (lf 98966515908636) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398278219) (lf 860278797688422412) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018089) (lf 8707809033486695284744) (lf 17249018089) (lf 17249018089))) (node (node (lf 6641530511650192507012) (lf 837768497676632116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16845856923) (lf 1008916274136809512) (lf 16845856923) (lf 16845856923)) (node (lf 1892581) (lf 91265840758820) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 891794094777729044) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832345229) (lf 1135043458626453624) (lf 14832345229) (lf 14832345229)) (node (lf 1646665) (lf 102266795671606) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 1098983323848310826) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309863) (lf 1098989367538040868) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 9002812842170206535722) (lf 155659)) (node (lf 1826971) (lf 9664004112) (lf 1826971) (lf 1826971)) (node (lf 13490495625) (lf 109964048269376) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 1004418178778546244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760605869320014209030) (lf 3178861) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1053944579064422562) (lf 9150404799263056248856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832787605) (lf 122610311200831) (lf 14832787605) (lf 14832787605)) (node (lf 2007157) (lf 7453115184498247565320) (lf 2007157) (lf 2007157))) (node (node (lf 1187983) (lf 819744752848519196) (lf 1187983) (lf 1187983)) (node (lf 16443154581) (lf 138548935098396) (lf 16443154581) (lf 16443154581)) (node (lf 1567320846489067610) (lf 990868890211549196) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889558125) (lf 891789696731217932) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677893641) (lf 1135007172595253302) (lf 1677893641) (lf 1677893641)) (node (lf 138551351476380) (lf 98967723868206) (lf 138551351476380) (lf 138551351476380)) (node (lf 7315693637) (lf 122610311200804) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 9002893894868871446548) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 9002902918560800620594) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 109960827043856) (lf 10805813401) (lf 10805813401)) (node (lf 981897982089117834) (lf 113263120072776) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960527) (lf 990900776048754758) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033517067) (lf 3424633) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 113259898847256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 882810539452432392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641205941) (lf 891787497707962376) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403094675) (lf 107214463729704) (lf 10403094675) (lf 10403094675)) (node (lf 8120623157) (lf 864790088797028392) (lf 8120623157) (lf 8120623157)) (node (lf 1826911) (lf 1004393986301149204) (lf 1826911) (lf 1826911)) (node (lf 16980484317) (lf 9002776796880513089548) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698127515) (lf 1117002671837872200) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 100067638165556) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 882796792805621798) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 1044926379994693668) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 8707908146763358076998) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 8264843990133075312664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092016033906830) (lf 131955220676686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723048) (lf 1062972121162809418) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 702640716170477700) (lf 107212047712272) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16107552912) (lf 819740897712603164) (lf 16107552912) (lf 16107552912)) (node (lf 16711868569) (lf 1062954524547579912) (lf 16711868569) (lf 16711868569)) (node (lf 16577650871) (lf 7748434226463977652232) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 138551552344104) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120508441) (lf 12482723880) (lf 8120508441) (lf 8120508441)) (node (lf 1843421) (lf 1004418175557320724) (lf 1843421) (lf 1843421)) (node (lf 2056431) (lf 8560235083095773691916) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875817996) (lf 1135020368882270286) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834057990151) (lf 113261777895476) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 1099000915765919782) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 891820483057057828) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3342685) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 7895990173451506008088) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429357200) (lf 8265123242996786741326) (lf 131956429357200) (lf 131956429357200)) (node (lf 8255348851) (lf 1062972122370768988) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892722831) (lf 89620398538776) (lf 13892722831) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 7084369465202851627036) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 50033349713947) (lf 1004396184787566604) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 8707908112678497615880) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838659603) (lf 963877534721294388) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 13825065000) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 105015306240036) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 1044916484390027284) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 6715299469142098378768) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 8265006136212335362102) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1004411580500721714) (lf 1925227) (lf 1925227)) (node (lf 3375405) (lf 1098993765584617508) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 8560181056392919564330) (lf 1138821)) (node (lf 1564815) (lf 7084360451406527102992) (lf 1564815) (lf 1564815)) (node (lf 15638012041) (lf 117660629778496) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 1044942878508122180) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7379382255801213173892) (lf 3375473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2885984269) (lf 105563317338136) (lf 2885984269) (lf 2885984269)) (node (lf 2007261) (lf 1004379691844468744) (lf 2007261) (lf 2007261)) (node (lf 13724936103172250681396) (lf 9002641686692668473352) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10805715085) (lf 900827138327379996) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 9150548916650155622428) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067548) (lf 1044957718492545036) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 14020102025499227619436) (lf 1044912086343516172) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268893321) (lf 981891933633462330) (lf 10268893321) (lf 10268893321)) (node (lf 516151) (lf 109962840309806) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 129749620351012) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 8707773011286746021908) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 9003074055346641010738) (lf 2483101701)) (node (lf 10805780625) (lf 123154966773776) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 136352864600136) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1062958376529264710) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 11745419407) (lf 131951596797976) (lf 11745419407) (lf 11745419407)) (node (lf 14430036119) (lf 1004411577682149384) (lf 14430036119) (lf 14430036119)) (node (lf 9298276040563618513076) (lf 1062924286098178056) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161207443) (lf 105564055535656) (lf 14161207443) (lf 14161207443)) (node (lf 3691323417) (lf 963869282075574312) (lf 3691323417) (lf 3691323417)) (node (lf 778319) (lf 860285395295158292) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 8707664920497642422284) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 14630469667) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 8264979113515059462196) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 945860936248999974) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 891806189405683748) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 9003074068540780544074) (lf 1006706695)) (node (lf 56628540153895) (lf 810731499300388888) (lf 56628540153895) (lf 56628540153895)) (node (lf 16175079631) (lf 138552827412566) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 990907373118521426) (lf 16175194345) (lf 16175194345))) (node (node (lf 85771370446980) (lf 837759150552727568) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466419) (lf 963856087935942684) (lf 1466419) (lf 1466419)) (node (lf 2040009) (lf 1098953083654496264) (lf 2040009) (lf 2040009)) (node (lf 70926621122665) (lf 8560172030501967134728) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86321931657349) (lf 11678277678) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751532957909034) (lf 12885426216) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 876645) (lf 1044957719029415956) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 8707854071681992327180) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 1135024766928781398) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 136351522422836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820840) (lf 1004410480452206634) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522847) (lf 990900775847247908) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 7084360455804573614104) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470404365078690807826) (lf 9150566962934502342742) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896947) (lf 1062977070374420584) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 13087473688) (lf 13892706439) (lf 13892706439)) (node (lf 3557187605) (lf 8265006121918684200988) (lf 3557187605) (lf 3557187605)) (node (lf 120410684874907) (lf 882782499154460684) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 6272559594774731063308) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 1008913530995081268) (lf 12282175639) (lf 12282175639)) (node (lf 12550840477) (lf 16107044904) (lf 12550840477) (lf 12550840477)) (node (lf 1892515) (lf 122608700391460) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 9002758786880050085908) (lf 17249050865) (lf 17249050865))) (node (node (lf 188431) (lf 8264825971336519286800) (lf 188431) (lf 188431)) (node (lf 13490512069) (lf 136351656640566) (lf 13490512069) (lf 13490512069)) (node (lf 7449960491) (lf 1044957721042681906) (lf 7449960491) (lf 7449960491)) (node (lf 3359023) (lf 1062977062656868388) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 9003001993354556440618) (lf 1138823)) (node (lf 4362346525) (lf 8264952072126085890064) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694914) (lf 136352327729216) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 131957302051044) (lf 1062957271447494724) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 900803498022609028) (lf 3482023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 164929563033612) (lf 8855301930079440338968) (lf 164929563033612) (lf 164929563033612)) (node (lf 2007189) (lf 105012487553032) (lf 2007189) (lf 2007189)) (node (lf 139104933028083) (lf 7305577260705321746440) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 981870486713819164) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 9298167905236374257692) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353243) (lf 1098983321835044876) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 7231871351402665394188) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805780617) (lf 927847087293972544) (lf 10805780617) (lf 10805780617)) (node (lf 1564855) (lf 131953073193006) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 134153237332004) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 8560280123490093989908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 8560280149878373056580) (lf 4630618117)) (node (lf 303139) (lf 9150666003643397701648) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 8265105225299742343240) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 1099000917913403462) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 8265123213309972791320) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843415) (lf 945860934235734024) (lf 1843415) (lf 1843415)) (node (lf 16712130803) (lf 8560036922513145774088) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 1335336) (lf 1220629) (lf 1220629)) (node (lf 4362510361) (lf 864791188308672552) (lf 4362510361) (lf 4362510361)) (node (lf 1827023) (lf 1004410478975811604) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 8707745985290935238668) (lf 909407) (lf 909407))) (node (node (lf 51129237069845) (lf 15033172035) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459221259681833026) (lf 8265006135112823734324) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16577781959) (lf 1004423674323501094) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 1044928579017981988) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 8707908158857985982556) (lf 4764917767)) (node (lf 100617059360903) (lf 10200875032) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101141137) (lf 138553095848026) (lf 15101141137) (lf 15101141137)) (node (lf 16175177961) (lf 1062964968028889170) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154239499) (lf 13087408144) (lf 3154239499) (lf 3154239499)) (node (lf 92484965266054652776169490) (lf 95667980976156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16711950489) (lf 1004384090159480844) (lf 16711950489) (lf 16711950489)) (node (lf 16712130805) (lf 8117459179931387346952) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268876933) (lf 1116999921649516590) (lf 10268876933) (lf 10268876933)) (node (lf 12550824091) (lf 1080969471201902632) (lf 12550824091) (lf 12550824091)) (node (lf 942187) (lf 1062972117538930708) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 9003074034455920082956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 1135026965952036954) (lf 121506840682637) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 8265105214304626065460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 1004423674591936554) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 945866977925742628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046766601) (lf 9150395792063801491480) (lf 7046766601) (lf 7046766601)) (node (lf 16309248211) (lf 9150666047623862812768) (lf 16309248211) (lf 16309248211)) (node (lf 16846332147) (lf 1099008059235991647) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 981891931351760920) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 8855337961075482624028) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 1004411577950584844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 8117234002149041668108) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 13087719478) (lf 12282159239) (lf 12282159239)) (node (lf 16980123829) (lf 1135020364117164072) (lf 16980123829) (lf 16980123829)) (node (lf 1990851) (lf 111063492804644) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 9002776801278559600660) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319067) (lf 7084252365015470014480) (lf 1319067) (lf 1319067)) (node (lf 15638012103) (lf 9150449853951027707962) (lf 15638012103) (lf 15638012103)) (node (lf 16846266603) (lf 891820491177246788) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 8707628905994274553894) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 8707854085975643488294) (lf 155653)) (node (lf 1269911) (lf 837748699420753936) (lf 1269911) (lf 1269911)) (node (lf 1646789) (lf 136351925076026) (lf 1646789) (lf 1646789)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187))) (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 100065759117336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728661) (lf 122608700391487) (lf 1728661) (lf 1728661)) (node (lf 16846315731) (lf 6272523563778688778248) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 878297595318222876) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12148170901) (lf 123155772080156) (lf 12148170901) (lf 12148170901)) (node (lf 53332555816989) (lf 945832893937762316) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 765688905285795852) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 1080971125167358006) (lf 13745439023113) (lf 13745439023113)) (node (lf 1135012671697354908) (lf 1135039055815114792) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7047258181) (lf 122609640030244) (lf 7047258181) (lf 7047258181)) (node (lf 9482761497348356702400) (lf 9002812830075578630164) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1335435) (lf 3162439) (lf 8707746006181656166450) (lf 1335435)) (node (lf 4362346513) (lf 105562780467216) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 9150666030031676768320) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 1004413780866187334) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033287691) (lf 3277173) (lf 5033287691) (lf 5033287691)) (node (lf 11142112669538808283150) (lf 8855337958876459368472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426781003847) (lf 1004393985495842824) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980582645) (lf 765686706262540296) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570256915) (lf 1135014318951071772) (lf 5570256915) (lf 5570256915)) (node (lf 4362526773) (lf 11677319208) (lf 4362526773) (lf 4362526773)) (node (lf 139103322218653) (lf 122605478903828) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050861) (lf 7231889365801174908940) (lf 17249050861) (lf 17249050861))) (node (node (lf 6107389979) (lf 963880284506996808) (lf 6107389979) (lf 6107389979)) (node (lf 2105537) (lf 6863008549512073887796) (lf 2105537) (lf 2105537)) (node (lf 7449944167) (lf 860285396503117862) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 9003074038853966594068) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 8560235114981610897478) (lf 10000343173)) (node (lf 1400995) (lf 7379400274593406222360) (lf 1400995) (lf 1400995)) (node (lf 16040714439) (lf 117661569302606) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 1044946171204460618) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16174817425) (lf 9150666008041444212760) (lf 16174817425) (lf 16174817425)) (node (lf 16711950551) (lf 1044940126038065160) (lf 16711950551) (lf 16711950551)) (node (lf 16577880247) (lf 8707628889501600137224) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836929063844724740) (lf 123158389325864) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362412057) (lf 1116992771199516712) (lf 4362412057) (lf 4362412057)) (node (lf 12987084341976450695200) (lf 1004413777510744084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 8560199054298754662412) (lf 2105567) (lf 2105567))) (node (node (lf 10477894764999764770828) (lf 1008919579315667022) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026930679425286276) (lf 8265042163909842763828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755017) (lf 1062972118746890278) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490077) (lf 1044932977064558628) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3244381) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981061849222) (lf 1134990677302902808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131955221397648) (lf 138554572243056) (lf 131955221397648) (lf 131955221397648)) (node (lf 1974505) (lf 1044956066809110620) (lf 1974505) (lf 1974505))) (node (node (lf 9731956875) (lf 1116999919636250640) (lf 9731956875) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 7896017197248293535772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398278171) (lf 1004393985764278284) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315284712) (lf 9002956938666584981512) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237015) (lf 878304193998700596) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 1080973869248479272) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 122606686879780) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 909808493555646484) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 5756068777307456864272) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259987013) (lf 7379562420672666271798) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 1098971775352168490) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326247) (lf 990907372917112868) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 7305793452179133595690) (lf 286739)) (node (lf 1237135) (lf 1008885487810969616) (lf 1237135) (lf 1237135)) (node (lf 1908937) (lf 9150485886046581620800) (lf 1908937) (lf 1908937)) (node (lf 1941613) (lf 990899682979577924) (lf 1941613) (lf 1941613))) (node (node (lf 79791760605869320014209028) (lf 3244397) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1053937981793255562) (lf 9297978751853001097240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443400389) (lf 127558314950719) (lf 16443400389) (lf 16443400389)) (node (lf 68727597867123) (lf 8117197971152999383048) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88520417976457) (lf 878301993364799516) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152566751380) (lf 7896134290838605381660) (lf 134152566751380) (lf 134152566751380)) (node (lf 1567305453124927516) (lf 1004423672578670604) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558109) (lf 909804095509135372) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10330320810210796666888) (lf 1135014320695902262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564735) (lf 102266258800686) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 127556167467044) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 8560181044298291658772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3293511) (lf 8560280139982768406578) (lf 1089541)) (node (lf 10805813393) (lf 8265042144118633463824) (lf 10805813393) (lf 10805813393)) (node (lf 1053955576127045770) (lf 119860189937736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 1004423676470984774) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 11745452199) (lf 117657945423896) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248573974) (lf 882780300131205128) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114357) (lf 909801896485879816) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013707411) (lf 100066497314856) (lf 12013707411) (lf 12013707411)) (node (lf 4362526761) (lf 900818886352863272) (lf 4362526761) (lf 4362526761)) (node (lf 794719) (lf 860280997248581652) (lf 794719) (lf 794719)) (node (lf 9445872513900345131228) (lf 7231925394598193938444) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 1135017070347386952) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 8264961099116549947444) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1004410480183771174) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 1062940778772611108) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 9003074066341757288518) (lf 13221666949)) (node (lf 1368103) (lf 9150287705672744402968) (lf 1368103) (lf 1368103)) (node (lf 15101190345) (lf 138552290541646) (lf 15101190345) (lf 15101190345)) (node (lf 1657395039200706664) (lf 1098989372571549770) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 702640716170477700) (lf 810737552788455440) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131954281660560) (lf 864776894657396764) (lf 131954281660560) (lf 131954281660560)) (node (lf 1843401) (lf 1062924286098661384) (lf 1843401) (lf 1843401)) (node (lf 9150697582724241866934) (lf 8560090965708674318344) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516071190675) (lf 878300895061114926) (lf 99516071190675) (lf 99516071190675)) (node (lf 11511056562061215858712) (lf 981886979388424232) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 2105569) (lf 990873288258060308) (lf 2105569) (lf 2105569)) (node (lf 2056415) (lf 8707809035685718540300) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 981902379597906006) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 119858847760436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129453998121) (lf 860285396771553322) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 1044942872669356068) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 8855220865286147522584) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 9150566958536455831630) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 1099000919389798492) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 837759151089598488) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 100066027552796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 860285394758287372) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332411) (lf 9003056017858387312648) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838921751) (lf 981891933230809140) (lf 5838921751) (lf 5838921751)) (node (lf 12953542837) (lf 14362001448) (lf 12953542837) (lf 12953542837)) (node (lf 1925351) (lf 122607492284452) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 1062930883167944724) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 7084234350616960499728) (lf 778273) (lf 778273)) (node (lf 1477237857281687560) (lf 9150449851752004452406) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7315742795) (lf 1004413779524010034) (lf 7315742795) (lf 7315742795)) (node (lf 3391789) (lf 1044956066809085988) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8707755008982864412714) (lf 1204357)) (node (lf 8191210140627507527822) (lf 7379508356586416799760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 119859653066816) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1044942872669577284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900799099506311300) (lf 3408241) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315218469) (lf 7600923333064909127704) (lf 7315218469) (lf 7315218469)) (node (lf 1810581) (lf 860268901815189512) (lf 1810581) (lf 1810581)) (node (lf 13724918087124272316468) (lf 666607514057605128) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187981) (lf 13087506460) (lf 1187981) (lf 1187981)) (node (lf 135801968418983) (lf 9298122869240100470812) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305051) (lf 1062954524816015372) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227619420) (lf 1062926485121433612) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88520954912905) (lf 1135014320964337722) (lf 88520954912905) (lf 88520954912905)) (node (lf 516143) (lf 8265042160611307880494) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 129755190755364) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 9002920916466635718676) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 7453376426261984362564) (lf 4630585349)) (node (lf 12953329817) (lf 136349106503696) (lf 12953329817) (lf 12953329817)) (node (lf 61028197556295) (lf 138551887888456) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 1062958370959122502) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 16040452263) (lf 136349643374616) (lf 16040452263) (lf 16040452263)) (node (lf 16577650839) (lf 909832137216704520) (lf 16577650839) (lf 16577650839)) (node (lf 8121147479) (lf 1098953083654012936) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 105557613084712) (lf 12013756563) (lf 12013756563)) (node (lf 8120623145) (lf 1008905279020367912) (lf 8120623145) (lf 8120623145)) (node (lf 1843423) (lf 1004400583371014164) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 9002812825677532119052) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 14631329882) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 9297996781644673400884) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 945847187588923430) (lf 15638257831) (lf 15638257831)) (node (lf 3195157) (lf 909820588183601188) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543577607) (lf 3293523) (lf 8707854110164899299410) (lf 1543577607)) (node (lf 88859811120685952419553314) (lf 819738698689347608) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15101190289) (lf 123159932829786) (lf 15101190289) (lf 15101190289)) (node (lf 16175194345) (lf 1004423677276291154) (lf 16175194345) (lf 16175194345))) (node (node (lf 85771571798148) (lf 864780748316999696) (lf 85771571798148) (lf 85771571798148)) (node (lf 32439284441139) (lf 1008892084880736284) (lf 32439284441139) (lf 32439284441139)) (node (lf 1646745) (lf 1099000913752653832) (lf 1646745) (lf 1646745)) (node (lf 8121131113) (lf 8707745983091911983112) (lf 8121131113) (lf 8121131113))) (node (node (lf 99516339658901) (lf 13087653934) (lf 99516339658901) (lf 99516339658901)) (node (lf 11585104751532957909018) (lf 927847081589604392) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942181) (lf 1062930883168165908) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 9003001976861882023948) (lf 2023615) (lf 2023615))) (node (node (lf 14832345243) (lf 1008926176385433690) (lf 14832345243) (lf 14832345243)) (node (lf 98531217821735768159698950) (lf 138550545711156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807456308923179341512744) (lf 1004411579963850794) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 1044943972181000228) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 13745036271623) (lf 13745036271623)) (node (lf 2751766537) (lf 7379508360984463310872) (lf 2751766537) (lf 2751766537)) (node (lf 12470512451469747699730) (lf 9298140915524447191126) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332435) (lf 1099005860212703327) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892968591) (lf 927848735823216664) (lf 13892968591) (lf 13892968591)) (node (lf 7852171315) (lf 9298023790048298139676) (lf 7852171315) (lf 7852171315)) (node (lf 138003407790235) (lf 1004410478438940684) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 7231790286609372577804) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429659287) (lf 1080971125033140276) (lf 14429659287) (lf 14429659287)) (node (lf 16980074677) (lf 16643981352) (lf 16980074677) (lf 16980074677)) (node (lf 1990891) (lf 108864469516324) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 6567806583544469602324) (lf 17249050849) (lf 17249050849))) (node (node (lf 516111) (lf 9150269686876188377104) (lf 516111) (lf 516111)) (node (lf 128106595147973) (lf 8043708257722201391158) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255266891) (lf 1062954527366152242) (lf 8255266891) (lf 8255266891)) (node (lf 3408175) (lf 1099005860212703268) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 8707908131370195288106) (lf 1204359)) (node (lf 6509830173) (lf 9297969740255699828752) (lf 6509830173) (lf 6509830173)) (node (lf 12175256455500754599946) (lf 138551351017536) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 138554573168874) (lf 1062972120760156228) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 164933992267812) (lf 9150449835259330035736) (lf 164933992267812) (lf 164933992267812)) (node (lf 14832672917) (lf 74773166325768) (lf 14832672917) (lf 14832672917)) (node (lf 16712114419) (lf 8559955857719852957704) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 9150666010240467468316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853149) (lf 1098955282677751820) (lf 14832853149) (lf 14832853149)) (node (lf 16980599029) (lf 7748380185467472363532) (lf 16980599029) (lf 16980599029))) (node (node (lf 720660063086346376) (lf 927848738507571264) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564847) (lf 136351119769646) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 134148203995172) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 8707854076080038838292) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 8707908145663846449220) (lf 2483200005)) (node (lf 319523) (lf 9298275985030361579536) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 8265123239698251857992) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 945866978798223434) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 9150566928849641881624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761481) (lf 945830694914506760) (lf 1761481) (lf 1761481)) (node (lf 16712130791) (lf 8707610875103090622472) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 1597480) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120705077) (lf 900819985864507432) (lf 8120705077) (lf 8120705077)) (node (lf 1843297) (lf 891817739512496148) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 8117459182130410602508) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237069837) (lf 15033983072) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459205866317692932) (lf 8855301945472603127860) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577781927) (lf 1044940128051331110) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 1062942977795899428) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 9003074078436385194076) (lf 4765048839)) (node (lf 127005875364007) (lf 981868287690604568) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174882961) (lf 131956428636256) (lf 16174882961) (lf 16174882961)) (node (lf 17248952557) (lf 1062972121699680338) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301723147) (lf 963877532305375248) (lf 5301723147) (lf 5301723147)) (node (lf 92487031301390908245950482) (lf 6715425576528734748700) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711753881) (lf 105012755988492) (lf 16711753881) (lf 16711753881)) (node (lf 16712130793) (lf 8707754990291166740488) (lf 16712130793) (lf 16712130793))) (node (node (lf 12147957909) (lf 1135014320159031342) (lf 12147957909) (lf 12147957909)) (node (lf 16845856947) (lf 1116998268757737512) (lf 16845856947) (lf 16845856947)) (node (lf 876579) (lf 1098983322371915796) (lf 876579) (lf 876579)) (node (lf 8658067577) (lf 765693303332306964) (lf 8658067577) (lf 8658067577))) (node (node (lf 14832378013) (lf 1117015865977405536) (lf 14832378013) (lf 14832378013)) (node (lf 8486430125394151096454) (lf 8855419039062914973748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 1044928579018416170) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 990902974870536228) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940888539839889416) (lf 9297969744653746339864) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8929206034056095482002) (lf 122605479125012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 1099008066416705644) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143082815497) (lf 1080971123154092056) (lf 18143082815497) (lf 18143082815497)) (node (lf 3557072917) (lf 9150485866255372320796) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029609626) (lf 909832137485139980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 8559955859918876213260) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 14429642887) (lf 14429642887)) (node (lf 16980123805) (lf 981902372551442472) (lf 16980123805) (lf 16980123805)) (node (lf 8929278100447367282850) (lf 111057050353700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 7231925398996240449556) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319063) (lf 85771570872336) (lf 1319063) (lf 1319063)) (node (lf 13490512009) (lf 109963645616186) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 891820484734795844) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 8707664934791293583398) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 8707908129171172032550) (lf 90119)) (node (lf 1269903) (lf 864770297587630096) (lf 1269903) (lf 1269903)) (node (lf 15638012101) (lf 9150593969139103825978) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 945863686705791044) (lf 16846250155) (lf 16846250155))) (node (node (lf 79791760605864921497911300) (lf 3260777) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082649227) (lf 8043600154838469885976) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832787653) (lf 122609103093823) (lf 14832787653) (lf 14832787653)) (node (lf 16846315699) (lf 7231754255613330292744) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971768328) (lf 810737553593761820) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16443154611) (lf 131951865233436) (lf 16443154611) (lf 16443154611)) (node (lf 68725718605853) (lf 1004418175020449804) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 801717702841630732) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143619751945) (lf 1116992774085738550) (lf 18143619751945) (lf 18143619751945)) (node (lf 138551351525532) (lf 1135043453861691432) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047258149) (lf 120959097602084) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3211591) (lf 9002893911361545863218) (lf 1597579)) (node (lf 6509830161) (lf 8265006115321614434320) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 9298239982621621616704) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 945864779774967878) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3309941) (lf 2885902347) (lf 2885902347)) (node (lf 11142328850567594852390) (lf 9150485864056349065240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 47834326425623) (lf 860280996443275272) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028021) (lf 801715503818375176) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570453523) (lf 107214061027368) (lf 5570453523) (lf 5570453523)) (node (lf 3691421737) (lf 927837185984806952) (lf 3691421737) (lf 3691421737)) (node (lf 16980353181) (lf 860278798225293332) (lf 16980353181) (lf 16980353181)) (node (lf 16980549869) (lf 7305676342096147333132) (lf 16980549869) (lf 16980549869))) (node (node (lf 10537361555) (lf 981894683016511560) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 7084369478396991160372) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 1004400584578973734) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 765703198936973348) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 8707809067571555745862) (lf 13221568645)) (node (lf 1466531) (lf 85772107743256) (lf 1466531) (lf 1466531)) (node (lf 13893165199) (lf 119860592590926) (lf 13893165199) (lf 13893165199)) (node (lf 1657386792662171752) (lf 1044957722653294666) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321394720907) (lf 138551552344099) (lf 86321394720907) (lf 86321394720907)) (node (lf 12886327440) (lf 9298275989428408090648) (lf 12886327440) (lf 12886327440)) (node (lf 15101255833) (lf 1044909887320743944) (lf 15101255833) (lf 15101255833)) (node (lf 16577781975) (lf 7231925392399170682888) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 131954482479144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120705065) (lf 864793387331960872) (lf 8120705065) (lf 8120705065)) (node (lf 12987084341976450695200) (lf 945860935041040404) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 9002920912068589207564) (lf 2105535) (lf 2105535))) (node (node (lf 85837127537679366701088780) (lf 1080977173353726030) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 8855337974269622157364) (lf 1630279) (lf 1630279)) (node (lf 57731273269289) (lf 1098983323579875366) (lf 57731273269289) (lf 57731273269289)) (node (lf 3522845) (lf 1062947375842476068) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 95667712540696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429406352) (lf 138555109113976) (lf 131956429406352) (lf 131956429406352)) (node (lf 2105585) (lf 1044957723861254236) (lf 2105585) (lf 2105585))) (node (node (lf 9731956871) (lf 1135014318145765392) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 8264952078723155656732) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 67626206978123) (lf 860280996711710732) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 8560280116893024223240) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 13087703092) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 1117002666804314152) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 105014769303588) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 945837291111481364) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 684626310882066448) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 105565330604086) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465800) (lf 882810542271004722) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424553) (lf 1044950569250865188) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 8560172049193664806954) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 1116971880478474256) (lf 1564823) (lf 1564823)) (node (lf 1646729) (lf 9298059838636526469184) (lf 1646729) (lf 1646729)) (node (lf 8389533805) (lf 990899676537126980) (lf 8389533805) (lf 8389533805))) (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578863022218) (lf 102264782405656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443400341) (lf 860264503768612872) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867061) (lf 8559919828922833928200) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940489) (lf 837759151358033948) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861148) (lf 1044940126306500620) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492573) (lf 945832893064970252) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 84122774184073) (lf 900827140340645946) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 105564793733166) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 127550328922148) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 8707754996888236507156) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3342663) (lf 8707908135768241799218) (lf 872488965)) (node (lf 12953329821) (lf 8855337954478412857360) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173196812426) (lf 123158724870216) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 1044943972181205062) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 11745452175) (lf 119856968712216) (lf 11745452175) (lf 11745452175)) (node (lf 14430134471) (lf 1004410478170505224) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 990866690986508296) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 107214597963816) (lf 14161191059) (lf 14161191059)) (node (lf 4362526745) (lf 12080021544) (lf 4362526745) (lf 4362526745)) (node (lf 778331) (lf 765693306889125908) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 7748434228663000907788) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 13826023502) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 9150404814656219037748) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1004411579695415334) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 801734195516096548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 882786900221427845) (lf 3195219) (lf 8707854105766852788298) (lf 882786900221427845)) (node (lf 30239724216359) (lf 9297861658262689251352) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174932169) (lf 119861129461846) (lf 16174932169) (lf 16174932169)) (node (lf 16175194349) (lf 1098989367538212938) (lf 16175194349) (lf 16175194349))) (node (node (lf 79174300680324) (lf 878300893047848976) (lf 79174300680324) (lf 79174300680324)) (node (lf 131954281660560) (lf 900805692213231644) (lf 131954281660560) (lf 131954281660560)) (node (lf 2040033) (lf 1062972116733624328) (lf 2040033) (lf 2040033)) (node (lf 2039929) (lf 9002812823478508863496) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 878304193596047406) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 1008908577555300392) (lf 1531963) (lf 1531963)) (node (lf 1843361) (lf 1004423673115541524) (lf 1843361) (lf 1843361)) (node (lf 2056383) (lf 9002956940865608237068) (lf 2056383) (lf 2056383))) (node (node (lf 10537361557) (lf 1080981571400237142) (lf 10537361557) (lf 10537361557)) (node (lf 98530627489893313900199942) (lf 123157382692916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 882810541734133802) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473695) (lf 1062957271447273508) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 2751782921) (lf 9150368770466037219352) (lf 2751782921) (lf 2751782921)) (node (lf 50033618214931) (lf 9298167932724164952142) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 1062977068226936936) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 900827138058944536) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 102265050841116) (lf 1482805) (lf 1482805)) (node (lf 138003542139083) (lf 1004400582834143244) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266907) (lf 9003074032256896827400) (lf 8255266907) (lf 8255266907))) (node (node (lf 10268893331) (lf 1008905279020367907) (lf 10268893331) (lf 10268893331)) (node (lf 12953542813) (lf 14630469672) (lf 12953542813) (lf 12953542813)) (node (lf 1990887) (lf 107764957872164) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 1098959680723779604) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 7379382255796850196496) (lf 221199) (lf 221199)) (node (lf 1477237857281671176) (lf 9150485880549023481910) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7315742763) (lf 1004418177570586674) (lf 7315742763) (lf 7315742763)) (node (lf 3457325) (lf 1062970465587003428) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 8117513241818613563434) (lf 1335429)) (node (lf 2214830105) (lf 98965710602256) (lf 2214830105) (lf 2214830105)) (node (lf 58829979639883) (lf 123158187999296) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399416036) (lf 1044957722250641476) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 900803497552822404) (lf 3441009) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315218445) (lf 8043645190834743672856) (lf 7315218445) (lf 7315218445)) (node (lf 2007237) (lf 666607518017028104) (lf 2007237) (lf 2007237)) (node (lf 13724936101522781798452) (lf 6567707497755597504520) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187977) (lf 927848736091652124) (lf 1187977) (lf 1187977)) (node (lf 135801968418967) (lf 8855446047466539712540) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103322218715) (lf 1062926485121916940) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227553884) (lf 1098955282677268492) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805780629) (lf 12886237248) (lf 10805780629) (lf 10805780629)) (node (lf 1581247) (lf 113261375242286) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 129749620613156) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 8707809040083765051412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 8117459212916736180292) (lf 1409392645)) (node (lf 12953329809) (lf 8265123208911926280208) (lf 12953329809) (lf 12953329809)) (node (lf 43435743043599) (lf 8043708267617806041160) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 1062972120894373958) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 138548666662936) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 909801897895477256) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 6272640657369000624136) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 109962102112296) (lf 14161240211) (lf 14161240211)) (node (lf 8120623129) (lf 1080962874132037672) (lf 8120623129) (lf 8120623129)) (node (lf 1827035) (lf 882810540257738772) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 7305793435686459179020) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 15033172003) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 7379562419573154644020) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1004418176765280294) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 945849385739436068) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 8707908153360427843666) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 864774695634141208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174932113) (lf 131956025983066) (lf 16174932113) (lf 16174932113)) (node (lf 1974511) (lf 1044950569250971730) (lf 1974511) (lf 1974511))) (node (node (lf 3154255887) (lf 900827137522073616) (lf 3154255887) (lf 3154255887)) (node (lf 63225610002451) (lf 1080949679992406044) (lf 63225610002451) (lf 63225610002451)) (node (lf 2039961) (lf 860268902083624972) (lf 2039961) (lf 2039961)) (node (lf 8658034793) (lf 7453376393276635529224) (lf 8658034793) (lf 8658034793))) (node (node (lf 10537345173) (lf 927848737299611694) (lf 10537345173) (lf 10537345173)) (node (lf 11585104751532957843482) (lf 981890277923356712) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 1062954525352886292) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 8707908114877520871436) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 1080983770423492698) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023060679) (lf 8043708256622689763380) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 945860936517435434) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 1062958370958917668) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133315338247) (lf 3490145) (lf 40133315338247) (lf 40133315338247)) (node (lf 7046766629) (lf 98966247473176) (lf 7046766629) (lf 7046766629)) (node (lf 12470512453668770955282) (lf 9298167937122211463254) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332403) (lf 1099005867393450088) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 963859940656201752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 109961632350236) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 891817738975625228) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 7453151215494289850380) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 1135014320561684532) (lf 12282159251) (lf 12282159251)) (node (lf 16980074653) (lf 16912449576) (lf 16980074653) (lf 16980074653)) (node (lf 1925315) (lf 108858027065380) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 8117333085738890510356) (lf 17249050817) (lf 17249050817))) (node (node (lf 778255) (lf 702640709391581200) (lf 778255) (lf 778255)) (node (lf 110514274869385) (lf 9150593966940080570422) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181262891) (lf 1098983324385181746) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 1099008059235991588) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 9003074050948594499626) (lf 1335431)) (node (lf 2214797329) (lf 7084369458605781860368) (lf 2214797329) (lf 2214797329)) (node (lf 12175328513094792527882) (lf 9150512907644345892928) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 138554371817700) (lf 1098986074036666436) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 2885787659) (lf 3539313) (lf 2885787659) (lf 2885787659)) (node (lf 164933992267788) (lf 9298023787849274884120) (lf 164933992267788) (lf 164933992267788)) (node (lf 16443285653) (lf 122604673597448) (lf 16443285653) (lf 16443285653)) (node (lf 136905641320629) (lf 8707529810309797806088) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161174) (lf 9298275991627431346204) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103053766813) (lf 1099000914021089292) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599021) (lf 8560036924712169029644) (lf 16980599021) (lf 16980599021))) (node (node (lf 1269787) (lf 1080969474624847936) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 138550143057966) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 134155384815652) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 9003001981259928535060) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 9003056050843736145988) (lf 4630683653)) (node (lf 352291) (lf 702645107438092312) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 9150566955237920948296) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 1004418179181199434) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953444497) (lf 9298140881439586730008) (lf 12953444497) (lf 12953444497)) (node (lf 2040023) (lf 1004418174752014344) (lf 2040023) (lf 2040023)) (node (lf 16712130775) (lf 7231889363602151653384) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 113262784528424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557105689) (lf 12214255656) (lf 3557105689) (lf 3557105689)) (node (lf 70925010313249) (lf 891794096455729172) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105595) (lf 8560181039900245147660) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521685) (lf 16107724912) (lf 51129505521685) (lf 51129505521685)) (node (lf 11953940559313576148996) (lf 9150449850652492824628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 1044926379995160614) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 1098971775351734308) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9003074085033454960744) (lf 9597689991)) (node (lf 819750800901554310) (lf 1008889885857480728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16175079569) (lf 136354475212896) (lf 16175079569) (lf 16175079569)) (node (lf 1974509) (lf 1098993770618060882) (lf 1974509) (lf 1974509))) (node (node (lf 3154239495) (lf 981891930814890000) (lf 3154239495) (lf 3154239495)) (node (lf 92487031319405306755432466) (lf 6862999529118679597084) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1117015867253129368) (lf 76972189581324) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018101) (lf 8560199052099731406856) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537312389) (lf 819754099167117364) (lf 10537312389) (lf 10537312389)) (node (lf 12550758555) (lf 13422362664) (lf 12550758555) (lf 12550758555)) (node (lf 942115) (lf 1099000914557960212) (lf 942115) (lf 942115)) (node (lf 8658067569) (lf 801722100888141844) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537312397) (lf 1135030264486920288) (lf 10537312397) (lf 10537312397)) (node (lf 8486466154191170060422) (lf 8855446060660679245876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 1044957720505810986) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162407) (lf 1044946171204288548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 6863008534118911098904) (lf 1400875) (lf 1400875)) (node (lf 1810643) (lf 14965792804) (lf 1810643) (lf 1810643)) (node (lf 16443662515) (lf 5460866824533992112136) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 1116999920173121560) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7852171301) (lf 113260167282716) (lf 7852171301) (lf 7852171301)) (node (lf 9224371956382669815962) (lf 909804096918732812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 8707529812508821061644) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 981884785264377910) (lf 14429905047) (lf 14429905047)) (node (lf 16980025501) (lf 1080981565829988392) (lf 16980025501) (lf 16980025501)) (node (lf 1876069) (lf 122609103093796) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 7305712375291212873748) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319055) (lf 8264843985735028801552) (lf 1319055) (lf 1319055)) (node (lf 15638012103) (lf 8265042167208377647162) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 1004411581708681284) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 9002812839971183280166) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p28439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec4026508f8762423a86bc53721ad456e025907aa0df147c83742bd873a0af2225c53b08950a261228288851b0914146428b848a0a2a1e2c3b1078913de29b84f688630ed4218442b876a10aa214c3b508510c761cd831c86430e6c190432387360c8a1b5c39906d50996121826484c3090c13042678486099a147c245051d0ade05a82b685cb091c17242e9848e0ba223ec3b708f9097e121825e87bf0ecc1ef44b98a7212e218dc39b06350c7e1cd831e85db091c17642e7848e0b9a175c24705d50a46122829087c30ecc1f043dd87660f721ecc3b307b10f6e1d983da885b0ed4216442f876a10ba27fc53709fd13ee29b84fa89f314dc27c44fd8a6e13f2830c3b520c103c61d980f0a21b091488650cf848e433a84ec39b213945660258826a2af011488d8162a2ab165c35950f785ba43dc0a347bd915a1ef2131c5bf04c51f2e3e581f8a2a700fc1e05151823e44728a7c56f0d651f9e45687e690bf21e442f514d8d2a0f043dc88a6a297047488e5149855e02d414651478cc6229a8a2c5bd0b6a1b928a1c6130c2a15f28a0c1b321150aee3ad82bb042903c603785bf07c103b607880ed00550f061d483c0a27f15c401090e0a27b14b43b78544a22744f48898a59065e2cf2889c345222544f65488be506662d4289dc21b0342072289cc5950bc944de10e887b03921f1e40b87c6a1a708a48695135811e44ce119819c8a9314b42a451318b6a1792897c6310c5e15f2896c39b02e60c6a455c8ad115544ae895912d14ae0cc452a512d86920cdc59d512b86960cd41a38a80a2530ab4145512785ba1fe440c51258e821d24396511d875200fc0a2910107812fb65f6911ca1a714b43b7854521a641a2844c0492111448e5608b8100f628e2890c1fb040a06725f6cbed068a0cbc5a24bed96ba0ccc5f6511f840608440ce511d9516298c1968a9ca2370074048511980c6099288bc5bd0b721d6a16ec24105b94456115819ca2272a0c1968a90a22316a402c85d7011222243cfc86d0f3d267649f88f5068a267204bc0450332025a887c2430b6a0982886c609017a0a3a885c5850bad418e51580c315ed2efe51c80c316312ebe1f58585078129ee8318a7b177e2e9c1a48bae977f0cbc19b8bbe94f7418c53d8a71066229ca884cc5718ca140c62e467b873219ec33f836a904300ec1e1c58b07851ee643688208cc721b43dc46558cc619543ad510786961a52882c59b0e4e1aca881c3a90386426c866910190461eee40687baa1ff15b42b78702a0d716fc83550fd8b2a16d406a50fb916a22dc44a43a18ec20e3c11483a0a1f318a430786488a8f14b43b58546a1ef1fe43d950f581aa1dc43ad50f3876614ec29c83e0a1e30af405b80f508591fe645787f8a1df183c63050eda1da16442c69040a1db3f3c2c48fd0877f04e423e4085806a0efc04290eb8f3a206a874c035077d098e121806f056a098a873c0b3085505e629c81790056069c10a50e5901e1fce45f87f2a1c714b42a381c7210721c43e0c8b70f811bce841884281ab1bd4379857c81a3034400980d4a1c3090c13150df816610b2835c24320d543760f78102a1b718a432550d9816610ba86bc6fb08f613ea86ac5950bfa186a869c81310ef21e443b50d18de206941aa46ff87321bfc317875a809b01341e250cf8d1204e417450cd85f604740a350cb868a0ccc5f350c98b0e092a458c7d70f3b22c43ce50c78086431608880cca187045406750c190320f0285fc2a301f20b2a85ec6f90eb542ee0f180d2a1731dcc39650b78dee1cb285ac789103142ce32f90b18e5618721ddc3a9077542be3888696a15b010c85050ab8372051a854c3a90785429e0c18144a14b032c0e681d70429428e1af8214911b22a4446410d83b2043406550a1821e033a84fc22b046a0e023c9c793114a1a5a84ec6cb02fe0c7a41bc1170129063e057818e832b20dc4578818831f006c00980ad0222024c0ca818f0429426e2c7803f0785426608f8146a12f08740fc85450f9222fc4375095875e19b408f8476a127051c848c7d90f6f22443db508f80960f12846c4130131422e37b84faa11302c4065409b848a3a9204cc09b00220262843c40d0bbe41fe36e86e30eb51e5e1da8609017a10b23c6c5830f3a1e7c3c687971146222434a85590bad41ee1d8907a825702c4156828c825304ac09482148fbf41fc3ef50858a7618f422547e582e606723cdc79b0fc920b63f1886d1059420e45f8892904b22bc41b47898f122092840c82520ff22bc4414fb58bde17b47da47e9915e1fa283ec7fb107141ee20283c4a0f305d410a48538f26214a83bc5a907a141d62eb88858f1a2212413c59920e91ff63c987fc8ff71e3441347e18fc222c43fd50758762101c1e2483f8f2e20fa3d6c8af0fbd188643a817d91361eb20bcc17902fa00aa30ec6210aca1872839c17b02ee00aa838c17102de00aa837c6f7035613ea836c0d7020941ae037826483eb07d40f786eb06ae1c5c40288bf116541a61c783a0a0cf030c07f5065a0ca0cf41928339168941968328bed064e2d72832c32b06822cea831d06320ca0d0c1958a80a0cb418c5f683291539418e19e832506762a2a15bc243056e0a22830c1a9035610ba1dec3a9077939fe8308e7f005e00cc7784e7fa0c23a5401c8e7ea0c300c401b803d1d01) (ReplayFast.packedGroup 6 0x36941788d60a48b0e641cd82e723f219fc6938dc706063582921c39b073a4746031825ea31f08948c746878d0e4742920c6eb0e2d48fe2a58462a47b1ad436c523b83de04128fac5030dd2425e3b0821d23ea425a91cc0d910ba2164423886f087a1cc49155237806609d42c882ff246b0224458824aa467015c01a808921d60ef2918c1b50e0213ea8fbc76123ed039e07280e7005548be0d0922d8dd60d52915c2270a9148a614091c2a44f14240e5522582d21ad425552238b260f02910d0ef18b92e1e2e48b86a2e3172c8b847198c1e1c6290fc17f097148762818a4e826704dc0998214a4372adc2848a46a43310442f35217958e140c55e51d98bfe0a32872d0e50551462611491888bd321f48ec45e78bce158c2f4521581b20864909d0970c42040a908c3df08951f3e3e78102a41f089c906d1b10209482e02180caa41308648b1d163038943e6296816921f21522903c05704b14816303828ea40704f410b81c8a403087484b51ff8dd21c5a8fecc5f0a122c228fdc84710e947e609682e4a3ef15148fad1110e292e8606c80d7174107d614081f4a2bb1d848ae51f3876e0ed427c51b9a3722112425c7cd109545a68b48104a3e31f1c0e551758c1e45d28f7c0570b561e528f6c885103547ae02290e9005547a68748090a3cf44442a251e58b760f7a8f1c85b10e5478631091c8a3bf41a40e587c5102547768d983c0834f069c0d4802a8f63173403f86470f62041a8edc21506260af23e7c17d0f9d47664498648a3af0fe422551d589a202628e9c6c30eb54746341875aa39f18b415451cd8bae472e44287d6a393035c08151c78ea20af28e2c7610a89470e0d086eb06ad47062ff828aa0f314e483c4835906a21d28dfc153029600aa8dec28106ad46ee43f91b990b612b28dbc07d020946d68bc8648a2531dac894854691771db445d51b38fba208a8d8c6210a9146be106819ca35b41cc19051ab81c610f28d4c509230d469e38084fea30f08740618547230e21d40f7817d020546961e486b902da12b28d1c173063d46163139184a3430124066518fa0d2463c08148bba32e227c32447cb8f821f2a3e3c7c71175467e0b98320a33b018c87050cd844e1d84284854510e221d43e0817d219945868b080fea33706ac27e51998b7e0f7a8c3c21d230d464e115815703c945d63af91930a8d22ce37588bf0c520a04326c8930fe620148ba82a883eb1bac38b81f511661fcc15446478c9a1cc43235197843646528c9c87110ea229444c9192a32b1db483451938e2e1cd4324519185020aa28c7c7af10254636114918b8ede41a440988770a9146263b79068a30f151c84181ca8fef21dc3fb518581b210ea8c1c17d020946060d081caa2ff02cc069517da106151244fc815113d45ee3c38818a2f345b42a4517787920fb28bac1ef06ad45ce8748094a2e3189c325516f8a8a45b643b889ca2d71ec4082516990861e9a8b3c1170131459631682aaa2c7041c8b0c17d0f85457e429881ea2bb1514894c7172223229443851038c42041287ec87d10dd43e63cc886ea1e301ec0618106a1d3017c03082148f2b1e543e850e38b2a1782866c0c321ba072a864c1f91101430608186490f631ec444f50af8b1e4532852c0d90209425e3b085090a89202e405887aa0ef04e434482eaa0cf163c86042bb873a0aea5f6c04921492ebe2969096918b0fa488848c3843a438a042c3a9010923061da90f0917f1d7c87c48bd8b1242ba45bc21920cd22d601a8bae915f090c89448ada2562fb2454c24321f90f0e1d483c291370ea48744879807e440a436c3ab20ed212611d90c8821b010c0864817807e4332095c24502550b6e12082da85530e541544285847e0a12211c3ad08450f361d583cc87a70eac1e94259847a096212ac23d04a9095e11e825685570e5415542a5872a0a9220fc3ad083d0d4e1c88352854f0e54153424b8476092a16fc24105bd11d61d78474879f0eac1e743d187560f421eac3ab07a911c61d7847088e70ebc239443b8a6610ea3e6c8170f99205640b88149017205c40547b1902e1ec20fcc87903f11f1643c87c4901b21e442447af90f21eba007c80d001d1f7640687dc8f4b20343d247a1901a1e82400c80d10011e56436879490d321b4434485590da215244cc89b1131211e44d8846906b226c41a47ef91361fba42dc8ad10b520ce4568832914b22dc45a4807916e201a3f6c8b70fd921f645f887c8f3322fc3cc4859917e2162421c8bf1085201645f88049123224445248679122219a401c891100521964548864907722a441d4561915e15823c3c8af0f0d2136457884c8e7b230439e4881918a1cf243fc8c30e7921f645e873c8ac321f42b047d3910215823e8c87f0ac107e63e881f88f9f1f3c0fc47cd8fa607e23e4c7cd03f11e663e481f8801f1e6400747958f2a003a3c8c791001d1e3e3c7800e8f171e2c00747878f0e003a1a8c39106a10d561c8835486af0e441ab44a98a6212a2255c531095512b629884ac887b14cc21e441d875a1072210c3ad0841106e1d6841a88ef0ebc23b45458a5a15122a0c52d0a81150e2968542a29309148a451418a6e450289ec2292279422e29b908aa233090c88c4547844e151a873c3b521cd0efe34483bea1b30ed486c509b8752426a868c39121a1437e1da90de809b)) (q (ReplayFast.packedGroup 6 0xa444248dcf0faa21342b084770bde17dc2708e1919423802853c21304da429c424803d060a34da853ccf1073a0e5c3ed87d70cc622149488cab214e190494f50a7a4fa381c10985ab04da0e641cd85d50ba60f8c36a8e1f061219fc69b82ed007a007408f8043021e429c049529f821e0b32948c21304da16ac03987d7110a33c494f85d30c820454948529f841e08041cd83970daa387c184819d22554a762718420a5370fa465a5291873a0e5c1664cfd99ce4a4467e4dc78b5217525c4c0631c65084e5c48dc704254a6632c90d4a52f077c06952938dc2177a72fc399073649f4176867f1cbd4a3e08e811f1ad649f46c0526f85fe092a929c035078243ac043524b84f600d4411881b0f4222140448337221541ee2b6861e9a4f0a2c6938288842741ec109924b0b0e16146b7524b9c26164c6c64213a0f62e24109839d072e197c1644847908e2172921c5630ada186a8e5c399073604b41764e6f822238ce0228199081e024a6fdc5fd21bd373626684668e8f1d1c3aa8d758d5a1b9269ed24b165133de08e81448cef010433b824a996b01640444cb18daa2f4a640c03d031609d491a4be38aea1aca436d1cb0ba519de3eb888524b10e3602091dd0495084e1cc839b073a084c1c68677003a0bb42b782608cef0e6c1ce825e8ce701640c58088871b0e6c1ce8d6b1bea097c1c6856d07320e7400d82910c870a546e6438d87360e7413042d987320e6c70f92651bcd084e1098d8d1cde49bc14c8d0e85af02c414842cf8a9611aa109c213059e0b5c9218caa85af0b5c9218cca85af0b5c020925324860b64658878907ca20641e042d9a4a60e6c1ce825f04c2490c028801b0ada32c465a842d07ca10cc43642d7882a1d3c1cc875907360e7416b856d0c16099c00d828885af0e641ce82950516490c65342cf8426490c64d4213a4a60e641cd839d042609e412f82611ade35d46ca8051003615b42d1803507d60a446b382cf1af610b4219886d0f12206444d42cf8bde0ea41208399073602ac1e088190ac21e1c16c82d717c5084e9298399072e084c6fd8d751c6601041f583c110461f7442482ef05ee0a6469e926719ed084e1c682131ade32046ca8643059e35ea321c0350b520fa402c83ab048217b41e088191046206c3c485610f424a3a167c035190216a41f48059075609041c692911ace17bc16788890fa217542eb86790cee19cc3b286431102217c1e0881910461e243d083d3244a0222167c03507d21ee41e042138b520fa402c92530eb2084c01982cf1c324a4c14a87db0fae373c3cf88852522021c2ea844b01f2190494ac467099a1192949c399072e212417782f71a6e0e0414c81df19e10b3e16783e911350b3e01985a907d201641ce83971046206c3d08885010e0b3c2ea529187320e7430480bd05214a3e442886d07a619e433b8673011217542eb8627244a1d94946c85f11014a2e01982f9109141ee5c4907b073a0e6c2b18260a50f472c2ea528380220f12936c56d085941ee5c4926d20f549fe23a927990a620aa8e6c587239a21220fcc53301c607e2930c11d05ee4982936c39b073a004412f525387360e742df806f04cd371e1cd839d221d36a601e82fd03164982693c56d0036099a650c5fd21b12e265c48da9194212646934dc18126358600d80cc97230e741cb82c69713358402085931942349c5c88b8905de42a4411881f0fba2244125830b1b8e0d1c93f4dbd8cca11826d9c43f0f2d0f362d483cc9b4b12bc6d0c06507bd338e0f183869943358401e8b8905de0e741cb8ca11b8e16446d2824b24a6368414a8293058e0b246e08ce30cb6043c9368dbc9b4b32846e38da51ac216446d9803d17120bbc928c7db0fb2198c4489278994336cc6b0803d17120bbc9418ca124a21f6c331818b028949466508d61007a494494352898cb61872943cd6117120bbc942c27504954a0e6b0839d072e494c6d08293058e043c6715281808e10241e25279828e1a5c3829278a4e30444049526d84f232825fdc11701252e469368dbd17120e643a38755073a0e5c9298da124e2349c1858dc70dca1b545fd8281172149c66b092531b420a4c671839d072e49d4938527f9b4a1a52938d26d1b7a358465082790276083c1008397033a49c2936cd61073a0e5c9298da1052a49dc6e052539ac249cc9369252a4f306e41cc8397070d369633792791b4936ce08f811d1b66369493ec399073604e609c868905d9185e2fe8616a4f7011c1e2527987320e6c334866d05da04e46d952778cb60b22924c39d072e492293ac10f058d49ce1cc839d24c549c60c58a56a4df0e741cb8115058d49b61cc839d238149ae337811d24d60b743ff87f90cc622848838144a4d70ccc19a9269828a451c34a526783be0e02932c67f05cd498e0588288a4c305148488848a4bf0fa42d4925d80b20f4a92dc03d028a4244125525987ca16a488552238082488a92bc5b307bd495612592478d2a491644887d897133584922839b073a491c5c48399174a35841408da105160a242ff80b124a7370414c8ce2a4a335842c984971b51209e0238826a49f1c9c1c142cf81f2190416752498cca0b3a923d247072e492c26b9248a49b1884915524ba4960cb41998a72a497294c1978b2aa493491c1cb8bd306620cd45955245a48a0bc46d25247a48a) (ReplayFast.packedGroup 6 0x34de74b83031d4d34ce050811f0386138c0a387b3104a21342108d2d8ab611da687c5ff1a1d348642687b290ab21543ff4d1b88ea00241e94d15a4f211c2687c359051d340e37b84f699fb17fc30f4cf18bfe186a676c2ad23b1339e32f861a885b17f42164ce3851a33762b690e099af18242174ccb8a961182662c35905d532ae05085ed083d329e2d483e900b20f4264dc5ab240d2b762d483e90bad27ae42b87e18f7605123a7c6cb243d190e2b28563087e0f7416bc01b0859094e01c80331d0d09468af90a881070b5c3a7808304a6190c6768cd704a2346a321c2530fc227aa129c59300820e641cb825324e627ac177924f0c8527ae2c980411a8e164c02089ea84a7084c6768cd7023a0bdc188826904961f543fc82dd0cf2120c681425185ee04742c980410752084c1cc839d0cde094c68a8d4704960a546738cfd051217b404e90a904a2449a129c66f05ee0474109839d072e094c13692771a1d1f8656e8d33060637da321c6431aae0bdc6fa46438c860a54696464385ee190a16bc74f0106084c6f38cf11a6e0c44109839d072e0b5c135927519550b5e01e82f7023a0b5c70f84830926381c706867905ba1ffc3fe88550fb229ec12584e30b1a380453f8e1885af1644337824b05ba1fe43ea425585ae1f5412585550aa20b743f0825485af1eb43fc82d684a700f42c892510495094611e825104a61e5264ac21b23bd2e9608a80d095bb0be417b8d5c94ff1c9c5084a7b824e19e423b41f983f22202508c59b0bfa187a4f5c213073a0e5c125826d194e0b1a400c2df10021f4a3a7c0831ade35ac109831119ba1d3c2aa858b0b1e36546cd8a1113d52906271847694230bcc5208d2093d70e641cb872707060e1c18581b91a42047401f90f68e9f35ac3a78cdd1a4229044f5849b1b362844337818304260c441cd8397024e0b743ff87f910aa228423b86970d2a1b3c1a48a7b02c2125457585071b0d29061cc839705de499a4f5cd2113d6049c508c4851b0127ae69082130622337408a8485192a360401a867905ba1ffc42a847707320e6c4f58a71174a28440ab81a524122b724f5c399073605740b08a7f13d629040d29208992b084c18884851b0219e416e8c950ffd1d3e6b58cdd023a00fc17981150e9e05143db881f21511d3e0c1818b1936103c04c42d784aa156416e408387320e6c0418cdd05ae366c33f82ed05b3005401190c285af020c16c8cdd19960bbc6b782d7239634841cc839b05da005408d8023198a00fc3db874e998b207c84d474f828e06e406942d7a4fa360433682ef075215d42b382d71ace33146ca874f1b821a5c450884d08ee138486c8d7b0bee338a6e7c7870f651d3e6628d9524fa4a3c69085750ace360433682ef07521d3c34b8dc18e0a373a3a7c8a100920b5c6b3874f0412338c2fb8d7b0166328427d81e101a5338e109823d0ac216ac6c68cd18cb6186a662ccc5060a3482662d27d1b0219b41778cc5114e1a5c3828399072e1c446718d86999749f41cc839b23f20b9c33f8399072e0e040f184a0998b1ee484d4b9183160fac88e42d981060b642c78d6e85b3020c6cd8399073619fc18382e681070b4c04185930b220b641838e1e8107020c5c84cbb802a008c0674bfb8036033a5f0c1b901a119ae0218dc083130054066c0230199020e6eb8083022a335a041c21304d203e46f180411bae2fec17e824b0fb61f64331879f1122020c66281890426010407c826905fa092c3ed879f0106198c17e8041021e49f41cc839b1976334408f867f028e4a441764189a4fa043c65d811f0cda42640a2869503121a2c93e82d307320e6c1cb833706922f840d084a10a02072c3df880506aa48bc3358696998b084c020826905fa092c3ed87d91122198c93e839b072e343c681811f028a060c6628d1b0cda44ac34a4cc583060e6c1cb86e11159329e939821304d60e741cb810f05923314653865b052a332a6f1cdd717f6384c6788d37249203e41698de3007a084c134824b0fb61e7c041810f1955020e02b818b0105378e177830305b1375e1cc839b060a47e26e7c5670aea187a16bc399073a0b5a5fdc21307320e6c1368dcf00822fec8fc82ef1092351e3ed8c958f7242a25fdcdcf17f6335c02083a9042616ac1368d47192a015c1f588b51032208c40d87ad0fba221412c88490656442a6a3c3990736010c6a38d5d0cfe0bb401190a09a8f49f46a3866d05fe0104109826d10921f644488c8f8daa1a525fdcdcf0082084c1368e7910921f6c3dc909b0082084c13688490fb61ee433183a924fa0e641cd8dd71a06346c08f867f116a0f040a282ed191e0f8c0c18015003a2fea6ebc041042609b442487db0f72198c7269273075249f41cc839b1bae378c08f867f028e22d417681b9194e005401190c49c9b0104109826d10921f6c3318e4d1cbe046c0a392918372429a726c7db0cc6084c2d583990736047c0a381b91c9a0bb4853c015004604540664e4d8cd219fc7264e79a4fa0e641cd839d072e0bbc18182e505ce008c2ba867f0522378c14a83831cf21cac2504e4d8752084c11e87d5109a158423b85ef0bee138473c8ca11c99373e16983990736373c17791f905b20c0c69b4dcfa4fa381c1d78cf1042616ac136823d07320e6c1ce90a705ca47e4173811b004634dc3348575007a))) (q (q (ReplayFast.packedGroup 6 0x377c33f812d198932d643c8e1717b23964070803f023e0f0c41187bb028a0bf46c84bd981c221e470b85390a6e0edc1df8df3090a354c01f811d0786208c3dd814505ee3642524c49317b2208c3dd88791c2e12546a9803f149239da5ecc0e110f2385c1e1803f092a354a43cc4811cb2125c73b8b7d1c8e0384306874d0e8a14dc2488e670e5a138c3888c5a877717b4271841a83c314e429d887881c3078407084971c2d03860f0849b1aa600fc07090a90b263642070c1e1090639645be8e470926399c271849b1aa600fc08f80e109ae39cc40c8823109a1eec23b81450cd20bbc88241e18776399c24a81e08f271e4c40f41e18776399c23f8e7303c2344c73b8d53157e0eec73384911c2e163c07085390a76396408f84d5247e0444664911d17b20f9c3828e3107b230fe2b1907a877707846898e7301c20eec70b859d09aa423a1ddc50101c214d429b83b9077605740ab8ea717872f3c571850517990eee70b8e770a7214dc6a984a1007e426c1db83bf104637cc3dd811d05f605120f0c3bb03c2120c72c41e18926125c24d8e6716fa391c27180e10182082c8c98e17007602841d681e10a7214dc29d8d530386047c26a891b161e050457c87b307921e1c718805107b521e603283f707b50eee43c8e67092a39dc29c85371aa600dc5e183b7077e121c1dd8df31c2e04743f0909a978739dc6a980371cb2047c2488e172136208c3dd8abf0289292623f8e59023e0c040a2487990f200dc01d8a491aa521e673b887909322f0c2428e58978739dc70b858f2152208c3d08819109a20945be8e47014203840f085370cda138c20e847714f6046c6f9815d0332135426b8cc91a6638c41e48cb5187e0d045e14d33842214e43a9853b01e20f64190856f05d121e65be8e470a7214dc6a981c310f2385c1d88d910b220c0c69981491cb21edc1df87d91be649ac1254879838621e484d8df310462a343dd8e59023e050285ec5390a6e14ec2158429004642862ba847c8fc31f844114ec58a6e14ec05e86090861397e33f82ea9c9b1cb43888b0a894f1c14294448b894e129421b843521910eee29c8537077e122c6f982fb1aa503860708705077614d429b852903721254248847f0926354c70b8e591cee00fc84d811f1c99038629a8ab107762adc2938a47043a14dc55781a31d8a39cc28087291cee12542a18d5310de21c472f88050f820bec0e58df321a22a3c14b83591bbd037606e80e10f0d3b1655b872b0775397e73b83bb17b32f645edc4911c2d2f6629c8537007e163c84d8823103e1eec44881450d2e046c08f866908fa3962569c65f0c312b0e1ac8382957f0c0c6c84abb89c62a7e8738e46951b14e429b8dc0950f14e429b853b07b20f6c2b6801b086129761ac8380949b14145574a498932385a2a3d1470d2d0eee73387450ea614dc1dd86e50a8e29241bf837b150e297455e85051499297673387450ea60eec372854714920dfc1bd8a870a6e2a3454b834714b92a362828a46950f14d45608a99068e297a524c3bb1cee3a5c53b45479cce14d42a38ab1111f140c55b45478a6e2aba1ddce670a6a14dc1dd8a770a8e1ac4524888f1576142455f488f8a0a141c5614547877629dc73382110ea614dc1bf830706f20c7c2a38a87152e0cc43568abc8a8f14d429b854715322a2419886ad1581151e2818a9f151a0cc435692168777364417e849b1aa5078629c8aad15a6124470b81e102ae354c01f847f0926396473b866d023e0c044f5847483c32b4c2488e170a0214d429b85290e0a1cac5be8e470a6a14e429b853b1ce617b42c58c51189e31142a38d1303c2184444781150f72118c1f183ba83c3084429a853b0c821dac230846703c244d22a3c58b0bda0ea401d8821104620743d2888d0a8e18425bec5370a76439c3cb8df51a26377c14b8e728a8f02843138546962b038c8e74ad395a6135488f820b162a464c0888b12962b2b4c26a911f1aa6399c29c8b13162a043c6894b1583862c02589c5350a76118a569ce670a7214dc0ab815d17b62c545ec8e971cee1a94569850518e60d045be4ad396260d045694bd98a7214dc5ec850515c92c5672f85390a6e2c525edc15d0a6a14e45ed849b1d4f39dc74bc2ff1b2131d62008dd68a8f151c3b580c5043a387c2a24b1598ea141458a4e798082364272fc5390a6e140c2848b109c9b44040a048c381c618b487241e1818204ec29c8e6703c22c040d188c28a8f1dac2a38e1fa2da192a0f4c1e90a91384e1ed83d91c1b00442b183c49c03045c048412f825e11f26f1c2f719dd19ee33d8d129b830edc1df467b8cf609dc670467b9c02378c2c283c11032208c40d884d0fba22146e086cf1c1a384c66d867b1a3e338470cc303049519ee101820b0a6e14ec3939105092615d433e867f1a1a07946838cef14f6138c6808431017a19ec1c44e1385de092c6704e0d9bc638042c283c11046126c68f87dd24de3382703ccfb01e23392700c04119c137d629b853b1bcf17f42144de38a7214ec1f183eb07ca324c67d8dd780ca0f6a6e0c5850a7214ec92c8cfb01e233942d585d707c60fac1ed80651925366e03791989493292490e8a4a9b2b1dcc85e4d87a3da17526c0c34f051d35ee02e82569adf197c30e4d6b855a43826b3c0a12539355e1498ec49a6f34dc17c82fb1d29) (ReplayFast.packedGroup 6 0x1bbc27280dd194e38940788db100ae09cc64d82572466175c92985d50d6e18a40b386d301f603f486440dd8dde0fac643803b0b0a42a440c884d0f1215741d4852b18e630f423780dd18d930f629a8539187a30ec63fc3f91c4931b63158c870a6a14ac61784d318be1b443698c6d110131ce31586ef00761614854881f1122156c28186910da21b4c43e888110de31b40f5854898e3246c5fa4c6d901a10ea61ec55b0aae346a5fac40f03321d1429a85390ea62fd25edc5390a7631d2451c097123620fc01d80030b0a42a440c884d0ab6155c3a285350a721d4c27184770012228c6cf8bdb19aa06642078bf58dca137a5edc81b110a208c3ee87a100760fac13c8b1110920d0c04448a38ab6246c04b883f0076000c2c290a9103e224445186d517b52c462c283eb04f2175a55ec0d9241d228e2ad891b012e20fc01d80030b0a42a440c884d09c611dc092847102d6046c41280a1083a207c433889110461e9429588a3008a066455e86910d2a1c3417781630372031428680d9044e15244378c7f0f312af60cc85350a721b3c58848a39236025c41f800309c614dc4518c9f07d630b2451c91b012e20fc2ad803b0006161485484e3103622142ab83e3114645342eb84d509a614dc19f8abc91471b54001483f8006381471186d51145003627183ad1ace20f441f88530fa2003423b4bd98a7214ec2d585a9161f36b40788dfe9147388c2428e0b0cda000c2c18c850a562c3c6b9823b17b2155c5ed88a3110a09dc2eb4bdb85fe1a525ecc4e30cda160c1d68d67107a20fc44888530fa21a4423884770b4a169c2d487090e1a05ac8dd4b0f9c46121470584e30e8a1d4c3728b0e97af0eb444681270f212c3e1f185350a7214dc29d8c6d18e6137c1e4815d029e37fc5e98d3305ea37a2274c4e909ce4322569c5390a76372c0788e3a825f14e429b812e957f04b417540979236000c7368ad3093238442c190a91036221455f8b0f0d9e134c04b8cc307d62f5c2eb40979c2214d429d80970c82045c2344097957e17441f28e2d00ca025a587c91b000639b456984991c22160c854881b110a1b545874b7d8a6a14ec92985d501f219042334b0f800638445878abf0b06175c5be8cc317af09e46c54b7d8a6a14e40cc8b11881e137a587c5350a720f8c1f584df0332330a0f0ccc303c238b2569c03b0932384255fc5390a7616ac2d48dbb01e238b255dc72719f92a7e2ff86189493120c6a5491b8936157c6ad859b0e4e34941498cfd1a6122362718a7a8ce30d64698455f85323492184c4971a7501e633f812d06120baa001c0790006344c6c882930532377c73985ff0b361c9c569409d802a446a001c0790a6e14ec24184931cb2399c0018abb0abd000e03c849b1aa6000c0c1809d07c6062c664804324e1157e03c849b1aa6000c29a8539030602741f184df031633243568a9f04221d4c29b853b00ca018c718832107922fd41948bd6813b01e42498e67090639643878e4709c61c3c7238a491c2e01e424d8d53007e0ef440c884d104a000c54f81690906396408f83a9191a14d4295853708ee156c2af8671157e037421080a9013a38c425683f910c230f411187cc8e1f14dc29d90e6813b01e42418e591492385c24d8d53007e124c73383bd1032213408f84770abe0ea44118a9f157e0f2c007809d0cea15542ad8a7b1be6000c646852b015602a46ef870f1a1e39ca387c81d111a207c433891b0a1a142c10b870f0915246e111891b09152afe29b853b188d2a7e29b853b157e2a7a57cc6d9115621fa55fc0790926399c2418e590a7214dc2718c4e950f04440484a49892e01e248dc76b0ec2184243cc05d0b5a0f422a3c66d0a8e42620ddc111081e118a03cc1bb1c2e01e440bc5350a76101408a846280f306ec70b807903c238c468985390406082c29b853b0816124424084991cce39646a981e50386205c72384e3161e2c441e48af8902f102c29b853b0852159493d40798376385c03c8e470922399c6898203041612646a981e5038614e429d840515fe2c045438af7079238c203ccd13199200bc0dd8e171cee000c101820b0a6e0eb405088171cce101424084991cb2354c0f2866d09c6047c0e1891b15f211dc03c879190a61e4240bc1bb17b51e3e3c7883b195506ee73c8e770b1e42a440f8891102e19b40dd8879157e1a5243cc1bb0a6a14e400181830d9e137c0c5840f199106ee6a988170376125473384e316fa391a40bce770b1e42a440f889110321fe400185390a6e39641db83bf1be61f242428d528f9319bc2c782fb023a1a5419b82dc837739dc2c790a9103e224441187bb10321fe41d48003191a14e429b88791cb20edc1df8df3048219bc23f8e67090a354c17d8817023a1a5410b81bb05ba1f2428486968f9314d429c852b0a6e14ec6388c6b02da489406e885b0f9121e673b858f215219b440f889110461f740018e970d2a36441a5824a81c31b3c26f400396fa391c07085ed10f2385c5248e6717b239642718003196a39dc3368477001600142108ea7832a0f0a65acbd91cb229247338b7d1c8e138c43c8e1701c2000c53d8df3196a354c1848ea71b21000e2f6885110a620ec40f842100060f0a753ccb51aa621e470b8a491cce2f6472c8b7d1c8e138c07085ed00820f0c40c8825109a108453d80ab1be6)) (q (ReplayFast.packedGroup 6 0x3c46d340fd8b5616a441f8a8d01fa1f442e380310f6e047c43047b78a7214ec6db80f11c51171e2e3878d8b8617d22e3c5ab0b521d143a985c315a61b9436a8bd30b8e025c0ae87cc8b8f16ac2d48ad30daa1d143a985c30dca03f43e8827b0a6a14e409d80310316447c26f886107c600243c6808881fb16ac2d485510ab21d1429a85390ea6170c42580fd10fe171c3db8ad30dca1b5426f83e3081645345ec47b7909603f443f8551092e2f646a3887f0aa219a409145c7907e2a342d48bdb1c52212c07e887f023e16ac2a88183028a1edc33187d9103e229c4518ad3092e2f641e085c70496048a451c5510ab2323a43fc03d0245212e0cc87cc907f16ac2d485a304221d4c18f883f01fa212c6d7887f00624464659487f8b5616a441f80fd109636bc1088753063e168c88c883f01fa16a42d5884b1bd604743e88861831616a42d585510ab22e440a28bd90cc6125c4538c8f15a5212e2d585510b4614e429d80f107b22f6c6d38ca507c60fcc08e818b223a2f6241fc2110ea60c7c2d585a90aa2168c2e1813b0016048c36982770f9a060c0cc87d10066092c3ed879f107e36bc42583eb102e2f62425c08900a2099241fc5390a760f6487983e300a202223e8c5390a7632cc0788ca48f9b126c2e181230b5616a42a885590e8a14d429c875315a61b9436a84df09320f8c5ec804122991c3e05892968ddf09e494546d38a7214ec70346b786b20a2a348c04903be058a091c5390a76048a33dc65f059519c629c853b1bad17d624d80968be31e8441745ef80ae48d220bc0970016157420b40978016336c04b8d5b0abb14d429d865f0a7d13a62ce908e86131c1430e40978016336c2f880030016336c1848097102e34ea184cd25047617bc1848d5f09d2000c07e8587075a1f443dc855d1a7601041e0455d8016205c66d43099a4a000c2fa855d061217d42c3804123ba0bbc2c3866984ee092a2aec5ef0ab918ae29b853b016610c22f7c5ed0bde35147628d308beb025c184455d949234940058cdb0006157418445f18e1e35122aec041075e161c11d80fd078220642b086690cf234d42ae85f1052a34c22f8c0b12185157600a82eb052a19c229fc11508cd13a629c85370cda19bc6a58dc11a69139e6758ec51a0111b672584e31cb9105e33d849f19e9002e0058df508da105c0058ec509cb0a5c6b444aba3da442a254c7110d21129e8f683c088db105c6cc44378cda1a5204bc09707ca350220bc00b082e3b1421ac2990526378220bcdf500150f4e1f5889a84af06e425341c18b56015c139825682d706640228e0080b70fac925400b8016125402d41258bfe0a3a091c5ab0b5203ee6b280f11af1016e0058d4500b6124469d803b000616141f283c11036221440f889110461e9405080fd0a6a14dc29d849308fe357c6a5866d0daa174434886410e0a119c29480f90372031202dcd4100b634ec2af8d5b0b3a0fc406ec5390a764a0c1ed405b8006350404b803b0b0a14ec29c80f11a5603f4854881b110a016c5ed8c9900ae2df204bc5390a760f8c1f583db00ca326202dc26d1a49002e00185390a76246c0058d4f1a8a357c2c180971a7600ec854881b110a03f402d8d4101e22f6c6958c9907d609cc36a910a80b7357c6a78d3b0b0600ec8548819104a028406082030416079402d84210bea17c42ae855b083a03f43c483ad0a7214dc1f2843701f603741e98c3900b2103c64c40dd8b0600ec8548819079603743c340fb88da128206ec16b0b0600ec854881f10ce224463e85390a5614dc6a583b7077e34d409180fb0d6a037207dc4ab10c2216c3e6887f038214fc286405b81fa160c01d90a9103e224440c8789075a31f429c852b0a6e138c2738d4b076e0efc69a82410cde03ec36886d30ac217c420b888110be049425484ab07ca016c1e841258a6a14e429d8c690a0a2c3207ec5390a7616ac2d48d2b01e2350207dc66f01bb1a5417c8d24812f14e429b853b0902352c2718405012e35046278c47079230b204bc5390a76384a005c499012e246c0018485107e0ea42c2803b0016037471f8e510cda42a440c80fb0ac208ec6bf40fb8a7214ec2d585a91b6203c471240dd8076000c2c283a9090a14e4295853b014218ac6448e6309ca0fac45a80fb1032208c40d87890f5a20943d087a5110a108420f80fd09ce03740928e2901e236dc2d580571936095c91985d70baa1adc31481670da613a2092c5a900b210d409283d28c5700ec6b38195215113962428cbf037b066402ac40f22cd002e04b891b107e000c2428557001638fc73180a10bda17dc2f885f51cba376402a8bf5197d015601d85852152206c44288230f4220643c48485191214d4295853b07d6015407c865f08d20fe4714805907a6049413982cb055a36da092c5d701121b44369928d2449015607d803b0b0a42a441187a501fa0fac40d8885191214ac06281bd1b0a09e458892530da21b4c02a90c881f70fac2c2805301f6494c06ec2791b09002e2ad8097123620fc01d80030b0a14ac854881910461e2442687a51146321c7288c7119720fac06e847700160024090812509ca18ac07e86ef01f6494c13c8d7e8ddf212c21d40fd8076070407e80c489cb14dc29d8ca718fe30da06ec3eb190e00ec2c290a91036221440c87ad0f12155c29c852b0a76) (ReplayFast.packedGroup 6 0xf52702c17f064137fe020824a9beb3d5c79d83e51e8137ce775903d07ce412a6bdc5ad1af5365609a8d949bd73e3c1f48fa09bc3068c8f891fe9a6f34dc75082f71d9d377e1ac830c8e33142490091110e3137665508c0b069230ca6eac4df08fe12e25a1cb5b06622d0a54dc34b1535374e0358264998b0c1c6624dcf85f63d726e5cfd91ec60bec7e14d87815e361a6e2c60f183936de3078c349b6301bc8704daf8c1e2dda6d6c05724a536a669b8eb49a5b1d2c3a18d2c9b4f06d40d583889b4701b425983de9b2b0d6c1754d918ece088c2a44d61802235826c3c1d10195033602480cc9b03111403783dc9aa73fcc6a98eb299cb004c6724d6b80b2494a418c3c922ee12b442c88309ad312043a74835906a15226b2c35f051d354e1f48fd69a8f0f242564d3383c60342698c3e907d640e2696c5210e5934ae37890fc819b077c06681629a3704cc23e4d13a1d6226a687c7b907a50ae615c863e99eb02c40674ceb9b9e051a672c01b0125332622090de99730a8c0e04cb59b0e0f025ebc3a920cd09061208bd69967088c87c4ca1843243c2254c5890951326e01e926099030bf464047198ebe1c6264cc21d244d23061ce88c097b304d45ec48f9843a23e2400c5051001212e2c3884a84af00f412b4a498b362922387c5850e1d323e1cc8d94991b00ec8544c89846a0672643c2731935094e020825290430ea44104c858a6e41ba1e9c58507a519a62c280410cd1104e2cb86e1082644c22d8c5af0b621d6a641c5b51ad531fe0d584fa98fb0bf41808eb498e715c42b485de98e301b41ed4c6d840a07f40f24c3d8b6e0f7261cc069042930de61b82f905ee3e4261bcf7f060640aa5facbf520620c0c7c04bf585f20bdc7d14bdb84d2084a5ecc20b04122e4634382ea96fb14ec075821491f314142a248f791ee23e42be4b0d89c622342888b0190ca2142569c60f0ebe1922543c0d90c4e10f2520c0b1051d22d63a1874b0e59228e838819c9003068c3e447d1843a07223e4c21d03951ede33782dc8f1b0c0c17d8d6c8e1f0f948a945d78a7214dc2eb467d8a722c02339c11f148117d642684748baf141462743bf8a7214dc33e847c81c3170c2fa8497077e35cc2c384831c16175c08f80e119ea19cc17e86ef807a424c12540e1877e125c070855d1c3906ee29a853b037503861df84971ae6161c2418e0b01c203ec1d580fd0f1a047c11d8299052a33d46e980b1055a04ac14485eb069e0d646f4867905ee2002339c1c3092638422ebc3bf04ee125c6b943bf8b8617d43878673077e03ec1f2858501fa00fc08f83c11046206c3dd87dd110a095c2eb86ef02820d0c0a3470f84ee19cc1df80fb07ca16142e18ce1001600dc08f83c110461eec3778141067e051a377c49319c2070c6c546d3855a0d648ce856d051519de1ac831e8ceb166c2ff8a488ce70efc2418d070b86002c01b80fb07ca16141e088230fba19cc13b8d848ce700dc12b8d848ab7166c88287270aea1862245c04300c62a1a1dfc0e1077e09dc13d8c9f0086018c0878421812a135404843bf81f60f942c285350a76170c24d8097007e0f0441187a10fba095c08a8463081e19cc64f425785fa092a091c2ad051103861df8dcb0b86038404b8d650246161c12b80fa877f170c07085f484af09dc36a8677093236b2091c49b05fe372a070c0fb077e36b41f281230b0a0f0440f889110461eec0708db7084236ec2498dcb04ae0c0c6b242578cda14d429b909904ae1a5a210c0fb077e36b41f281230b0a0f0440c884d104a03846db86d3190614dc29d84211b623b146fa90e71b46371414b8ce4884314d429585370a76138c2398c5508ee311c616855b0cea13542698421155e316405482230ece122a20bc4e31a5a359a1dfc13b0406082c24b84911b76205c2028ce503ca070c6dd8dcb0e9a1d1429a853b08c2197c7268dc481c303842408dac81c303841f1858502460f0440f889110321fe429c8537076e0efc6d386d30906372c17d841681c303ec2408dad0b0a048c1f284811b5a14e429b83b7077e369c36985350906372c17d866f223a45340c180e08da714e429b811f023a36dc6e08da68c571ab45e241238082359207dc12301f5105e3e4911c81f714e429d80fa8247170c5868097024612143db41238b862c3400586d316221f440198587047603f41d7841715a619b40918daf0c5615845be462b8bd618ac4518e248247105c569866d075e2c342e1809700161b4c024858704762c443e880fd0a7214dc29d80f10e1e32846d88b910ac217ac2fb8da301620a3c09187db0f7222d4587859d0c3e0ddc069412396221f44377835902452e4658887d10066161c5bec7d505fe212a20bcb0d0b86002c36980970a7214ec20b870f01e238dc14a81df1baa0454844470f8b862c3404b800b0da601246e282950e1e368a587c5390a762c3a586cb0d16221f4413c8da8961b047c08e8b0d0f6e1a240914b1384f2161c17e8da900123202588c40f022e2c4a586c5390a6e046c08f847d0f6d292639386189237077c8d048a38bee04ac6ea487f8b9e1a52430c7f90482158416f85eb1b01171e021810f0129048e29c853b0b8d03f62d485ab0b86218456985f501fa0bf4091486181fa0bfc091484b84f2092a41fd24504951ed63ce87b48f9b00f40a245c79bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x8540d491bea4d7172459b526784860af2930d10d0579471e8e3832280d301a41ed5253844a41a28b6c76522d9493e31387650b92192c44b889d10b6493a928c03d0496424409f524f901a07ca922c0650129378610c80c31bc148fe2fd86188bb71a9437245d98bb6176406a48c391864622070c0e10005487e2c98149823e496a0a1c149000a050a201c5b30806178a2d7c5af2525485e1a2832d1511476e3b58761184d46ae2e686468573180c15c464f8c9e48fa8cac593242d424e3069092a30318b48d5484b8066212a171c6c505c511ee37d847a8a3f1bdc28f4e058d9638126d8c5bf1b6133263008cc89a5b0e748ed4c0d8c7a18cc1644bf3a32a2fcc6068c1a97e70cb41a38bf2981b0cd45f34befa30238da5f2cd2d17de0cd41a38be497df2fbc1968c0c987b111461e5209a43e49149048c1aa48b0d1c1a58a92a4671d9c2a2521d84e209dc7d45209868a2ad27d8c5af0b32178a792cf2505320a5c7d84f259e4a0a54784501d9fe640747ab51ff80c6482245dc117117547b6285881d90ca20728e7c0bb09e606da1c6c593071922ee32b88baa3730d1c5604ea59d4a2b2a5a6c1a303422d325fbd24f065a0d1c5fb4eb99d7248cc13c826b200516e62dc8260a2df2fac1998a98a2571dac8b786489a5b2d445b3833116790ae62dc82b891770dec45d8d2d22553a965a18b5d1d4a46ea895c2c90c7a44ac23051b59d8609c475b4e839d1e09c4741514794b62d4c1978b3ea2570dec3a8912b239e451c90f919f232b2dd45a98331167d451e2068ea2a25710348a34ebd9d7a44ac7594ebda25609a475e512b84ea09bc7d64b5d85322d72752c29724692d0e5a191b896bb09ac8da4b43852e0a647524acb9596401c7f9826b1dd52b2e5658eb304da3af2565c279243922ee92291ed228e0dec8e7860d0c461d441bf91ff1d462d0c5ae88bb113e2b641108331147e467c5654b5d96ba4654268912aa32b467c90f489f913e46528ffd24506f647fa927cc23066a2faa925cb5916820cc45c04b4397062d6c5a18349233e29828ffd1ff08c118fe31f8c7ea49308741118a3e9d133a241f28e8ea0df173c2e68ac4913f227c837524588a231fc31f82bf081a116c30691cf1d461354311837f248a1f1c5b9914d11762d6275cceb91d5e09b47735245947e2b548628ad6a4833c4c1358f1ea47f167463f52359e2609cc78152339fda09cc7d451dd8b2601048ee511d823e163c88e52278b1e3fd290fca5b16ea0d245a9521d9f5a09cc7f94ebb8b0e417a751d21d1d763ac41388ea29d7709dc1348ebaa43b09ec13782751f55485e2c585851fe5483e2c3858d0b2640f2904c5b921c147fe31e82c8a3f716e415a90e09d9719b43378eca810b016404251f98cda1a5a2f8c21d0be147b62d785950bc5479e1a38c0a96872d0c5c151df98160d1455051cf856a472e1bd82c8a387173c2e68c62a37746ec13982791f4d46ee7dd826b1ff146e674282951d0146d614a8f18a03b0a4c80e4d579d22355c7595199807e42ba849c58b21d91f1e3e39092a3031dac70f502d843a40b28bec1a1192943163b582232369424e8629092a2ef0a0458a516d8b92192a3e8c1a30a0a1f42718ce3122da191a153c281054d3cfe1f38f3ea29b1dac8da51478e861d4489bc6a70dc944d63b68645113e4652837c76d0c911f1e86282210436292a38bc7c70e2d202e900880b2385112635a906e81ef112407b5127840a083405f9070885318042208428a23f146c396511ba0ee1d3a882c05d04b120c603e85c90d6a05a441851018452152228bc5170e5943f60aa91149c0f017470350f98086024a87bc3e51b8d40b60d085f09cb3142472c4f9b9f363fb417b902c906b20d41f650f38a0a3052878cf6d05f63f1a875c67f05d1439617c8f82a18b08a410e82231485428e2db83d88c7f158c31f50939532085c579463f8aca18fa824c50718a940ee2c592529ec717247738845a0920f9c81d41e9879210f4422884310b621bc0f48d46815f02bc05682148eb3012c06547578eb21d5c8258f63214507ce35a83c903e612b2844c6030519420e05c8214a0f7006c1ee4d2b8a5a34ac47c506fa1fa15225e6c50317992ebe28281a3175d419e1db923113b53266284917d1931412e301828aa08701840c050398c1e2f5223dc51d08f536062db8d80a06b0f242a491fb23553f6619d8bd29fab0c7c18e817b21c1058e02481629f9717e430c4d2d8d6234b27e1c243048e0c7263fc5f90c3511ee23d8c7e82db05b46a342e385c6468a7c0cfd507ce3f3276bced720860fac81a4f7f835607924fdc21d13f517c62f885429ec702d414646b981c605b435c47c78f8e07221a9c6eb06a539668f392408d730f2435c8e589cf339e426f4e97823e1bba73cc4790e9d147e28f919a9cef1d9c2a44e678046007407b4dcb85c242726d4c7c9186e0fa469b47198d1e1c625fad1370a891f265fa8dcb1cce3fd22f8d0830f91021e02c925f0be2021a69bcd371b5139ce1b682ed0619399e17d83031f8939761b8837b05d539668dc843c9c9b08b45be479d82d2391a3c5c0870f3a1e2a725c21d2301391e1e48e3f8d6a12b271bc76b0a9138c63b585409b972fd47b54c37986e372a0f9c1f3087938961f583e91f95387602090a89c2f04a40c048a38ad615a44514e078b5a) (ReplayFast.packedGroup 6 0x1a943964e178a72474a708c68705d937c60d083509bb719b408f92689b770acc8704d8b86b60bb266ec5931919041e1568cdd0255040608081eb020d2a1e11280d922d22a1a3fac7ed0fe93436144828b004634326bdc289016a420a6a7c76b1c3e4a0a686c56d0aea0bac7ea4c8b99162f4c661c34b165d322e19f834316e931d64cc8997005523ce47988f1005530966128fd91569309619e82dd869229da093c12705b92aee3a891ff06412a6e2fe842e9423385c10a487f8c1e315a430cf7d204e0bdc7c547ff8b1616142c7905e8ffb161491347b7868e2a6a35ccac5068a309234bc56d0aca1782338c56307bd17562b685650bbd157612292668a7f1b0418f43a99e4a40447e782931e750b7e33282c883c3088411289f2824718b435c40e1847e027c3c340a5814a362a066c5390a760fd40d940a98a6a14ec29f40a58476048c16f8e11075201042c986710baa330c3db8e4303c20294686869700160284975889b01c245ea052c1e10f6e390c2ea8cc30ce20b7c708859300820ea4091823b191614ac060855d1cd6226c40c88230f42038408a87fd071a022481d82ef0306087c0668d4f25d606143c380a9014a1f3a3fec5d504ea330a070c05100ae03846418dba8f6f048c7628ddb052a4bbc5088e6a8bab14ec2ea8e2d0a7231d22eac1230f6e0384001826d01fa19c416f8e110b26488c40c881b0f5a22146bd85d50546190408b82ca8f9b02c485647b7882214d429d86971a1a044433284688d2f048c2cb8299052639ac6ed87270cb22a7a338c2df1c22048c1f187b7198619c434b8e2d1a1a0f9414c80031cd61b8432c92188f6f0f8c29c853b07d60f9c00181b31c591a5e16f8e1107c614d429d8671022238b423483e50cca000a16fc1230b3e0b7c6868299052639ac55d8dda85bf048c125c59f22b5048e09181e19bb60a5414992f2824739b497685911d8a390c8fc92eb007a0c0c0918d0d0532028473585ff03c2384464688191046207c3fc87dd11220b7c1258697115e1c146dd92f104da000a0f0c5ff060600f497592ed0b2208ec108875303c21f5412587b71b7622bc1568ced06b2006c18f825e8f6f09b41358003104e330a0f0cec51c860eb43fc878705be22bc6dd805d00ae078216fc34f06b20b7c6f841239cda47e418192eb1d8a390c1d692ed0b2202c43db87fd1be21ffc3fc886105be168c3e6834f024636ea3ffc0b1060600f42c887b30faa092c43f87ff025636ea43fc591060600f43ea824b0f661ff405882110ea615b43ff8dbb055a0c7c13047ff807a4bac1358cc32156431a3fec0b1060600f47628e43075a4bb42c8823b151a0d6472a828f051217ac2b682ad1b761f342b087b30faa426412581b904d64bd23e6c5390a7603f42d680031c5a0fd41ec47b7816247e409d8e110f6e37c454684a08f6f47e47368303007a4bac97685910ffa39ac1e1881910461fe43dd87dd0f6e1f34199824a8ffb0c0c01e8591024a0d3c16f87ff0ffa1fe43dc87d911420f0434b869507c621fc38286cf187e44e400151f9a5f2000c97b85950bfe334241fc591107e47e297bcd4f1cd60a6497b52f99a9e170c00592f79a1a02c40ef811523414bd68638cc2a5e734342ae8e6aa5e3165432d8618a5df0a543938e6aa5d7047c08e92eaa5db19bc33692eb9be22a3472a52e98b3a185a973c2c108c9425e28490968d531aa434e857c836716cc1ec41af836606ba960c04325814b969578e08a3e347c438a41af835e00aa27fc20709fd469e0da91a68df71bec37e857ca5c711e462a52e18b1e32328afc58f22bd4b7e1568db0a5bb4ae40e1883d25b7219c28652d9a58e362296bc479188d4b5623f8e689b4b00ec95c819507811946328875a880310046d252d38a6614bc05585f708454aae20d92ab257d4b462408cbca4df09dc93752cfa5863822966c0b312354b2e05980cea5930f343c48bd6a58f0c0c42552b98a6614bc95c52c59a0a121466c515f8782457c961487f860621fc4244d219a424262961c66d0a5e14c42384b018a5e14c433692bf160211c295fc52f0a5a4afa960c0b300554af629785310cda4af41e152bf8e22142a95ed15f08e1106e299852f0bda106a1e6c5330a620f3295dc27704ad4ae6050841ca56f00fc1de92b5a2be4aba959c1c3255e2c0428652b183861432957c52f0a62047c23952ad883a4aae4128862a40f01641e742dd8cf20b7202dc5ab00ae206402d87ad240d478e71b91e309594a961cd86c10eb5335e05e8cd6a54701bc952500f8d7e1b927e0c017004a033a7becfc106060be47be500d89d212640f24f81a01a403c1f48ebe9c4b4a8c7128f80a553280403e8a52a54f29d403d8a14a54b16fc1ee52a39d623aa41f28eaa93d3020403f89e8a40b0d849024fc19ec20bec7e046858d0e0b9a340c6850d021d6a377c3030ddd4a862ce83c4a53f085c10c89f0a53b2a84515807b16bd4a5e10c80c303954a4e0a8815f01d945960719164a52316542ef528f8d7a1aec2be528d8bfe290271fc1691c7d4a2e8bc90daa5071dac915527d8ee21cb293cc3fd24891b663b2922b10e621d445588990db21ce432552779de20bec7834dcf9b9e3eba046c2490541020e0f280c10105022e0468001011549d684d9271903a14428dfc3d92146054e2dd875a8297054c0a5839d01da)) (q (ReplayFast.packedGroup 6 0x8c498188ff124623940b0821f038d08c63af875d13c1071e28c843b07660ed41188207038e188c22589c711ea2724314899312ad071e28c84eb071e1f440e3846e8e2b008400c809318e615ec2b485770ae20ed435a88f711ba273c4d2878b0e29071e0e389c0846308c40138019019e07921c7c38f26251f46298852f139913ae1b9930688df21f4407837920d231d221dc0210032024c639853308de23bc4d589a9134a235c4d381690eba1ad431380d9043e1ba43e888812192217c406922509d610ea3e8c38f072a2542237c3b107660edc237878b07921f4441888a500fa238c42e88e4914b0ec41d983b711fe23f442ec5c91ec6138c822483187660edc76d84e31db11f4646f89d711f620c44ec478b8af615a42bb83b10ae20ecc1db88f713a223744e789cd00fa17247708f6288df15ec2b485770ae20ed423783c911ee274446e89cf0e2b01f42e48ede88df0ec41d983b51dad10e621c845f11b510e622c80290042009c00c88f308a626bc4d1846f08722702237c4bb136110e603e80d9043e05a4723918310b9038e4e180db01c626f20fcc0d901ae2712071c4bb005200840138019138223cc4d8875d042e14c40b486b50692266463a8955072a0db44c886eb034248a40fc8807135e1cf422992eb137d036e1d380db01c614243b0821d0a8a21bc4028715076a0edc21c846f133225544da91a724522642237c349138110e60dc853d07620edc2708439027614a425044398a121d8410e854510e21f043e843a780520084013801911e5038e0148021004e006447980e31381071e35a89b0833f05a44d840e386920d2c63a83791205036e1d983b71202278c111876701b614042a2886f033e249428e89db01c624940d283731329067e1da83b7033e068c0d089db234e26520cfc9010446278c3b380db0a02151443783b3076e038e071874f066e2632071c90102ce278c111853d0a5a137c071899312b9038e1ca879901ae038c98640db9202059c4f187670446231c38a853d0a5a0e9c1d883b3076e128409d8161124a364443988710f7a216c3e0819f0872071c452818d06920d2c19b802f133226344ae874f072a274c26f8baf244a0f8c06d80d701be11bc3c5416787660edc0b48167252922960cf83b3076a0edc4ed906723e613dc4ca8205040e1d24373874b072244ec25c844b1332274c4e588e912b910e6492819f1b2221cc42d886f0ece14f429683b3076a0edc28289df20ce47cc27b8995040a081c3a486e70e960e4425c844b13a6272c35a8e3f196610e443e419f833e068c8f989da8e2b1c544f189010696252a38ac7150926229207fc0d701fd27561d983b712821d3c49748e982d21ad40fc48a58d1622943b0853d0a5a0ecc1da83b70a1227544748923234e47cc27b82231222067c10282070e921b9c3a58391089612e448b891902d21ad40fc890513270d244cc41f98c5a07e2452c8a518ea0ed41db930f0dce1bac37484f706da264a452c3b5076e08a489e91f710e21b9c37488a509ee4bfc47d47158d16124c38a91ff26211c563b0854123fe1d8443888a50e2a4c4c97fc34925fe276238ad1ff11f61ba438a531386f231d2988c50313694c3e84b91f7044623a2986c8e708a2272a985c3b3076a4c26230846b01d703ac22553078dd61ba44c94959871e0e544cc8958a60b0f248c049c5938a483c4ac53038a46248a980c39f133244fc89652ff8dd21d8c38a52fd871e0e544cc894c992b030c64a52fb8586025297cc20b0eb50946020859304a222326ffc5931bfd4bde360831ca5eb209440c8c8ca5e7008400c8836a5df047c9284c998ec232624a8c99912a14bb64a083c9127d226e2c5889aa5d718a43138955241e26ba882c6290c4e2724907895a9a27344c0444e1f8ed64a0c3138e1e8b5b16b48825295931a1d3c4e948bf9296249c45f8946a51724ac497832b1291499e28d9266a44f089c08149df93aa277c4924999a44e0afc4cc526d8a3a47fa920c2c108cd263e1da83b7131e469c4d35235a46a09e4920498586662612934c3b107662f4c4a489ab04923892913d2271331277e93489dea42b030c90a52698a0a276a933c3b5076e340a91cc6272299489e90782c12529275691385070a122752913c91f0a06247228cc51923fd31d60148021004e006463a4ee189c63b82907c63d241d46961e492392349483e1d983b501ea112a8ffc1ab23e540de1f49036a10b03d484251fb9cbe41dc09a908a82f71b041cd831f063a08440bd91fb0eb547e6360831d228a3f52868c1a1043a1d9c47c886f10e220143e090d105e607227bfc22b1efd10b621f842c9b4f369c1b190fea3a716ec3658da0a32b1c7c61f48358b9e20d28aec509043a45727bec4f1094121867be886096770cec1948b3a8bf317e42fd875aa2f71aac2d04be38aca2f8a7e7c2fd07191a8e90791951f9e16047e6469b8d361a8c2be5169940e0cc4501515b866a2e9a89cc5cd0ed64a2a73bc2271ced446e0b98dd289570fac25583d290c321847e850ab846a1f9268acd1524bd420e21f8c70a0771814277842ea02310fc9514609817a1824146442b816e110c2154fd98cca179a792c643087e0f14008801324da0f72736c01b002620da735c43f07b939563c48ca69c87446c84e4351834221bc43888050f82392c14b83509c5b) (ReplayFast.packedGroup 6 0x17c5f643a7a3a6467a1cac6bd0b810e4e0238094871f3b2c76786791dc908c610e821b0432289a0d2c247048a1c041b5416782fe1b2c6ea40db8b1e0f02014c6a324b5009e08b8ea280431de433286e48033008400c83a68043135c06d40198726059c06d857b005215c400c82eb071e1b041da89991fa900660d282310c8200641d982231c6e21d444c8395004215a42b8802704ca178c4cc8c7506f63a8c45f4019834a00641d88c75076b08841a2918b128908c60d28019076a0ec463a8231068a25121d8c5690ae20e7c16285e3076108c611183b5061e069400c818318ea0d143b7894713aa24e422b899d04620b0c49343b5876a009c63a43b580320b144c289468767260419989448763036c3608571133231d43be86e5060e3f521cac1170033069400c42918ee244da013c32f068a24ba00cc02702ce15dc1ca8291004200640c1809307620ecc16583b51262232c49c892700fa0a047608ebf07ca199476143b5872a0b2c89f80210032060c04986651d450e5601080190306024c0b3920f13320e7c1978345133a27544658939079201f45438947004e15dc1d9828f1d823aac14a865f1db90e4e26780da870b2d0c6ab41f987d6404a0b3c167068a24f20d2c4d301b5067e360832082cf31d41b7836d02ce242419f890282cf0edc1da91a70766266463a81a506de0db41c7874f0fa2085c1c9833f027a0e144a181a3033e059c4ae88e7072a035c06187990f7e07120cfc2170346141c90187bf0f8221c48e2819f01b6133c0fc4385858a252c4a189470a0e1ba40d1875f07090e4e10b83b7076a469c1d9874f0fa215a463a836d034a26642bb897712da253497e896b0a0e068c0b48393119e0b1489f892b12ea186430781171d790e4e06b87cb252d0e3e1c78961067e24ba1c7c333065224aa0f3c0351a2505b68408adc81d73b4476d83e51dcd036e4e0816d01d6079c26080db12820d1c2bd802918ea0dec980837105d505b607581e7098225f419a894081d7079c0b6876701d648ac43d881510ea05f406d8393122a0df41c74393844e030c8e48955231226621c7d18918e903ae07588da834b0dc463a40eb81d6079c0b6c4d1137903ae0f380db02da03ac19e896681d71d9c35a80db24ce266463a837107260df4075896d121225944a6838f1a5503ae1c987670d6a14c421c891d122224140d286f105020d5c403873d0c4618b40758916887326444da850521a105b63b3837b02ba22ec63a822922021354439885b01d61d9c11986b5135e268c1e4816d12f61f940398835127903ae1d983b501d5079e0f383a683f3247c4ac88e1034607e43cc41e781b6079c1a4837b18e90e4e1c88395129d038e7ae8f7505f23dea06dc0db01c625dc4f1834112950e3e314862d12ea115c4b443858c1e1c5a133c33f06962f4a071c0db01c627040f3c0290042009c00c8967068623ca071c3930872038c4cc80db0af615a435984d109aa0e3c1c2849504ce0ed41db913f24d2467c75187491256251427b868f03cd099e010857104ce3a8c945443981c6036c2bd85690d66055c26a838f07260e1663a89990af600a40108571076642ac13382e91d460e121c9c4d525e50e3e2b485710bc90e164958da91271079e4a191f51205038e1cf80db09a20ed41db80e3234e49b41c240e38af615a406d86b307620edc071850113be055c25040e3a1a6277419e897281b7036c26880e2838f0a0440540e381b6038c0e384d51359071e07189e301b613044e989bd0ece252c0ae83e3038e249410e8347066a266463a898d12ba08d40b990ab03ce0e4c4e582318c5a40d20e3c1c71295079e4a583e30042006404a87e5066a2632071c9bd01b613040ae876101c608ac93681e7128225244a186b50dd2140c26a82311272250435a822b08720e3c4378540871f24e44a086b50a5a008400c884310b20e3c4978173072624fc97681f32302189c49392fb128d0e4e907845715764c2a1c7c85907660ed41c9838e887314b41d983b50fca24bc2a0839310e621bc42d838f90fa05b431180eb127d08c649c87610a5a008400c83b3076a025446587e5245624bc437887b0726469443e8815127e188c929844b18ea083464441e7a4da036c260815d038e27444ec850303ce13544d541e78ec20de463a913d10de21d4421889903ce27841f1822b0042006419689890fca025422b89c90792460497d895a83cf1734882864a838f0d1c98940e3937a036c07181c709aa244a0e3c9031246130448c876102ba15a41d88571076e0f8c2e785e5068e266463a81c7227e225c44e8893115621dc402923d0d160cd4250890d0a0244b41b6923305a624440f3922c838f0f8c48180210032266463a8905227e436c49082c5012a3a8a071c3b101b605741db84c1137a135407184a10a520edc2848761043a15144378805076a469c18682d3245e2642071c5090ec208742a2887311560ed41db868b092647dc37386eb0dd213dc4c789cd13b2250c2e7923c81b7036c4de80e3138610e40e384bb122a116c11883b1076e14640b0852309420e3c1b9868b260e26fc4d187d1138226c497585c90d6a2be20e3c4cd01c6245421d84bb138610e411883b1076e14640b0852309d61f44250838f0e2a1a2c0e3846f043e236a237c8ef11fa17249758af8887712ec4e180e30872))) (q (q (ReplayFast.packedGroup 6 0x8a44fe8af106f6232c04781e989ae2c22047c6b5065607a45768af7011e42aa46cc8d30d621a944658b09037f0d0456840978a02082c10180a903ca235c29b88d3012e14d429d850508c206fc35888cb027a135455741bf8a02082c10180a903ca231c29b88d70a0a315c3138097038606fc469874d0e8a1cb468f860d113e30541bd83011195235e280820b040602a40f288d3012e231c29a85370a76315462e8b050c4e06fc0e188d70c1a379c3938d011a3e138c6838a8d19de0bec5e7837b113e305a46bc0970a02082c10180a903ca14d458281c311a61d343a2872d0a02082c10181e511a61ac4465853519c223561248b7091a714d429b88d191a2318462a8507160923464678b0b0a062c0a04bc0970a6a14ec20684608abf157c6ad48cf8a0a142462d48cd8a6a14dc43bc87717a9232e29a853717851e363c68d5f1a4a0be469a45198a6a14ec5e88bcf179614645dc478d8f1a37e417b8d9e919315d42b3861a918f14d429b853b188e31242828afe81f7015c02c80fa917f00445fd48ab8cda19bc7058a8d1bd1175e2eb867c89df13bc7be47bf97b61efa328c65d0ca122a6878830321c9229677f83031e29225e7ad8293203d1aae02191e88d3f1aac34f80ca82db497c13d816c90fb0c040c58dda8f27163c3888793078521de5e68bce85530aa439a91bc90bb030c90948599f5e0a5c7e34835852e3fda311c01f048e090c31148318ed6192a3fec01f1275020e104820101051f460368c388f97141c6f047998186463a3cac1a703c91d0e02c879481e703cc01546fb8166012c067859d0bfa115c30d4145800200240a2469b8ea21d0c37245b7843e01f48b5916c82a716dc0a9401980321a6a354c0190d5119ee00c92c08c73006437d41af803206ba316c0192525069e00c81a68bb300642ec45dd80324a3a0a5c0190295170600c91ac8afb006489340e78032039a2bcc01923d515a600c9142869f006489742df803222a2127c01921e905e600c817881ab006406a4245803241ca0d2c01920e100ae00c802a819700642be4091a4ee3c5a012c24704864bda00fc2df003e024421082a3004a091400b82c706da0de431680cb034a093c468897912160a0406182691e0906960128017003e108415182c706f2032c1b68243048a069442c87991f4e3c0c14085c0834b090c12284690486091441a809b852a0a6478c401f812210841518247004a090c12280170af244b416f82c70596026c127801f034a0dbc0658327119a241c0618f031e320a5479041a592c609243e8401f803e005c1a783270c721f4442e8335012a17745e9409b8842007c00b895f049206944bc82810f96026c1a080950bba261a0d2c42111a2035c0128017034a0dbc1b8897f0196242c4c585690432030c0d1850700e6458494b42df8af2045c16f44699e0611a47d6457988420a8c2bc867a8c7310841218245049e1f44124863904ee3fe23e8c421049e090c1228fa7064e18e22bcc1170ad615e41218cd11d4502462b585790fa23344048811701220b7e08a856881230b7c3e884210546007c0128017058e0244165865b10ba15a4065836f01360a0431c833f11d9026e121824501363e9a2b4c2431d7a2174122856904de17867818469852e3e9a16fc7d108420a8c23482de813709bc04d4469803e005c700837906f60db441887d110b21084123856b048615cc75e8469058a178497b87fd049e260c307898a8ffb108412182451f4e0a043fe4469884200941218245002e032c2348569050209bc7d348318fa2216400f80171062024442e4831822a20c242ec2431d7a0a5413a8243048a09a475b48318fa2216441881170ad1216621082a30af2196c8e592f0906b09a41218245101920c6121824504d62d74406cffb05263c82404c1c324e9201e8dd91b48ffb25e419988ec8f97090c12287ca8fa3090c00f80171c023a8a3e5cfa704e23eea3dfc21304e236323ccc243048a09dc1348f1f05263fe23c5c20925f1193610e864c8ebb087464c417b8efa05ea3acc2232271016e137805a8eaf1bdc88f473d8b0e49ba2d7c5970b5d180e15886028e7304d46c547178b261ff238ac5872575078611481e08e0302cc3ac46df8ede476a36dc0b124091ace1f88f2481db0064151842101d919e610e8bf48c9b1d8472c464580822f5a301c6030ead021e1f480868c73108414089628c5b091c121912c8b83243c06188d28a831d842a4446991a623b403d8568884310842a089b8884346344a98421057e265a210c4211192089c2e0918b1265108623484210b8619948c689530a5223544cd8e1f133d11a62a089530a520b04234840f081a1792311c8eb225a24b2210c2431d46007c00b84208bcb090c75145c192a614a42a092408af73db41798fc68aef1d8c929457182c207922b4c2450709157691a8e828a83254c2b58579048615cc12285410586186c49d811508b6045c2f18ea48a83254c2668fc11342236400f8245002e150497d893b00fe2d0c32f8d568a831194294c0f50c7a1572291c56b0af2339a28cc6270452227a275c75f0c1e1c4a237c247036b057418641a5836a069221ec639057910ee14086290c9a191221cc3c91086216421e87391a8d0a7e14f83b78fde20221dac2ad05910ece36d86df0eb50ec605991a0831f39bc088818f00c2) (ReplayFast.packedGroup 6 0x11fc1f18d73223a3612337c491195d12261f5866e85f714dc00580a51ae616141f591511b0a12245468d9f05f635b2324cc9f195e0104324467d80664732337c279071917be019826b0bdd0bee2c782fa8c9314dc65790af19a9176e00584910149170e2e18d248baf335471183e71c7514de00580a50abe125429b45c380161254052455f8016124c05245378a6e367c1808d248a6f0bf417f8d5e8a07066424542fb85f6452a20bc825109a105a273c40d0bcd139608b908c891f0ca45f5448d891a0cfc19c8a90891b296419d8b5088db0df416844498b6a178a218d0a1086110d632d90e2883315b48ce43ff8a7214ec1ff81b2879719b43378d85151a35b21e4c5c90b9a2b621b5c585007e42a217cd09b007e1f82105c115059504be6ff80dd8b2646cc70e405b80b60f4a04bc6270ed6461437986488017084429a8753012e04bc5e7800b151a03741bd8c1704160c7c62f8bf109ae0cbc55840dd812e14d40978bcf00162a344698379182e037455884d718be082e10885350ea60daa06ec53504221d4c06e400b8416025c29a812f179e08443a9837b182e002c0ae83051562037618f832f17e1002e29a809704161d143a68501025e2f3c1bf86b10e5a002c30a8b0509420be41e585350a76312429c8c51185e03741e48d41038633ea1e5c535012e04bc5e7820b0a021ac41dfc4050941082e04b8535025e2f3c28082110406082c3a988d302c20de40f28c1705f20c1c3568c5f06d70c7c1988bf085f3205c250412f8a6e14e40978dc105f214d404b8c550a7610d48738502825f0be429a8537012e315429d836b077e04bc8738434877f0dac85e812e86d70be429a80970a6e31544dd89b70a76312429c8c5100161404101820b06d6112424790bd077e12340f2811b003a32ec46a85390a7636646b98d251afe00fc1e1841910321e1c1e58d7908ba0f6a224c2f90a6a14dc04b8c550abe10d627384491d8a10d42728d98889311b414c84488abf0dac29a8537012e315429d90e70892157c2718def03be0bdc6a5455f9bda077c17b8d4489cf34646708d07052a138c273436b8a6a025c3a68b0505de002c10585370a76157c2e18ec521ce0dac1c082c516e228cc12480c319c1157e04b8535160a0be424783bf214e157c2eb8ce08abf070c2af45d79bc6336a2e1c5350a6e170a17cc09705f2166c2eb85db0f1a14d4378867d17e11e363a6820b06ee33f41b546f184221d4c18f467d8a6a300416a88d51ad9176e17c872711a5175e29b85391b8214ec6f385350b87025c62a850391aa11266bf84e31b0904be29a8537012e04bc62a42f9812e14d429b853b1bce11245b8412f825e1e34242850309c6394417c8dec8a07398c17c8dee889314d429b809718aa0924097cd7f09c6361454684850f19025e09788d30a6e002c04b85030892232c28085c30e9a1d1429b85d70cbe1cb22ebc6a5068631622e1c537025e025c28184491196141419f8ad0889304bc29b80970a06234c1bd844921e62bc2281ca4d148d112629b834516de1414568412f812e14dc09781eb0b8623341bc8503068a11222e1c537067e1122097c09706fa0dfc097852b984a306c5498343177104be280800b0e9a1d143a986a50e5a196c3724097825e025a28cc04317f60252281cc150a063072224cb770a062dba0ddc01b012904be28082110406082c0ab91930376067204bc09709ae2c240978af103e70d1c568412f91a60dec0df88ca812f14dc2828097182a04bc26b8c58825f14dc1a38b6e812f14dc28281b9119e0dec26b88cb18b20d045b7400b8a6e025c0dc88c7001604bc2eb850518ae189c10e853709ae316471b887310de216c42181f309aa30b2097c53518ba135c62f808f0006172c5b8408f89ae13542f3400b812e06e446988c7011e04ec280874d0e8a14d429b812f18aa317455881a30c4e085c2248c17232e176c4098bcf0f8a1ac40e2872d0a56002a224c535025e2ac404b81b911a60dec4658535067e2dc2097c0970372234c46385010e9a1d1429b8505043a315c55786271c6e21ec40a9197182a0dec4658343229a31643068e2c812f023c29a8537012e1124097910902ae14640f585c302c223322e1c5370b860cec60e45c38a060cec60a45198c3a04ec29a853b1892305c9108ab10c4e088489a81df0b86002c68c412f811e126c280808f012e11240b0849902a21c143a687450a6e14ec396860d1bce23240ef83770a3204bc175867d1b0a35b45868d7e8cfb19f417c8e631c460944728467d99de37bc6f68de919ba138c93845db8a6a0cec558452b8b86183489a44498a6a1124047837d0c3a48840b08bcf0a560bfc6cc452b893639f2224c5370a7614ac2248c470a060df4626452b8a6a14dc1be91088893112404785370c4e0df40f58161044623348a6833f1b5d11260ab808e83d7223c5574097918e19f45838097148e135c5848b07249e135457b40978a6a2c1404b80a9a31a2bc204bc535160a1dac111854910ea2264463862711a61d143a9837b11960d0c4188b090b86176a047c5010e9a1d14101820b0152079446388d311ae025c583862711b21cb4306808f218a291a047c74d11a61d1428088c70c4e1dac46c872d0c1a14dc58185d70a56023c44f8af106e22bbc1c886f109ae1124584408f8bae234c46381eb044e)) (q (ReplayFast.packedGroup 6 0x1ab46ef46f3921e07e414b88e8810b046433382c50cca042c08b82c3022a117c22e845701f225ac379808492e736a44b6cbb9231a2f3a042c39b2412060c0b987e50932021495183211c0a1d242d8408587521a8c1c2883112be0212379c39b0de605640b9835f0bdd1bce1cd896d09be05fc379909c92db0e6c2f7817f09bd25ae1628bf292d33a944b1496784c2383412f496596a246345b1496396e225768c68b5286630cc45e9834722b51efe75187bf12ba349c1b4892492870a2c1448565128505d60ba86cc92bb3a8c3df895c92c324bc4ac839902a625641af80fa92bf38944748299121d25761e5826092b7096c015495985160a242b6907a8fbf371c3ef85ac92af1c7c2fd861e92ab0d2c19b8a0292a7108418f49518842468a33cc1a10cf1253e05c8d64929b0d64173857514811d76061875c91eb23d42f7420f80460a22100c201041e06724a5c5950c3525262c7859321263fda4a3c0b30895218661b88611a6e35ac61b886107ce34da4a2c18b243d250e00983c4927b1d2449e48ef91de17ba2b4c7730ad208424a0c8d519c924fe2fc8618925f181c497493d8c16108249dc203127304c444f418183b2060233bc0431b0e19da069c0af01a523de00d88f692671c5c43046c38022033a2b4c15307be1b0c2b44931a13a366a497c361051524b63ab842e92571df4343492780060f7a492c74d04bd248e11681e492431084108491f8e920d7418f491d8d3e1b9209eca5b15a204f4597471996ca2da45b38b2d159e1c645b1490f921e3a241f58f3e9233000c1ed42918d820a420b1d0a702c5245e568880b169524561e582649227087410c8a0c922308441e5842104c9243e79b8f3907d23a1a247cbbb091e2a62363ce170d8e032a486c50915c5242e11189ec8cab153c2a584bb0ca9006600c869a82db1b540b649098ada23f2483c9071f123a741f38f8c920f241c1f583e51d35241e74c83e91f0d108636486c501950a1e1518421073a0a1c1af81a50405241614789038aea0bb20c0ccbb019e060405749018c0a084247fc69f061923f62ba86cc91f7218469b83eb0f9123de01181808cab080c32a81810266128247ac4b509bd23ce1af80b9024923be1af820291db1c7c392821091d712c410844b7873a06943f040ed83fe0834076819c80db01b425b48e99be634c476a83e51db907e67c088e903f23b02474c3e507ce3b0a2eec5dd0dc9065e0c8819704051d760d0875c91cf09341098535062a17e406546fb8df637ea472c1ad0405238e3a4873f0dc9074e0ed81d30405238625a85bd0632060426e86cc91bf012c67a46ef823e1bba46ec5a911ad236e2ce927a849f177412748d98b3a186a259c4b307b5235e2c28cb491ab064c0cd820291a702bc06748cd834e080a084c1130212080a374c1a30dd247c2465c8cb1e2a160478948cb8b0e16347ab45f58bea1eca463c591007a3862455c66d248d22964528f5a913f14d41744571870615c41c348319062227c7a082932029227e14a82991e4d223e1b4828e90b71bdc0db4843822e0e4a418cf0b1fae0a5c7d9468d8ab21a342e944b7896e479240bc0bb085d0a9e0ff91ae82b30e6c0b98202829b18a415340ed829a056407647e1846603a410144ff884a1bf427f844a880719642ca84028fa30d6483b478d8422000c61e475b8b2638723a9c2ad0c111d36035806704051bfe02c827b07d21bfa3a2c0370386426237fc18b00620222379c36504051bc62c791528d5702e410146878d821b92342c6eb212d1a066db8c3085bf165416f923e866341945948bd306622caa001c0030fa119de00186aa82a7000c0a94651800619420c7c003031d0ece00183b28cdf000c34245f9800617e232ac00314211926001907e8bdf000c6bd45db800638422ebc0031721052e001814a815f000c05745c380061a022d8c003237d15e600191728abf000c952453b800616c229cc0030ca914de0018c8e8a6b000c3434133800604ca24ec0030af110060018d2c87ff000c87442bb80060aea1e5c003222d093e001824e85f7000c37f42158006421a094c00302510846001875a8407000c10a40fd80061a0468d40fb80061f441ee40cd8b661002052c67f1989000e5888002801715bc2b385e2800703ec06682fb0a6e176c657838d019a0294649800b00060bec10182110ea609a465285b5086a333c14a8ca901620ab48878677051102960058003019a0bec10180a504d232942da84350532333a052c0cd0bb632bc07d82fb0a6e0e32005c00b019a157c66a80fb05f614dc07e86d504ee4732005c0cd05f6002c05280410cdd080e36780fb019a002c0528493092211fc3248cd50cda32fa07dc00b014a124c00580a5092a0f8c10887450a6a14e410187530a76067426f8dbd0dc9033617d85370016029410887450a6a14e41018753006609d42af80cd07c61254248847f033a137c36786e507fe175c2c89255115619b41f38e28819b157c17d82750a6e002c052849509220e3469d8e2303160bec13a8537071a002c0528591246e17bc00480fb00b2496c0018b0f019a12746a042fb993e002c05286f10b86062c24886cf0a6e35cc17d800307fe1b846bc8d9f07ce0f2c8cc46f18016029437884951a491bc664f85370016029410885350a72080c09d818b033a157c26f8d9f0922) (ReplayFast.packedGroup 6 0xf2c49d45bba54616ea484c2c10f020dbc497828b2096242252ac08508c5294e0618b4d0be1293612d82c6942318f42334a0d874a24bc10849e386562dd24f0d169141d277e2d98926809b167402649dd9f6e3c3c14b8fe893b718f484280f524c1276606b910293af077c06849d58bfe23622ddce0507b231c42dd832093a733c463f82bc8fc7070468787e2939b18f44e646c387be006c36149cb939629624e8cb75066e2cfa4e7c08501a1273607a82bc8d87021436183de8693279c5078349140d272e59e833716cd260615682c706da0a2c4c082889393006c0db874c8843108418e48359e2e20d47df49c7954a172c55349c58c1e2b1a4e1c1df174927066e28c18856f0e941d1892f1a4e412c15b8211063223ba4dfc13105d91a661688699058d26f61b682888d33042c15e46938d32155434947b58f6a050a3e5c60f0ebe1f2a4d8c12d1cb9269e1608a6682c7077c0b1497b92f6298c1958a5492f70d0c4bd46618cc2269a4bbc2b121110ce619c897714e60cb45384977868a0ccc5d3481192ee0e12194c8111132191a193c9b106520c9c19f8a828e371c6c1338aa7068229d2164c39705910e8640a83a089d713ac56946478c1e191a275c73509d526ee30784eb21f6191a4dbc62922991c6e38d8b66936b16cc2f1432994b20ca459e49b1975229d41998b2c935f04c417549a59b5e2dca4cec26706822672164c39d058f0b2416340e381c6269417b8303201507760ee83de8593021416441dda1fe054a0eac1dd03aa080a4d6c1d903a2080a4d5c751127926562b1914e92f32f4c4ca8bd316520cdc5294131826225e24d4cc8b14b5269e52a832514ad268e0d589a2934b373c7df4995869626524d1c51d12451c6e596834314b1198619f8b3a8c33166c2fc871b0c3114de330853693432f3c5e88a770eb22e2a29bca77068a2ee209ad0eb0cfe04d4098853705cd267e5e9899f165a172c5e3499f8b9e49aa4c7c98f23862dcc2e48b74933b0c9c545497b84ce0ca45a24339867e0ce41938a8092031dc43724661867e0ce454946018c022402246c97b091a19845db499b8abe24524cac33514e1263602089948bbb1dc42ee49219332252a1cdc39b12411ede364919c8d731ae4530898d16b51ae63db86b88d0b2da45a48b630d0a2b3a4ccc56d0aca178a4cbd1df16bd1af601d86bc932b00e401e8ef4921324241084993a31a2b324b9c973228d264631490c487930f2458e85cf15ad263e5af8c330b9630c24c6c3491705262e58385cb1611262687f83ca91c301ac470468d8b061a3233ec2790cf9063e207818e829708ac0a544ff8c6e13fa3f0c39d0fc1236e0b990fc8c2b102446d46138c2a184c3fe80ca879709341e549878b7a08424c2c4052019260e3b2917092fb0d2c51447398e720c320ddc0130375245e48b8b7092e7432c4b94855965e296c1948b3e8cc30d1453a46538ca619843c5412794f621540934953983a14245784123824625f2472c95304860c6a19ec983130a0cf44728b74930b2d4c1a08c1a93072cbc4728bb8930315b400d90e092ff0d1c1a28ab88247048c1a2834b184525f65ac8b810692297a4bdc48d165917063b38c28891f3f0c2e0432f891e0cbc53c832515110cbe197833b175925e609a8202922f245c5bb497395260cb4542496b8ef21b924b2cb41166a0cac5c0496184462a4a363c6c704212566186837505d924ee3a690e09273031c064802a91cb0ce41a38bd291871b046ba46a98c621aa20acc1591b2a44b234fc62f0c621a7c34d487d849a09841e5c213079504260e88108901b054c4934245840a02fc12244a78b0a129c2e847bf94be2d641978b408ed32d645c08b4f15aa1da48be40858cbe021235ec03f1de116c613385b106720d0454e45b197a60d2c1a38a728a6f0e641014331a0ca0cc222fc6a524f911764068fac871701042d5838a88af0a5414c8f28871709b446b416782ce137a1b4c03110f909ae2c9826b1b590d8e1408b4a8647181c145426f870a09d413785e11d790ba661982c5a3ce2d7a161c6070421048e8dc8a98810b04541618665010a048c22f845d08ae045c1628657023225943bc855f05d21b044b0849906c60e041c183230e422f640f243638a6e0d8c1c5849103c90c8e24b86c107020e0c3908c6d06464a8c4b942e98d5a238a161c123010a1de41618657125e157a091c115010a117c22e84570b620da41618117021619941628119070a048c4bb8b2d16a20c9459e41238cae19943bc838512ee258424c84970dca403c3aa86bb0d7a0f6409182e9127223941734369810a1de422f845d08ae09fc08b866505860b1408c88c30b62045c33281190cae042c16180850ef2117422b895912761efc1b4895f0932125c091d00f1b52048a49dc39906ca24ea4acc9591286257a091cb3316522c840918b308b63117c22e85b112d6045c33282c512cb0e144b2897784f609d480e89759e260a5c7dd496b8b6202143bc845f08ba115c13f82c3022e1994162811911871efc5a88b6316c2230c5914969851223dc2f745b1810a117c22e84570b620b0c08b8665058a25844b38ea5097e2cfc5b58b2502462db24b0c95f254625a22d8c0850ef2117422b82c3022e199408c896086d325641cc84b306d216c41d9900e8967000c259820292c325844af89430932))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27dc35b8da912b127de22b838507d220c22b8c3a5010a179c61e83990ae225664cf897492070e942f388b5224a0e6450688fb8ae2267c22b45718bce263c3e440ed8902135c26084910fca448410082c7181a0cc448185711bbe48c447d80ec920705bc4ac8375211615bc0db88fb210a335c4e646b786b2240c35b49f38592080a47dd11b01e6158c2b688fb0789229614982951149279e4f28ff30b123fd24f2c5870b0616047fb497592ea3d4237ed231221a0a3c37e84f692eb3fb414c905a8c37167430d8c7f24864a842fe80112421115e80e897508ae407249fc7e1058d227e7f68269200507860f0889f043e289a10bc21713c9242e14a8f2a81fb03f4733847c913f078444f8a9883b703440ed88d2913f089c48543998732227a316c0d1009218b22fcc2c9127d032e2fc80ca93c73d4474682791e2127460618b1e930f14b4298853318d124768fe8c668b7309842dc90ff130d233e90b916e870f0e1c77382771d5d0096012891c831335840c441a9919e06a248ec6c112391ba628386e891cf091c47349cf97ee492a4e5c8910d25057e0af8151005526d61fc90849363216c1664817902e27cc54d49939caa2062363c7410d8d262611389fa92ff0d1c19a8a1e92fb04c417241a9a092318205fc1a9017d23ee009842e8727018c1c940f3a0d6421407947179b2a0792077c7fd07e203bc233467b91f61c5c7e885831f990e661cc82e483131ff40c4867a92332df448c497b939243824aac3e51d911ed63da808892a341dc25049339266218249ed1d708cd03ce6d8825f0b72019c22540ef889603bc07949178262176a489c6290c4e2c9a484c595136923ee38b85910b0e40fa474c98921c1223e5c38b8490bb088c91c41af835613e2038c6f72116450427b81af040e10b4038485b939a119a416c137239d1d5641685ac8d8f1d243a887550d8d205e2fe881690ab366c4e640cb82a6032a3fbc15722291da6740827b1e25052e12d817302964452354c97f183e0d2c4bd462d83ae234a1ecc26107961be41ec44638ac615b42b78abf12a10f66126821304c2097c49283cb0036007442d438784ea09ec7f643258172223a17dc32509ae0bea192c38705f6055c17d838704561f9423183d906fa19947518b53165e0c9459f4463870e0dfc1ecc2fb070e055c17d838704561f94316833105f60e1c11591210cca0f64153911507c6080483c865f0c5a1f940b7836f12120b947518631124e2654231462d85f60e1c1bc822b0fca2fca28dc2270c59118e47d8b2e87b319941ec87f6870f197c42a8665070e23a428d80850ffa244c1f189cf05f6118c3198917225a467c3a491250d521abc52e893d087e1bca28dc665010a0e1c47482fb0a02245c896854b0a361254153876914ba1aaa3b4c3751d4626743b4885d14a6264a48bcbf311d30e1c33282fb11d23a8c1bd8b3f13c62cba489c665139e02141ec90630aba2d7a474d12d233e1b144d890aa9187283c501832b14010e1e1c3885589a20bea1c3c85505f62fcc19e912d05c20e1a42ac665010a0b04751885490bb27dc8168a0490ab2ddc5058ad116e22c94489885c8e8f0b240cb46ab858e195c15e40fb888e03ea2ddc1a5222912d605a86aa81db03b415e443d815e46821ecc4d505f50e5609685d685f7197c17d43698daa160c1b441b787be249c00d81b685f70bec267839485af0f641ed856d05ad0e5690482fb08a619941ca874707c60b0432b843d0b76257a21ec54f0cc20db421e83970bde283425a8968887b29d475289d0872b0e5426782fa872b0bec04280d108a60e54332920907c60b041bc836f0cc2498c2dd8630872b0bec22c84530cca1dfc0428cbb01a21ff432b82c910aa0b1c24691131bb24bdc0cf86c10b7645ec29a82e1041a0e5406582c3087921561bc836f0e360c9c2eb92f68e8f1d1c33287f79d462d7a3a3c45905f50d264be83488d531ac485c42fb8e8e1aa433287f70ef21ff417d46a98e8e199475188548c6323a40fc82951c490bee97b819f0d8205dc3728e5f05f60d74354855e8c5f1c741d940198ffa18bc31880188e8f19943fb8779118619943fb874712e6197c1d1836d06f61fdc1bc82c10cca1de44aa900f12d2273c4e58363964a0d8c48b49cb8cca3a920c0c0d1019e006c0c0436786ce29ca4cecad10186282a4aac6ad0fed251e30090d891eb02b44a342c3a4e60b0c52047f78fee199475184df1c0a197c456866106f2273c16089cb0592021432b837b06da23d41c2895514a2279c52f899d14ca28fc42ec0d710b9255603e895491eb0e8c47a8a0c8c5b478473b4245841a09120ffc1ff0c5a07924f9c0b7040525e637c83808fef482453d8665010a0b0422787f713520de41bd836d12f22a041a589f3161228d46338ba104462172540cb6b14162dc4568921516ed1fde160827f1d462dac5ba8a5b16e22c9458a87f71b2126a664589a914ee0d0455a4a7594ea296a4aac955141d29ee33289cf24120de475189a893e72e8c8918c07177e0a0474249e5843227ca4cec227043a27924bcca47156e27c4558921515551986330899d12f11a8635086af019527d697b833892fb27d41a2897c93eb27b41a389f492f725fc54a466192f625e219cc3390cc234f24e4c01d139129e650480c3159d29d655a8335150929ce303870294e3) (ReplayFast.packedGroup 6 0x43e0cb82ad20163f240878ecf05263cd44e18f8503160bf410581b917491e7e059842c8dff0a4c805410f832e0ab48058fc90dfe0acc6fb82931e6a122c0878d8711a91bfe7e4804305263cd20cbc2c7032e3cd47e48df705261bfc805835f06c20e8c1d28a708dff3f2414c82932066470480544198d822402105cfc91232212a0cbc19720623f241058ecf13863e1438a87db0f3e1bfc6d8902a8417467424591d10ac605cc20c4197832e3cd4332820a832f065c81982991f91065e32d85951f920a4c8058a9f076a0ab40cb41438386050a48cd091028505ae0b58f84921b02ec4a040fb83b203ec4d649059c0a36c4721490380aa0bea475c93d08d50786081922703c1239620785789147111495182fa913f01f4505486189a2015242ac7fd002a007465d8794908f1c5c65d82ea903b06c4842480d896220323ffc5990891195652086548fc314c42978c4e8f6f29bc5358a6d249e29a238cc4cf09cd1af6236837f06fa01c4267852a8cab253c0f2452586fe0df426786bc8107113422a84530caa1c643ba852506ee0df438f8083041223cc1668785a10a273431e88eb1b35020e22684550a9e07944c2928d01060b34842878d0962215232ac7190a9e1dd429285fd20c207944c28cc90166437c1bb837d14fe1c7c092845308aa110c45f80830406084426887850ca91e2e40e90a88f0b0c6446082cc85bb0b745dc4719899e1c62392c8e30e591c661be81610d7b134429546a18432030c8b14685a43a227a33dc3fd08d519c6061808c8c770ff46cd46378cb2252a230ca5508c116de06b86290b6d188e42393048873036485284390f4d18863b5917913051866038808513422f02304d0db172d14de29b8b5314b60cec59745e593ea14aa2c0c37d058d15f62fe8a488ad73bcc77f82951de114a64c686bc844314a460b8221156114a611489608a471ac43ab44fd8c420402127c595049e4a4227cc5b307f639aa261ca3101862bf225cc54b14aa332a25bc66509cd11f632c8920812b005400e809488df09848ca887c81cb02145b88ad1164a03945b944699d1a3d441f48f3c87c319c41e243dd87ba130c1f044458976384a218cc670c1e318a1b3c53506ce08421e4c5ab04b10e26392861c87030c6c3db91a282a7054c1ef436586ca2d7a0c8c0bb03221e2a1b2cb7516e62db49278b6a850f0f245678afd0b962bea119c5730ad6178a100c45704e209dc23441dd929243b20dac9eb2129065e1b891c0832313d4217416f870a0ea41f58456817302e409883651209056e5de90d317bd023e36384b880e3045c08a8071010a023a063c4d70bcd01c6038815704661f9426b84d109aa01c40ab89a304661304063808501f20674100816f02e231b42808527092619ec0ad836f057e0de41d281dd05ca097c751896510c22cdc4cf90391c61056e038815704660674268808509aa118463684930a4e080415384d70f0a056c1b9830d181a245a0adc07102ae08cc0ce84d518da149c26b84c1018e0a9c02782c707060a1c5f281b103f10566896919f0d0605620a7c7ff029e40fc2c4903c829f16042c1904081cf2f544868bce81cb08744db4071822a045c2688071018e08cc04284c109aa135c0da80e5226608043f2816f0c3a490c464846121621c9c392871f0d9a1284108847d088213f2072c08509aa135c2f384c100e2031c119815b029e064421887e1072e065c48c80e501ce47642f281f9126d06d603882c9036a056c0a781970ffa039a0dac381071208cc3f29133057e1354042846108660a9c26b85e70982031c02781b52106182415e41b586da0dec0b8825f0592135423784450896124c82581b4871308cc3f2913302e20e0415f825f010a135426b85e70982031c7518389210618240fc8b5e871308cc3f2913302e20e0415f825f010a135426b85e71d46031c027846102de0a9c164807101f2111422586370c760e24249848321d613e43fe898f165e2b4435081a91f350e260b8825f1d46013c0b784d5071215f435b8933165d11160368da3088a15cc506857c8703031c26084d509ae44cc0428461058e14a460682a70bce01c402784b70a460e04225452388c210cc2f39083017a0af20dacea3036a1a2c0fc8684836b05742508139036911be237816f02ba013c0da86b70af910c60c8893e836f0e141d483e7106106b61808cb080e3045c890849509ae1354260815b02ba12140a78209040e08140638233010a06b415f8fd911de10c430e92430a460dc403881f9178230cc1a08b5e80e308241028d9b00e206da218c98f08ad06b689084d702b605741038205030606b419843819b363a8c4b141ad861e188c0d682c683f338940fc8293121d0af61d48457070a20c44c983d28363366c15e89cd214504de0858202819304dc06441ad87020d7c0d681b106b6256c8e340ed8e921cfc30c40c9817613cc21840c781da1c6406380c902ae08cc26a908f021e228a38cc23301da045c176c15705da12446364419a25a106447240ed822e03b22b8c4c11bad0e26123846f003e24dc6d4892881db045426a80ec85db12640ce40ed8932021426082a709a2118430d913302e205bc24084d7092208cc3f291210402125c2f380ed07120dec186836d05da435c468898f12e90e2604285e7057e259c7518903071248c446885710e32)) (q (ReplayFast.packedGroup 6 0xa9415682b1073a045c167871f05710b3e1528117055a139c75142b98c923a8a152c61d23820dc4163429f8502201a07fc0ff010a0ae207fc0ff17fa0b3c30e8c351456183432d82c11726470406b8281054a0de457b9063053e48a2152cb5f0c1a2f041248fbb053a1fac13887f3054903fe5af82cf0c3a28ac306836d06de2f0457b80d120c6092410c86710fe2196c16087af1e262e4c13d80fe859f28ac393837d06e20dec57b80d120c62ff40d08219178218345af867104921fc478b87c50602071215cc61d06f62f04038827395420cfc5af4259808e102c049425184561e520f0c227236207820facab314ce2adc0fa8a8e8407493491341e784560bb209cc30d1bbe04e2095c3f9087e12e202dc05b1edd01ae02b858b07a60fac13985ab1032079c25587ad066e321a02dc2b91d42080c7d2805b081a1fd47d1405b80b619ec42e405b84063e9449e82031f4a0ae4750812b1f4601ac02d412b84063e9412c875f1f160a547bd80b112ee1b6c1958f950716357412886491f220e342ea812b1ee509661958f950ebe3e2c15c8ea107d60f9c7d18f910cf63c04128c38b059e3e7c2d98da304063e943af8f8b1aba0a547bd80b10db625dc10a8565229229044d683591ac2043c12c82511f3119ee10188d686570ae4750875f1f160e2c1958fa30cf60f9c7c8843f067919ee15c8ea1087709d45af432b84063e9402d82950ea63dea15cc40f05723c0408880431ede1aac7d182031f4a1d7c7c58837248a018c7c88f7307ca0e3215cc203126e3e9206ac0d50429080e7b7832b0ebe3e2c08b8ea105723e8c1f5827904062d7a15cc47d04070e2c21d838b0656232430e8451022a3c0408b8ea10232042c7b78d5d1f46016c1498f7b11e633b415c88ed0406008c470432b86561a5c780432b9ede0cac2ca893e86573dbc1958ea11f46016c1c5861d0cf60a4c49f8f7b0aca0dc4457467b87160b42041c61d08ca11ac041906286570e2c20786d31e020cac7c8867b081e0e2c92184bb1b411b4e5d2861d0cd31494235432b8ebe3e2c3558fa307ca3dbc1498f7b24462064411881b0f5a1f7444286690d563e8c3af8f8b04924964178832b021e16b43698f729277133c2f3475f9ede1d7c7d2859d12763c0449fc38b052633c47bd475f8ebe24ee7b7811511be03bc7bd82951f490e2e32f8fa507163a843328fa30fea3dba3afc9371e010e2e1c580651f221d7c30a8f6f1f4a24ec49ec2991e0124ee1c58085117d0e2e207838b1f22210c3af4933819e23d42688460871702141c58f0111b3010c93c438b9ede0e2c7c5861511af0a647d2438b9266021446c8f0100860e2c1f1924487173dbc02086ab1f46190446b838b0b463dcc20792fb2339236646c893785323dba3afcf6f1f161aac7d185870c820f94499875f21ed24ce3558fa304ee3dba477c0b30ffa010c0c48061034a074a46cc65f1f492226207851890bb045478047f580b60a64780806b9aba0a540358f7a8fc7018c41b475f91121ee4911438d8082164c1e088190f5a09a41c685ad05320a5417782f1061e3c047bd894d021d1aae3329219022e135c846426b80864b2a02dcf7300b63c0414c82931f4a3dec32f85ff11b23e2c1f587e3217e09aa02dcf7300b61a5c7d2405b822a0a547bd88df00b63e2a34bc65f0c3a04542368ba483630bc40874061a1f219ac02f806103a501a66cd89cd00d206c231fcdcb1b360c7219ec40d08c9084e35582d08413115c41883e5075104de102820911dd039634b84d308b6183408b8085097a1144921833d026e0e5c1d182bf06fa24ec75180e4826f183404288c9248618fc126821311da1b3418c8119026d18fe0388ea30c7e4634091463f80e2021442e8a56867b021445d863f057e0cf234bc0850877252c269869686c317f446c417b8d8234341b0835902f505363af860f0dd60a040a641f58c52183c0fa414d887609dc138829d0fea053242ecb5b16b221745aa48f791ee12d2494c0d70ece01fc906406b855a041c163806700d60e8c4774075801201d49284919a1360c044e5881e916309144d583208dff018c37dc047081620da35ec27505fa2512045c2790e2a062c04544e5880e3ec212cc4af24ad082e2c8803305fe4a12045c8b10115069e018830304f220fa0b5c26904ad043e0878fff1f9209a40b540c78cca031c272416b9f92069c8138041041640cc0b587db0f720f0a105c1a7041503be32f8ba50c3a012c27486fb1976193c29280ee8417197c08782591e6a04545d2820b0c3913e6216801b09f10966813816b0fb61ee466e8fc882d705ac8188fc904b23cd414c90330b2a199467886fe84b305ac818810f1f9204548ac90270b2609648198295201602c448d82571f09096608a8665174a4a24105c20b0d7a0df44d8416b834e409c7e4825907ca0fac8158ecf00ca1c540b54259834e409c7e489191bfe01040878fff0b56161c1e0881910361eb4442910b12523b3c38a832b1f0a09640288e329253043c02d8ffe9233043c7ff8fc901f2045c76783eb04d5069e7e481a71e6a0a4c14c900b206610d632f89d4834f3f2408a804b0ffa237c45f80d12016069c14a90331a6607644c2420ba51a03441bb861c832f018c2e3410f821e40c42da8197055a402c15a8df7041640cc32d843505be1922105c2951f91) (ReplayFast.packedGroup 6 0x11ac22184410eea23541278a9b0dee14ea447d0d90ada436447e888e90db1e3417d47638daa21b439e46e99856302c61a8a2b01b21d8c8c7467b8ffa111c032867a8aef08643744329865215da492c74d0eed245e307912a8967153c2594915856a0b32489c56b052e0a647ae49119f423dac14c8efc921b3c5c0e18ff091ef3f940e18f6691e725e439643f79d3e0fdc74848ef83420d52476c4b5240909c6138826904ee401a21ec43d04d209dc78f42719fe609c47d6443d9e2609c478142c9859210f2472c2c9137d23861648e4c91af0b2447740d585920352030c2c900c103ee16480fa91ab0b2448644b5859212d2406c2c910190ade16482b68f0b0b243c2424f8592093a0a9c2c902a502e616480b886cf0b241b348d3859225f2065c2c90195076e16481da81fb0b2407e48cd859225a20c0c2c90301205e16488168b730b242dc48a5859225ea449c2c9122d0e5616483948c5f0b24317488f8592251a0e9c2c903a521e616488d290bb0b24538481d859226ba403c2c913bd1fd616489c882630b2409841d585920752076c2c901d91ede16489ac8c030b24300479d8592266a3cac2c911d912ce16484b282130b24084478f8592249a069c2c901a519de16486768f1b0b2446a4569859215a23bbc2c912291d7e16489248e9b0b243a6475585921e32001c2c900051946164865087670b241d9466f859219ba2f7c2c90bdd176e16485da8baf0b242eb40af859202ba2e1c2c90b8515e616485788a770b2429d4539859214e229ac2c90a6904ce1648132893b0b2424e43ff85920ffa0bcc2c902f10856164821482530b2409442118592084238fc2c912211c4e1608db08dcf0bfc02d46db843e46da324c2c90c911aae549807b16a519ee164822b119919d64a98c168c5b444438942d7887e0b5a314c461088a112a0fac04703e9188e164807103362392310c0e501a1186602592ca8c13010c92243f58b3216cc1fa85e28adf0b24156892f058e0e8c1d2813714e1130e16381c7059508de14380c314f208dc26145298c6a2842237c7150fb2224417e86d50e221a4a1f0c3e11265050e0c58142875b0eb4050878e827f047409f445fa4fe497221dc3051b290fde0e18ee881034a7403f808113e10e5e0c381852191028e21f90de80a7014c051878686cb223c5b441b5823e06d2133c5fd19cd08de2e58a2e83eb01941fb8836838f04f404282370c3a071c08b807106fa10341338ea3249207d2133c14d027a021411b861d081a1c9c3bb82bf00e211bc49589a8846f01c4133823714b5099e0e38223046e07d60e3813d08a20afc0428b7316d62c940fa8e3710de0dc43f991771695071e09e845b16e2071c11bc397046e0afc08b8115027a10341d288111d4604dc4978a70838f02140388237057e045c09e845b029a10341d2861d0e4e0df45b88ab11d460f6420c8266829b05340e3813d08b601c4558824d86962dc20e3c37b029a04f422882bf010a071c1118d9110ea22641b6824d18962e6c6c8886f0fe62c541408c02849b1d9c12681f5934a07d2126c5cb0c4218220fac9132299071e1b68085029a1d9c15f807106f2486c0fa414d827a134c5ba813d022a045c042837b081a1874316881081c7412c176409181c6229441a8091052e22a209ec14d027a14a20a6c13d1fb205340e3843b06ca117c1268115022e01c40428ab501023a3c0e48eeb01ca1874761828106e23012126c24d027a05340e3836500e20d2c555924f09762ab222fc2bf173a0afc0388085069612ec3db4365827a053404284bb06c910ee042898e838f02144c7824d022a045c7ec813d057e01c404281c70e360dec30e8eeb08763fca0e3cc2b16be2e4c6198983038e224a126c085186202146318071010a2acc15f814d049a04f4042834b16f2117c25d8b7e88bf188c3ce424d810a2e6a0e4c2991d61071e3f99165162a093414b855c829b118409ec455057e021409e860d0c3a03fc30c858106f6072419f856e827b04f415f8455010a117c2b7837b06f20db431481c9029a31946018c5d160e071c5cd414d829a2b6c5c68b9f1732183c326414d8eb231840a68c008c5301c40428c2f154230c45c986811321117e09e807108be0cfc550445f88aa0afc0388085067e299c55981c906fa0dbc55b88b3151d072603880851562299c5598a470c52173410e8bee827b0afc22a8071010a2dc45928a5b16e618a411186191b5e2fbc71b898f10de21c41bd88050f8216041b88ad1027a2d2c0d081c9237a1404373845e8c5b2604751461980e202145b88b2514b626445b9456f8c322cba294c4cf08c10b8e2b782e304c9145e02387e289cf1d4c22b44ab860e397a231c0b12175111632b846a887b103c0304137840e04da1dcc0f510390e761f9844482b308d40ac438d859218b20c7c2c9031d04963ba812481df0454077406780ce36ea1c5c3b90a51085e10e8216865733d4072c08501c908a6114853d0f8e01c44c442ed872e2832167c2c908790ae62b98462854b1d5443c41258dee145a072c0e508aa049415c82ed0976039609282a5055a01c407284df1c0a0b3a072c61d0bfe253c07242ed88b60d92167c071054a0afc45681258c3a0a9415682bf024a01c41ba83590bc9049633a861d0bfe252c20c8771201e0a941ce8071024a046447b42b98c3a))) (q (q (ReplayFast.packedGroup 6 0x11340ea84ed1cca38ac0b68cc0876b14cc296844f08b231221d5c65f00ea0854041858f009a0f8c6d2861d0e0a021c3958e40842b101402641339ba24b4c7014083809a01d4298840d07f2103c70a8dfd195a160c0b6404d809a085403a80830d2e33cc0998d39257220f44298485259d085604180750b1e0b5c099869700ea085466c428f822e324210ac2151032213496184851a0908563ad8cde8107020c03a869719fe013470181331a864b8440c884d2586121471e4133809a020c34b80750a5e14b410a81331c0642cc720828f25c104ce03a86970106013410a8133107a4ae2099c2150266160c16b852f10a6219c84a8e09067a11fc707433d8a5e14b49584215826633cc10a881f06d5085632f852f10a6425468288670c3a1c1405d847f1a1504ce09982151a2104ce09982151c890a3e19e881e842b19642ca8637248631fc2fd8214826704cc050828f1c290cf60e192da851f1964299852f251218dc38285eb0baa108c367883d11220c0434941338b1e0b5a026c697009a04cc327828f1b1e196431b85d50bf61922147c29308fa10d46ee413388fa3442026c697009a04cc6918cd90cbe0a4c4ea8d2e826701d434b80832542005c00980110b3a4a04327852f0a5a1244099833d051e35f496e8d88867b14bc2968cb725ba3302147c52f258e1f544269095051e120471e428f8faa209495c428b8902394a099c53319fe337c64892c70faa1e244128ca725a633e467485ff19e20a3c30f86f90ad1020e2fe869700ea18dc133859d0cbe187438280831a22385404390b11cc9021e297852d23da4b82041c0750d2e099c2ce86430cbe14c419e8cf31ae237f404181331959020e01c827907d2021c07c8082826701d434b82670c86167419e865f2162383c6798d710756382430e8531022e0a2c23584651536153c2928441088613cc2428795026627cc3c68d390976410c18181c3062e0c3457243ab80724b0c42b87dd0e790cf61d583b519f20cf466f43b58076096c6bb8e272586214c40f8cdc8757197c30e87050a5e11fc242838b04b633e471588091a7d0cf6020825a85af4bd495c40db8b1e036c857881b0ab241d2136c3f9095e0b5a12dc3e5259105d685a83cc81df03bc64e827b1b1d03be13b8275198d02ee297852d0a15028e30e873b0a5e07b40fb87330a5a149428f8c79218228da04fc3e5079901d60518e7b00ea027c68e865f0679027e0518e7b0cbe02ec71089d51b3a379411d809f02e902ee29980a31cf601d405d80ef1c9e02dc71c865f19a614b41f38c2f18561154041417581de393c05d8cd3005e01d40518e7b009a1acc02d8e39075601641da92af023e1e42077c0ef1c4236740518e7b0b3a197c67882931bc903be05d8cd300ea028c73d92b91072209432f87fb10320bdc1e98e39121239d205dc11701de01d405d8d9b014639ec2018e750cbe0264265898e817701d4298852d1b9202ec08b809916da131c5b840bb9b3a03bc0518e7b04da100c73a40b7885a10fc05b80bb09661182077cd9d014639ec03a80ef1cea045c32c817481df38e40518e7b0c2a38841f283cd01171e24045407580ea103c669407580ea393c6ce80a31cf603bc71c8db30f3e37941498d1c81df03bc73a8d9d04f200cc2c383e3079a20bc3c487a10fba220c94d884b06862b72077c0751c9e028c94c8e7a80eb028c73d80ef1c4201d473a841107f6165432c8cd31c720bdc414883b19e24b4c6f2407584b634741f1807519a60ff43e68e391bca0f3483e92d280eb03bc7108d9d07c601d46f292d306572094045c819244501d66ce827901de38842c9825b1a3a0f8c0518e7b0c420cac0dc804900b60bf46408075011503be12d8d1d014603bc73d425b9b3a0f8c12d8e2107e2101c71c8e75079a20a441d92b884b7164c6d241d58a5e14b462a40a3814636720e7c58b0781028e12d83f51c4207540e787d50f12209420d8e4f022a0bdc71c80a3087e181430b83e307d60b5c2328e75096214e230bc3f51c4247740e742f78a6614c402c83e7079d073e17b8e75022a163414a81cf1bca00440248c8300b605ac6e442f787ea38840ea83eb10960bbc14a8de5022a02c448d805b05ee4adc08787d11cc10fd614c8d1d009604540e743b5890239821b0c66507e905d68b38fd909b605d20eac1d519a50a2e05b88d483ab075412dc2991a3907560218111039f0a5467a8de4833f14c4609852d0976305a0bcc359225905d6208846a82c30a2c07185ef0ada15d40b98174803f045c0e3801f00e225ca00fc1c7003e01c42699208803f007c0cf82c704ba096c0b083df045a04540858085076a404405f81791b4627cc0ea81cf009d07560b0819f058e097412d83df0962045404283b500e20fd424b81d5120209be1bf852a83ab021430e881082c3067c04283b5022a058429284cf0c3a179c4084161858e0454085819f010a01c4230908506c205841378493061a0c4c0ea4361876a12341b383610ffe20421b3c1f9124206da137c19f010a0ed408a822d02c231b449189a3102e41844cc8810833f0214163810b033e274c2ca8ea2833f3a8c25b819f25ee02141168115081a002c25b86e30dba042c1b3881d06b209ba1b3c2c706fe0c1463684b9181a27344d183668a7740e45e8433d822a1b4a127c659022e16542fe8617067a) (ReplayFast.packedGroup 6 0xf0c68b807519fe29fc00040af8bfa1c9c97840938926000203ac00100ea124c685407580020134679803f00a2345c2cd865f19e233a4969883d10ce0c2405d404d892e0002015c3e502ea1c3a000c04d015e00ac00084811a09000602680af0126336403a80011a2e1624297866d212a215c42687dd1142337c01e8303118e441c0da40af8056456400080750a62124424080af0162032472b8e5b1ca6360c95592c71c7a0f3c3ea40c980ea4b0c42b87dd019a032496c8e64819b000403a8d97258e39c2064cb0100e902c6057802b090212440499159000201d429785311ab235446a48d4d0cda4aac68a8d430d6634fa057c02b09021244049800100ea14bc29680af192e35646a48d4d02224b0c38892ab10a203246a140af805612440578111016200ac2408491000201d4297852d1b06365c6c492c30e224aac4288d7d0193219438081b90a1d02c6088802b09021244202800100ea032472d80b11ca50326181803d0a5e03240da81b9030619aa058c11100561204025807525562c049658e3c815f00ac000807525a233345808cc08127126401540618a6614c4903402b8056018403a80930b1e00d405790a910461f7410540af800201d46c480b11b2d024e0958061009a000403a852f0a5a33cc70d8e0f0e22024c43180ae8127013467980750002386c0308e0f0e2204ac297852d012602be5f0850e812701d40008e1b00c2383c9558e03009a33cc0958869114e4b3403a884d258638243c480011c36018470792ab1c0600ac69c809304da37f2049c5330a6201641ea8559117a0c0c6b8402b82560184026800100ea00ac6798e1b1c1e32b4955826b1c0500ae092812b0ffa0184000802b1cd233040498d4d1b1201040288e4101660ec40e681d702a21272049c00100c239a4095803f00a209ac720402b824a000403a8133007e02c4666800100ea00fc058812b005639c420881971b8604ec2c780931c6a0f6c41787dd02d6365a049c061019a1282015c04300ea00fc05887fd0002096c71a840f00ca024c0c18193033602bc015830102360be2099c12b024a04cc00080751b2e348c64e92bf1c662e2443180651ac61e241ed8d768267000403a8041016235640c78ccc824b01d4030804d0002345c6858b01024a00fc962412b82560454026828e82570184026812b026502c62c780b0825700d40954133822a33ca095c115024b01d42c7804d0002345c68580b18f164afa041c0b3016204ca030c08303c604940308083092a34e403a8d710606010c656802d0a9614bc298852d08fe382484a81b510ae31440c187dd097a231c08a8080824b018404184951a7201d4297847f1c124254428883b08c63744969917f1c05018624a808303aa01840e98125000201d423f812b07ce333495e8cbc825704ac00080751c6a4af40b641d381060184092807503a6076c23f92bd1c79076e092805083a701840ea83e30972000466683e707d638d473884470b66368c0e98ba480c307541f18043022201840c981da83ab152c298852d03aa044420782c9098230ea0eac54b00ea14b4092915f03aa05b41fc8c2e83ab01d4092915f03aa11fc6a441d58de2206423f878905ee32f20b6c47f1c4d049601a803f192d021e088806111ae1344221846081070134679849519b201340008d17007e01d423f92bd1a090146753841a809b01d4298852d042a1624026803b257a42a416b881f10ce4afc0288e3d1ca6152c0958c510e9e12fc2608bf118be0cdc558405180ea0854026803b0b1242a414c881f10ce4afc02880871b11014601d85892152207c43392bf05ae11fc720404d851612040418215009a0a646be404d8516085402680750a6214b4359816d03aa0494628846109fe0144961885110ca4afc248840280a3130425f8e2707b636d412180511cae16642da86c70c72177c248865309f5014629985310b52497c1ea8cbd00a2045c12c412589760004092821500ea14c462987110a2a100e14c8d8883ab1f8425d81d482db20ac429886725864afc14c816c8517073c10a408380ea08542998cab107a219c95f828b1c1e214c9618e09010614bc1fa85210a2a114c43f8c5a87eb14bc298852d25c63142145c533195620f443392bf10a64b0c248828a87b714cc2988e06879f1e24359925f1c4d0eae05085330a5e0f3a10ac001042a386c24c8d59092200dc73481c307550f3e956833c8757000424c8d5900ea12046cb8e5b0606032669092c2800712bc21f83db130e03242a78002842b01d400082151cb64b0c429881f25c1085600092d5000201d4297852d25c2207c433850d038612146ac404d800201342028e1b039f0a646b8416d9b12121c6c140878a5e14b4276854b18a9013602685310a5a020c22681d508f23142041c5330a5e14c496b8c44809b0f8c03a803b22be000472d81cf10321e2402683f91c4d01361f183cd05ee395c2088cbc800301d434b804d07c60854041858f010e000401d8da5076a457c71e90d51cae360c1fc8e27079a1e24322400187c614cc2988d0522be4b0c0008035109e32443fd83fd079e33e2043c0750d2e013410a8083010e163c298840d07f2103c6888cf902da3242043c075009a0854041858f0a6614bc29683ab076a1874382808707ea116c2288c6b08f2261a1fac5fd081e0fe431b85311b9a)) (q (ReplayFast.packedGroup 6 0x125c379848c81271e1423240798e8e1e34027401d803a01e424b80b70126018418a890305a1024e32b82d0803b19fc72e801d00460054394830706e247ec05780b7048e0e8c098842b013a024c18a82b301ee0182049c727017501e605b867f060e365404983711cba08d403c80150c461f9205dc6af1161024e049830714ba1abc3938497016e19fc1838d950e461c7412384d109aa1184222846b00c20e6c3058315088621b205bc6a5060e49941b88330816304640858130815f024c06840a387964382049c67f06fe0ddc1758cbb01250276157828881270ddc03c867f06fe1ca41758015003a091c12882e702ee0df43578093062a0b4404e809f892e0bea049c67f048e0184190834f1229023e18a85bd04ca00742ed40898562412a000c001072d020e00085e880eb00043e7406b80022202030c7230e3a0842026c2bb10b900ae3a6826480130cc43f285b0800f238c3ce40058f3207bc64a400383a203ea000c003000e0fec2d980010b2e178c3328006800700146bb80050002027c0028007000645646fe80010eb6206442692af015d001e0028003000200ac003824b1bf9001e0008483000a00ac71780611aee000c7138009010634fc003804900e24b2a015c02b009a0184000808f00d6395c35e849b1aa101ae04783f900560134030853307d609e403a800984f20fac01a852f0a6201ac1e984891032208c40d884d0f4222142398471001215640448343221501d621f8b6080d738f40358074811f00ac02680610002363c6c180830936348a026c001009a023c2418e08811f013470a80611ae209e42c3808b00020134066408b85fa062c0a4406180c2024c2c2808b193a03bc06e800104ae023a045c0050002022c05180af893634fa051c093000a022c6bb80010e2a1f5442692af013f120c713408b8116000a049c005000638bc0458cc680c3001400180010126125c6fe8d71081e01940308e6f108234e43ee87151c29024e00084971959020e95a83d280c3000c08887fd00c2010c04181a52416134433d84608117044446c408787e2423a035c89b032a106a030c3fd00ca43e2003c48905de058c00140058002120c03083e3009a001400180010a5e14b470483e507ce395c65e80070826044472d8db507b620ac41488671076106c71e818900d606e42868e5280d7103c0434061800a01340158e0900c238f403a806b1b0501d600181150182396c5d2865f014501ae195841a80c300140158003016601848568cbc80c30014026802b1c12360c04582f680a31b8425b402b89060002002c04d000a00040668005255e215c42787bb0ff600ac1f1840d081e0182015c3db1b5614cc29880511c2a00ac2d4818307aa051417e8d7080a300042cb806a80570f6c6d580030a663854653848b1959001600288190f1221349578050800b14bc298802b255e11cc23880050aaa0f041f183e500e9023e24d8c9680eb02c46a8800707863562015c84f0ff600ac028c09f07b6000402880750826126c6944075800635442818dbe80a30bdc0588c968057213c3fd83db05ee00040158051198e328c2cb840d00d71b848984051807e00ac42787fb07b6000c2078051032e36fa028c40f07b6000c0cb80070786370a003c1250001000e047854b00a201d4064803b000214bc296812b000e01ac0e1850d10c6219c426881f255e20841b583bd07c6000c05b80af1c5d000e0288e350006396a035c08f00a202c40648d3f087e0fe480880b702d634a46ac8c9700d6354425d81b2800f01d406480510162000404980071aa202bc6ac882101762062003c075019200ec39d87370a6614bc0f881ed03ee14c429681c30a1a218c43588670fd21e243dd87a5103e0bdc1ed88210eb632342a9855107aa001c00480c5028e04143d387a90fe620143f682ab05e60d54142829c8257014405880c900ea3534099840f02d638ac0158e6502561ff43c4824f10322084734416b881e023c028843f0976375a099c0b11a9a01440648075000233042418e53255e213c42987fb103e0bdc1e988211c56399427c8e688257000417b83db1982104c6dc40bb8f120bdc1ed8c97082634a2049c0c90b0a01d401d83e502ea0f02028c093016201d40008051090604ca028c093016201d4064803b00024ae441e882510ce206402883bd02560f8c05d81258cb2049205dc0c900ea0b5c2c280b11cca0cf46a840938a96023e297852d18aa024c05d852d011e05b40b58b0482db02142968a3282d7030c03a408f8a6614b4624852d18ba02ec5828001011e0fd427b8d0301da43bc0b5408f8a5a02ec5828001084a10fc2be816b244214c42968c51137200041fa86af21160814047416b816201d46ac81c31cd102ee05d80b10a5e07b40fb87330a6214b40498c6d18aa31440d58f7f11c207945588a33045e067c83488130f5e1b6c61784c9024505463338210817714cc297852d18d6147423085330a5a14bc63581ab0162248c05d41338a5e14b47208d43256638f2064c001092e0322095cd591c920eac734412593322922064c0750002032470d859b024a20f495c82671c05049642980010936120c9728d38819b126c69c40c9839e01d205dc3b508cd02c624d800080c30f340308cc680eb000403a849b19b101d600080751032213495784831a0901d60268cf3007e) (ReplayFast.packedGroup 6 0x2b2c73f80c9001a3db47598ff71f5a19b411e805701c2047c1d780a10f2219ca006c3f3093201ac24b803900fa065c24083611b362b2c0648e7f0312063c4f281b108661acc05d84e3001a02a40d78b6e801b06e40e180b71ee2015c2d5866d075e0284271800d048210742fb8f8310823de402b823b0f36003c64381c102360c3c15186b680fb0d8424c8039090201ac24b84a303ea02f403e8f571d2209e4064407d892e0fcc0358481007212641b084a303ea02f473f84c1097603e435980bb0142138c0a0805b016e047c0e181af082e30b455787a300fa03120a0c4e3014219b4238885110761074090c43308c102ee828905304f202ea07cce9f1dde0c0c08f866d0bea1d1205ece7f13ce3c547f98f6d1d663fdc0e1811f0cda11d442b884f10a21eec3d28885107621943a28141030e02f4070c6b31fc102f605084e31ace031420e85110a1a155c03e868f2472174205bcf5b00b6070c0544039890201ac1f984971ea63fbc82e90550cda12641b08f9d20b6047c01c84a308ea215c3ee87148073047c1d78fef007208ec6cd8197200a3ae47748057118e1f5442680e10f0e425480c80a109c2335c827406b83ea0fcc001806a80ef02f437e8cd680d703e41f984991cfe0d842488481092e1acc0d8843300d602dc090805b023e070c05481af030a02842718417136630b414c87a3075a3ad403b80c4830b0a647f14121878e162409082991d5a3d941b48fde816f18341e388cb016e3c340908f16816f02dc7a38e931eb20eec420883d0f36214c14a888d1e56043c96f83591e4632e44a140b78c1a232c1e381211e8a02dc0d241218e2219b42f684e3077620f4412889110a6219c44584a908ee11c428585110c221ad4090821d23c501ae1d78e7f0c1a0f1c0ca88cb1d1a3d4477d8f551a12278c7888f43258e069c08f83030cda08ec2f687d50fba1c2c383925b0fa621340c285a50b4e11d4256885f00d506561d7860d0532279c7f68f691d5e3fc47ee811f0cda17b40508cab107a214c23a84a31b363ea411e91ee81f3124424080f91e920a647f240f9892e120424c8361032a067c07c86b305323f6a07cc3f3092e120424c849106c206540cf80a10bda18344f28e7f05323fac47b8711036210cc20f8841107a20943d288671116031428980f90a7a11ac320861083630fcc1ce8460833f3c3c7a7846f1df102de0cf80b6834b1acc77b419f8aba09e4951843f1d15065e93d85631b4106567f382991e95063e82f80b71f4106267718e9f1dde02dc774407581b201d20bbc2ff0361055e4f0897f02ad05d67bb8f69052a3e720b8c37b058d05b63fa826482d7081c0ff41638ebe06ac2dc409b813611720abca0f14520cb45104003a11e158c6d1800317490106059804b218500ee130875f1b4e21f201ac03b006a01047404149816231f474a41459b46000a099c5410ec218b2074c76f0ec2170200dc8cf0f7d002e0a284d3028a0df4334822d06ee0dfc0a48117058e08cc4cc800b0672123407486dd0036207409985e5213a1ffc4578d9b06cd05261bf81450d4a0df40a3c419067105161be826e826704240bb89388037004400d8a4d091d04ae0d08281055104960b4821f00fa10e2054c14515e202a40958af7024a04cc054412b82561354523412b825602a20a2c1f3015302a40a481570a7a07a45238ad1028a2b6c15f89fd028e0cfc585837b15c505160a48157160e2c243ac814482af2c240548ad102c6052404289fd044e055c2a485410e622c2c1608adb01ae41b43d383710fe64644577415782c602144fe887502fa055c0824163810a27f403f807b15ee1374523415781ae0b0456d40a9815205220aac5d90c91052658484cf1609051e5838b05250621d444c864715a2262c2e6814589a62bda099ca4702570d2c5684125824a1344582412580e227f40958b07024a06fc571412b844e0b04568892915b504961bd8b0b0ece01c44fe922b10ea22642e48646822321bc43a880502fa48ec1ab4087845613443338657000e021404384d502ae130423081110fee448415387e502e2049417d8d9b020e23d422583cb111e40ec27884ef21162652092c04b07c104460428888820f446c0ce408789aa0214083860909821b0c6cd8563010e0bea083c4d108c205541bc865f0cae199400387fd11ea03ec46d82a70b76112c02582fb0ea618c45f240fb810a146207bc4fd1ced033e26b8054815b012c20292cb019e133c0568628800f021407d87790cca001c0258497080a033c26780f70dc9001e042888905f6197c3328007117e03ec08384d709a618c41398bc0800f199435680fb0ef202143fe869f09a6133c23084d711ea026445f80cf000e012c17d410d8dca238c360887c81f7021445f84d3097e366c042860907be158c84782fa81ef1d4447a846081df184c39640dd80be112a066c4970922417205bc03d016d032678a8eff1eb639fc05b8f4c81773f847c980b7918e1f6c33187d5109a0c0c41f90950a0e4262021cce5008643e46c3810d07fd02c617e86e68113089c4ec8e76804702242eb8023013a04c2057c9db0595029622d813c809f0214261401d803a02dc33f83071b2a1ca439187270e3a091c0e381170162045408c810b014a27cc18b849b0906018484580af080a10a40278244815f02142d7875500e2)))) (q (q (q (ReplayFast.packedGroup 6 0x21452d809904920bec38989a90dc23892064cab7018a01ac064836f151e033c28081eb035611ec06580e101ba034c4d440e1810a0314035822f06de11ec06d81ab021e037624d806b06de2a3c11780c5010a079445f8007132a2f8c8aa86550582296c33b8a6721c20a7a06dcabf108d032e0628a7700d61a2c3478711156a296c12480d301960a741db835281a701ac0628a770f02034a067c6eb010a27c411380c514ee01ac3c091f70d161a3c55a80cf01a70b4c16a8a85058247e2067c08513e2089c3b0854510de2014035835301970a044d340c9956e02a490d920110e21f043b0808513e2030c94b81ef04050316035808513e20314558837b06f20db455b80a90eba2a3a062c459010a27c403582c114ce035c025837901520db454788b701261e9a035d2090cca14dc4b986c10d5a25aa018c03100d6114c5b5845916be021450584d10976296c05ec12516d900c60358085006211648ea4031802200c475180010ade2042035c657010a02dc0088491018a258c0648827008e102c1e28099106e0e4c2b2819b0d0a15e4230866700d602f4830891d068e19d2064c0c5016e48240628963080a1184248803109321204000865700060044153844b00ee2042062c499092212040008003010a02dc00880c5058203245ba8a0b16e22c9473b82270746035c43a817d020626740f3836f18da296c2f7801681930b0401884051d46259c3a790ab09bd03163c084910902000432b80850022209c023840b058249ec04c883708c20e4c0dd8623017a1594035828d20c210bc918820106c502f620492810df611840dd85650b3e24b403540b7880a004a00bc385031600e2009c031019e125c47184cf0002126400180110902124426b927d0026005c61780b70115005e18682d311c649f400b80b7231a088460e854110de20144fb830d05a609fc6ef835317f102de18688e30d361df449583790a6a1ce405484fb03520e1c234814d1339005e8c68aa1186a302c111854106f20db40548bfd0a120d443264013899e126424b84d700262f040a4804b185e46340e38c0a802700440008003092e133c24884810d36004c042930900ee27da009c499092e133c26b801300960522009cbcf14ee46345dc892b17560ccc59740118cbe167420283c5002e004c008800313aa02dc23584650a9a02f44e690850c7a17f421792e90dee1c7a05ec59d080a02dc23584d1099e0f1400a84970932000c0188615017a0c34464861d1cba0b3205ec2cd01fe18744648e5d1b52285c5e98bd114ee16dc5c540b7838e01c405b80bb899e482205bc1c700e248242028461021612fc30d40ad92624bda055c77b0d0d029e2b1856d04ba1082050c2f51e0d00d63a4891f063e0c141ca402f806a094c754802f1e1100de4c68f09006e3d82049c7f3100a04aa045cb7115620d1460b40878c6a18cc73340838766156a040c2c106de241203ec8ab118d01ae03280dc80af1b5406d4053845208c4579404ba53a020444f8a5a80831dc43ab4039922615ac7b682931ef100c62038fd90cca101c2cc844906c20f1400984e51332130c3248031085e40ec27886fd118100ce4f492a88063133c984400f828e14aa000c405022a1464000400984220d742eb4001974a00042488481008206ba000c003092e12642488481174a06e4000908f0aca15fc274915921b2003c08a88df070e00240188295203500c60188295202d002675780091ed100c63778174801f423c2b290d90006125c24c849109022e9401880010ace456402581d9001e08340298033022a237c01c836f029220743e48da904f62d7a01cc115041a03041c180390e960d742258da90dd1014e00790d906e60de452087030073083408a8629022a12ec268854d030200e4108865701260b3201cc20d0632084a019c53b10ee02143bf8087099e22fc5e982dd05820dbc4748ea3165d00c6847856509d2012c45a8c850a4a003c86c820d001900260188fe51fe23fb47ee8fb91f6a3f4c1d7811f0cda16a4055823f0e8500065d280090001003622584608013124424c800d0372423c2bf8563090213a424b9159000604540568619117e00246a981891bd600cc377904707d2415a019d05f07d24132004c1fd1596374c8708313210a0c349738008800312640dc908f0afe1204274849722b200e40008e9f1dde3bac75982770ddd00068ac8497093213a42408491007200047f9905b04ea063a000d159093213a4240803904f60ebc24884990372423c2b2857f09d2125c001805705de0dcc52080331eda3fbc6c98ff71fae3ef408f80310a8e19b484c85a900b208fc386870908be1ecc3da8ceb094a014c2b080a70be60002019c03310961f543ec87d70f1222444428e9700b635547ce8f8f0cda20fc34a85a900b20f446e3870d0e121b44313808280af1264847857f09d2125c02b8ff70116016a02bc49909d2125c02b83691ed9015e0588bc080733fa47cb905716263b8a006c04b001a003e08481d910f10036025800f01a1000e1f980030019003e08980d2801b12441f9800d0b3a0f14008801712ae003c32e8388801f054c25886511192032a006c3610932120403584970072003482c9057001e07d4771400f9fd209e47f48f4d1f2e0c0c46387db0cc6050a006c039090201ac1f9849709320d8403e8d9b032e) (ReplayFast.packedGroup 6 0x29604280988117086c834407d81d621141f5903680e3164403e401f934a0dec597400b838e002c03885368017007c038837b00164822013c6d516e9007e04581c7004e007c054850921a6032c0428c18804f007c03881c716ee009c0528a4f068a2bd2013c085004e309a052c01f038e2ddc03880a50f8e021436f854910ea21ec44c8815232e042c60789c12355042e04284511842270491c40e58c9a480443887c10a12392c14b880a804f009c86985090151009e0428c64803f022c00f80268117071c05280710115009e0e3895c80273bac0e48e8e8017043c35388e31176002c087810b02320dfc14880270ee21a9c10886bb06ea2394186837505220dec45d86a7014a01c4042813b16e61a643df80e50ed646340818acd168e140433c400b82ea0dec3b886a70026045c038829102a2002c072900f1b3604540fc911282a304643b8852305221dc4353914506fe0dd40b6402789a60dec3b886a700e2043c14888e3004e05442b79113022a004c08b808506cd043e45d86490df2046425f84d306f6029404281750d3244340878807261105d645d84bf0c92134c1bd80851b360b7c2b78071022a004c08b81b7132d013e1868ddf041e1ada009c405014a013c038801309bd013e02782bf014a01c425f814b115905ae2e485cd16e9026e22e809b0bc1029626780a482bf0bf41788f8282a71aa45aa40d981b207820a8d06b1b02157a0a6c72f0e6a192a0a5c4df000635a2071c6690d4a199432f852702050246235844502a1021e04389551d99021e1f383eb205100ce5b9865f16e6001c07182c109a60df4332836f045e1de4019892b0d3a126c249871718da14fa019c08501320e14043803b064e0bec019849709320242071c36f045e0b04071817b0d7e2332043c66f05ca021c4694149979e285c28d8b8a821f181c19240cd80ca017a063c0ff23a1019641a82991215017e7fb8065081e017c421406583ba41040328f5b00aa066402d80c704ae1f6c3dc8c8c818f103c13b80c680cb103c2e3805f881e459c06681bd00c64024032904d00be060c3c68001021d03360de805b00c64024032904d00be3d6c02a81830f1a09a4058810f019a209c0e1814925de052a087c0b104d2016c0ee904104ae487c3ea90590f5a16b41878311021e1a2439c90ce8297120482c40c7818e417a0a4c58d1d75002e03880850c3a071c005808508a2134c22d80710c1a1f1c35c8123231a48e4608414786322492052c0a500e248220a1c76904ee09d474740dd818a02a206dc0db05fe03720a0c9c5158904de09b813d810a13348ea4137827a0dbc160845308b2199432f88a3026e250c000881113ee2d7a09bc459027a114c451865f0cca13441bc82fb0ade04dc00389a8826f204409b8b5e827b0214068845308b2199432f88a300620bec2b78811010a03444ce890f16bd028e3fa80a2826f07e432d81b6825705dc050883505ea2162047c741011d04263a48108823f0ab415b40b58c02064201bc38b006d029e2b980a680831a94020409d816a0272005c0850015046e0fd81368173081c05c4087810a021a07ec5c301f9044e170863e82131d0440641038ee21c9207fc173070103e6121814a817307ec05c40e185c20c6a004c399062a002206ec2f506023d7a06dc05b05e6043a069c277250e1c52050c17701423c5a067c3d9007503160618a16817f298453185c914b102ee83789c6812f00cc9538b2c811b1d84915406b80d62a4c05d80ce80d702ec55880c5156e01ac559861d0c1e071c4f891a9015208bc06e8a8f0dd644a428081eb06f211ec53b80db012e030465d8a5b011a1fbc3f686911172225445484ea812f038405d8ab1018a2adc0358ab3038e27c48d480a9045e183c06e8a8f0dd644a40f585010356034c53388f103ca025c0af874d10b5025e47880bb1562071c4f8806b1566031455b80dd151e183c37591290a0246a405480d314ce05ac07081eb017e105421380971555038605d8ab1018a2adc0358ab3038e27c48d480a90c1e037454786eb225214040f581ab045e44348cd81af0e921cfc3a582c3090a079206ec0bb1562031455b806b1566071c4f891a906de02a2069c0bb1562031455b806b1566071c4f891a9015222cc1b78a8e81970874284860f122e1cd48ae40bb8176133455040bb818a2adc0358ab3017627c40698a9301960ca2069c0bb13e201ac55980c5156e034c054929f0c1e030c3d88a5a81a7031455b806b1566133c1b78379156a2a3c53b85c90dd61a3c4dd40bb87c602ec09e8a9281770e7c05d40cb8b92133c55a40c5818a02ec06540cfa31a2ac2065cab1018a463454940c586f60312064c6b1018b14dc1be80a9018a030c0e389f0818b0df40548371151e29dc52d8249018a0afc4f880d1253e032413f80cb0f861fbc338860d14ee296c12489a9019e3bc48ab8e8109a6012a067c3010d4a20d2065c37d01520dc406282bf253e034454781a114ee296c12481cb038a14044d483010d4a2432064c1a105361fc43f587c5100a07141798df0818b130c035c08513e201ac0628a7701920dc41be8a8f0152030c1608a6714b6035c140824901261fac14d40c981922ac42678ab7018a29dc55a868f019e032c0428a5b0132012c1248eb4819f032422c8ab081970324558845900d6125c55080c514ee)) (q (ReplayFast.packedGroup 6 0x28c204ec00b142d026e00589f88133002c51e40958016287a049c00b13fd022e0058a3a8113002c4f640878016119a042c00b144901ce0058a1880e303c495183d707b901860af857a80ab002c232401d8582018400e807100e603fc02a407380c21c741d1805b0ee6197c24b82fb0ade0f2c24d8107002e0322038c3a305820df4030877307b200a404f40618cca018426b8061046a0b0432f837100b6058422b807104022dd436a8065906a019444b407180c21354160806106f6197c1b8877306fa08d4067800d21561d5c15c88a480c30dec03082c106e201c41d1837d026e01cc04384df089e197c3b98757010a195c02a80fd05f60efc39080a2810f1dcc086890280e70b041be83a300e20dc43b98085120a0f6417d84bd013101c632f806105820dc409b84910902040c1df84df120a1982030c49906f6197c2d087fd092a42e437a85dd1351016e0148773010a275c0688cbb06ee14942c081d903a20dfc1be80010c6a0bec2eb82b30f6e016c06d896c80b71c740a38060808f021c811902107d23b1a019c65f0de5006600c813700b5006600c84d705d208d4160805f0cca195c3c0804f02e6197c005800d215600d4167821110221b24362804716d2126c24a80ee8033016c00580990cbe190400c866506f201cc0388033000e204200cc0a90032011c0058089145a27bc072833f14460db450a40898032011c8668aa3067e32845e287a706da0b044028bff24522e52023c00b14122b3c8668b628033011c5b4837b00321c6a023c00b0132011c4f78a451552030c1bd871b000e19940a14047867e02241a5878106f6310c360804681131c6c5e480198cca106400c862e80e70de404084de80e31b04160865705d9017e0b9856f02f217ba02dcc0b073e0b1402f8c3300b646343bc80710cca1b94267862a80e3133c19d8aa280bf135c619404f82e6013a025c00b0095016e1cf86c105d1013e01487f6808f19946ba403d80160b4201bc00b08d500b639380d1014100a6207800d81d6003401b80fb005a1994052865f0326066c0cc8457096a031c02380291f563dac18882f3007a0b040388baa807b00345f940298cbe199407d8037014a00b40cc8029007a0bf4027829904e22cba027c43d165d011e7e28f31053240ba01bc03701f6197c02780cd0cbe03ec0528199008e013c1d4803906021b5432f802d01f600dc023804f0cca053c320909b1232207c40d8891110a1a54100868c809f02940cc80eb006e04f4042804f0f1a0abc04e82c706b20dbc6ef80db17a603740a4404f81d600dc08d894f058215d400687390661011e0528199033603ac01b8085008e013c00685790172046c18682c10661013e33280a5033203ac01b80fb005a197c32089e50402026c01c85ab019a1b540d683010ba600a44438891086e12044ee403781d603ec0168665014a04f432f804f00b6080401b82c706f20dec1b68362806f021416080370425016e02780850376003403882c117e5013e04281bb001a029419882c1046a013c0b0828d06e22f8a027c00d06620b0407d802d0cca04f432f808500e608044b28b751186022459240378cbe0ba402284470ae100a617780fb014a04f432f823b001a00a402f858704ee013c18580390326066c24b860311da00dc1d988490fba066c0c984b500b601c64de82c680b72dd413f808500e60b0415782e902ae273c3c685c5231a39dc113894f06be24d45a381110bd61bb43e9404f80be09dc014800d01f6197c042807100b600e4186804f1bbe1b5431a809516ea1de42ed407182ba029202fc02901f61994052865f02ba00f677e82991f4100a600682ef01f600b433280a50306197c09d8093053209c401e845700be0c1c817811d092e00a202fc30d009e02e4157878c807b00b432f866501260a641388293007a04ec00682ef0c82161c045805f0daa1d8c03885ab200204e47fd408b8e2a1f5c44287d910061f6c33187d50ff21eb42c3802d0cbe1994049829904e20bbc05281830c820c1c06985ab0ba61b5c0458497025e4092069c65f053209c40c18c9b1ff9024e00682ef01f600b433280a50306197c21e80931e3e026c06984971e36487c2418f1c81a704ec1778f2302721b540388f1c8127197c33280fb119600b421e803d001a029432080d30b561d8c04983071eb6031c032409385de04ec18684970125034e32f866501f6232c016843d04ae1f6c331803d001a0bbc052818308ae031c67b8f30818f02e41ac809d0f19024e12b87d7110a1f6440187db0cc61f543fc87ad030619042d585d30dae022c796921f09063cba045c03d023a04fc188825507920b6c1a680df0126203c0454045892e0822006c0a502e600b48cf804501c2031c09e8751074e0274886800c818f00b4052912d008a0c1c1d3830f01f6199432f864108ae080404d8831018e27943ef40458cbe199401680a5233e1d0489683a7061e03ec09e80450402026c41880c702420a92063c6650cbe00b405283a701f600c4104404586b2427c011c359004500b603185c7010a0e4c0758085005a018c15681bb19c500b6332865f0d46018c05280850c82115c1d486570cce025441b802d008a00e4085919d1b62031c2d1883100120c1c1f280d3106a1b54253410b8cbe19941d48457014a0b0417483e5106213046cd40eb89ae) (ReplayFast.packedGroup 6 0xb041bc836f045e1c4c0ef81631c861f9426f402180020bec332865f058e0ab4174863100020bec5d285bf0289007e0b7800313ed006e4f28065070a20c436a88c48023004401b8021003608d40b9800d0339006e008878100360064160800b22ce007c6d880350066001c8b3895e8067004400d8781006a0b048b3801f1b6200642308633003a137c73c81670d9601f410888d10066020201ac4971256052a00fce0505f6137c24b86868037199401b8011826e1c64010801b06f20dec0088137174a35bc2a580a909a2459c0258ea3134a0fda00dc011026e006c106831b04721e0c2618023003d006e008815922ce08e409b87830042130c26785e7003e008c18e831b00da152c02a9085015e01dc1b7837109022e9400d80e10069007e4e68054802304dc3c1801f002200fc1ad8bd9056a130a01fc239026e004418989f30566130a008c01f0ade04dc010804d174a00fc24b87ff00220172026c137003e15bc010837d1ade0134029849700020176055811480a712ec00f804d06fa13446cd856f099e35bc8b386310e35013609b8718807f04dc49d803f174a04dc26182b5003e12ec6cd856f00420134087890f02862cb2026c0db0106134403f403f803e12ec6cd802101ba0394070803f009a0d04050404d89b6459c029403f80a2036a00fc4bb1b3604dc010837b06f2034412e801f02e60c4c8b3804d007e038402985e71332040a01fc379026e133c01ad167174a35bc2f380530d023bfc7ab8e91031602ea00fc0d105660de45d2837b1ade0db417784bb1b3615bc09b823900420c3c4f98035062a1b042f38055077220b4026805d16e62dd400f80e50eca3bfc79d8f4d1eae3ccc6fa803f050e0d9402b81270aee028a02ec1370bce2e946b7805d00be30c43408f4d1eae3ccc14385cb024e310c3e5809e80bf043c487405d826e179c070810f00a72e9400d404d892e0c3201ac0d1056608e44f982b50976366c09b8783016a421402a402180421b2c0bf909d1c0a04b40298783047200d4182804d01fa0d6c4824053804205fc36580350121008602e865f026e118416084330042137c11a817300a6017c07784990332199415e402180ba1b0424d802080bb00dc267805c80ff459c025838480bb00dc26884950936121424c89c322ce00bc02e82ef06f60c146b785e722ce012c4c78ee71dda3bac1c787931da5017601b84d1092a12142f38499138601746cd856f22ce07e438d405d8f0608e402a84c3139a01dc0119085014e368c18d40539b3608d48cf912d02121a0c21d4033897e052c1bc8ba522ce0db470282c11b620c8c019402d85e2011a007c02d00d61344007402d805a1334007402d807a302c042800f005a304c0928453182100b625d800e804b00c417d400f801e135401284d7001d009660b80851816306c0078b5300fe0cd407b803717ce009402780a8804b030c042400f804a003c904402596a601ac1a584d31835003e0868085182e089c8b3800f183a1d840468abd0a6e25cc4378875182202dc360880502fa04140f780d7171e00dc17d825d004a4214056811305a648b45fc40258ef21b0430086650049006e483890f0a9602a40e1807c801f135c035803d0036199435282ef0306003a00dc4cf000b134c071801b00a60014570918d15cd00163b8800b0d4a038c4798501005a00140ad866500ba106426b832e80bb150c8698875019a05f406190dd0be1001600290d3230e0332002c0c917761db400240538036134c5e0801b09a600741b880e30016014c57380c912e225bc5d98b3517be086406181a100fe17343d886a102021eac3d387af10661f9c402889d07de0fb40a6803f07860d5c477829510320a0c08e827d00ba1e1a029c09d01c6089c0298adf15922ba4044c07f1c6e173443a8d4f02fa226439a810123560a5c0884053844e014c061808910ea05f408084d7012d022635287711c6e150c5ee8501216d006e269817109ae02fc31a810b05220dec071800b0082006c8c680ed01720224199809481db4634076805317d22d5c1998a9681db2b3457583331485014e0618052817f0dec01e407b80f6027205dc0bb017d020e0768082806b1cfc01a411b8cbe156a038c65f0bf101be0378070811f1d4404741198cbe3f2a076c65f01d904562f388fa806b1d2c01a410d8d560212068c1370985020e32f808280a7068c28285f0805b0344114802d00a503f61d282b500110356266800b822a103c6b7865f248603f4005859501a9002e08a84d31ade197c086865f1ade00f41b8837b0016028406e834101c9002e6b7865f022a00f41bd80fd0f2a1a5c0a183f9010e02bc047800b165d03f632f80fd0985045e0cc9166814302a406180a0822b197c01b40939f5e0a5c783402d844a024a005c00b0059036600580d8812f002c04b410f80164752048c00b01210436005846c81c7002c07140c580160312029c00b00a5037600580dc815f002c057410b8ffa0552021c00b0085041e00586e882071ff447f40ff801608da07ec00b0a5103563fe80d481f7002c42a40f1801623aa077c00b071903ae005821681cb002c4ce40e18016418a06fc00b117d034e005834881a3002c11840cf80162872066c00b142503260058a1a818f002c50540b98016281a052c00b1471028e0058a088143002c51a409f8016))) (q (q (ReplayFast.packedGroup 6 0x4444940278056009c01d402b802e1b3c7ec800b000209c45af402780b600ba003c6cf000d006600c9166803f002c4884017802e133c0174017802e009200dc90705e6011a009c00b00250066268802e802f00bc00b837d16ea3f64268837922ce0034001833f009d005e5ba8fd9005e016c00b804d0005005e5ba8fd9001600047368271218e10f4018860f0031000e0058acb0003000c02d8d6f0ade00f4000801f002e000c2678fd90035007e4308002802f000c02d8001004e15bc01f806500a2115c00f802b002e09dc78a840f007500ae000856f007e01940288811002f00f400f8001004e15bc01f80650006016c01d8f15093600fc2b78001002e0ea400f8fcf0071005e00f803f0002009c2b7806500a2232c001805b0dfe0e1400b883100b200f401d849f1e2a320477f4017807a000c000856f007e019437f849f1b36005c015401f800215bc01f806500a20f8c0168517003d00b61f180010ade00fc0328051000605bc8b38045098e18ea013c001004e00fc2b7802c807f010c001403d899a000a016c49b00c900ae263806a804f0004013802b005a019433f83071b2a000c012801d04720ad41598401026900b606a803d004e00ac33f800300b6133c25d84d122ce00b42cd8c3f0a9a046403888e70d9900b6000802c807b009c001805b000200f2015c00300b600aa01ecd6f00ca00ae4c08359023e2b0a013c00300b635bc01580010ade009c179803880570054015800c805b005c035402b804a0de400184cf13020144000800b01ca028422b85cf0696012c26c806a804f015404980608037204401384568007006c2df806704c6000c01f401b8006017c00740018002009200ac30d01b60032004c4d500d5000e0128001004a000c00e82b3056a1d4c004849b00a2002c408801f002e01ac26a8b5e80130e940318497081e004441b91670eee01e43a480b480032e941bc8000800700b40128753002a000c00583a50746019422b86d5003a0ad4159812900120bbc1bc837b005624ac8a2801a8057002c050804d16ea09dc78a401b8016115c8359119106227dc1c288110b52039401e867d1e2900560018753001616d4012801d00ce0e8c1d282b502520054004c00d001204aa00ac01d056a00941d185b506f20db42068fd90022192401584f502d9000e3a9800b00ca00e4180800d061a000c2da8025003a019c1d183a506da0ad409885db011e02d420040038ea6002c032803906020034001840f0fc6459c031801505c600940088e728007002c3a9845700ca00e41808e7f1022005c02080030035002e005804380b635ba020ce7f0ea6139c032801f00ae0ea2016c0b305b2430c5d28cc9009200941d28379001a002406d400180ba078c11789c300a6000407d84aa80030174028837d001a00044e1804102362654030806d09a213340218145005a00ea036c00d13860174020811b00c20df401784d5009a0d0c035405fa10a0072020c4cf008101760f1800d0002270c029895101b5014e1b78ba48087103c021404189a600ba014cac700b62b02006c00d09a200342678bd3198601aa006cbcf001a06e401480cb0082033c0739186808302740298bcf001a00a48c3800b00822f4c37b8025074a1404396868b0db2172c5974053979e00a43b5800d0372014c5e1918680a701cc47c88710f820314400400d80520094006805301360df40674053801a0094054837d1672003401280a906de0df45da8bcf00ba014c02f8a7d0696134c5e940538112014a006cbcf0e0a02748ba80e7001a017e26a802e801b00941b7800d176222cc5c5400d804a0dbc5d8805d013a003c02f83e30dd603d40128bcf22ea183c38283a31c6e4534099887310e221d431287bd0fda05f444c8647001a030408082a10daa19f2006c50110ee06ac4f981e500d6059409d800d0319017e3758bcf0016025c8b38e3710ea04440be827f020203041c2405d979e089c04e40078b9e001a016c02d1c49016e26884cf099a00941bd80110cc100d67b583011fe900c601880c30069015617e803880a7014c620805509a22aa202acb690696310c02984cf1881014e29e802e800f05ac0038b72809f001c0a0404d800e10c2025c00701fd00fe00380f0807b001c4d2403b800e1a0201bc007162d00d6003808a8067001c63d4031800e2c72017c007006d00a60038bd0804b001c01e401d800e130a00cc9d10131003e0038086801b01ec5974007805e00c40148025001a199400c82c1003a003c003865f09aa26a41b6898110220d8a018c019058200743c08029004a0de4117803b009e26a200cc019005f134c0064019801a1354904400d8cca00340148025001e118407980310022006401980070cbe00ba019d085058d00be96f816e801f114c09b8459001d0086268804a801f1344007806b132e48241a284c516d602f4063400d8cca0034003865f0052007c4088b5f0cbe001c00f84570c8210141fc802f07522374418400d8f2e113c3a9800d0049001e0148007174a000417d80df00420b041bc822f04be270c3f289a88043000417d802108b2113c5d282c7006603e4110805b0182034c09180e90a92036443d81530d520e845bd403380421354456402180020bec332805b0182008409b845300de0b1c15681070cbe18c2010c00105f6199c5d2805b0042) (ReplayFast.packedGroup 3 0x13341264001899a004c00084d5149500060098ad5081e0d2c58c8013006e2b540058001067e001458d860f1d79003e008800e8027001c1b7801d002213340074007800e0072008c0070002273488689b4800f00940088117002e009c00386cf1fb200444e18013004200ba008c02f00b60e8c1d280170d9e004400a8be3132a13448b38497001a005c3678fd9004e12ec00c8023129e1e3c00d4019804e002c0348630802b00bc00b8027000e1b3c7ec837900322e9400f8013031613440354011802e009c00386cf1fb20044058803480230054006836d06f22e941d183a5002e009c00386cf1fb2002c22b82af0562)) (q (ReplayFast.packedGroup 2 0x3c00e4001899a001400084d30065000600084cd000a0034207800b0012183c2068002801b086407584dd01490026002800909a613540144009800a0004266801d097a004c19f800d06da0044004401389a60292004c0c3067e00341bd8c77181231bc0b48008801713345b840098722068403a40058012) (ReplayFast.packedGroup 0 0x25000e1354269800106da26a2000c0010a7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28439 : (runProg 6 (evenMask 217) (s28439,get4 s28439 0) p28439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h38 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,Z7386,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4770 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 Z1853 108),(R (R Z5676 u38 38) u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2738 113),Z6538,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z161,Z3774,Z161,Z161⟩,⟨(R u22 Z1025 22),Z4980,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5887 u82 82),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2952 113),(R Z6714 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4120,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 Z1304 28),(R (R Z5159 u38 38) u102 102),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2348,Z6072,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6900,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z562,Z4456,Z562,Z562⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5308 u84 84),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2542 49),(R Z6210 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),Z7104,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,Z7588,(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4836,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1896 u38 38),Z5731,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6567,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3842,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R Z5012 u38 38) u102 102),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u106 Z2187 106),Z5966,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2997 106),Z6747,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4180,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1392 u92 92),(R Z5208 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 Z2386 106),(R Z6102 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u94 Z3213 94),Z6930,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4554 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5486,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2593 u82 82),Z6234,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3359,Z7170,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z7768,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4908,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),Z5785,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2859,Z6615,Z2859,Z2859⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨(R u88 Z1217 88),Z5052,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6015,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3051 127),Z6784,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4232 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u28 Z1409 28),(R Z5243 u84 84),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6136,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),Z7007,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z686,(R (R Z4616 u38 38) u102 102),Z686,Z686⟩,⟨(R Z1736 u42 42),(R (R Z5542 u38 38) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,Z6286,Z2645,Z2645⟩,⟨Z3452,(R Z7217 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z965 u84 84),(R Z4934 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5813 u38 38) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u104 Z2902 104),Z6671,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z318 15),Z4036,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1262,Z5104,Z1262,Z1262⟩,⟨Z2295,(R Z6036 u82 82),Z2295,Z2295⟩,⟨(R u108 Z3111 108),Z6871,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u106 Z504 106),Z4372,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u94 Z1482 94),(R Z5269 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2524 49),(R Z6170 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7043 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,Z4724,Z715,Z715⟩,⟨Z1817,Z5587,Z1817,Z1817⟩,⟨(R Z2695 u84 84),Z6344,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3500,(R Z7270 u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,Z7397,(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z4774 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1857 104),Z5704,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2745 113),Z6547,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z165,Z3799,Z165,Z165⟩,⟨(R Z1070 u86 86),Z4987,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2168 106),Z5930,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2958 113),Z6722,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4136,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1324,(R (R Z5163 u38 38) u102 102),Z1324,Z1324⟩,⟨Z2364,Z6085,Z2364,Z2364⟩,⟨Z3183,(R Z6907 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u28 Z577 28),Z4464,(R u28 Z577 28),(R u28 Z577 28)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5418,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2546 49),(R Z6219 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z7134,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7602,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z4857,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1918 u102 102),Z5752,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2815 63),Z6580,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3854,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1153 u24 24),Z5020,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2210 u44 44),Z5972,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u106 Z3005 106),(R Z6754 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4198 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1397 28),(R Z5222 u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2398 u102 102),Z6107,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u94 Z3222 94),Z6943,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z646 79),Z4580,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5511,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6254,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,(R Z7184 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,Z7791,(R u65 Z66 65)⟩,⟨(R u22 Z875 22),Z4916,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u104 Z2013 104),(R (R Z5792 u38 38) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6623,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z284,(R Z3982 u84 84),Z284,Z284⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5059 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 Z2276 108),Z6020,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3062 127),Z6809,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4248 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u28 Z1413 28),(R Z5248 u84 84),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6147,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z7023,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4644,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1770,Z5550,Z1770,Z1770⟩,⟨Z2664,Z6291,Z2664,Z2664⟩,⟨Z3460,(R Z7226 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z972 28),Z4958,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u104 Z2081 104),Z5824,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2912,Z6695,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z4052,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1285,Z5112,Z1285,Z1285⟩,⟨Z2304,Z6043,Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z6879,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4392,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1493,(R Z5276 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2528 113),(R Z6176 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z7049 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4737,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R Z2699 u84 84),Z6412,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3517,(R Z7281 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,Z7451,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4813,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1863 104),(R (R Z5717 u38 38) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2774 u38 38),Z6556,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z188 u84 84),Z3823,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1075,Z5002,Z1075,Z1075⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5955,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R Z2986 u42 42),Z6729,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 Z392 104),Z4144,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u28 Z1343 28),Z5178,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6091,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3194,(R Z6913 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4480 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5462,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6224 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3323,Z7144,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,Z7631,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),Z4866,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,(R (R Z5758 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z6592,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1159 88),(R (R Z5025 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2223 108),Z5994,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u106 Z3010 106),(R Z6761 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4208 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1401 28),(R Z5227 u84 84),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6112,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z6968,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4600 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5523 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6264,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R Z7192 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z7815,Z88⟩,⟨Z925,(R Z4922 u84 84),Z925,Z925⟩,⟨(R u104 Z2063 104),(R (R Z5803 u38 38) u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u88 Z2889 88),Z6628,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3998,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6026,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3073,Z6844,Z3073,Z3073⟩⟩,⟨⟨(R u106 Z492 106),Z4332,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1468 u30 30),(R Z5258 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2509 49),Z6159,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z7031,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4688,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1788,(R (R Z5556 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2668,Z6311,Z2668,Z2668⟩,⟨Z3465,(R Z7256 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨(R u28 Z979 28),Z4966,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2104 u42 42),Z5853,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2926 49),Z6703,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4086 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1290 28),(R (R Z5139 u38 38) u102 102),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2338,Z6062,Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R Z6884 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4407,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1530 94),(R (R (R Z5281 u38 38) u84 84) u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2532 113),(R Z6195 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z7066,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4742 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z1845 104),(R (R Z5621 u38 38) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2712 49),Z6436,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3533,(R Z7289 u82 82),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7484,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4821,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1886,(R (R Z5722 u38 38) u102 102),Z1886,Z1886⟩,⟨(R Z2801 u86 86),Z6562,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z192 u84 84),Z3829,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u22 Z1095 22),Z5008,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5960,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z2991 u42 42),Z6738,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4168,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1387,Z5188,Z1387,Z1387⟩,⟨Z2378,Z6096,Z2378,Z2378⟩,⟨(R Z3203 u30 30),Z6917,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4520 u38 38) u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5477 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6228 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3327,Z7162,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,Z7739,(R u1 Z41 1)⟩,⟨(R u79 Z794 79),Z4899,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1996,Z5774,Z1996,Z1996⟩,⟨(R u127 Z2847 127),Z6599,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3877,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1168,Z5034,Z1168,Z1168⟩,⟨Z2241,Z6000,Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6775,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4216 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1405 28),(R Z5234 u84 84),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6131,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z6998,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,(R (R Z4606 u38 38) u102 102),Z671,Z671⟩,⟨Z1712,(R (R Z5533 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6279,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R Z7198 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z7842,(R u1 Z92 1)⟩,⟨Z941,(R Z4927 u84 84),Z941,Z941⟩,⟨(R u104 Z2073 104),(R (R Z5809 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2897 104),Z6664,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4014 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1254,(R Z5071 u84 84),Z1254,Z1254⟩,⟨(R u108 Z2286 108),Z6031,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3092 u44 44),Z6850,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z499,Z4356,Z499,Z499⟩,⟨(R u94 Z1478 94),(R Z5264 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2515 49),Z6163,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z7035,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4704,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1812,Z5572,Z1812,Z1812⟩,⟨Z2678,Z6328,Z2678,Z2678⟩,⟨Z3493,(R Z7264 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z150,Z3763,Z150,Z150⟩,⟨Z986,Z4975,Z986,Z986⟩,⟨(R u106 Z2110 106),Z5863,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2932 49),Z6710,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,⟨Z1297,Z5152,Z1297,Z1297⟩,⟨Z2343,Z6067,Z2343,Z2343⟩,⟨(R u127 Z3154 127),Z6895,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4422,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1538 94),(R Z5289 u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2536 113),(R Z6200 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z7080,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4754,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5654 u38 38) u102 102),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2727 113),Z6448,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,Z7304,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,Z7392,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R Z4771 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1854,(R (R Z5677 u38 38) u102 102),Z1854,Z1854⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z162,Z3793,Z162,Z162⟩,⟨(R u22 Z1031 22),Z4981,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5890,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2953 113),Z6715,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4124 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1308,(R (R Z5160 u38 38) u102 102),Z1308,Z1308⟩,⟨Z2351,Z6078,Z2351,Z2351⟩,⟨Z3175,(R Z6901 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z565,Z4458,Z565,Z565⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5310 u84 84),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2543 49),(R Z6211 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),Z7105,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7594,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4839,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1897,Z5748,Z1897,Z1897⟩,⟨Z2806,Z6568,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z206 1),Z3843,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,Z5017,Z1129,Z1129⟩,⟨Z2189,Z5967,Z2189,Z2189⟩,⟨Z3002,(R Z6748 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z423 1),Z4184,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1393,(R Z5212 u84 84),Z1393,Z1393⟩,⟨(R u106 Z2387 106),(R Z6103 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u94 Z3216 94),Z6931,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4556 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5504,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2594,Z6236,Z2594,Z2594⟩,⟨Z3372,Z7171,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,Z7773,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4910,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2007 104),Z5788,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2860,Z6616,Z2860,Z2860⟩⟩,⟨⟨(R u22 Z261 22),Z3883,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u88 Z1218 88),Z5053,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2273 108),Z6016,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3056 127),Z6790,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4236 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u28 Z1410 28),(R Z5244 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6139,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),Z7012,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,(R (R Z4620 u38 38) u102 102),Z689,Z689⟩,⟨(R (R Z1737 u38 38) u42 42),Z5546,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2647,Z6287,Z2647,Z2647⟩,⟨Z3455,(R Z7218 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z966 u84 84),(R Z4935 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5814 u38 38) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u88 Z2903 88),Z6672,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4040,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1265,(R (R Z5106 u38 38) u102 102),Z1265,Z1265⟩,⟨Z2300,Z6038,Z2300,Z2300⟩,⟨(R u108 Z3114 108),Z6872,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z506,Z4374,Z506,Z506⟩,⟨(R u94 Z1483 94),(R Z5273 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2525 113),(R Z6171 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z7044 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z717 94),Z4732,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1818,(R (R Z5589 u38 38) u102 102),Z1818,Z1818⟩,⟨(R Z2696 u84 84),Z6346,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3505,(R Z7271 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7422,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 Z1859 108),(R (R Z5708 u38 38) u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2750,Z6548,Z2750,Z2750⟩⟩,⟨⟨Z166,Z3810,Z166,Z166⟩,⟨(R Z1071 u86 86),Z4989,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2169 106),Z5938,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2965,Z6723,Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4138,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u94 Z1333 94),(R (R Z5164 u38 38) u102 102),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6087,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3188,(R Z6908 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u28 Z579 28),Z4466,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5422 u38 38) u102 102),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u49 Z2547 49),(R Z6220 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7604,(R u65 Z34 65)⟩,⟨(R u79 Z785 79),(R (R Z4859 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1919 u102 102),(R (R Z5753 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2820 63),Z6587,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R (R Z5021 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2212 u44 44),Z5990,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3006,(R Z6755 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z437 65),(R Z4200 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1398 28),(R Z5224 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨(R u94 Z3223 94),Z6945,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4584,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5512 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6255,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3394,(R Z7185 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,Z7794,(R u65 Z68 65)⟩,⟨Z888,Z4917,Z888,Z888⟩,⟨Z2029,(R (R Z5793 u38 38) u102 102),Z2029,Z2029⟩,⟨(R (R Z2884 u24 24) u40 40),Z6624,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3984 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5060 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 Z2278 108),Z6022,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3063 127),Z6812,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z486,(R Z4252 u84 84),Z486,Z486⟩,⟨(R u28 Z1414 28),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6148,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3254 127),Z7024,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4648,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1783,(R (R Z5551 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2665,Z6292,Z2665,Z2665⟩,⟨Z3462,(R Z7248 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z973,Z4960,Z973,Z973⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5828,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u49 Z2917 49),Z6696,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4054 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1286,Z5116,Z1286,Z1286⟩,⟨Z2313,Z6044,Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z6881,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4400,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2529 113),(R Z6182 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R Z7050 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4738,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,Z5604,Z1834,Z1834⟩,⟨Z2700,Z6416,Z2700,Z2700⟩,⟨Z3527,(R Z7282 u82 82),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7458,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4815,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 Z1864 108),(R (R Z5719 u38 38) u102 102),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2781,Z6558,Z2781,Z2781⟩⟩,⟨⟨Z189,Z3826,Z189,Z189⟩,⟨(R u22 Z1082 22),(R (R Z5003 u38 38) u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5956,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z2988 u42 42),Z6730,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),Z4152,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1381,Z5181,Z1381,Z1381⟩,⟨(R (R Z2374 u38 38) u42 42),Z6092,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R Z3199 u30 30),(R Z6914 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u108 Z600 108),Z4496,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5464 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6225 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,Z7150,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,Z7632,(R u1 Z38 1)⟩,⟨(R u79 Z789 79),(R (R Z4872 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,(R (R Z5759 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6594,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1161 88),(R (R Z5026 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2224 108),Z5996,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3013,(R Z6762 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z447 65),(R Z4210 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1402 28),(R Z5229 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6118,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z6969,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4601 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5528,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6270,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,(R Z7193 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,Z7817,(R u1 Z89 1)⟩,⟨Z926,(R Z4923 u84 84),Z926,Z926⟩,⟨(R u104 Z2064 104),(R (R Z5806 u38 38) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2891 104),Z6659,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4002,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1235,(R Z5067 u84 84),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6027,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3082,Z6845,Z3082,Z3082⟩⟩,⟨⟨Z496,(R (R Z4334 u38 38) u102 102),Z496,Z496⟩,⟨(R Z1469 u30 30),(R (R (R Z5259 u38 38) u84 84) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2510 49),Z6160,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z7032,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,Z4692,Z706,Z706⟩,⟨Z1789,(R (R Z5557 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2669,Z6312,Z2669,Z2669⟩,⟨Z3467,(R Z7261 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z980,Z4968,Z980,Z980⟩,⟨(R Z2105 u42 42),Z5855,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2927 49),Z6704,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4088 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 Z1291 28),Z5144,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2339,Z6063,Z2339,Z2339⟩,⟨(R u127 Z3151 127),Z6886,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4408,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1532 94),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2533 113),(R Z6196 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),Z7067,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4747,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 Z1846 108),(R (R Z5623 u38 38) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2713 49),Z6440,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3536,(R Z7290 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7485,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4822,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1892 u38 38),(R (R Z5723 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6563,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z193 u84 84),Z3830,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z5009,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5962 u82 82),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2992,Z6739,Z2992,Z2992⟩⟩,⟨⟨Z406,Z4169,Z406,Z406⟩,⟨(R Z1388 u92 92),Z5189,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u106 Z2380 106),Z6098,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3208,Z6922,Z3208,Z3208⟩⟩,⟨⟨(R u108 Z609 108),Z4522,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5478 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6230 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,Z7167,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,Z7763,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4901,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),Z5775,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2849 127),Z6600,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,Z5047,Z1174,Z1174⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6006,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3045 127),Z6776,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,(R (R (R Z4218 u38 38) u84 84) u102 102),Z459,Z459⟩,⟨(R u28 Z1406 28),(R Z5236 u84 84),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6132,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),Z6999,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z678,(R (R Z4607 u38 38) u102 102),Z678,Z678⟩,⟨(R (R Z1733 u38 38) u42 42),Z5538,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6280,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z7199 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,Z7849,(R u1 Z103 1)⟩,⟨Z960,(R (R (R Z4928 u38 38) u84 84) u102 102),Z960,Z960⟩,⟨(R u104 Z2074 104),(R (R Z5810 u38 38) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u88 Z2898 88),Z6667,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4016 u38 38) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1256,(R (R Z5093 u38 38) u102 102),Z1256,Z1256⟩,⟨(R u108 Z2287 108),Z6032,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3100 108),Z6852,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u106 Z500 106),Z4364,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u94 Z1479 94),(R Z5265 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2518 49),Z6164,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z7036,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,Z4708,Z712,Z712⟩,⟨Z1813,Z5573,Z1813,Z1813⟩,⟨Z2684,Z6336,Z2684,Z2684⟩,⟨Z3495,(R Z7266 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3764,Z158,Z158⟩,⟨(R u28 Z990 28),Z4977,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u106 Z2115 106),Z5869,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2943 113),Z6711,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,Z4104,Z354,Z354⟩,⟨Z1298,Z5154,Z1298,Z1298⟩,⟨Z2344,Z6068,Z2344,Z2344⟩,⟨(R u127 Z3162 127),Z6897,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4436 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1539 94),(R Z5291 u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2537 113),(R Z6202 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),Z7081,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4757,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1850 104),Z5661,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2731 113),Z6534,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3555,Z7305,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7393,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z4772 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5678 u38 38) u102 102),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z163,Z3794,Z163,Z163⟩,⟨Z1049,(R (R Z4982 u38 38) u102 102),Z1049,Z1049⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5914,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2955 113),Z6716,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4132,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1320 94),(R (R Z5161 u38 38) u102 102),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2352,Z6079,Z2352,Z2352⟩,⟨Z3177,(R Z6902 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z567,Z4460,Z567,Z567⟩,⟨(R u94 Z1549 94),(R Z5311 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2544 49),(R Z6212 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3316,Z7106,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7595,(R u65 Z29 65)⟩,⟨(R u15 Z766 15),(R (R Z4850 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,Z5750,Z1911,Z1911⟩,⟨(R u63 Z2811 63),Z6572,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3847,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1150 u24 24),Z5018,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2203,Z5968,Z2203,Z2203⟩,⟨(R u106 Z3003 106),(R Z6749 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4188,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u28 Z1395 28),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2390,(R Z6104 u82 82),Z2390,Z2390⟩,⟨(R u94 Z3218 94),Z6936,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4568,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5509,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2595 49),Z6242,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,Z7172,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,Z7784,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4911,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2009 104),(R (R Z5790 u38 38) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2881 u24 24),Z6619,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z269 u38 38),Z3885,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1228 88),Z5054,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2274 108),Z6018,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3057 127),Z6791,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4240 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u28 Z1411 28),(R Z5245 u84 84),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R Z2477 u44 44),Z6140,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),Z7013,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4636,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1761 u102 102),Z5547,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2655,Z6288,Z2655,Z2655⟩,⟨Z3456,(R Z7224 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z967 u84 84),(R Z4936 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5815 u38 38) u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6691,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z4044,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1282,Z5109,Z1282,Z1282⟩,⟨Z2302,Z6040,Z2302,Z2302⟩,⟨(R Z3119 u92 92),Z6873,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z512,Z4376,Z512,Z512⟩,⟨Z1490,(R Z5274 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z6172 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z7045 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,Z4733,Z719,Z719⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨(R Z2697 u84 84),Z6347,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3506,(R Z7279 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7444,(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R Z4780 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5715,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2753,Z6554,Z2753,Z2753⟩⟩,⟨⟨Z167,Z3813,Z167,Z167⟩,⟨(R Z1072 u86 86),Z4990,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2170 106),Z5942,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2966,Z6727,Z2966,Z2966⟩⟩,⟨⟨Z390,Z4140,Z390,Z390⟩,⟨(R (R Z1338 u82 82) u92 92),Z5166,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6088,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3189,(R Z6909 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R Z587 u44 44),Z4468,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1553,(R (R Z5445 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2548 49),(R Z6222 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z7142,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7627,Z35⟩,⟨(R u79 Z786 79),Z4864,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),(R (R Z5756 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),Z6588,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1156 88),(R (R Z5023 u38 38) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2214 u44 44),Z5991,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3007 106),(R Z6756 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4202 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1399 28),(R Z5225 u84 84),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6110,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3224,Z6961,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),Z4588,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5517,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6256,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7186 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,Z7796,(R u65 Z70 65)⟩,⟨Z917,Z4919,Z917,Z917⟩,⟨(R u104 Z2061 104),(R (R Z5795 u38 38) u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6626,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z295 u102 102),Z3994,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5062 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6023,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3068,Z6815,Z3068,Z3068⟩⟩,⟨⟨Z488,Z4316,Z488,Z488⟩,⟨(R u28 Z1415 28),(R Z5253 u84 84),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6155,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3255 127),Z7025,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,Z4676,Z702,Z702⟩,⟨Z1786,(R (R Z5554 u38 38) u102 102),Z1786,Z1786⟩,⟨Z2666,Z6298,Z2666,Z2666⟩,⟨Z3463,(R Z7254 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z974,Z4963,Z974,Z974⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6700,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4074,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R (R Z5118 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2326,Z6050,Z2326,Z2326⟩,⟨(R u63 Z3137 63),Z6882,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4404,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1527 94),(R (R (R Z5279 u38 38) u84 84) u102 102),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2530 113),(R Z6184 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z7051 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4740,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5606,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2706 49),Z6420,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3528,(R Z7287 u82 82),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7459,(R u65 Z21 65)⟩,⟨(R u79 Z757 79),Z4816,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R (R Z5720 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2790,Z6559,Z2790,Z2790⟩⟩,⟨⟨(R Z190 u84 84),Z3827,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u22 Z1083 22),Z5004,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5958,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z2989 u42 42),(R Z6731 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4156 u38 38) u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1382,Z5182,Z1382,Z1382⟩,⟨(R u106 Z2375 106),Z6094,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3200 u30 30),(R Z6915 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z602,Z4512,Z602,Z602⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5469,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6226 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,Z7151,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,Z7733,(R u1 Z39 1)⟩,⟨(R u79 Z790 79),(R (R Z4874 u38 38) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1989,(R (R Z5760 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z6595,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1162 88),(R (R Z5027 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2225 108),Z5998,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3024 63),(R Z6763 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4211 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1403 28),(R Z5231 u84 84),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6120,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),Z6970,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4604 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5531,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6271,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3413,(R Z7194 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3704,Z7838,(R u1 Z90 1)⟩,⟨Z939,(R Z4924 u84 84),Z939,Z939⟩,⟨(R u104 Z2065 104),(R (R Z5807 u38 38) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2892 88),Z6660,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4006,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1236,(R Z5069 u84 84),Z1236,Z1236⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6028,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u28 Z3086 28),Z6846,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z497,(R (R Z4336 u38 38) u102 102),Z497,Z497⟩,⟨(R Z1470 u30 30),(R Z5260 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2511 49),Z6161,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z7033,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4696,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1791,(R (R Z5558 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2670,Z6316,Z2670,Z2670⟩,⟨Z3488,(R Z7262 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z146,Z3761,Z146,Z146⟩,⟨(R u28 Z984 28),Z4969,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2107 u42 42),Z5856,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2929 49),Z6707,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4092,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 Z1292 28),Z5147,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2341,Z6064,Z2341,Z2341⟩,⟨(R u127 Z3152 127),Z6891,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4412,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1533 94),(R (R (R Z5283 u38 38) u84 84) u102 102),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2534 113),(R Z6198 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z7069,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4749,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1847,Z5627,Z1847,Z1847⟩,⟨(R u49 Z2717 49),Z6442,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3538,(R Z7291 u82 82),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z7486,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4825,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1893 u38 38),(R (R Z5724 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6564,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z5010,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u106 Z2180 106),(R Z5963 u82 82),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2994 106),Z6745,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4172,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1389 u92 92),Z5190,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u106 Z2381 106),Z6099,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u94 Z3210 94),Z6926,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z612 u92 92),Z4524,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5479 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6231 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,Z7168,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,Z7766,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4903,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),Z5779,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z6607,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,Z5049,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6007,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3049 127),Z6777,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z471,(R (R (R Z4220 u38 38) u84 84) u102 102),Z471,Z471⟩,⟨(R u28 Z1407 28),(R Z5237 u84 84),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2454,Z6134,Z2454,Z2454⟩,⟨(R u63 Z3247 63),Z7005,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z680,(R (R Z4608 u38 38) u102 102),Z680,Z680⟩,⟨(R (R Z1734 u38 38) u42 42),Z5539,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),Z6282,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z7200 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,Z7851,(R u1 Z104 1)⟩,⟨Z961,(R Z4932 u84 84),Z961,Z961⟩,⟨(R u104 Z2075 104),(R (R Z5811 u38 38) u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u88 Z2900 88),Z6668,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z315 15),Z4028,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1259,Z5102,Z1259,Z1259⟩,⟨(R u108 Z2288 108),(R Z6034 u82 82),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u108 Z3105 108),Z6854,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u106 Z501 106),Z4368,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u94 Z1480 94),(R Z5266 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2520 49),Z6166,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3265 63),(R Z7038 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4716,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1814,Z5578,Z1814,Z1814⟩,⟨Z2690,Z6339,Z2690,Z2690⟩,⟨Z3496,(R Z7268 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z159,Z3765,Z159,Z159⟩,⟨(R Z993 u24 24),Z4978,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2135,Z5882,Z2135,Z2135⟩,⟨(R u113 Z2946 113),Z6712,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z364,Z4112,Z364,Z364⟩,⟨(R u28 Z1302 28),Z5155,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2345,Z6070,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6898,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4448,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1542 94),(R Z5298 u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2540 113),(R Z6203 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),Z7097,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4759 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1851 104),(R (R Z5663 u38 38) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2732 113),Z6535,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,Z7330,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z7395,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z4773 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1856 104),Z5703,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2744 113),Z6546,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z164,Z3797,Z164,Z164⟩,⟨Z1063,Z4986,Z1063,Z1063⟩,⟨(R u106 Z2167 106),Z5922,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2956 113),Z6721,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4134,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1321 94),(R (R Z5162 u38 38) u102 102),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2358,Z6080,Z2358,Z2358⟩,⟨Z3182,(R Z6904 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z576,Z4462,Z576,Z576⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5312 u84 84),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2545 49),(R Z6218 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z7596,(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4855,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,Z5751,Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z6579,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3848,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1151 u24 24),Z5019,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2204,Z5970,Z2204,Z2204⟩,⟨Z3004,(R Z6751 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z426 1),(R Z4196 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u28 Z1396 28),(R Z5214 u84 84),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u106 Z2393 106),Z6106,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u94 Z3221 94),Z6937,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4572,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,Z5510,Z1659,Z1659⟩,⟨(R u49 Z2596 49),Z6244,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z7173 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,Z7785,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4912 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2010 104),(R (R Z5791 u38 38) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6620,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3970,Z275,Z275⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5056,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 Z2275 108),Z6019,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3061 127),Z6808,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4244 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u28 Z1412 28),(R Z5247 u84 84),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2478 u40 40),Z6146,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),Z7015,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z693,Z4640,Z693,Z693⟩,⟨Z1765,Z5548,Z1765,Z1765⟩,⟨Z2657,Z6290,Z2657,Z2657⟩,⟨Z3458,(R Z7225 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,(R (R Z4957 u38 38) u102 102),Z969,Z969⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5816 u38 38) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6692,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),Z4048,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1283,Z5111,Z1283,Z1283⟩,⟨Z2303,Z6042,Z2303,Z2303⟩,⟨Z3124,Z6878,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4388 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,(R Z5275 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R Z6174 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z7047 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4734 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,(R (R Z5599 u38 38) u102 102),Z1822,Z1822⟩,⟨(R Z2698 u84 84),Z6410,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3510,(R Z7280 u82 82),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7450,(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z4782 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5716,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u22 Z2768 22),Z6555,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z185,Z3816,Z185,Z185⟩,⟨(R Z1074 u86 86),(R (R Z4993 u38 38) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2172 106),Z5954,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2978,Z6728,Z2978,Z2978⟩⟩,⟨⟨(R u88 Z391 88),Z4142,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨(R Z2371 u42 42),Z6090,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3191,(R Z6911 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z593,Z4476,Z593,Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5455 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6223 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,Z7143,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7630,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z4865,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1922 u102 102),(R (R Z5757 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),Z6591,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1158 88),(R (R Z5024 u38 38) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2217 108),Z5992,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z3008 106),(R Z6760 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4204 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1400 28),(R (R (R Z5226 u38 38) u84 84) u102 102),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6111,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z6965,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4592 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5519,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6260,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z7189 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3699,Z7813,(R Z87 u82 82)⟩,⟨Z922,Z4920,Z922,Z922⟩,⟨(R u104 Z2062 104),(R (R Z5802 u38 38) u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2888 104),Z6627,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3996,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5063 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6024,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3071,Z6817,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z489 106),Z4324,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1447,(R Z5254 u84 84),Z1447,Z1447⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6156,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3256 127),Z7026,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4684,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1787,(R (R Z5555 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2667,Z6310,Z2667,Z2667⟩,⟨Z3464,(R Z7255 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z978 28),Z4964,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2096,Z5834,Z2096,Z2096⟩,⟨(R u49 Z2921 49),Z6702,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4084,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,(R (R Z5129 u38 38) u102 102),Z1288,Z1288⟩,⟨Z2329,Z6052,Z2329,Z2329⟩,⟨(R u63 Z3138 63),Z6883,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4405,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1529 94),(R (R (R Z5280 u38 38) u84 84) u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2531 113),(R Z6194 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R Z7052 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4741,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5615,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),Z6428,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3531,(R Z7288 u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7475,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R (R Z4817 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1885,(R (R Z5721 u38 38) u102 102),Z1885,Z1885⟩,⟨(R Z2800 u102 102),Z6560,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z191 u84 84),Z3828,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u22 Z1086 22),Z5007,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5959,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z2990 u42 42),Z6735,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4160,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1383,Z5187,Z1383,Z1383⟩,⟨Z2377,Z6095,Z2377,Z2377⟩,⟨(R Z3201 u30 30),(R Z6916 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4518 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5473 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6227 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,Z7161,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,Z7737,(R u1 Z40 1)⟩,⟨(R u79 Z792 79),Z4894,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1990,Z5763,Z1990,Z1990⟩,⟨(R u127 Z2846 127),Z6596,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,(R (R Z5028 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2235,Z5999,Z2235,Z2235⟩,⟨(R u63 Z3025 63),Z6764,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4214 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u28 Z1404 28),(R Z5232 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6130,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z6992,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,(R (R Z4605 u38 38) u102 102),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5532,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6272,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z7196 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,Z7840,(R u1 Z91 1)⟩,⟨Z940,(R Z4926 u84 84),Z940,Z940⟩,⟨(R u104 Z2066 104),(R (R Z5808 u38 38) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6663,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4012,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1251,(R Z5070 u84 84),Z1251,Z1251⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6030,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u28 Z3089 28),Z6848,(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R u106 Z498 106),Z4340,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1471 u30 30),(R Z5263 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2514 49),Z6162,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z7034,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4700,Z708,Z708⟩,⟨Z1799,Z5561,Z1799,Z1799⟩,⟨Z2671,Z6326,Z2671,Z2671⟩,⟨Z3489,(R Z7263 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z148,Z3762,Z148,Z148⟩,⟨(R u28 Z985 28),(R (R Z4970 u38 38) u102 102),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2108 u42 42),Z5859,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2930 49),Z6708,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,Z4098,Z349,Z349⟩,⟨Z1296,(R (R Z5148 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2342,Z6066,Z2342,Z2342⟩,⟨(R u127 Z3153 127),Z6893,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4420,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1536 94),(R (R (R Z5284 u38 38) u84 84) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2535 113),(R Z6199 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z7078,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4751 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1848,Z5648,Z1848,Z1848⟩,⟨(R u49 Z2719 49),Z6446,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R Z7292 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z7488,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4827,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1894 u38 38),Z5730,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6566,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z5011,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u106 Z2182 106),(R Z5964 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2995,Z6746,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z415 1),Z4176,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u92 92),Z5192,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2384,Z6100,Z2384,Z2384⟩,⟨(R u94 Z3212 94),Z6929,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z618,Z4542,Z618,Z618⟩,⟨Z1606,(R (R Z5480 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R Z6232 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z7169,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,Z7767,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4904 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),Z5781,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2855,Z6608,Z2855,Z2855⟩⟩,⟨⟨Z244,Z3881,Z244,Z244⟩,⟨(R u88 Z1216 88),Z5050,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6008,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3050 127),Z6783,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z480,(R Z4224 u84 84),Z480,Z480⟩,⟨(R u28 Z1408 28),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2470,Z6135,Z2470,Z2470⟩,⟨(R u127 Z3248 127),Z7006,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z684,(R (R Z4612 u38 38) u102 102),Z684,Z684⟩,⟨(R Z1735 u38 38),Z5540,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2636 113),Z6283,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z7201 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,Z7852,(R u65 Z115 65)⟩,⟨(R Z964 u84 84),(R Z4933 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2076 104),(R (R Z5812 u38 38) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6670,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z317 15),Z4032,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1260,Z5103,Z1260,Z1260⟩,⟨(R u108 Z2293 108),(R Z6035 u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u108 Z3109 108),Z6860,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u106 Z503 106),Z4370,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u94 Z1481 94),(R (R (R Z5268 u38 38) u84 84) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2522 49),Z6168,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3266 63),(R Z7040 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4720,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1815,Z5581,Z1815,Z1815⟩,⟨Z2694,Z6340,Z2694,Z2694⟩,⟨Z3498,(R Z7269 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3773,Z160,Z160⟩,⟨Z1023,Z4979,Z1023,Z1023⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5886 u82 82),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2947 113),Z6713,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4116,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u28 Z1303 28),(R (R Z5157 u38 38) u102 102),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2347,Z6071,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6899,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4450,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1545 94),(R Z5300 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2541,(R Z6204 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3298 127),Z7098,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4764,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 Z1852 108),Z5668,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2733 113),Z6536,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,Z7331,Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28439 ok28439)
