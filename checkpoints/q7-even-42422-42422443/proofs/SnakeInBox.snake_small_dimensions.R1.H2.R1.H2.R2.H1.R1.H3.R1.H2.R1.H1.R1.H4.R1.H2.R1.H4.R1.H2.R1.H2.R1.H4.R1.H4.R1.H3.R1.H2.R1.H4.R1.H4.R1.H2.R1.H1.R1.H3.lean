import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s30533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 9002893916859104002108) (lf 57349)) (node (lf 1564815) (lf 109958679560208) (lf 1564815) (lf 1564815)) (node (lf 936859236700815496) (lf 860264503768612872) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911055) (lf 891789696731217932) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268778631) (lf 3375481) (lf 129755928952906) (lf 10268778631)) (node (lf 1548429) (lf 9150485864056349065240) (lf 1548429) (lf 1548429)) (node (lf 6510223433) (lf 122608700391460) (lf 6510223433) (lf 6510223433)) (node (lf 9150697582724241866934) (lf 882786895388770324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 89620667564060) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 9298275991627431346204) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 909835989198389318) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703804) (lf 12348489764) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 720660063086346376) (lf 109958679560259) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806492703664705601592) (lf 1135007169977909302) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 8707529810309797806088) (lf 7449944167) (lf 7449944167)) (node (lf 3375385) (lf 107763548586026) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1204359) (lf 3195219) (lf 12617220156) (lf 1204359)) (node (lf 123156108116120) (lf 138546787516432) (lf 123156108116120) (lf 123156108116120)) (node (lf 8634058124478159274122) (lf 1044940126038065160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 7231925394598193938444) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 3473791) (lf 16375513180) (lf 13624254603)) (node (lf 11289920815357025861650) (lf 9298275989428408090648) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12470404365078690807826) (lf 882796792805621798) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956185273) (lf 7674692292762348781588) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268876947) (lf 123158389325870) (lf 10268876947) (lf 10268876947)) (node (lf 2039993) (lf 113254932676654) (lf 2039993) (lf 2039993)) (node (lf 12987084341976450596896) (lf 13959299135) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 936857579513495588) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 83565970915344) (lf 14698127515) (lf 14698127515)) (node (lf 13490495621) (lf 1008916274136809536) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 97865662087176) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 8707709977384637136946) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 114362363281476) (lf 4630683653)) (node (lf 56628540203047) (lf 927825091356901400) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315529741) (lf 909832137485139980) (lf 7315529741) (lf 7315529741)) (node (lf 1675405039932162148) (lf 8560136003903971360780) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 85771370446980) (lf 123156241842192) (lf 85771370446980) (lf 85771370446980)) (node (lf 12685090965) (lf 819740901605031964) (lf 12685090965) (lf 12685090965)) (node (lf 134154513055892) (lf 945860937054306354) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980598971) (lf 114359142055956) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 107214598438966) (lf 1677910023) (lf 1677910023)) (node (lf 7010609527555859234970) (lf 1135020364117164078) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 15570108511) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 14093533220) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 1008892084880637968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 138546787516480) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 9002893888271801679880) (lf 8255283307) (lf 8255283307)) (node (lf 3522863) (lf 103366441533496) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 7674755370644922777670) (lf 13355786375)) (node (lf 1908921) (lf 7379535382582227583000) (lf 1908921) (lf 1908921)) (node (lf 131405666967751) (lf 882786897200971796) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023543) (lf 909804096717406220) (lf 2023543) (lf 2023543))) (node (node (lf 10035389073414974177288) (lf 107212584779800) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 7600959364060951412764) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 891820484734795844) (lf 67626072694811) (lf 67626072694811)) (node (lf 68726792364093) (lf 846770192460890148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1253401) (lf 117658683621440) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 9297996782744185028662) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 630578717038575624) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 7305757421183091310630) (lf 3383707) (lf 3383707))) (node (node (lf 221199) (lf 1116992771199516688) (lf 221199) (lf 221199)) (node (lf 44535120437257) (lf 1135017065582559304) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930667) (lf 127552476479496) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178813) (lf 8560226100085774745656) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 548869) (lf 3293511) (lf 891816086486958140) (lf 548869)) (node (lf 2214830097) (lf 113257214492688) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 860280996443275272) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 76971988254732) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13490135177) (lf 3539321) (lf 13959397456) (lf 13490135177)) (node (lf 129754989936780) (lf 9150512885654113337368) (lf 129754989936780) (lf 129754989936780)) (node (lf 6510223377) (lf 114362027737124) (lf 6510223377) (lf 6510223377)) (node (lf 70926621122665) (lf 945837291111481364) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161240211) (lf 1134996726765027356) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 100063074762798) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861148) (lf 108864469696582) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056879) (lf 936852081955274788) (lf 1056879) (lf 1056879))) (node (node (lf 828750302635262088) (lf 113260637323342) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1597507) (lf 981886979388473402) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 9127100424) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 111062083518506) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1044938474623041596) (lf 1597579)) (node (lf 352291) (lf 6862891440528599253016) (lf 352291) (lf 352291)) (node (lf 5436432397) (lf 860268902083624972) (lf 5436432397) (lf 5436432397)) (node (lf 16443662547) (lf 7231952416195958210572) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 10939293742) (lf 1062977062656868444) (lf 13624369291)) (node (lf 16308953267) (lf 900805692213280796) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 882810541734133802) (lf 16309215443) (lf 16309215443)) (node (lf 1121531563521933496) (lf 7453367392674450538516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86321931657349) (lf 136350381572142) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064487979) (lf 7516717102) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564843680) (lf 114355585384528) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1958111) (lf 945866977925742628) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 900803493189845008) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 963883575726948416) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044900) (lf 7674674271766769500168) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 8707746006181656166450) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 115461874925636) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1116976278525034520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7315628045) (lf 12818939916) (lf 7315628045) (lf 7315628045)) (node (lf 16712114419) (lf 7674728317161321299980) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154255887) (lf 13087146000) (lf 3154255887) (lf 3154255887)) (node (lf 103366442500244) (lf 7379535384781250838556) (lf 103366442500244) (lf 103366442500244)) (node (lf 12618104422856248672278) (lf 12348547128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 127553281785876) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175943) (lf 900822190994817082) (lf 3691175943) (lf 3691175943)) (node (lf 9224227823600260169882) (lf 119854284357678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 15839518828) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 16375513124) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 100059182383120) (lf 86322065875085) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 927851481917931592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 7674755336560062316552) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 7453367412465659838520) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13288308806) (lf 13355901063)) (node (lf 32438747488267) (lf 9297996766251510611992) (lf 32438747488267) (lf 32438747488267)) (node (lf 8191291231262545068174) (lf 936853735786283028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896983) (lf 8560226075896518934540) (lf 7986896983) (lf 7986896983))) (node (node (lf 1204243) (lf 89620399128600) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 900805694897848348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 945863686705791044) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 11408850980) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759285257) (lf 123158389325888) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072765) (lf 1008906378532094006) (lf 2072765) (lf 2072765)) (node (lf 7315693605) (lf 7453115184498247565320) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 882796792604295206) (lf 3326217) (lf 3326217))) (node (node (lf 778255) (lf 1116994970222805008) (lf 778255) (lf 778255)) (node (lf 12101532530700077006856) (lf 9150593980134220103758) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13429788193594314408036) (lf 1062924286098636808) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 909830484996472892) (lf 548883)) (node (lf 4362346521) (lf 117655261069328) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 891817738707189768) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242064) (lf 7231871351402665394188) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 2885787659) (lf 3391869) (lf 1044949469739319376) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 9298122867041077215256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843385361) (lf 1564708) (lf 62127843385361) (lf 62127843385361)) (node (lf 113643749955258445950943288) (lf 1098959680723779604) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944596496403) (lf 4295344163) (lf 15944596496403) (lf 15944596496403)) (node (lf 1405189058732695576) (lf 900822184887795758) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778319) (lf 13557555274) (lf 778319) (lf 778319)) (node (lf 974959) (lf 891820483057057828) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 123156241973344) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 1135009369000771642) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 7231889363602151653384) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 127554758180906) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3391835) (lf 891820484533469252) (lf 1089541)) (node (lf 1466531) (lf 8264843990133075312664) (lf 1466531) (lf 1466531)) (node (lf 7315628107) (lf 765688908842614796) (lf 7315628107) (lf 7315628107)) (node (lf 16846315731) (lf 828739303424589836) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944059559947) (lf 89620666875920) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602945163411) (lf 1008892084880785436) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056095482002) (lf 12819185706) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615731) (lf 8707745989688981749780) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268876933) (lf 100066497396790) (lf 10268876933) (lf 10268876933)) (node (lf 32439015923739) (lf 1008916274136809518) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 1044950575089516626) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 1062960569982205988) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569883) (lf 1008889885857349648) (lf 51131384569883) (lf 51131384569883)) (node (lf 98531217821732469624815622) (lf 1135020364117164096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860028488) (lf 103363220307976) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195179) (lf 115460666966066) (lf 3195179) (lf 3195179)))) (node (node (node (lf 882786900221427845) (lf 3195235) (lf 129755526299716) (lf 882786900221427845)) (node (lf 15503515783) (lf 7379517368183718068248) (lf 15503515783) (lf 15503515783)) (node (lf 12249124504285802479628) (lf 76972190040076) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16980582645) (lf 8707745985290935238668) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 734172511369134104) (lf 13892706439) (lf 13892706439)) (node (lf 134153036562580) (lf 900805692213428252) (lf 134153036562580) (lf 134153036562580)) (node (lf 135804116066455) (lf 882810542942093372) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084845) (lf 8707908119275567382548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282175639) (lf 1008908582051905594) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860061) (lf 1117015860944044078) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 127550328922204) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 1099005860212703268) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228692) (lf 117653515911184) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1646665) (lf 9298122893429356281928) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 9002920909869565952008) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 7674737348549831868472) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 1044943972181180486) (lf 13745036271621)) (node (lf 12550758539) (lf 981868287690801176) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 81370236551188) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 129751768203276) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 89620667023388) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 9150548916650155622428) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331803290) (lf 13154115652) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105067245757) (lf 846774590507466788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330428900450345598996) (lf 136352529055808) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 532543) (lf 8265042165009354391606) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 630578720796672008) (lf 15906709733) (lf 15906709733)) (node (lf 3440913) (lf 114360350015526) (lf 3440913) (lf 3440913))) (node (node (lf 1319055) (lf 117653516058640) (lf 1319055) (lf 1319055)) (node (lf 128107132035271) (lf 9298167939321234718810) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 8707908139066776682552) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 8560226102284798001212) (lf 1204357)) (node (lf 6510092321) (lf 123152819290128) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173398212802) (lf 12818907144) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255348851) (lf 7231889365801174908940) (lf 8255348851) (lf 8255348851))) (node (node (lf 5033517067) (lf 3539325) (lf 9003074071839315427408) (lf 5033517067)) (node (lf 63225878470707) (lf 9150593950447406153752) (lf 63225878470707) (lf 63225878470707)) (node (lf 15034097870) (lf 127556167467044) (lf 15034097870) (lf 15034097870)) (node (lf 13872528070710125199416) (lf 93468420816916) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1243006692703223812) (lf 109962102112302) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416639129) (lf 102262098051118) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 111057050501194) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 107758314094628) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 136350381572208) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 9298167921729048674362) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 8707628889501600137224) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 6936804531906789441586) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 909834883042984004) (lf 4630585349)) (node (lf 1315106069256880132) (lf 819738698689396760) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7315529797) (lf 846753702135431180) (lf 7315529797) (lf 7315529797)) (node (lf 2007157) (lf 7453331359479384997900) (lf 2007157) (lf 2007157))) (node (node (lf 1946296333) (lf 10939269136) (lf 1946296333) (lf 1946296333)) (node (lf 16443187379) (lf 6863008536317934354460) (lf 16443187379) (lf 16443187379)) (node (lf 16443285653) (lf 1098983323848310826) (lf 16443285653) (lf 16443285653)) (node (lf 8255135803) (lf 7674755343157132083220) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286293) (lf 927841589735833654) (lf 1286293) (lf 1286293)) (node (lf 103916399648939) (lf 981897974504865838) (lf 103916399648939) (lf 103916399648939)) (node (lf 942115) (lf 1564764) (lf 942115) (lf 942115)) (node (lf 8658034801) (lf 114355383959588) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569877) (lf 85764994203664) (lf 51131384569877) (lf 51131384569877)) (node (lf 113812943986823) (lf 123152819290176) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241481) (lf 7674728314962298044424) (lf 15638241481) (lf 15638241481)) (node (lf 3326251) (lf 8707908135768241799218) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 1098986069003305028) (lf 4765048839)) (node (lf 1908903) (lf 819738702581776408) (lf 1908903) (lf 1908903)) (node (lf 100949364644900102929465358) (lf 105013292859412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2040053) (lf 8560181039900245147660) (lf 2040053) (lf 2040053))) (node (node (lf 44531361898505) (lf 837759151089598488) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508531) (lf 1008892084880932892) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553853078) (lf 12819333180) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558109) (lf 936839987327189028) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12282159239) (lf 109962102112320) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656064114716) (lf 1135043453861691438) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 8929278100447367282850) (lf 1062977062656868447) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 7231925408891845099558) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 136347495284752) (lf 270363) (lf 270363)) (node (lf 57729796874311) (lf 1008916275210747976) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250155) (lf 115457848393736) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 111063023042616) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 936859779342139466) (lf 9740205138888510980100)) (node (lf 1548459) (lf 1134990677303099416) (lf 1548459) (lf 1548459)) (node (lf 5436465169) (lf 105014769303588) (lf 5436465169) (lf 5436465169)) (node (lf 16577880247) (lf 1098955282677727244) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 85766403784732) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 9150593952646429409308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 1044942872669577284) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975724) (lf 846777889042399268) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84122774184073) (lf 1008916278633300040) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564859) (lf 9150512902146787754038) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 7231790284410349322248) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 134151559610406) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 138546787123216) (lf 1564827) (lf 1564827)) (node (lf 114912455598217) (lf 9298276029010826690656) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960527) (lf 8707529812508821061644) (lf 7449960527) (lf 7449960527)) (node (lf 3178821) (lf 107764756545596) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 7453376421863937851452) (lf 90117)) (node (lf 8191210140627507527822) (lf 1117002666804314128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1044945627757707400) (lf 860268901815189512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407344877774) (lf 909804095509135372) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 13490004103) (lf 3424633) (lf 1062960569982353482) (lf 13490004103)) (node (lf 1941693) (lf 9298059816646293913624) (lf 1941693) (lf 1941693)) (node (lf 7583965257) (lf 108864469516324) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 891794094777729044) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 85769423708188) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 100059853537326) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321693) (lf 945864779774967878) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609204256956) (lf 101161244229668) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 828750302635278484) (lf 109964249923656) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 96718788228421268288241696) (lf 9298276005921082507318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 846751500763168776) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 882798991627550762) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335431) (lf 3227987) (lf 127555966140476) (lf 1335431)) (node (lf 1335331) (lf 1135043453861691408) (lf 1335331) (lf 1335331)) (node (lf 5436432453) (lf 1044909887320743944) (lf 5436432453) (lf 5436432453)) (node (lf 7718199347) (lf 7674647252368028483596) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 3506559) (lf 129757942218856) (lf 11476787339)) (node (lf 92487031319406406267060242) (lf 819740897712652316) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12470512451469747699730) (lf 12819152934) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410315284712) (lf 103364025614356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 7516569635) (lf 10537312403) (lf 10537312403)) (node (lf 16711622809) (lf 117653516058670) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668560) (lf 13960208464) (lf 140752589668560) (lf 140752589668560)) (node (lf 2056383) (lf 13288128548) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 819738698689216528) (lf 12550627475) (lf 12550627475)) (node (lf 15369543813) (lf 109958679560256) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642343) (lf 801715506637062152) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 7453367409167124955186) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 936856480807256132) (lf 4630814725)) (node (lf 56628003266567) (lf 981868287690653720) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315628101) (lf 909804096918732812) (lf 7315628101) (lf 7315628101)) (node (lf 1675407238955417700) (lf 8707709956493916209164) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1171471) (lf 123158389325840) (lf 1171471) (lf 1171471)) (node (lf 16443220153) (lf 9150404801462079504412) (lf 16443220153) (lf 16443220153)) (node (lf 134154513055892) (lf 12819251250) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315739) (lf 936830092528189460) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 1116992774085738550) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 1008923970718318638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 15838576703) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 753700) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 85769423388688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 1135043453861691456) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 108860778528776) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 846777891189915704) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 111063962566726) (lf 11208351879)) (node (lf 1908873) (lf 8043618169236979400728) (lf 1908873) (lf 1908873)) (node (lf 114912858267791) (lf 891817739512496148) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147507) (lf 8707773006888699510796) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035389081661512728588) (lf 900827138058944536) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 7896107269240841109532) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 909834889686761540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 882798990016725028) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13745439023113) (lf 119857706909760) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 900819985864589366) (lf 12685107357) (lf 12685107357)) (node (lf 7047258149) (lf 6567671468958578475016) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 103365233573926) (lf 3211529) (lf 3211529))) (node (node (lf 778267) (lf 1135007169977434128) (lf 778267) (lf 778267)) (node (lf 57729259970569) (lf 9298276015816687157320) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194667) (lf 129751499767816) (lf 7584194667) (lf 7584194667)) (node (lf 3244349) (lf 8707800052675719594040) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 90119) (lf 3342663) (lf 8707755018878469062716) (lf 90119)) (node (lf 4362346525) (lf 1117005965339246608) (lf 4362346525) (lf 4362346525)) (node (lf 6107553867) (lf 860285394489851912) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695761) (lf 1044912086343516172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 900803497552822404) (lf 3187075) (lf 127557308317776) (lf 900803497552822404)) (node (lf 25841409253391) (lf 9298086838244058185752) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 114355585286180) (lf 7583965201) (lf 7583965201)) (node (lf 66528306077753) (lf 9932406804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 1134992876326379548) (lf 14161436819) (lf 14161436819)) (node (lf 1405158271937331224) (lf 1116992771199516718) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 794719) (lf 108858027245638) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 12616957988) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 1117005970372755534) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1008908577555349562) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1062924286098178056) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 9002920928561263624234) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1062952873400959036) (lf 1335443)) (node (lf 417827) (lf 702645109048705048) (lf 417827) (lf 417827)) (node (lf 6241738821) (lf 105012755988492) (lf 6241738821) (lf 6241738821)) (node (lf 16443662515) (lf 7453313345080875483148) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 123156241842243) (lf 1099005860212703324) (lf 13624500363)) (node (lf 12550824083) (lf 927827290380156956) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 882798991828877354) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315186360) (lf 107762072190996) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537345173) (lf 136352529055790) (lf 10537345173) (lf 10537345173)) (node (lf 33539064422427) (lf 136347495432238) (lf 33539064422427) (lf 33539064422427)) (node (lf 843877) (lf 14094426194) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 13556596772) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 927825091356721168) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 1008919572671742016) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040712) (lf 101164197019656) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211559) (lf 9002893911361545863218) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 8707809066472044118084) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 1134990677302951960) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285802479684) (lf 9396019212) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16980549875) (lf 107761535320076) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301739535) (lf 136350381572112) (lf 5301739535) (lf 5301739535)) (node (lf 134153036562610) (lf 8264979100320919928860) (lf 134153036562610) (lf 134153036562610)) (node (lf 12618104422856248573974) (lf 12819300408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 129752305074196) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 927843788759089210) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 1117012562409111598) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 16376127604) (lf 1892547) (lf 1892547)) (node (lf 141304157634784) (lf 127550328897572) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 88521223348365) (lf 102258474074128) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 8043744296414825070664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 111059801817096) (lf 16040960235) (lf 16040960235)) (node (lf 3326259) (lf 7674728341350577111096) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 127556637229126) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 900803493190172696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092566125297806) (lf 945860935041040404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798647) (lf 8707800028486463782924) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 107212585173016) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 9150485866255372320796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868874) (lf 945863680263340100) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852565098911132447113276) (lf 93464662720548) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338296188937) (lf 10939662400) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980091037) (lf 100063074844726) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 7674476113383164837896) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 8707745999584586399782) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614215221262) (lf 1135009369000722448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912455614661) (lf 1117005965339525198) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980484331) (lf 1098953083654471688) (lf 16980484331) (lf 16980484331)) (node (lf 3375425) (lf 129754720993336) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 8707773033276978577468) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 1117010363385823248) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439435) (lf 891787499385962504) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323209296) (lf 7674593209172499939340) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5033271307) (lf 3416479) (lf 1062963868517236816) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 8265123213309972791320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 778276) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259515448) (lf 7231871355800711905300) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15944596496389) (lf 10939269166) (lf 15944596496389) (lf 15944596496389)) (node (lf 1515703) (lf 927843783054671918) (lf 1515703) (lf 1515703)) (node (lf 1843423) (lf 13556768842) (lf 1843423) (lf 1843423)) (node (lf 909407) (lf 909834881834975268) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 123158389456992) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 900822187572265018) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 7453250292487068925960) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 129753781469226) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3490139) (lf 8707755023276515573828) (lf 872488965)) (node (lf 160531180961796) (lf 702645112269930520) (lf 160531180961796) (lf 160531180961796)) (node (lf 6241738765) (lf 860285394758287372) (lf 6241738765) (lf 6241738765)) (node (lf 16846315699) (lf 8707691942095406694412) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957195) (lf 13086605328) (lf 1140957195) (lf 1140957195)) (node (lf 8929061901273685835922) (lf 85769423536156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443400389) (lf 105014769713194) (lf 16443400389) (lf 16443400389)) (node (lf 8389615723) (lf 108861583835156) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253525) (lf 107214598045750) (lf 1253525) (lf 1253525)) (node (lf 67623924949035) (lf 109958679560238) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 1044950569250971730) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 1098989367538040868) (lf 8658067569) (lf 8658067569))) (node (node (lf 18143888187405) (lf 83570400100368) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 1008923970718318656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 846751502910849032) (lf 16712016103) (lf 16712016103)) (node (lf 3244331) (lf 11946131506) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3228003) (lf 134153572876356) (lf 1105927)) (node (lf 1035927981061849222) (lf 7600878297068635340824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285802430476) (lf 1044940126306500620) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16980582645) (lf 9002893890470824935436) (lf 16980582645) (lf 16980582645))) (node (node (lf 113259295359110) (lf 89620398587928) (lf 113259295359110) (lf 113259295359110)) (node (lf 1499191) (lf 927827290380304412) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 882808887433527356) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084829) (lf 765703198936973348) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14429659287) (lf 102265521045562) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311901) (lf 1135030259721961518) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 129749620613212) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 1099008059235991588) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228684) (lf 119852807602192) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 44535120453701) (lf 8265123239698251857992) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 114358336749576) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 108863999754296) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133315338245) (lf 3506545) (lf 1062958370959097926) (lf 40133315338245)) (node (lf 15772115115) (lf 1008889885857677336) (lf 15772115115) (lf 15772115115)) (node (lf 5436465225) (lf 1044940126843371540) (lf 5436465225) (lf 5436465225)) (node (lf 16712130775) (lf 134149814779916) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422740499) (lf 819744752848519196) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418983) (lf 8265123215508996046876) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 107764958068804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 882803388063301668) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428896601853558792) (lf 138549404860480) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516155) (lf 900819988549009462) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 8559919828922833928200) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 11140825126) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 123151745286160) (lf 1564833) (lf 1564833)) (node (lf 114912455614601) (lf 9298276025712291807322) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584211051) (lf 7453151215494289850380) (lf 7584211051) (lf 7584211051)) (node (lf 3506497) (lf 9003074058645175894072) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 8707800054874742849596) (lf 1335429)) (node (lf 10805813401) (lf 1117015860944044048) (lf 10805813401) (lf 10805813401)) (node (lf 981897982089117834) (lf 9127583752) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 7305676342096147333132) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 3359103) (lf 14093615186) (lf 9597722763)) (node (lf 11289668611578869858322) (lf 9298167903037351002136) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15034097864) (lf 127550328922148) (lf 15034097864) (lf 15034097864)) (node (lf 136905775554793) (lf 7231925398996240449556) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243008891726479364) (lf 109964249595950) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622839) (lf 1116994970222805038) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 1062960575552520266) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 1044942872669356068) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 136352529055856) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 1135009369001164858) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 6936777487219280986120) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 101167015591986) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3293533) (lf 8560199085085080240196) (lf 1409392645)) (node (lf 1315106069256880132) (lf 837753097467314200) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436383245) (lf 882810539720867852) (lf 5436383245) (lf 5436383245)) (node (lf 68727597867123) (lf 7674692288364302270476) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887580933094851559428) (lf 4496818192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685041813) (lf 819740898383806492) (lf 12685041813) (lf 12685041813)) (node (lf 16376283332) (lf 882810542271004722) (lf 16376283332) (lf 16376283332)) (node (lf 16980599027) (lf 111060607123476) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220741) (lf 963870386754863158) (lf 1220741) (lf 1220741)) (node (lf 103916399648923) (lf 1008919572671741998) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 778332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 1044949469739221028) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569869) (lf 837755296490422288) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023060679) (lf 1117015860944044096) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016073) (lf 107761266884616) (lf 16712016073) (lf 16712016073)) (node (lf 3359023) (lf 7231970454783723536440) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 8707908145663846449220) (lf 9597689991)) (node (lf 12416508041) (lf 9150404799263056248856) (lf 12416508041) (lf 12416508041)) (node (lf 100949364644900102929432590) (lf 860290892853379092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549861) (lf 8707754992490189996044) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143082815497) (lf 83567178965016) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772698647) (lf 85769423683612) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 103360469106748) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 11140382756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 109964249595968) (lf 14429642887) (lf 14429642887)) (node (lf 1423205656265465884) (lf 837769590544482358) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1876069) (lf 1099005865245966440) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 6936804525309719674918) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 138546786975760) (lf 270359) (lf 270359)) (node (lf 44535120453641) (lf 9150593976835685220424) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 945830694713180168) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 8707773031077955321912) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143286557491204) (lf 3309941) (lf 8707800062571324244042) (lf 9740205143286557491204)) (node (lf 1400973) (lf 7600959361861928157208) (lf 1400973) (lf 1400973)) (node (lf 62128917192783) (lf 122606955348004) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 8707908114877520871436) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 107212853215260) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 9298167905236374257692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 1062957277017636932) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 882806686598234148) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88520954912905) (lf 1008916280780783688) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564855) (lf 963870383332311094) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 7453151213295266594824) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 101166478721066) (lf 3195157) (lf 3195157))) (node (node (lf 1826971) (lf 927851479636181008) (lf 1826971) (lf 1826971)) (node (lf 128106595131529) (lf 1135043453861691504) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 828739301008506892) (lf 7449927727) (lf 7449927727)) (node (lf 3195205) (lf 882808887232200764) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 7674737350748855124028) (lf 155653)) (node (lf 1318945) (lf 1135017065582231568) (lf 1318945) (lf 1318945)) (node (lf 1044949476249747592) (lf 666607518017028104) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129856946281) (lf 936825693676011532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268778629) (lf 3449251) (lf 8707908148962381332554) (lf 10268778629)) (node (lf 1941645) (lf 8265069170114444247064) (lf 1941645) (lf 1941645)) (node (lf 5436416017) (lf 111063492804644) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393833) (lf 909808493555646484) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161207443) (lf 107212853608476) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 900819985864507438) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 13289119814) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 1062950674377408548) (lf 1056891) (lf 1056891))) (node (node (lf 828746454143238280) (lf 1117002671837872200) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806492703664705601568) (lf 900822184887844922) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 882780298319003656) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 8560172049193664806954) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3277139) (lf 129754989428796) (lf 1204363)) (node (lf 303139) (lf 702645107840745496) (lf 303139) (lf 303139)) (node (lf 6241787979) (lf 1062954524547579912) (lf 6241787979) (lf 6241787979)) (node (lf 16577896691) (lf 97865930522636) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 3539327) (lf 134155988795496) (lf 13624270987)) (node (lf 12550856883) (lf 837755296490569756) (lf 12550856883) (lf 12550856883)) (node (lf 12470512453668770955282) (lf 11140849702) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9445854497302812360888) (lf 8560136008302017871892) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312403) (lf 10939662382) (lf 10537312403) (lf 10537312403)) (node (lf 16711622809) (lf 119852807749678) (lf 16711622809) (lf 16711622809)) (node (lf 123709957996704) (lf 13959422032) (lf 123709957996704) (lf 123709957996704)) (node (lf 2023663) (lf 1044943972181000228) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 837753097467133968) (lf 14698111123) (lf 14698111123)) (node (lf 1026930679425286276) (lf 1117002666804314176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 8707664918298619166728) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 107764085456946) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 8560226106682844512324) (lf 9463472261)) (node (lf 56628540137479) (lf 1008889885857529880) (lf 56628540137479) (lf 56628540137479)) (node (lf 6241689613) (lf 945860934504169484) (lf 6241689613) (lf 6241689613)) (node (lf 1675407239156768868) (lf 7305793435686459179020) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1140973579) (lf 10939662352) (lf 1140973579) (lf 1140973579)) (node (lf 16443187349) (lf 9297978754052024352796) (lf 16443187349) (lf 16443187349)) (node (lf 16376168596) (lf 11946156082) (lf 16376168596) (lf 16376168596)) (node (lf 16846315707) (lf 8707800032884510294036) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 1116999922186387510) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 117655261069358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 15839256684) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 15570108452) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663780156267462668) (lf 1116978477548142608) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023044231) (lf 8043708267617806041160) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742763) (lf 891787499184635912) (lf 7315742763) (lf 7315742763)) (node (lf 3195187) (lf 8560136028093227171896) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 114362497499206) (lf 13355835527)) (node (lf 127555698213000) (lf 837753101091291160) (lf 127555698213000) (lf 127555698213000)) (node (lf 131405532717255) (lf 909832138022010900) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 114358605185036) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035389081661512728584) (lf 1008895936929988632) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 65424633258007) (lf 8043681221830785957916) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 909834883244310596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 909820588183601188) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759301641) (lf 119859854393408) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091067) (lf 927841584031465526) (lf 16980091067) (lf 16980091067)) (node (lf 7852630117) (lf 7231754255613330292744) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 7453367402570055188518) (lf 3260681) (lf 3260681))) (node (node (lf 188431) (lf 102258876825616) (lf 188431) (lf 188431)) (node (lf 57729796874249) (lf 8043744299713359953998) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930661) (lf 134149546344456) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277117) (lf 115461069619256) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155655) (lf 3424585) (lf 7674755365147364638780) (lf 155655)) (node (lf 6509830173) (lf 1135020364117164048) (lf 6509830173) (lf 6509830173)) (node (lf 7181393995) (lf 882810539452432392) (lf 7181393995) (lf 7181393995)) (node (lf 111225898279995991999184976) (lf 1062926485121433612) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1138699) (lf 3219847) (lf 129756331606096) (lf 1138699)) (node (lf 61026049810471) (lf 963853890657894424) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 122609505796132) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926621024313) (lf 81370034765844) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 7748434236364146507923) (lf 100066497314862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058732695606) (lf 1135007169977434158) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778331) (lf 1044943978019749958) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 103360267517988) (lf 1007735) (lf 1007735))) (node (node (lf 1946378259) (lf 117658683834454) (lf 1946378259) (lf 1946378259)) (node (lf 581699) (lf 102262098100282) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 114360618450986) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3490135) (lf 8707908141265799938108) (lf 1597587)) (node (lf 1368227) (lf 7379400274593406222360) (lf 1368227) (lf 1368227)) (node (lf 7315480645) (lf 76972189581324) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 7674674273965792755724) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 10939662403) (lf 9003074085033454960744) (lf 7453250302387237781643)) (node (lf 16308986035) (lf 963856087935991836) (lf 16308986035) (lf 16308986035)) (node (lf 16309248211) (lf 909832139498405930) (lf 16309248211) (lf 16309248211)) (node (lf 1153058410180968632) (lf 882786896999645204) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537345173) (lf 138549404860462) (lf 10537345173) (lf 10537345173)) (node (lf 67624059232299) (lf 138546787123246) (lf 67624059232299) (lf 67624059232299)) (node (lf 876645) (lf 14093639762) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 111056849027108) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 963853888912556048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 113257214492736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 8560117987306438590472) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309863) (lf 7748569357542543196210) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13154091076) (lf 13221601413)) (node (lf 12282290311) (lf 6863008534118911098904) (lf 12282290311) (lf 12282290311)) (node (lf 12249052440094292082700) (lf 14966423564) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16980549875) (lf 882782498953134092) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301985295) (lf 138549404860432) (lf 5301985295) (lf 5301985295)) (node (lf 134152768077972) (lf 837755300114546716) (lf 134152768077972) (lf 134152768077972)) (node (lf 135804116164807) (lf 14966784056) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 134150351650836) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893331) (lf 963872585778118714) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026781) (lf 1135026961187029038) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 16375513183) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 134148203970596) (lf 3162371) (lf 3162371))) (node (node (lf 6936696433977169445004) (lf 4295344144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466154191170060422) (lf 8265105225299742343240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 909801897694150664) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 107764488110136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 129755660517446) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 927825091357048856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125265038) (lf 12819005460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986667575) (lf 9395994636) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 1116982327987077144) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 9298059818845317169180) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 13153894463) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 114852675792886373586534460) (lf 1044928579017981988) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84626873552489231146975240) (lf 13087146048) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091037) (lf 1116992771199598646) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 7748263089678137262088) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 9002893904764476096550) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 109955995140112) (lf 1319067) (lf 1319067)) (node (lf 128106595147973) (lf 1008923971792142422) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484325) (lf 8707908112678497615880) (lf 16980484325) (lf 16980484325)) (node (lf 3408193) (lf 134152767569976) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 114361826410556) (lf 1106053)) (node (lf 4362346513) (lf 1135024762163740688) (lf 4362346513) (lf 4362346513)) (node (lf 129206509461643) (lf 909832137216704520) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132188991568) (lf 91268860657676) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5033287691) (lf 3441021) (lf 1098992666073071696) (lf 5033287691)) (node (lf 1466419) (lf 9298140881439586730008) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 12818546724) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496543863466164280) (lf 7231889370199221420052) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182728842672787832836) (lf 4496818222) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639129) (lf 963872580610506798) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 14966931530) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 936856480001851428) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 1117015863829921888) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 9150485882748046737466) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 93467615510536) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 1098971775352143914) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 7674755369545411149892) (lf 1409359877)) (node (lf 160535408844834) (lf 9150287705672744402968) (lf 160535408844834) (lf 160535408844834)) (node (lf 7315480589) (lf 860288693293219852) (lf 7315480589) (lf 7315480589)) (node (lf 16309182643) (lf 7231970430594467725324) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946263563) (lf 100066497314832) (lf 1946263563) (lf 1946263563)) (node (lf 12685090995) (lf 1116978477548290076) (lf 12685090995) (lf 12685090995)) (node (lf 14161584277) (lf 93464864456746) (lf 14161584277) (lf 14161584277)) (node (lf 8389615707) (lf 891794096254402580) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312389) (lf 900819991971561526) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 1117002666804314158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843843) (lf 1062964968028889170) (lf 843843) (lf 843843)) (node (lf 8658067553) (lf 945870276460675108) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537050976269) (lf 1116976278524854288) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 119854284357696) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257865) (lf 8707709954294892953608) (lf 15638257865) (lf 15638257865)) (node (lf 3260715) (lf 127555295051826) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 1044942872669552708) (lf 2617319431)) (node (lf 1515687) (lf 7896026202248525037592) (lf 1515687) (lf 1515687)) (node (lf 1695823) (lf 1062926485121916940) (lf 1695823) (lf 1695823)) (node (lf 16712114405) (lf 108861046964236) (lf 16712114405) (lf 16712114405))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 963856087936139292) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 909830485197799484) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732019261) (lf 882796790993436708) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282159251) (lf 107214866874426) (lf 12282159251) (lf 12282159251)) (node (lf 1423172670715281436) (lf 136347495825454) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990851) (lf 134153237332060) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 7231889380094826070054) (lf 3252619) (lf 3252619))) (node (node (lf 846763051944411276) (lf 123151745138704) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259987013) (lf 981894677446475848) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 936823495458422792) (lf 16040943787) (lf 16040943787)) (node (lf 3211577) (lf 8560181064089500958776) (lf 3211577) (lf 3211577)))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 8707908146763358076998) (lf 40133852274697)) (node (lf 15771984011) (lf 83570400428056) (lf 15771984011) (lf 15771984011)) (node (lf 6510223439) (lf 1062954525352886292) (lf 6510223439) (lf 6510223439)) (node (lf 16712130743) (lf 1044912086343974924) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 837759151358033948) (lf 3422773267) (lf 3422773267)) (node (lf 135801968418967) (lf 9298140883638609985564) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321755) (lf 107758515617860) (lf 6510321755) (lf 6510321755)) (node (lf 141304224719037) (lf 936846584397053988) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330428900450345598984) (lf 138546787147840) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516151) (lf 9150485880549023481910) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 8707493781512778776584) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 127554489745446) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 7516717072) (lf 1269911) (lf 1269911)) (node (lf 128106595147913) (lf 1117015860944175200) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211023) (lf 7674512144379207122956) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 7453367414664683094076) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 9002947960054632546364) (lf 1597573)) (node (lf 15100813469) (lf 1135030259721961488) (lf 15100813469) (lf 15100813469)) (node (lf 1053955576127045770) (lf 105012488011784) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 93467883945996) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 3383707) (lf 15570108508) (lf 10403029131)) (node (lf 11289920815357227327522) (lf 1116976278525575192) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728595) (lf 127558314950692) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 7674647256766074994708) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243008891927830532) (lf 119857706909742) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 136901614297241) (lf 1135009369000722478) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695200) (lf 1062960569982378058) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 1062957271447273508) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 138549404860528) (lf 10537361547) (lf 10537361547)) (node (lf 11953940559313576148996) (lf 9298276008120105762874) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 7231925392399170682888) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 7305757427780161077298) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3342685) (lf 8707773037675025088580) (lf 2483134469)) (node (lf 1368103) (lf 83567179055128) (lf 1368103) (lf 1368103)) (node (lf 7315628113) (lf 882782499154460684) (lf 7315628113) (lf 7315628113)) (node (lf 13724936103172250681444) (lf 103363488743436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246859) (lf 13086752784) (lf 10537246859) (lf 10537246859)) (node (lf 16443220147) (lf 7379517370382741323804) (lf 16443220147) (lf 16443220147)) (node (lf 14094467220) (lf 891817741525762098) (lf 14094467220) (lf 14094467220)) (node (lf 16980599019) (lf 8707773011286746021908) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 1008906383028650038) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 113257214492718) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 1826908) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 1062963868517138468) (lf 8658034753) (lf 8658034753))) (node (node (lf 85835946946058649289785356) (lf 85766202163216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118210990497927) (lf 1135030259721961536) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425608) (lf 882780299929878536) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457327) (lf 7305757431078695960632) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3260777) (lf 9003056050843736145988) (lf 10134560903)) (node (lf 15637733513) (lf 9297978751853001097240) (lf 15637733513) (lf 15637733513)) (node (lf 114912858300615) (lf 882786895388991508) (lf 114912858300615) (lf 114912858300615)) (node (lf 2072821) (lf 7674755338759085572108) (lf 2072821) (lf 2072821))) (node (node (lf 44531361882121) (lf 89620398735384) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 1116978477548437532) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 1044940129527726140) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 1044926379994693668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 113260637044800) (lf 14429905047) (lf 14429905047)) (node (lf 1548475) (lf 7379535399074901999670) (lf 1548475) (lf 1548475)) (node (lf 7315726437) (lf 1099008064269221996) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 101166210285606) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 100059853537296) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 9298167929425630068808) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 8707809033486695284744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 114361557975096) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205143287027277830) (lf 3342709) (lf 13556744266) (lf 9740205143287027277830)) (node (lf 1941675) (lf 8265042148516679974936) (lf 1941675) (lf 1941675)) (node (lf 53331750412305) (lf 107764957872164) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781943) (lf 747678904554389524) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 900809546141335580) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1116978477548830748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 1062957271447494724) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975676) (lf 909828284765110308) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101715094446217) (lf 109958679560227) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738222010401) (lf 9150593966940080570422) (lf 35738222010401) (lf 35738222010401)) (node (lf 1099008067021611204) (lf 81372987424776) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3277077) (lf 103365502009386) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 963880277192015888) (lf 1237135) (lf 1237135)) (node (lf 128107132035209) (lf 1564767) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449731119) (lf 846753699786424332) (lf 7449731119) (lf 7449731119)) (node (lf 3293509) (lf 8560172059089269456956) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 108864268189756) (lf 286725)) (node (lf 2214830105) (lf 1008919572671741968) (lf 2214830105) (lf 2214830105)) (node (lf 1044949476249731208) (lf 105012487553032) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856913489) (lf 9395535884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13490004101) (lf 3506553) (lf 115462680232016) (lf 13490004101)) (node (lf 15906349197) (lf 927825093638864920) (lf 15906349197) (lf 15906349197)) (node (lf 7584096337) (lf 111057050353700) (lf 7584096337) (lf 7584096337)) (node (lf 66528440295481) (lf 936830091722522644) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013756563) (lf 1116982328255512604) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 1008906378532012078) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369885) (lf 13288333382) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 882808885621522468) (lf 1056887) (lf 1056887))) (node (node (lf 828750302635278472) (lf 1008919577168183374) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11806492703664705568800) (lf 927843783054721082) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 936823494652755976) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 9002893906963499352106) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3342675) (lf 134153036005436) (lf 1335435)) (node (lf 319523) (lf 6715317487938654404632) (lf 319523) (lf 319523)) (node (lf 7315529803) (lf 1098983321566609416) (lf 7315529803) (lf 7315529803)) (node (lf 16846332147) (lf 801717705660317708) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 10939293712) (lf 134156257230956) (lf 11476885643)) (node (lf 12282388627) (lf 85766202310684) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 91265841201190) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 8707709960891962720276) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220755) (lf 7516741678) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 123151745286190) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 14966980688) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023615) (lf 936859778536783908) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 83567178874896) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 1135017065582231616) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 7305739390291907379208) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 8560172053591711318066) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 8707800059272789360708) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 83570400280600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7315431437) (lf 9395757068) (lf 7315431437) (lf 7315431437)) (node (lf 16712114419) (lf 7453367388276404027404) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973575) (lf 7516741648) (lf 1140973575) (lf 1140973575)) (node (lf 16443220117) (lf 837755296893321244) (lf 16443220117) (lf 16443220117)) (node (lf 1761367) (lf 882810542673657912) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 9932865556) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 102265520652346) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 1135024762163740718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 15838576735) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 15838576676) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736230924) (lf 1134992876326060048) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489772093634) (lf 8265069196502723313736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960491) (lf 8707754990291166740488) (lf 7449960491) (lf 7449960491)) (node (lf 3227955) (lf 8707709980683172020280) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 936857580318883910) (lf 11208417415)) (node (lf 1400875) (lf 9150422813661565763608) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 909808494965243924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 936825694481678348) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389081661512712200) (lf 1008913529116033048) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 65424633159703) (lf 8265042150715703230492) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 936856481008582724) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 936842186350477348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143619751945) (lf 123156241842240) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548445) (lf 981884780365217846) (lf 1548445) (lf 1548445)) (node (lf 7315693637) (lf 7305541231908302716936) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 107763280150566) (lf 3293449) (lf 3293449))) (node (node (lf 516111) (lf 900822184887795728) (lf 516111) (lf 516111)) (node (lf 12101424440460528091144) (lf 1008919573745631310) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8389533805) (lf 1044909887320719368) (lf 8389533805) (lf 8389533805)) (node (lf 3326269) (lf 12348784696) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 111063291478076) (lf 155659)) (node (lf 2214797329) (lf 1008923970718318608) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 882780300131205128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577312605488510992464) (lf 6936723446222775697420) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812045835) (lf 3375485) (lf 134154378182736) (lf 1812045835)) (node (lf 61026049810447) (lf 9150548914451132366872) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750363153) (lf 115455096930340) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872528070710259515496) (lf 1044916484390027284) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1220629) (lf 102265520603182) (lf 1220629) (lf 1220629)) (node (lf 1405189058262908952) (lf 102258876825646) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778327) (lf 945866978798223434) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 1044938474622779428) (lf 1007727) (lf 1007727))) (node (node (lf 1946378251) (lf 119857707090010) (lf 1946378251) (lf 1946378251)) (node (lf 614467) (lf 1116994970222854202) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 6936741458422261956616) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 11409260586) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 108864805060676) (lf 7158066364012550996100)) (node (lf 1400995) (lf 8043483061248158040088) (lf 1400995) (lf 1400995)) (node (lf 5033730061) (lf 860280996711710732) (lf 5033730061) (lf 5033730061)) (node (lf 16577880243) (lf 101164465455116) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 89620398407696) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 981870486713909276) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 945860936517435434) (lf 16309182611) (lf 16309182611)) (node (lf 2056315) (lf 8560172037099036901396) (lf 2056315) (lf 2056315))) (node (node (lf 10268876933) (lf 837769597188259894) (lf 10268876933) (lf 10268876933)) (node (lf 67624059232283) (lf 981894675969933358) (lf 67624059232283) (lf 67624059232283)) (node (lf 942181) (lf 115455097012306) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 1044946171204288548) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 981868287690473488) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 1117005965339246656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 7674692286165279014920) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162411) (lf 114361155321906) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 127556503011396) (lf 13221666949)) (node (lf 15503646887) (lf 819738699360550936) (lf 15503646887) (lf 15503646887)) (node (lf 12249124497688330010636) (lf 105012756447244) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 2007283) (lf 8560172032700990390284) (lf 2007283) (lf 2007283))) (node (node (lf 13892706443) (lf 138546787147792) (lf 13892706443) (lf 13892706443)) (node (lf 134153036513428) (lf 9150422815860589019164) (lf 134153036513428) (lf 134153036513428)) (node (lf 118211661586583) (lf 1044940129259290680) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 1062930883168403476) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 981886984287633466) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311931) (lf 123152819290158) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 127556167467100) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 1062977062656868388) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 109955994992656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 963880278936961096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 8707773004689676255240) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 8707746009480191049784) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3457393) (lf 134153707094086) (lf 1122313)) (node (lf 10994736881380117200906) (lf 963853888912883736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 9932890132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 127552744914956) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 1116999920173121560) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669491) (lf 9150512887853136592924) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126021967331868826) (lf 13154902084) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067245805) (lf 1062942977795899428) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330320810210796666888) (lf 136350381572160) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564735) (lf 1135007169977516086) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 76974940848136) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 108862791794726) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 113254932676624) (lf 1319063) (lf 1319063)) (node (lf 110514274869385) (lf 9150593986731289870426) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371817700) (lf 666609713080860684) (lf 138554371817700) (lf 138554371817700)) (node (lf 3440961) (lf 1062950674377703480) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 936852082760745020) (lf 1138821)) (node (lf 6509830161) (lf 1135026961187029008) (lf 6509830161) (lf 6509830161)) (node (lf 129207314768011) (lf 945830694914506760) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 747674510131773452) (lf 1990771) (lf 1990771))) (node (node (lf 2885902347) (lf 3506557) (lf 8707908152260916215888) (lf 2885902347)) (node (lf 32439284424723) (lf 1008889886931681304) (lf 32439284424723) (lf 32439284424723)) (node (lf 14027440328) (lf 6376095780) (lf 14027440328) (lf 14027440328)) (node (lf 13872528070710259417144) (lf 7674611227969055965204) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1243008891927830546) (lf 13086752814) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 16711622839) (lf 1008908577555300398) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 111063492952138) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 13153894436) (lf 2105595) (lf 2105595))) (node (node (lf 3959644171) (lf 1117015865977405536) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 9298059835337991585850) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 765686709618032648) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 8707908131370195288106) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3178845) (lf 111063828348996) (lf 2483101701)) (node (lf 1315106069256880132) (lf 9297861658262689251352) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241787973) (lf 860290892316508172) (lf 6241787973) (lf 6241787973)) (node (lf 9224480056519836713138) (lf 7305757406889440149516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559941) (lf 102265520603152) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416606357) (lf 1134992876326207516) (lf 12416606357) (lf 12416606357)) (node (lf 16443400341) (lf 1062954526829281322) (lf 16443400341) (lf 16443400341)) (node (lf 8389615675) (lf 8707754996888236507156) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 900827140072210486) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 1135017065582231598) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1098993770618060882) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 13959299108) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 1134990677302771728) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486189767) (lf 1135026961187029056) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016101) (lf 7453367386077380771848) (lf 16712016101) (lf 16712016101)) (node (lf 3309867) (lf 129754318340146) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 1062957271447470148) (lf 4764803079)) (node (lf 1368201) (lf 8264961083723387158552) (lf 1368201) (lf 1368201)) (node (lf 44535523139655) (lf 1098983321835044876) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114405) (lf 891789698207891468) (lf 16712114405) (lf 16712114405))) (node (node (lf 44531361898509) (lf 878301993096364056) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772796951) (lf 981870486714056732) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 936852082962071612) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558125) (lf 891803990382395428) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642899) (lf 1116994973108994106) (lf 14429642899) (lf 14429642899)) (node (lf 1423205656265465914) (lf 138546787516462) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990819) (lf 1062977068226936936) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 6936777503711955402790) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413179532) (lf 7516569616) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 40136939708425) (lf 9298140907827865796680) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 8707800026287440527368) (lf 16846250187) (lf 16846250187)) (node (lf 3277113) (lf 7674755362948341383224) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9739988966106397196292) (lf 3178869) (lf 114362765934666) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 1116976278525181976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965263) (lf 1098983322371915796) (lf 7583965263) (lf 7583965263)) (node (lf 16577880279) (lf 1062926485121892364) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570256915) (lf 89620667170844) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 1008892085954936860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 1044942878508122180) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527037) (lf 11945787428) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330428900450345582600) (lf 138551552344128) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516143) (lf 9298059833138968330294) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 666607514057605128) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 129753513033766) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 136347495432208) (lf 1269903) (lf 1269903)) (node (lf 128107132035269) (lf 1135030259722092640) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584210991) (lf 81373255860236) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 7674728343549600366652) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 115461338054716) (lf 1138823)) (node (lf 15100813465) (lf 136347495825424) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173196812426) (lf 74773166784520) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332435) (lf 6936777489418304241676) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476770955) (lf 3441023) (lf 15838576732) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 1134990677303492632) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12470512453668972421186) (lf 129755190755364) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141303956283625) (lf 101165002326036) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86321931657363) (lf 123156241842222) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515673) (lf 109955995140142) (lf 1515673) (lf 1515673)) (node (lf 106390194929471084095471648) (lf 1098989372571549770) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 1098986069003108388) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 702645106632753168) (lf 12550643867) (lf 12550643867)) (node (lf 15369576645) (lf 927851479636181056) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266164902) (lf 7453286321284087955464) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 8560136024794692288562) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 9002920942854914785348) (lf 2483200005)) (node (lf 30239724199943) (lf 900803493190025240) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241787917) (lf 891817738975625228) (lf 6241787917) (lf 6241787917)) (node (lf 13724936103172250681444) (lf 846753701934104588) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246853) (lf 117658683621392) (lf 10537246853) (lf 10537246853)) (node (lf 16443138197) (lf 8264961085922410414108) (lf 16443138197) (lf 16443138197)) (node (lf 16376283284) (lf 909832140035276850) (lf 16376283284) (lf 16376283284)) (node (lf 16980599003) (lf 7748569341049868779540) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 100066497790006) (lf 1677910035) (lf 1677910035)) (node (lf 138001260109995) (lf 1117005965339246638) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 15570821224) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 1098992666072973348) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127537679366701088780) (lf 900805692213133328) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007083520135) (lf 136347495825472) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 8707745983091911983112) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 7453331383668640809016) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 9003074065242245660740) (lf 11208302727)) (node (lf 1515657) (lf 837753097870065688) (lf 1515657) (lf 1515657)) (node (lf 131405666967755) (lf 882810540257738772) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007269) (lf 111060070252556) (lf 2007269) (lf 2007269))) (node (node (lf 10035172900632860393480) (lf 83567380529176) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424767508503) (lf 1134992876326354972) (lf 65424767508503) (lf 65424767508503)) (node (lf 67626206978131) (lf 891820491177246788) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329235005) (lf 828755793682972708) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7896026202252887867526) (lf 113262784528448) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 9150422830154240180278) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 5460866824533992112136) (lf 7852597349) (lf 7852597349)) (node (lf 3416479) (lf 7231970444888118886438) (lf 3416479) (lf 3416479))) (node (node (lf 221207) (lf 900819985864507408) (lf 221207) (lf 221207)) (node (lf 57729796874309) (lf 1117002666804641864) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 9127559176) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 936849883737489464) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143287027277828) (lf 3252619) (lf 127556905664586) (lf 9740205143287027277828)) (node (lf 15906201741) (lf 900803495874592792) (lf 15906201741) (lf 15906201741)) (node (lf 62127843434513) (lf 107758515421220) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577650871) (lf 765693303332306964) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1134992876326748188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 1098986074036666436) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910140) (lf 936849882931986468) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6789122479188201341064) (lf 109962102440008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806208975238779568160) (lf 1116992771199991862) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 666607517815701512) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 7453367404769078444074) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 1008916274136809488) (lf 1564823) (lf 1564823)) (node (lf 1044949476249747652) (lf 127556167467103) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943823) (lf 882782497342259212) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 8707746011679214305340) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p30533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4c0188c9d1012323464485c71bde438c3c68ed890130e4c40483eb025a28fa404c27b00623c8c79f8809100632043a987b121c631ec63c8dee993b00c4060809f1e6e24647918f3f10061d4c3d890e31dd132067698ed721c6204e4098f3e92330fac554452d807200dc01a8e8118fa3204018852d21c61ec43a987ab10061a2479f8ed51e220e546f790e68e0700dc01a803112321c0c7438f2f1d1d1c0e48c8393006e00c47468ee3193a43943814c9d806e00c464e8c991dba37bc7a54ee3872600dc0188575193a326476e8ef31bdf07240e580bd040603ec6f74e8d806200dc25c839310123a341d28ee31e760fb47904ee3a1ca0fac7924e8d8726177c01b80310a8a15d47a88f0f1e76327464c8f4b1e4a0d2c36e81c9039602f41f587010406432c541470384b23b62380c7010e2e1c0a48cc03700723c5478d89191d1937be11680c1005e07246f74919807200dc01a8e8100de00c44048f11072a0fc41308919155228fc0e580bd2196061a746c2591da937be0e58dee9d0b187414f446b8a3211aa404c009000e00042c58249075e1eb63d6883f1011218e38a86131136214e44e88689033222c407481390d61ec23c6d0df0d111d863a788008d13001c00085870491113e00380051dc5091e445885883cf032406c80cb03c2077401c8037006600d40188009000e000c0d787c503ce030404f80a1048e113c2e4826d0f6e1d74409840f09fa06fc229878d10e22062227c2851e61091e1428eee83d30a147a341e7a1d20e4c3e2844f035e032406c8073019600dc01a80310182027c05081e703d23a1c73f8e9121c615ec3d883a50ea60fac4018f3f1d0507a625c8f3308623d320f3c0370f8a06bc01880c1013e02840f4803503ce3a142188e8c83d317142e18ee483cf1f140d780310182028404f80c9006e001c00181e70e9e1ebc1368ee508623baa0f3c1e90dba113c2ae807310b221dc3af87c5035e00c4060809f019200dc003800303ce09b477441e7889e157401887c5035e07a436e88630bd2168c06080a121d201cc0f081dd006e00cc01a8009000e1ecc3aa885303ce14ec44d861b0ec21e240df8431096a3ca20f4c7c5035e00c4060809f089e091c064807303c2077401b8033006a06f43c4876111361a242e290e303d23b7e44587ae8d130a0477041e9800e000c86d868b03ce214c3aa87b304da3b7c12a8ed283cf218c42c855d0d0a079c2f485ab0b0243520f3c6850d1215740f481e70012001c30285a30e2a186429d50e98f8a00e401b90e9050a3c72874c1af0f8a00dc01c803121cf03040508f1308623c6286dc55d03d2079c42c90db0b5a1b5c36885810b061c52871c0070006171413650db90b221dc3af48258eb2209279fc00900023c1e2c283ae9ddb16b442dc75310b51d7e2d685330c79113e06480d9006e00c47058eed1e0e1d7c2274f2f8aea4392783ce0b035e00dc01a8031000e000c7798f4b21ca3a1c1428f3d0b8a09b43d987551046002400284b509723ce479a8f3f0c3613f42524ef39c1600dc01885750af23cba776c247007200dc76a82591e353b8e194861d05411f263ac87c890d71d4c4014247835e00dc01882470f8a030404f8ee88f8b00dc0198e068ebf15d487285c784f63b9a296c27b1dc5113e13d8eec84d71eac44687c4848f032406c8073007200cc00380030002091c2c382490f521eac3a7875310b21ec4136852d0b8a171c2e485ab0b5a1ce4308886b0ebe205c2274247835e032406c8073006e00c40038003000209ac70582471e963bcc1c990e5050a3cf42e2826d0f621d4c3d582490b163c841f683a49de700e401b8035000e000c0008ef31e2a3a0478382851e3a171413687af0f621d3c3a988770f56092429585330afe162c78883f10b7a1a0c58f83530c7e0afc78f4247807200dc01a8007000600042a085450ab63d2c2ba857121c63bcc7408f071e3a03fc2e286dd04da1ebc3d8874f0ea61f8443b87ab048e0924169853305660adc1938efb0c7e0c141ab4f4b806e00c41428f2f9e9e03040508f2f08623d2a705c039006e00cc01890db1bfe38148728e0aa1c30e541f583a49c031ccc30947c7911a1eaa135c0c901b201cc0658039006e00c40048007000600043e382490f561eb43a9875d0f62202413583af065238047878f070aea43941408f088f8f00dc00380050006000429885330b1609b43d887b30ea61d543d587c7048e0b5470090e106520a82872c39307ee0e92871c5730aea3c7a870cf0f0502098477c4f0785023c1a787c2811e1d380601c8037006600c486d8dff1c0a382c700839307e20e9286fc7ab111a1ec286ec7390d25436e6ff85751c15436644587a8a1af1f1c43f87b2a1ab07a40f386d70da21c52869c0e721a3211c3b9c8710ee5433e0ab815b005d43360ac8155005d432e0a7814d005d432606480e4870b0dc41c250c7843605440c350c5833a068420f50c3a1863f6c2238fc8a18710d42178fcea183111c7fa50bfa17e390c222902aa17f111c2218e3ea17b0f541f18dc2a177089411b50b98e3a1c5c1388346a16f1c7438b819f068942d65ec8489140142ce240848508e6281a6f7c067040535866b090b3006600dc6f750b39ac235dc01e8d5e9ac300d401d803f1ac142c68588e71088a427a858c447088639b2857c2190705) (ReplayFast.packedGroup 6 0x9b4350cedf0f391a7634e86a10e593cfe04c826c8f87222c3e14189831215b42b4905e83133c742b28f1e830b06140f781889e77042c25842e986ea0ba2644c37119110ac601790cd05620bea799d041088e3992794c0a108353c960d0819d08353c863f58f11913a1eea0dfc50b0a3e06fc787c8430f17224c3c54ef38e7e142c2fa845b0c263bbe429881a9dbb1af435d85589cd7174c3014dc99b92411c76e90349b933724217842d1cd5372683d84471cb936e66dc8dd7085a3722775c1e101c53b9635f86fe9dc7064c2724edd886a10b47244ed98142107a256c6c3095a13ba76bc36d0e0135ae6dc8dd7088e35aa76aced5208e11147354ed5888611247244e899cce424c22390429cfb142c10c8c890a3e32763f9884990962122644c219070d31ee28985269047013c1d241d78ca21bf20eac1d503da075a11cc5630471200685d87af80f21ea63cf8763911a1d8a11bc2371fd215d47e685710efb3fac3aec4431fcd14e602280c0899f10bc7484237846e36ac29c84cf1fb2208c11b8dab1f9a0f8c29c84cf1fb20e3c2ad877d0f4a1d743fe839c8efb08dc6d58f010a723222356c7f907391aa635687190d5114e601b8f00899f133c2a1853f0a720e2c1c68fcd1fa615e47f5841d08ba1d3e7f3843d1fb914e626782371b56156c2a1853f0a723f342bc8f011fd6107485d879d0e9e20043d4877d1fb91ea621e8fe68efb39f422e83dd1fa514e67f384cf046e36ac1f185390ff21d3c40085430a7e107473e84371fb914e62ad839c899f08dc6d5855b014238bc01984cf1f9a0e2c1f1839d046e36ac0508e2f0066156c3fe875d0f4a42ec78044cf814238bc2bc8feb08923f9a11bcc9d1fda15142a185410a7a332c11b801f004a02343be85330a6e14e430d861d1fca3e6c63d8fcd1e023a247ec80ab01423dec717803d19121e743a787a90f5e09bc12b83271eba0acc169824b00b23f4c1f783cd099e133417e4e8998f6208c7e64c7b846e31ec7f34e7f8ec21fe263dc445085639fa3bec77d1fd63c04744855b21761e943ae87fd18f63a461428e2e98f71df47f585791f9a0e2c744855b085e10ec7ec8fdd073a0f441ea849708ba3f4a3becf010bbe32742d0857d10463f643be82571eb91df611b80a11c5e00f40558f7b0b8a16842ef8c9d0afa089400f855b0a8614f42c390bb0f3a1d3c427853b071a3f4c1f783cb08ba1d662208fdc846f32747f6855b0a8a150c11b8f010efa3f342bc80491fd600bc63d8e9f007e3b5412b8f5d0eb23a4276ac61b0c3a3f940858f9a9d1f1b6c3214c7b993a3fb411b8f010a8a150c3be8fcd009200bc07f8f9b0c3a156c2bc8feb0eb208d611282348477089401e823a8eb31e8c3ac887918f6190a3bec77d008a38bc2228fe68efb3b543d2875d0ffa1e8c3ac877d1e02010c1c582370ab615142a1802f01d23a3c74f839d02320f440b0808a9d1f03a43d2875d0ffa1e743a7881f071632747f6855b01fe04047cd8fe50c3a128c1ce84c71d1d3b56780804319113a3e2a1853d07a20f541e68fd2889f086c0c14237846e3c0401e8e2f1d123fac22782811f813a262bc8f0100863f32227ce891ef608dc0308fd30b0a017c7ae805300423c042e28003044e32747f6855b0a8a150411a879d0e9e1ea43d787c3049609bc22782d3064e0acc7cd4e89846e017c7ae82270ab63c040218fcd0af23fac7448234846f3a3c11b8f009da7111c717486590fe219211bc05f1eba089c2ad82369d23089c2ad82371e013a3e010805300c23f4c7488fcd0af23fac3ce874f109e1ebc3d4805f1eba089c2c2838d002a32747f6855b0a8a150c2a0853f1996092c1698e8f1ef6171429d861d1f360acc193826f012202647178fd90182107c86283670d960d1a748c7a50eba1ff41c6855b07aa0e72747c0611fa616143ce874f00a620041c68e891fd615e413f8fcd1c5e0f541d78455085e091c7ec4e898a7e151413b87a30eb221e464e8fed0b42156c2ef857d1d123a3413c8fc09d1b1b743214e899fda186c30e8fe51f360ce425a82d0993b3c042bd8fcd008608942bb8feb0ab6327411b4e858ffa1d74741c7a5217539fe7ec80a11c5d39f622a845d1fa6161402b83ae993b1e943ae87fd0af63f3464e842d1fb13276780857b1f9a010c1c585731fd2156c2a1853d073a10e41e883d507c63f747e98dab08ba01841e54c8d8eb221e43214c898ab642ea640c67f02ba0bea404c09d101131ee36d8fe69233098c6d548238af23fac2188fe69027115424b480f901e222c3ce4809803e005c04d808b100705ec0bc82028f8b03c408d47b38ada08ea3d8c67f02ba135a3d5c11b0f1b1e8c34fc8670ef91a6e34d869f0e591d5602683a48ea7051433281750e071a5c344c7851096221a2e3c3750286199c17586970f9a2274440452d8d7e13ba294c5130a51091e1cb85db015610720f3c6c9068503f629885aa800f001c0028e8481f703f407d8202801300243e2803703d1036618285ac80e7091c3d4400983ce032406c807300e2032c0618037006a00c400480050f8a1c0c29683930b8e3a1c3c6827b017a39fc87187b10f661d4c3aa87ab1006208c3448f3f1cfa3a0c116806b07d6167401783a5079a15ec25584c71d223a2430d84a28f1b00dc01a827b1cfe246487188131d05171e381852d006e)) (q (ReplayFast.packedGroup 6 0xf328b7c19309fe45b635a84e4a2d71fa444b5169843604b40e7483583561b2c2784787876a11b439284d88c2b1e1c41a460f8c2a1c243075167841645963a08384a2c71dd43f951618e860e128afc8490f7d45763a1838522b7327428f5159819611628abc77301c9455643786129e1f070c787851ea2a71fd443a5151a29a14823c2c7850fe5453e28f914d909221ca8a5c77701c9452640d876ea28f17f414951458eee184a8a1c6b509c5450641584c8a27f07f40c3513d8dd2443643c8842a20f434407251038f721e6a87bc02f21d704840c150e38eb6210286ac05b00ba080a3ccc0130f31434e24990d3218942be0f588569e7f038c30887778eee21d243dc56b10f53c1e1da84d89de7032c0724ee38e6a141428e4ed590de1842747c7df10993a3637385650dd137be0258dee8d5b15ac3564e8984524432158c37b05611d7e2af875e9cfb0f7488341bf841a06fa400c0371001171e18385c6914b159474748a38ada3a32450c3711cf9227e76a8e88913b11ec7794893886a43aa448c03921ed22361bb910291170dc486a4885844a438a43fc5c91e7d21c62868ee290970e3478347b3807e1eca41fc56d217508e6112823883af1d140eb429b84560a6a119c22504650e1e1b8838685230ddc148426f845209ba136c22904d9103e1c7840e90670854864451f8a16147a1d5c38d07550ec61c683b085d70dd4175424b844e092a124c22704910a4e1bb8292854708ac15142a184560a8214ec22b05391fde1b890ae87070dc41c1438186e20e021bfc37106fd128e1c884a2875b0e341d643af871a0eba1d9c38d0765127e1c8849e89430e4425044e58a1a139222cc51108b11e563fb87948feb1fdc3fa47df8fee1f7a3e9c7f70fa51f063fb87c08f0f1fdc3c347778fee1dda0f5c84b03d51e3e425878e903b212c40e47e9909620ca3bac84b0ee91e1642587848fcf1fa43f347a78fd21e9a3b4c7e90ed11f2e3f487ca802720fc009483b907e20ea3b6c83f0ed921be438886e8f7b21c43de482b910a20aa406c885101921e644988909063224c41848179126205a3edc8930fb5214644e88508eb722743ad482f913a20ba414c89d1051206e44e881a8fb322743ec47cd913a1f32433c86710f120e643388388fcb219c3f247d790ce1f5a408c87f10211f8e43f87e28ed721fc3b547d5911a1f52427c88b109d1d36445874c903f222c40f471591421c5244dc8a50e29215e451871490ab227c38a485191361c5229dc8510a75213e427853a8f37215c29d479990aa14ea0f5c79903d51e5e3cb81ea8f2b1e6c0f547938f2a07aa3adc79303d5004e3ad80128eaf1d5c00947518ea2004a3a6c74d00250cd61b98334866f0dcc19b44e38a1a138a264c50f0991132e28784ca88b7144422d44a58722129228ec50b0a3914b628a852ca2530864894512186f24482887c513221d444e1179112a2130de488450c5842e4312644c7431911439e2e490e69e4b0e5c7924f29872e3ca279dc6351e753b661cb8ed8a27715a411d5139843a31ea411c39310451d561c98754895b145425641e786f2079a237c51908dd0e961c983a489d714542754421872e108220dc397083510661cb841888d3146423444678a32119a236c51908d90be61bd82f885fb0dec17e42ff86f60bfa1a4c37906910d0e1bc834286830de41a04253845a094a258c39909610f361ca83cc89b3145c26c44d78a2e135a17bc37b05ed0bee1bd82fa856708c41594277845e09da1e7c395079d0f2e1ca83ca878f0e541e343c9872a0f2220ec3970839107e1cb841e89a7145c26944d58a2e1352279c51509e513be28a84ee89db145427644f18a2a13c2292c5130a49148e2898522a25b0e5489647b18a2e1ec2640c37b190144de0268f2ea26b21143c1c8850f0544ce020839c905b212c41647cf910a1f3a898c19f039921ee320839d0ffa21ea296c1a90a5944be02f806b080544b6035859d079d44ae11886c10d760aca1cec38b073944a628587430a3942e60d390b8a24f082c1a6912583220702891c20d109a07043c8c7f70f21445610c9114a2431b041a145218a16148288fc37b02a20bda88ec68f22372114441c8851105357e88d81b90376357a88dcd7f036a35c288cc19d017a073288bc5170cf60eec26c51158a161d0c28e8c9d0709444e1cb85db0ab1149e289821f0e8e149a1a2c379068944460f681f502fd443e10f8526a21b1714048853b04da215c3dcc7e90f71166e885821b03ea07422cbc59b0b2e1cb214fc22b053d442e10d817ea2131b041a251078b0a015c2d6910580f6217e42f8767907e1d9a429c6130f77214c3dd510381920a4a1a3c379068d44061bc86c1068d43fe0cf81d2a1fb08a4048826ea1f7101c2018461079d43e687c904f07ba40ba87cc3e307ae41aa87ace2f02d237da879d0f321ea39342168e76a1eb43cc87a842b1ca143de1f18561073943d621890f39cc639842218e46a1e310fc21d8429207143be38f87170d5543b639986e6a1d710cc2179056a1d307b40fa8180a1cf08a404c826e8ffb20fc3fe50e583da07d40c350e381e200fc3d9878d02311dfe41f877ea1bf110c2228d74a1b717dc1bb80c90521435639b8382a18b142c39f84930a3d37be05e8def00c600ba823c5651e9b00dc85d4f4b8ad2171411480910476) (ReplayFast.packedGroup 6 0x7aa05ac9a3060a269a059d29b06f602cc12980531a7e02d41c68d04816b089401d84c719864a1c11c80b501e234aa263c225007603bc26340b39a7e152401d83d10ac634141c6805718063a0c02b838d044a00ec3b380790166004c0778cc29807089401d837906f60acc07484c7816a08e21d8d29b06f20dec00a8017003200c40278049009a0e8412985470a9215fc2c982b3185e0ec46868c63190632f42b180ef21761e943bf811b036e34221d8c3b118e631a46018c590ac60f7402b90bb0f3a1d8440983ae87630de41bd82b30762301c60580ef04661e943bf811b036e30721d8c38d06f20dec159827700ae30fc20f8c150866024c64a83b107ba353a1d8c22500ae0e341bc837b056630cc3b0874d076203c407784c70962330261fd29f1986324411280ef016a08e485d856d1ab502d63ce87a50e9a1dfc05a811a985f0de413b8c53187e30046158c2f07ba015c20e823908aa1e743b0884a98671e7492e4c1598ca34046568c15190a32fc1c682290122015c077929d24b930be6298c29187e30cc6208c01185630bc1c6822b01de015c04c8239253b004c3d2522588e20804395929b08da1c740f9929d074214a4859d22521662f1c23c89fea53f1c8c0fc84b309dd4a761d28259253611c412b8404a5370dec94cc59d00d6094a94bcccb1a961a2c69f5273807e05a4939529586f6106420d8547003e094a76cc5cf1db14a4e0459291803e0302947c45d048d4a368bb90ba875716141d5528b80c20f3231fc7a310ce18fa944cb03060e28f234fc11b0d3e1e8c92e528786f20dec942c10b0c6a0aca941c5cf0bdd4a061fd927f80920e9293ec28105a1323664687a2a4f721942f452798006001413790d705412dae5df830716d549de2e290fc8ed71dac3d05275836e046a939c1190f1a08e2938c3dd0b0a015c1d8526b807e49aa937c591079949b643387a2a4d7046434f87a3217549a630e8640a4cf21f43d390baa4cb17dc308526386e61adc42852618e82461e10a91868c671fd444d462f8c6618ba92fc6b70dd1497601f8232a4b715ec3aa525998f6495e38c84d8a4ab1994347525383e211aa8e4c0cd2391494603d924f8f5242ea926c1ab0d9613ba925c7450ca21a9a28ec7350a3949263a486a6a48f1d2489c5245a2c60e1a921c1910d6e0cd2920c365220146763a48c7a88fb085c23e919ca47f085c2478520a47b19b40a582eaa477051433284c8a303141c8c052398f4e1e6a91bc2950c720b3a8c0c351230148d6866802f054e0bea919c3070286199c1755231837206ec6fb522f89ee28da916c21302e940e63328692821343cc4499039088e420a082c109020a080a57ac5010a0613d457a522b894e134a858d0b1209948a639b86b509f6469a8fcc19f068d476e03a91da97eb47e46ef4be997d22fd450f847d17d52fa6914849308fe2fa2914ca1b08f6282a904c14b2411489e2de82648fb71f6c3f65161843245828bfc6b922fd489623a8489090227ea0a0c4710282488e9118a1b090e287a911c48909162fd2910c21521b61d0478887eb070d487e104873301721d5a8ebc85123ad3bae10487750f1e3baa90dc0b90412122490d521d8196082423e921ba3621f4686880e28263052c33681eb0fa20ba2090c121026200ba8ecd1d901c5486625384d6a1c7142c0a290e30a41485e02a824aa42b01d40ba52138d6a1ba257cc5010a0e2be2908c047011544360ae84d88a3b147488686e68fa71f4c44d520f8196032459f513d8e6a44f2906c399072e13b2905c19f03a1482633682e8a1ef43dc0c381850262432a87bc081010a432c87b520780de0392902c7170e3613c40fb846aa4071e440e1518183221adc8c081c29dab211c3878ed4a40301542c38798a3ff216c29d51fd84de01548fdc0130f6d47e606e8e6ca3ef087429251f58d9209cc1a351c786f2471a8f9c04721aa00ba8f8c7830fde0e1a8f7c599079947b63a38522a3d70ee423451e982a2060a8f3c4b90e0147960d081d2a36b46d422c51e39062210a8f0c3850386477e3c787f2a33b032c0715177a33a0e723abc5e7236d05063a39176827f050409f829f0f921d5a8d5c191235547760cd819d005d46ae1a891aaa3b7050c0ba51d98ee61e5a8ebc8690c21475638c82fca3a7066c09281d0a3a31c6438f86fea39f09dc14451cd903611628e5c6770e5947262fe8458a38f1b141a2862f8c5e1cb28e2c5ad2387216c3cf51c18fe6212429051bf8bb209da8dec6c9068d46ee3a6879d217546e63a38c7aa36f03242fb8f3ea2f30d4c8bc51b5a292038a8c8c351232146ce06480e2a363141439a851ea35f1b043a386fea3270d4c8c951ad84ce436a8d5c6b7066d46a639b91a7870a1ba4094c8790fd9047e094811f005d469603a80e4a34704b40c2515d843245728a8d1510c2146862388522a3071d048c1519f83c2461a8cec7a70ffd466e8688520a3333c443b7519787061e140ba5195a19a0bf28c9c20b0a0a463a8c8c1910a0a0834421878b0172070a8c7c49322b946360a882faa2b317d48ac518b8192461a8c4c04b0181461e1c2916301c546162fb9183a2ce454c30851818dd21e463c88898a2ff0664272517d82a20bf289ed13d0a3d3bae77581c2a2f705140ba51798e6e0e128bbc21d0a5145d60d084f0a2e7129c27551718b3a))) (q (q (ReplayFast.packedGroup 6 0x4a1c1bc837b081a22443a98043012a311461480f10986315c31582b9056630d400c802121761e943bf87fd02320e740b0816907a2022c60044c39122130a04ad2870c2a316c6988c6b01e22ffc02190bb012a1e943bf87fd0232046c1ce816102d206bc1e888a3184131ae9438d3101e2010c1bc837b1ab618ac15c82b3199e006401090bb0f4a1dfc3fe8119073a05840b483d10116308262dcc5b0d0631ac074804306f20dec85d87a50efe046c0d78c99056618ac6a54c6b80860de41bd90bb0f4a1e8c3bf88670c82185c65182b298b709846358c5a98ef0d9c1684c6b8c7249f262dc04306f20dec07490bb0f4a1dfc3fe811b073a06bc1e88c990566302e2a485410b79228e02292928c2b4a1c63580430502316c85d87a310ce302c63b861b11461852605c37906f618ac1598025003203040f981f903a103a60748c0a898718e494384c298eb143c2514095812a42ea627c5710b791d4e4488c3b189e317a04ac61b01e20e4402f822706de1e743d287a3103e1dfc43384a3094a1f1408c86410c8619940a286b509fe064c10387310d2e1d4c44380550fd207ac3a6809509c9313e627828119a1313e01f928719d242ec3d2877f0f8a30de0dc8cf29123103415f8c790c2e0aec4488c3b046a1e8c4338cd119fe0a144518cfa9123010c93382bb18f2185c15f889118ae30dc32186df189d224615d8c79057e224463a8c9f04c63372654c305061228e264fc61711460a141318d5698eb098c6ad489198f2185c15f88910c820a146ae84431aa9301e2f38f3e9123010c85d87a50ffa0adc63c85410a920e741e8868300be08f4913440d80be089c2c38cef0716010c20682bf18f2185c15b82390f3a1e8c3cf884f10ce216c4488c5710e230d2448c5a1050a4a5c02f85870b5219042f18d5c90e31a2c320440d881a31b230ac28518e9103667780430716017c2c39287044e08e43ce87a50f461dfc3fe8867180e2244695881f01e2186c3e28119109e128c25286410c86081c0a2840d0d6a13f4438868b0c2a05d2603c04304721e943fe877f07164a1c1bc837b180e311462b80f10c5622441ce8119056630041e88161192b0064010808a980f010c11c87a50efe301c13d928706f20dec6578cb901e218ac08d8c9f0565301e02182390f4a1dfc64a8c07194703a408d8c9f835e326264ac7a50efe017c2c3837906f603c408d81af192a0acc64cc019004a030264ac6170c560e2c02f82270f3a207c42784a50b8a172426d8d5d1db2347a646c7a7046932162c2860b07b216aa42fc07910be16aa62cc32924f1314e2c285aa80bf328c12c805e98232d8c1838ba4981b153c13b4c0b81e2301e1bc837b250e0acc3158d368167172488190e680bf02cc02f8c070ac6158463e4c0799ee15bc64c405f8166328c648805f19ee010c94d8d0d21761e943fe825718420f5c1ce425b8a8e17ba02fcca3016632446038c0b04b60e2c02190bb0f4a1ff44488c07192218e41bd805f008642ec3d287fd253630441ea839c84b7328c059825b18a642ea12dc79f10b6328c94d80b319be161431c837b18b216b41ee8c0d00bf017c12d82530a7a151c2a485ef06d2320e1688c790595316662c8ca29817328c059929b1816328c0598c91180e309c0598cff0aee1974651929b0166337c2c282250bbe0dec11a879d0f4a1e7c76f87610ece216c2d685ab0e7217bc2a385cf0ba2094c6718ca900a6017c43f83af181a17dc22b803718d201e2629c03718a531e61bc837b18e703fc1594689828a40e4344817098d349943dd888c98cb015c03d4c63807e05a49284c598d1609546634c418bc6213a61fc05702d201ea605cc0b19be0f746294c0ba5360f541f18c3e980f301c67b8d570886353a603cc0b180e3104629c25718193106021929b04ae30441ea928c987f095c6084c079816095c6034c0ba536302c66f8c8307c6309e021928c9817302c63e8c25993e110c64a4c09807210e4223842d1811302e6778037071a3a144484c098b0a0f7402b879d0f4a1e7c3b0876710b6212c03d80790b56083c06586052369300e2ed80ab04ed02ce651929b0166156c2ba857b0af20dec29e825300be0de429f801f04ee150401082b31806014c69f8d0506f209dc6058c79197232dc01b8c09196608e493688a4981732441ee80371a9608a42c2838d181208e43ce8761109e212c2e485c508aa107468d4c098c3a330a601cc27184a30446108c071812302c2e2838d0b0a089430e884f0f3a08d25f7d1ff0b5921868e185aa8c7b1e9c60e43b18a8e1072059cca304ae02cc5f78c19244a0ec41d2825718060fdc31e8c4118da0f4469f8d4b0b0a30fc2af88610b5a095494b4c4198060fdc02b83d1253e31b46248d3f1a7230fc405884b08aa4a546888431050a351261fc0350f4e08e46484c33904a201a617c563238a08e25f7cca32536341231ed22507620e9412b83d1253612e425a8c191a0a07cc38e8c7b03f21c8c27787270d4634fc6a58d391a5616142af861b0c7a4a5c1608c9119b200dc11c885d8dbe323231ec55f0b5a2174433863d0a0213ec5f74c1d806e08e2601d29b04b21012059c0b30972300a60ac7a900f5300e391871d1a7210cc2248d111a8a173c2f783690df902ce651922507620e9412c8c6d1946095c60c8ca301663242263c511019a) (ReplayFast.packedGroup 6 0x26f2985c4491c954c26845904107aa41923c8c79103814c1e0a29196a60b03c43d55303828a05ba980c15d05fd4bfe0a584c8a247448c28f5171a2e201e297ec2b305994bee30692bf0d314be603084688fa70dd433687d324794bde0f684ee96ff0c241818b7ea54b0c4c168515b83ea0bfa3b1c14325491d463b187508fef1d0c8ad87f6a5eb199426550f98e7e148285ed0f921794bce2c28c2ea5e30e7c861c65f0af938ae8618e331c5210b471552ef8da22142976c619109d0ece2c583b2894703c425152eb806e30741ee80570f5d4ba60ae82fc8b5316142d440e981d21e7283acded20b60f5c83a527ba4f61e8265fc58b197d4b9e0f784d89063082c19cc3531115076e41887ec838f378c82883d720d9071619c82cc82ef07140ec81c682e705dc0ed8172a5cb1f3c95252e397462dcc1818a7ea32f08448cb52e18092022a706cf1d1c1a10bc79852b9a5723c7421d8e0ca5bf362479b83e11e2d4b765dc847517594b6e0d583488e07199c38191da80e701cc2d54a19941211d450c52d98706222434b52d7828a050c5bd50bd9bc242f46dd52d58cce050c85752d3885a3c5a968c73b259f084c29052cd886a116295ac01725694b2e6c48f1707ae3c8a6c2c0351b094b2624a8528a58f0ea4265503387ba0f8c81952c58d16429a961c13305a14b063338696a237446c29052bf910621b295ec3291f7138e671c842d1c694aee95d8f13086a37fa95dc447085a380a95cc439088237fa95bc42f1c854ad600f808aa56701841e552b18c3a03bc15052af81de34226f7c8810d2530961168dee8d5b0e2c3564077806e01da1c8c39118491d4e311875281670e3c05941318a1e04c2871c21321c50ac62aa82b090e3157c4385293842a4a4a956c03d01ed31e62ae8c789813159c6044c698bee31a28edc20f23b5487e245921ea30b1d048c2518b842a462a94dc58d253548be10b922e9a6f13e469b4c4d8ac23132263c377098d46ce10a91b2a31f085c8c7529582b24a52667c151199d1f1e02187c6a4870d449215179841645e28f2c21d23c946c610691b090ff08a443f47b3844a1eca3fbc7430fed4aae048826d8b8a09b2886c67f22194aa62c6858f0e594a062ba9280a54f15d43aa52a58cce0ba2951c1a109dd152e2a585430b790f2603483c8a5434a841f083db205d4a866e183d31b754a7e0fa81ef039d4a6e2e585710ab14a5e032820289031204242848314314a5612682fca5270dfc790888ca49f03bc3d54077a49e01da946c21102e149e610582150422267a808d279088610b480852799ff610c47fa52738bfe1562917c0c909261f4486248a18e862282913c0cb08fe17d422d4d498cb21aa269bc1931a6d34f610681c09a6f08340e14d27860a0c0c54c4d158e7640e2684c61d053d31361ea91328a2b14546268d3d0866345468484491a91145669e85151a2a109469b8d26a44b010c1ce51ff8c5212c23d5c03f0f5547864148880987f00d461f51c58d42439a8dac56324e600346314cb7807e32da8d3c03f2175467e0448186a25300dc89451718ed2202a894c05524a1440e2bc8754a1a7085c86950fd89ea2fca612c0f90c46309279fc61b0c813cee02a880090c3218485d429d8f860a72124c58700aa092276cc5330c813a1610c8743070e32748944e838652439a28cc0450115145628a85191e51357602c858b075d356e1fc927e884302ac2ed84209aaf121c5434d5589ea2a526a7c2fb05fa0aa41278558945f28bc6a78a930a0a2a526a7c4f909fe2a6a69bc5130a321262698c51f1a3f453430943818e820e0268dd1550fe104a609486e69a1b0e6479d4d098a2a1464680c5cf083133fe03083c899f71d1c89c4cf78a0e122c05c82090e660d4c8cf91e082eb19940a2873d06120e1c3f787831056220c0ba8cf389960f7434b4ce98d9606ac1a34ce386a60d4452f4cdf8e6e1ad48d34cdd80d645c2668c361221128be517922f1461333e18c82fc998f013c660c49d097d32fe02c82488d3b17bc2a385cd0b961a746274cbd8ad242ea3bcc7c5094a207c3bc4cbb9866127a65cc6bf09d532de0da87ab8f5642ea659c5cf083932162ed841e81ef157464291c32175023e1c880f7011e1d32657c58507ba015c1d74cad894a30cc4254ca387ba41b264fc587242d31f62c283dd0b5931e61f2860b0b5531ae35090fc98bf1c7c38c865b0df5311629f853d08ba0f2c00f841c8fc70f1c1e78061080d1f2685d83590fc61e823e3c03d006e35923dac271034e0d023a9c0f90542311485d400f8ea614bc11a879d1dbe1f0c0074753853a49e43e487a30465103601f832901de09bc3da8edf0f921e74150852f21750a6e3e3879e801f0a7414d8537001e09ba04ac753012a103462f8cd9008615bc85d87a50efe330c63680ef023606e469c4c5f8502312262dc56f008642ea61dc8890d2510363a98095081a0a0461d440d98be49746688cbb18be03bc01f840c98af15b430e90bb053e31163e1879c986f082c8f04c3581f2188c2524c2b898e215a614c00f054122263fa8888984b0a843e5879a98431cf43498c0191122ffe3fa838691231cf41c34095812a1d4e63e8c2b050a309230ac45d092d130e1f885bc81d343641244095812a15bc2b68cff057a0afc6688c5f007e03a492e840d8f4a1dfc61b811a812b)) (q (ReplayFast.packedGroup 6 0x1ce45dc53118cf24c4a3b1c3070ec519de33b93108e0f19e438352e98cfe4ba234ec5710d391d5e2458756827f050c09f50fba74e43ea9f4c65d05a14d6e9ad90f89cc704cc2624dc99b92398c21c8441084e391a714d3e927d610e42208e28a7d738b42238fcaa7d33f8c7e7843b1c653f262138fc8a07b4134736842f20f905be109816e9cc7398c214843b2079398e72884231cc54f9e32e82ce835b029c19e810703594f9682093e3888a3992936c3b52219191611a926d0c894f860fa84ee9cbb10ac72e4955834e4e1a482c955069a24128a7c73f229e18429efc65d27bb0da496153d5a7aa23825ffd3b50e8208445ff8874a7b70a9489053d9826606129ebc441084e397a301c59508c2180a6b9d3d522c9359e6b383d51ae505d61088174a7ab454c9da53d38a5a32ca3ccc0590f311ea63d48232a2ef316c2b7804322ed4f462b58f5085db0b4417682cea79f158c85653cd9b72108c21c8dcea797159c2b08f4ea793158c2b4856f20b54f1e79e842d1e4d4f162c38c2ea787187432153c18c36190a9dfc05500ed2d961a68b649a631cfc698402b805608c489081ac94a70c1452953bd8ad215747a253bb8ad22002735ce8b02d23c02232c4651cd54ee675581691f994ede01f8d78a747159c0c4465b8cb615f2693d3a31a4d4d6e39f8d1e9a371d0468d916696e72f7c1828b7296cb064461b4ac3860e2d92513ca2715854d06108830911c1349e9ad934091131cf44448386944f0c245134b5f8b4e184a52bc21904222392477cd2716be0c2452b48d791ae23ba69ec19309f234f2470c741070d235e46b830911c14ed63a08610a29b45343074e5987ae39629d9c13905a14ec639f9150a75f0c2418288d4a75b08649d5c7430a4232748b053a9a2a645926a7c313264a353a9d3c3950726100a9d2c395072610029d1d35b0422082c51853a1a7420d3c1a98acaa7432e641a68afa8983042c260539f86c60d1a3c8c6b703221e429cec6b5032613fc27147918f221ba2561cac3060628d29cdc2b3059d3a3e40b884296fb46c474791aa96bf349c5be494594ce0c0c5af48ef928a23ba5cecb9d069e0d4c5674b9d96020d345ce52fda5fa0b429a8caa106062e0a964c21f259143ce280851e93f326ec4fc472b83ea07f405690ca8e531cac39485d504ee4d4405182029e1f077c19a4893842e3c3a084d0f30212224c224844520793c3e05c85031e1d22264448694a73301641255397827207524f2c0b909fa38fa4ddc9bb137a0d444f253958bce497a9c9c1ef18f54e467dd8fc7085a3efa4b8c73d12e126ee1a7835313752f9e23c8be6a71f084410389bca71b3f749c5d08f0d16422a9c4c5cb0bdd4e1e1ae8346a70b086429053838bda15629c0c8790dc54dfe095910aa6fb043c16652fd86ba4bf299cc2a526720d12973d2e70a514b66333830525b10ece02c83b2816b4df405a8309060e27729bec9f7136a0c0c4f04a638d6a1adc531537b8e7a1ce44fa5379878601b29bbc5e716594dd66c483db1e454dce08084baa6e3006c01380c0a6df0ee40365291802a4a429b6ce5507ba39ba9b5c1ef05f94d366e9934d1fb92ef68e18234944f28ac1828a26949b297c1828a4c91af238418288d692e31cc45de494592e20c0c4a2536986ba0a943da53678c9a0aa4165536384e202b29a8c0a726a143f687e9362a6cb010c01f8eaa97172b645c5835117794d8e57c8bf8a1fb2be487e52fb8b4e1ce497d4ac9869e2b229b0c42f1d6144f62f3913c94730c1451c4bb98e761cf45dc52d98e7a4b625bfca59060a29d25b5cb7f16d51ebe01b87af04653dbe02b80551edd4d7e9af936107ca0f646e153619bc20f6c835535f9ba641941ee908aa6bb2e8c5ef830914fd2dee332866716f54d6e10c820d042628aa9acd29524694d5e8268ddf07ae41a29aacd0d097d4cb6287932ca6a7408c7fc83e31b614d462ea8276a5434a846e9904107ae41929a7cdd320820f8c845534d82d23b0299fc53d267d4d2e7a392d3a5a63caa9a4c023003e005412690cd00d94d1e2f3918097832f0456d835117194d16390871b0c961bea98cd069213a0f746ef42b1a52a0ac234cd3190d314d0e2c38f6ea68329cc1038ad8a5bb1cf43a08bdea1f743ec2ca840297574b74243847717554cfe29f86028b371cac39087290e36166a99ed07107ae415299dc09d0136080a2cdc59704a5067604492e48337086c095831f0b3607440428081033606740178231059133461528cd1267307d417d533787c635ba99ac68b21414b6e117823112c64b6c4a34cf3861233ca999c1ef05f54cc641687f292670c0417c48e191c20c1c49947e38fc60ffa997c02307954b960999197863e0612383c3150e0d33ce0a2866504221cf41a9888b232e1fbc415888319e51e4e97287928fbb1f7419a532d8cca498a995c3210cb249221c8c22b07214ca60cf835f264f0a941a25325845a08c417c5323a4c61adc1a8888f0dcd16362c685bca64300dc3d78c1ca4e718049395135855a0d120b7d13502dd4ade80992b71ffd4c7e7558eb307ae35f298ec3210c924922769cfeb1da63f3298dc26b05414c661cc839509a54c5e11883990c6a156298ac5bb0d554c4e15482faa5830c1496047078552463234cd0cf09b11a5634c87070d294c4625484d2a61f034c101530d841a) (q (ReplayFast.packedGroup 6 0xda41a58295239633bc5fe805f06de0dec0488f4b24ee0a349e88d3f0b0e11040088d2306020b5416693991a0a15ec87053d1a39633bc2ba83a507ee110469153958ae217ba8e5d1cb1a8a4e541428c48a72b111469c51cb888634e228bc51723954c8e31782b2980f1ccc60351f18a8217ba8a6c47f1ae51de65b58a9c8a5f03c465b852f0ef1039e023942081c303840ee80e69aaf1ce43f787f1110621bca09869688eb11d454b8477150911d623a8d56868b07d41a24c378e6e064c27f8c36a26b032c9f950978d8a44d2449c4891125411639993949e7b124c8a690c49e67194c3544d1f8cea1aaa68dc5f70e7e50442498d1e82e705cc560c21123e1277621f843d1ca10a7e07c829e9217158c11a4903a67e4e2247cc8f90876111c84b48f9a0b6110482248cf8b9e107a463c5b30b6e156245dc71f068915362a685450b79222e21c889e8ac315849e848658876111c79e476b807a42ec3b580ba8f433ccc22084391c951e263c493d720ee10d47324789a11a39c421490808daf401c80a8457201d15462a985450bdd150e2a885430bdd17a629e83cc8487151c29f85bc84830a9c17b41b3a3ba0732079c0890309004601e82330f4a1e7476f822725560ccc00880f3052e0b8c11f8013118e233c05c844926461cdc45d40f38bd203cc05c89e281e7112405c89dd0416222c39b8128802300f4119879d1dbe4aac1458333066217142b487a5044e112430e8011109e090c12085870b12004c07980ef036617a656285e7158106ce01e82330f4221940d986d724c6215c3c481eb224e08244ee41b38ad22dbc2f484411a35004601e823308921e7476f92ab05160ccc19887a50eda1f0c0088d0905c60b840d988f91206233e05c88ce92071b5c93188570f1207ac8938209117523e648580bb11f21b5c93182150fd6222a0d9c1b3118f242c2f38902836706cc05c81eb118e22ec3a08856a8c3161c2d5489f8736227c21d84371ced5116108821513614f0632994448f33089c3cc52678ada499c9e0545f890e0472252c61b094951762bc9282a8b7158c60e91c318f903a607490baa8b313a425e5457843e060a28ec505041a147264ed411193a2382a2ac1a1043a074232ac0c923b1191e32a86470ab1514e15e8c80a8a316441e353e1894e4f8490c41a583520692a11c0452845513e10d8180a407480c373544d8de6512e2bb85eea5471b0c2ac841109e1189e3138629254551260d586cb0689511e44c87f507093c1e3398f06a86f0e5c2bb9436a48b1c6c38c92449e9b15b47a641a5834a00ba191c323030951163a283230d4d19de25386772456135438f867b03ea433c2ac841709e5510e392846c8e070c1c38154418e924682363c1ef09b21c6429146c38d861b1c2ac54398ada1b7c9e0542d8b1a16f42c8846ca84f50b46a39439284d50fe3a48522a87b1e9c60e8c92a87717342e784eaa87310fc69d54378b9e1562a1ac285185950ce35f94318e8e1bf2a17c03d107d1726288850d01321724207542d887a34eaa15c04d018150a61da84008d5b0eac3b086aca84f0a146255425808a1d3224fc61b0a1a143c24f5423814200ba412c825094101e606e8078986730cc25043ab8a22143c1d544a18a1a143c07884a0a8430404017541f8ec249c28a3c1ef09a93a1602b83ac8e9b0284060463d9dbe025c13781950e990a7e311829e80f300cc03c45378c7a202a14ec749221d047639f851e819b033408e400f85aa08cc007879d0a6e0a723fbc2190fed1e4e07680eb01de1e4a642c0ab1909332e0358cca9a7b087c2924ccd8e3611b2665c59d079518c633d84d88c5b18c4316872c995b15e41d247858c4e1894396461f819a451a303c3531a7914866668ccb0405137e3a18219070e1fbc44186650d2e1fcc4248521028a1e142d383090cca1d0c10c850b06e211ec3038e85070e1fbc3f587831056214494692f52476187c26f80f100ae32b23c2c3090f095076338866f0ab148561c381e50fde1e0c90a53838bd64e0a916c215245945f63328696863b0c748be5245876a3c1c0fe846ca45b49140724785a45a1e1464452f5828a4bd2a0dc3b5080948561079214a8331e1447054118e7e5042a0bc7450df1505639c849328222114423888310de1a3ca09c7110c25504610b84930a41503e1848c8889c317f41bb850d0fde1fcc3f5882b098e214427084c880ff19cc26c407d80fe000403e540d86be47e2a05c5990e59502695485bca80f08546b951ff898a47fc25e5405842a0e129f8c3670256075292ac5a70bee4fc492a47bb8bee18443dd829296bf1ce45af411d8bfa472408e8292a807220c3b85401a48a038a9ffc15102fd4ff610a888880cb019423353fb8b2216f29fcc5a70d2d4cbe2a6932ea7ef04b40e853f58c560aca9f9c47f24c14fc695f861280cb0f34032846a9e1f1fbc3f587cf0fb23c3c17453ef86da4faa9f6c36927d7197438053cb815e0a229d3c653253b0da438051c18e7a08648e08c88823b20743df4117843e1d242944005823a001408b460d844a015494e823289cb102c2fa87330bce13ec35a860d10e61fa440e84e52743078422c4bb183ea07f40564b878af217ba569cad3170e0d445d84aff869e2bfa5c5d3a1171525561388954a74715bc9e5538f8bbe4e8a4b8c73b12e14c4e107938e9773) (ReplayFast.packedGroup 6 0x964459803707ae3d9c22b829b046513861c98395205e0e5c83184a5085a10bc0e382851ca91296252917703d10d1615282f905ee1c7c1a244a5872636ec1ca902f00ae0e648248ced19e203a445e8fcd06260c8418f826104aa3c5c49b8985003a238c8278f67006e050c333873d04224bac11c83870f3a1fbc3b090d9103e1e0c441884b24e209249468693019613843c984a4917b00741c98f1706020e4c6dd8395205e015c07480370f5e08cc4c1891b0f4a1d9c61f8c651d560c0c1848937130a516c33a904f1a3609644bd82f9057e492230fc039008636222f8c71f0e2e1a9a074c01d072a0e4c20180e902c20f4412c8395116607a47b78037182a08ca074c3950726100c2dd80e911ae0b4c1ca839308064e9407485a104b222f42f8849508e20f444598f6f03d2187c3d741e987260e5c78b8f2b085e10b40f48e068c3f1d0401b82330f3a1e9486c876700f60c24495898b0bee184c4398869103a3c4491384570c3d03a61ca83930806096413088bd0e824e9423883d1072e36ac7ae8fcd1fb23f4c7808f6f0072162c2b7842f085a03a479d8215236d22f61ca8393080616841e888c9003a22f447585bb04c2266c18493fd1f9a3c042b58c26917b0e541c984030be223242d0801d042a16ec391899b12821cf41828c01258122ce1c983971b76372c216842f1bc60a146b745f1803a0e541c98403274a17c44c985a108e21d0c9c28845109a220c3fa916119120c042dd825913364b04a07894111d6447c86382a5120917c62f88741003917c61ca839308064e942d085f1118622cc238801d0b76265c49085f70c2621d43fa88e106124b9447348b3842a00722f8d3a508e21cfc2f89385003917c639f93a5072a0e4c20185a108e2211c3b9886f0c26183c2f885f708e20e4c1ca8397093211bc45980c3042e038c21a8447206d115e2c5939880531c7c37d401d88ae25dc45e896911f600a400e8cfb018122f622b89771972259447d80af12da245c45e84f5245d23ee9e4845712ee4aec4b488bd017233ec47d53c99cda4aec4b4845712ee32e44b2874709fa44e447d52bb917a4aec10b891712da17dc9e485df27614836064895b842e038a22bd3e312b6115c4b493d111f613dc90653e388ae25a445e92bb892625b28f1c0af01c5256e4ad85df08ae25a439a8917279202bc8f188bc92b7256c4b651e38192459e10b87d18fa2147a4adc45712d24f4447d916712ca13dc4ad495f8bee453a4adc9170bee22f42a1c2170926453a22bc6cf08ae25b42a185e7279202bc23893d111f6459c4b284fb122e0e5c841840b12be12544b688bd12b61ccc60c92bb23c5115e9e888fb22ce259427d821d0d9e0e541cb85290e3625b42a184670bce41cc4af909308ae420a9ebc4711a794f464b68917243e22f29e4c393072e04229d1c773108e147a9b1c42d20f14c0639c903899730e5c1cc8cb8a32346448d852c5817207ca95dc393072a41cc1eb9056a50f0a9416552778856424a906d16712c9478e439877501c1472e1a8925ea33f07d40f781d0a2cf06849065131a0aa36f4818c3dd2061438610d93f69e97121c2f3914e838b07141684e0da5763832798c6570d5132ce22e8cb29e3b0d8c8984d4b85fa166433f928a9a8b069c9b14d3f869e497a69cc5990ce64a2a68bc445085e345a640c5cb0b9a1cb25e0cc8127ca10fc7254b9b86ce075257fc7450d552b365e08aff159a0d4c5cd4aff869a2bfa695cd2b1e3a108c7984d2b8872109c7894d2386ce0b3a688c42d1fad3416392871b0d5531160678c4499b34f249d18f1d0aba3c6a661cf450d163d2265dd2c5214532c638c84d69923216ca3048f991f239ec47c8e6911f210e47274c8d9fba10e47f54c81886e4f8a636c629286d3126a308f6298530ca4614826e988b1054235417d832605f261dc4870a06453a272c47709c93066245926497fb19fc9804b99997649c2567c59d04aa32041294acb88ba0f22563c45d19952ae6622845d074a005400b83b1079521f61fb849a90bb02e4002485388923eca391c21f02a20c648cf431d8cea0c7238ed16301c11a7e33293f88a6b082405c91b68a4317dc245885321b5138e1a6916686df0c0c9ea41f383220d440e1417d841a13e408e91e309c5003e0078cc3250e34ac69c817d19b207cc63682bf1922352ca1c856d03ff323443e41f39922003c66192871a5634e40be8cd9037203c401f869e82fb003c661928700230af415d84be801f32440078d3903e61c7463d801119b20dbc6588329052a017c1bc81f906f631b416782c903a206e431c8301158e2ae456582e304321d0c190838718762b3a007d1cb19de12e400780371832043c69c81f30e3a31ec0088cd906de32c419482950e460de46a582cb0dfa1b7c180817d17222e64534874302e5003e69c81f3002233641b78cb10652017c0ff820103f2003c29082c51a96187441f856d10b90dbe1bc8c031a2209f46a284311a710046648805f03e607e40ff820100220b0429082d5058e352c2b691cb19de08d43ce87c31a1203e425a8d2a80230a046248c6d01de324401f834b239633bc5fe805f06de0dec1b483671a0a012460c82330f3a3b7c86c82831a8a09e465880911e9649dc306828d0a6a004416a92169a0b0a0c6a28279196232441408c4922761e7486c8edf06ce))))) (q (q (q (ReplayFast.packedGroup 6 0xa4404b8293046208bc0c583410e06229c45b834f032a0cc4778860d1b351c0e118822d17fa1fac78881e100260a4c1bb873703c621442c4822f03160d04381893f12a623a433382e3069e3bc46cd8f9f006e01d461747038fd63c440f08013052208c4117818b068217f4248847f09261c0c4878949121a252a487c34f0662366c7cf80dd0c16387c1428fa08e0708c41168bfd045e062c1a08979130e254449e83b5069e0cc43338f9d1de2366ca2d8f9e8bfb1fc443787f30eea004c11793b50aa646ca0ccc545002608c411788b912d617dc399891f0bfa062c1a089470322066447b8963121e0a248f285df12ce124c8a845fd8a8a247c4b58733002617dc45c80c9123a0ddc118822d0bfa24c45fe88d3063225844b788dd0a1e19940a290ae8bfb151448f896b0e66004c2fb88b901922474130825f06ee0c7c19088dd12de050c33392d50bfa142c287895d12ce2584486870312b1247e45c820f063e237248ec6af0d6a1adc96d42e78fd63c443f983770192085444682e703d5244e39b940522f222c2476c303060a23b2487c733002602bc3ab454584620b2409c8544921b1254a0d460d806e1832478c31f0591234e118822d206d22a6a138cd69133295c4b3821311b91f4624487d08ea7188c62c87528fb7439c3508c5a8f6f08c4116822f06860d0438f915a8dcb177c14445538bbe4f2a2a2c5450aa608bc2f7866ba6e20a22197c32f10a111f639f85f5228a11f226ec06f072b1684132438386660b8417190ae8703211c0379156869323fc1a68950867322e445b834d11610a662fa93d4852f14148ae4245842a23820e1c2150fb504a62458c06802708c40948013038623c41b68cec8387004c414890f0252244c49287410462082c1a68369059e0b2c087830107061fcc3c79127002604a449289131d5613f448f94331239004e4968913070223c41a9820b025208c41ca83390fe61e3c00982cf021e070c4878349123a13fc26e41c38dca244a009c92d070223c41ca8129124a0d74487889900260c7c469401380260c4c48640139226082c19c87eb0fb246ac92186b703221fb443c87f30f1e1fbc3e783530e8222a411182970532050c49481130a0e070c3748e8d01224aac74487b70cd6004c12282ea9253244c10583390fe61e3c37248999226082c19c87f30f1e08c4166810f0dcb141c89343958252244c118822d06020b3409988d306120c0c81e8928870304a4118836719d904a6489865d125a04a41a9834f11e20e544874129924a1974496863912261d0409488f1072a0d9c48785e70d6e1b9444c87f5070208c41808139059140f61cb890c825319744968639122604a448e903d207504a648989250cba24b431c87410692243c35b8507025140f644c87f522f140ee27f83d2a06f0c6c1cb4395846208bc1b183949d57121c6d0c50322b933b609c82ce869306ac1a44829846208bc1b091208ddb08740e746eb8dda1c1437546938752206c414845b0e224b1a0b8c66702861e0c3e7888302e21d8c349810f246d32e68be91e125e932360509188987f2f7457384ff17a530de2c385630b591a8e392871b0d4530d628288a08f33162c3cc4c2b9c76405c0db8ea0984f0834105820913e50d26118822f0d960d22600c20b041222e2297c1b50a5d266e93c837e932f122c23b89aa93270844a0c928c931715ac1ce498587a2126a4c1c2631a9124de2fb89368fab1f543cf497b8e421bf24bbc5bb1a9125b62f387ba92d304e446b49658cea4caa4a0c749262924de11e8292925719d417e453b8d661ac429d49218e3e1bf248dd0551c9e10cc81d45fd8a2217f23a8c75100f5245e39c87038b4e1c0a482c21111c123ee1828c8891d736f46e283d51bcd239e39c925491c7085c8834129825245e246bc35d054a0b22464c81d0fd211dc20593a122d9230e1af920a917b0d4489245fd8bfa30aa459d38110851f6e2fa914c8f970d4c61b479388de1262150c6230541187e0fa81828b870c9407945558e6e48b22a5c7410c2514d6245853489c302e491744dd8416064c0e043d38d6a1cdc37343998fb6490a0fdc1fb0e590e5e33a82f8854303e419482a121ae439a1cac19f06810e4e80383d520450e2698483d307be41aa13fc37506e20c2a049c225007a024c8dd402d844a15a42e19239217500761c9839707320e2400e903720923c5c26e84bb04fe12f200ec01d005a0e541cb84e120c60f54131907e89c310ac1c4427f857e0b1c7d28ff9186a188c07c88270f961e9c1508233046a0ca401e85691f02392c13f9050871300741c98395209a41a41ea8389213912968bb8eaa83d332347e640e9a07a03a481b84331c9500760f4917700390e26131802c81b310bc737401d87263c5c1ca902f005a0074131825f04ae413c7e68f670b0a158c11a879d0f3e436442d80d908ad03a621584451cbd00b6270879305a60e4c1ca84a5217a4b2c12c82610aaa00b41cb80e9038e0e246dd8dcb1b56363430f856f05aa3684159832704fa42ec8e28d9487130b4c2aa802d07260e5c01b83d7206e3f347b382d51f4a0acc19383890d4208ca1c4c27d21ce3e02074c393072a129485e80e92596089412c854b07120e5c1cc8569116600dc1eb903720923d9c2e1858b197a1e74427861b0cb2414a3c9c4e107260e5425290bd2596) (ReplayFast.packedGroup 6 0x1afc0eb4553802617dc2a2d18308e247b2263c349050a078c4f2434981ea1c0432880f4866f1d1c77242e7802617dca1385fc8547078c1048013019203d40a38747046208bc890870312d60a8c14287010dfe474431c86af0d7e258c28682e712620cdc328896e866f258c28680130bee0ddc39c92d50a4e2372173c231045a2ff419b88d305f22584443896f06024c02151c209002608bc14485df0a6a02e4245870b0e720b9c4b788d312610a3e009822f0a6a4dc437241e383c60d3407a801312d60bac190896f0e7209a632e8701047f177c29a422381ea08c411141e3846208bc07a912103c624bc111c3130331078e118822f01ea44844a381e311b20c0c4a98013041217dc0ca88e083c703d4293814783c625ac4b38147046208bc07a912104d2078c07a8967044625ac9f580130bee177c2a9914e83c708fc0a381e3046208bc07a912100260ddc1a4850b04461d0c14782890bbe0a8c47a8901065a17dc24391d706de198433388d12782241a151c013069a0a8c4a9428f846208bc07a9121028e0d2411f8013051e0d344a985f706720a1424985fd11f64e9c4ab428f828e08c411780f52242004c48085f7069209a411f8339050a17f447d93a7120d08fe147823f12cd0a3e11f896b047e051c118822f01ea44844988339046208b45fe8961045e03d489087030e7e004c1bb80c90926438c189911f11b908fe0a381e3046208bc07a912100260ddc11683490a16088c3a1823f11ea23cc480832d0bee09a487c8841109a21443fa866112663222134c493067108fe118822f01ea44840a383490e86088c009834d12a617dc11f85df090e454211fd3eb01e9051e2a28147047e23cc4988eab127d08fe0a38231045e03d4890823f11ea251c118822f01ea44847558952847f051c111850b03c6004c1bb8231045a08fc7ab833104d217dc147896b22c21fcc0f5814305ae0b967ad831f11d109a6118822d047e3d5c0f183330662004c0a382230a160ddc134829302921efc3de81eb05ca1c52134c1470446004c064860d0bbe22c461d88c4847f078c009814704460a2c1348589098e45843f982311de2004c11f82230a160ddc0f5814305b63e6430685df04c2097c7cf8d9b0ac619a403b460d845e19aa2c4c231045e03d489088f70e061622134c01305160a342858377066205241c142238432083447b41498e861cfc4b541478a8a24f40f18013046208bc07a912112a209a447f860d032222ac00983770446259c4608c271322138c06492610fe6509c248878f0eea07ac0de80df028605240a380350ea1183605c88c08a8b1514460854512ce23fc118822f01ea44844a881e3002608b405c93711c1e0a344c8819509c50cde07a801306ee08c411681eb027a0cda2a2c545098f08c411780f522421c0c3a181e10c1a12248c3915d017211242634703928e064447b466989121d0c8c380b9098d1836306819111611836118822f01ea448445b45458026151406488b90026151406488b10a0644522a2c545222a23dc2c4c96b0e7e224c45c44c78432131c00945458a8a177c00985530432140c263c4c71201154e28188f68a8b234c2858231045a2ff407a801306ee474438082ff05f2333c31c813d060222643ad87eb110245844b08d1512dd131e2fb84871ae50cde8e882fe85d703d4118819885cf004c0648377046208b47078e1f05c24762151c5f71875078e0f182a312ce23fc00988c11322436c79084e28547078c009822f054622e447b896b0192082439f90db09261efc788877510d2038c2a992648547004c1178219054622c448080c90bee436c24987bf1e221dd443480e30aa64ed2151c013069a06448b087eb1e221f6419b870f0522032475588c483c708c411780f52242004c47a8951128e083445b80c912a617dc86d84930f7e17f4424877522c243140dd80e28333197416540f581ea15144ce88cd12e6004c2fb8741060208540ca838681eb15140cc80f5042a084418f88ae81eb066439b8545060208c4117838701ea1abc38786b70686254c45b8195891617f207ac545063e066439b854506020e1c3f5826104be004c07a819503c60b9c2fb801301920c041c387f306ee17f41519427092211fc18d81eb11aa24d449c813d028a3c1c49d42e7862624fa151c01301921fac3f98377046208b42fe9427092211fc249885103d6198409e82ff128624d449c893d0cca243449d41e3802608c411688c5116a17dc5fe87b711a622fc45b932d119506560cc87370a8a0c041c380f50fde1fcc130825f032a077c457832102e2232a0efc3870fd6004c1bb81970bfa509c1738850832f004c06483870fe60ddc474814303d6131c285850f284e26244c8898d245a243403a897e832b004c1bb87130bee231447480c9028607aa07ac7ef0f9e06642a2825f0602004c118822f03be062c1a080f50e2217dc4a988ad069e06540cb8313127e0bac1468ee10c1a363a07ac231045e062c1a081e303c21fac78881990e6e1514130825f00260ddc149829110a2162438188a70cda199433482a301ea24741988d9b242e0a6c487491d925e234c4ab40f58462360c778921704d603d2151c34f062624ba07ac33101ea0a8a487c0370465229e3f58f1103c2004c1488231045e062c1a088bf129a263448785fc8e071fac78881e10026)) (q (ReplayFast.packedGroup 6 0x28a41a78a2a918b0b0ca2948b98cda4bfa191c13306451fde28087f690ef18742b286dd0b8a190c43b8edf0f8630a245bc2b3057a33a2458c2b3056a33a2009c023002622c41b488cc9163004c011836706d222c448488e9133922c6011836912e5004e011834b0026231439988b906ce0d744588913116e1fb443c85e70a0e472a009c0230026122c1b3835d120225ac4a980b90a0e1cdc5b2401380460d2c00988f706ce24044b580b90e6e462a47bc8fb002617dc011834b243e179ca0388f691f70d9c01148f5891223ce280915c91e31fc443788ed8e66179c60c48e98e82008c1a58013091602e48c548e58ce61a9a46cc21b22d204b430f489789fe225a46ac1f10a51234610485072589138628184e0830315140c048cb80d24a5a464c0b91dd5231e0d586cb06ba4c9a460c50128bd22fe0718709239a1dba45ac21b22220732457c84d0fea503a456c0d1005d22ae18a91e886c30d8400e827318be137a453c1a121c1226605f80bd0a25225e0c9914303b620c20ffc56d03fe21c2445c001001a04623e9c043182a316a3dbc4fb0bea23223d6cc7b03de48623c8c5011e9516c6107807522962d7a2d7c36d03a914ae2d8852b0b5d1d5e2ca940a8ea31eb465f44af895e18ac086401d803a4e0a073c01d01cd1cae00e88c68c8f0074323470b803a508a381c01d25451b0e00e86c28cef007433b41a5803a06920d9c01d03651be600e91dc8dc70074a0e46b9803a465234fc01d0e551a4600e8d4e8cd700749a44669803a4d620cdc01d0335183600e92728bfb007494d4589803a48d208fc01d023d048600e81208ac300748f94559803a43da2abc01d1849154e00e8edc8a9700748664545803a432a289c01d219d00be00e802e89bf00742ac41fb89f617d42f387330d6a232444b86e283f307e40fd44db8e661d5a263c215070d0e5e1a9903a87031cdc69f43498bee152a19cc47111150cde0358ace86671afc37c432f843232720ccc55703310cb62b7856085ff0864a2242eb814250aa120c15504810b9e1b093da85cb17fc62242b187d62ae2151d42719cd0a6ea138d28851f509c645422ba84e3492111c3510f21077e1069122827f08ac09f41bd87364f320ccc6790561065628787d2816708a4059413186ea04c20a0c30723b503d6068936e805719bc98e4023805603d40098141118a22e42fb80231182121c10c8d730bbe4fb20a0c141032a008c10a802b132212249d54195842a00ac00985f7032a45920a0c96b004605044b341979f52214c7104149842a1dbc3b98f110fe2223438483868047008c67d80f48283085c00985f7019208bc24994112762211c2ef877323c60a22015c02301ea33ec0158013045a06642fb81971132088c0a481bd0282232c4ca80c903bd06f63a08223032e008c07a8cfb046208bc890829b11da23843f787cf037a0a3c0b888ae837b06f4009429b832e008c07a8cfb046208bc89080130536254446088e5127a0c24189922106523e6a14dc231045a0a3c45788b506122ff426f88be851f004c2fb822d0192124c0efc5fd19120c041328381282105261118197113208c411780f52242259c4a388b911ba25bc0a4849303c6077c498422381ea08c432983210595078e968830702e221120efc9670926004c064850b0bee0ddc118822d17fa234c4b0941112de438c332832f108106f64a888c111ca488419487628333008c07a8cfb12d6264407a82310332065c47482190e860c0464487ef06420c4c4cc8171127d065e0118231025623c20a3d3af11da250a011c02b004622c40cb80f5028e004c48085f711ee08541479164832f08c411780f52242008c47a88b111ee240411188f3032e097c17541978e82004c2fb8215045a0994180831f24420cb419581de8047004c01188c5046208bc07a9121116e064419c88b91802138c3f9878f032e043c0de81c1015e0a242ef843f2309065e11893e701e900ae13082ea8047004c15181e30412032407a8147046208bc8908377045a065c5fe80230056254c4c681910a1e0a6c3ad87eb06910a6e118822d17fa26340a2852711d100ae11880130412032407a822f22420ddc2fb874122ca1fac1738f1121b62234015875b0322253c19b85df0a8900ae00985f7046208b45fe82d306ee04f417b82ff0cc22144015823106663bc4130825f1f3e366c64f829b183900ae118822f01ea44844a681450aa5008e118822d032e2ff41bd80130546078c10480c901ea051c3a38513045e44841bb8023004e136c286819300560b942fb874122ca1fbc3f987eb110607ac09e82f705fe0c04330867510a21ae44ab894d028a1a7c46c8949043e4b2498742e580260324118822d05ca0d26a02837f0e7a0c041cb899885cb08c41168bfd131a143400983770fe607ac09e814505ee0c64474419780260a8c0f182090192051c118822f01ea44841bb822d0692065c2868193098e254c49f89990d721cf41828667280a1fcc78781eb02860b8417244c78412131a2a9c52711b1131e00985f722ca03d4147c747234217f20cbc3490546078c0a381970e820a3a0cbc013041203d43a38231045e44844a9893f1332263c0c8873d060a199c35f94050dfa1fbc3f9863911061dd434885a123da31ec238821f106601bc0cb43498546078c07a81470692177c2638553131e) (ReplayFast.packedGroup 6 0x3d5a7e8c71922713e8664086b89e5b152c17b4f198a9e47c206cd07f01b2413a789d177209d380e6ff9177123537fe7018f131e3210cc6ff4f13885610bc7044e039c063c4c2228f2c9f3f0a941a14f9d83de07327abc309260d11f623d847c86df08441b741b3804606ca212c471084922de31588b68d8b1b147ab4ee3841a3b8a7cdc47f22b118f604380830b2f004c017438f847a165a049c38f01250dbe2fb836e845308a431e452f807e14ba2c4d3250b113e667ee8e2f08523f6244fc2a905911e863d0889f20a134467cc84391a213e667ed84231fc53e569428273262d200e05180a710053c3e17d93250a953a3e5c28351174d147e2258e8f0a3d254e7878425884a254a7c6cb0f165a0d445534f8b85ee0bf41188c808d734c9435c41ffa13642748508f430c3607fa7c3c43520f93d865f18a8306122e9a5b4cf0122ee3f3252ec309060a2972477c8ef16d13d6e08382029eaf0ab41a14f4b9f9a208c74f4f3585560d02793d00f204a10b47fc4177a3be05da790ce07086a3caa5e0cbc11cda422421d904c9e1f41e4821842f1ccd33be6778db29e0f300c84b91129deb144c26b4d95869a2e5a6b4cd951ad210b46ba4d95888e10bc6e74d17814e09da082c4bd020a47fa677d0291e1a516c804409599de345c04a48b38e6a22cc28f495392a643c46ca4ef1852a490a28bc5170e591eae0dc87aa9dcf3bd479a8f271dce0a847844ee5884e36da37fc7210dfd3b866d8902307ca405261fd27b2175165e02f8596805b0e3c0164953a08643c472646cd987e254c57684f917ad13b60d284ec835307d4056854a834f06a40d386cc884b10fc21284371c8d35fe1528d7e9dbb007c1e74389a6120e2481783d9209d391633d859e82af055c72243bb89be19ec1dd4ebd8ca2505a039c58700e6327a75ad3751e6d3aae32e8a789d1b0ef401740fb8a8a00bc07d81829cd7015c02a8f608f330e343cc4e399cd638e2744c57b074939ae21a90c09b6b3ffc6da83e3205939866f190a31e8e4bac8364e598a062282608c8cd146d2dd65ba8a8114a20c145354b7598220c0c1848b749c971cec88e923e9c8b12ac26a46978e721a5a710c56b0ade4e3c7a946f18ae61bc449c4e1f814211ba707c30516092e260c98b888d4f1c9438d86a69be71b14364872a9b8f049c0174d8f8e3e363a6d4c4d50d01366e7168fd708663f7a6cac4231cc1363e2ee8c809acf19c41294c19803e3062352ce6f0d1639ca18bc3170c8e1a9269fcd3f1ace0f8c72c4d839bc641441f190a29aff0c548c64d4f9c0a45dc7244d3f9c8a393c1ee8d649a5304340174d258b9a1b1426f45178a2e19ec26f4b7996f22f0a1ddc3bb0b3d30569b68d6e96d32da460a8bba9a2b084c4d34ced8d92137a5b8cb711bc5339e87a8d6e99c73b4475883e31b01335e9b08ebc997f37c46fc842d1be5327675a8ead07ae35fa645cda91fc20f747e84c818cfa19e426f4c5f8d8606942784a558cce295262cc48718b1175e2eb872c98b3122450c416f82de4b3a438c86710e1311639c873b17b130ee7a28f1707aa3c8a612cd891e8a0f8c78b4c19804a057a098c193026130561838a7296d72dac6d844d180d21342603cfc120461a2c8134b0b96160c0c5244c0187c636525fed075206636fc1ea8dc6974339bc99b8e4a973f167c2a94b7f96e23faa5bccb6f060e29e25b8c1691d952dae0b48ea28c5f08f402f862f05e624f426f4acf86122eaa564cf871f1610ac7ca4ab98e8a1bea52bc1f703e2074251cc71f0e2e1a92514c2ab005d27962bc927e8f0b1bcc3c2485f80aa161c42f499d8df2080a4ccc0ff005d265602d92f893230de41558935005d113e2a2844e92df277c501830513d924c637c81d091bb12cc26a4147828e25bc46e83071261263e056802e931b1b0c2754835906a4a124c4d28505991de65b58b7f0ef1261e51c8a4892ff2ebc1818b7892e724ac17e858f0b7925ae37086df2131259e9268c0292c72e841828b7092c3144c26a495d8c8e1b8a274cb9f08fe2e8a19dc33b067a0a220fcc4e903f125668438faf1f1a4054150907692af1b0c2784835906a34324a9c50509ee2b924a8c1a7129f068c01744d189a247ba4a5cdb107ae401a0bdc04b02f205ec49a894b0182072449640a98152107a363c6c70a49243e1bd8151040522be45792d0863b0c943a4821f0cea054418e890f0d552536909916b2285252e00989350096047c0604949843e054e0a98182928f117489649438ad644ca334c1c9040513be0538202883b0c4c334441b883a106c2eb84ee927f39ac6c448cb8ad208d228ac51511951d5e28a8756927b1454640493b8a2a4c8a49cc515281124d628a933a8c5b145431647858a2a1e12401c515100524ce28a92a88d3b145434e462f8a2a18ba082c5150209158628a8560925f14548e3492d8a2a43522cbc5150b2d155e28a85568d37145434d48098a2a202207dc51501f51cb628a872c84071454101492983221adc90146e38dc61a9a3b5c1b50ed524962c5884e923f1e7c42d8c52923b00dc6174913806e015403d490f84ba061a484c3e322ed04660778118920f16441e7475386521d4a480c56d278523fe01b926681670ca405948e991d22bb247dc25905f9132e33692091172132c311931b197d23de28088a091d32b2456848cd99c6))) (q (q (ReplayFast.packedGroup 6 0xd026d7c095081a47dc12f84071b1e02cc474827d0506365626282b7068123a64748d951e123f6a55ec9ed06a626fa350c36f15791036190828504be398c141827d016602546c782c505724e5c2bb85df28964a0c2df81e708e20c045ce8acd0e720c7c4668dff1b5e45dc20686110bee1a82731cd8f012a02cc12f827d05060a142ef93971cc53d965df8afd06a62fea5c1cb8317862d641b78aa09e130c9c1a888e89d1f2e8c5f0835315d1398e23883011cc6131415b8341173a2b3446687391b5e18442fb8e5d092a23a459b8351162139762fa85f715a6431c1a98b409b5f21cc43a881d0fea24146d78e8f11d136be24a840315a627e41d392269b1f0a0c5fbcf0b22ee3fe250ec4951cb902561908094943340646d78f0928b6401204ac0951235281e456846e92f70f048864095812a126a4a9c953140e11dc50c41f99b1e2b3204ac09512f5040650e848b17ed025624c80b304c2097c141827d050a3c6412d874b0046100c22e83b506261a0408082c5012a3e72080c3b508c212ec2628101096207e409d898e978314145114ac992e21cd439f8bfa915b033c4564603927a180c39649859e6e45dc820497b84be460a059c0b312370a145e04631a2ee3ce2059c65d01650d0e38d897a81670a0c1a1898501650d0e3a391b9098a12ec37e916303de049c35f86bb0962445c31883c1092d02ce130828304fa131415b82850d9e097c011849b0932100c8a5845d003a185c12a8dff068645648bb87a31eca246c43385870c863eac564903f016640026fecdfd22ee38d2490c7191241465693c93d4a31b4f4c6804e45878239121c7c38f0039460e1308406a2db02b42894bff966a2f7c2fb8bfea2d729dc5508353146945a624c898f8772118c22e898ea2c7008c2f6915b8aa61bf25cfc0230bda1bf43908b9ea2b30cb42b6856320b9454e502848b17c11f1e5d38b3717c22ddc1b78a82868737fc3e38c5b2176158c48d434186860d0438b81ed18f5454699892f4a2673c348bb8ffa9b67376c6d18db31b2e0a846e64d959b2a2e9a470d13311c1453638c914ca297101c8a58402a29b1c7c3928516a2970edc24c465586ee19528a2c0b901c104a62fa8128a27f0d3c9145133a2a6183a898cf411dd23cac1508ef6a24f192c3778757003944963f2835a8e4f1c7c39287270a2d02a62e780a8a23702ac19f8276a2170a946bf871f06853e7e3648f9ea1bf0c245f948b5a1be36fc2248d648d8704b488588b489e71b0c279496392c62f6a7fac439084e3fd22d5c0550b0e16aa81dcabd060a2baa7e5c73b22361cec347492f925e3f2c81d512386ce04ac45a510b817e02f42a2910a89df028c277503b925e40ea890c6730d5534fe1838b5a97fb2ff469f8449088e44c276ec2e51db944565d38a8306062dda806c15b22293fde7fb900d085a406a88fc4471b79387e04d8e1ea23b1cd45bc511581a24de23a8c7511ab92aee50183091351261e4c38a3c944f289c55d8a2b060e2b72889c4c722c646ca0d4c1fd035102960528202a17f42fc71a8fff08923fea28ac125039214540175111841226c220cc419097528a64aa8a29068544164aa834305560d1c01781f503ee01b22d5d1050b5530067c88c011f01441e49a80c0a1f304ec2624fe384e64e1a7e5c27309bd31ce1658c7305a1252e4a58ff88aaf048c2ab4fc9a2ee4142783c2791e0d34468468e65182311248444be79fc63f7c2248e2c94d334447e78fc91f9523364668c1114f20d345344b9d973a2f9a87bc0b91ae9106625384cd08311f5618887d521750f1e66583c69f7745dc7dd50f58b2211ba878c1f1227d438e1de806ca1af11c420250d58c1614aa1e4cc8105f90f1e97483c70792166417e50cf87ca42321f0d34f07c237841ef8dba87c30f941f0904e89a30be426882f69947428c6518de2a18336241ee8f22a07746f426f4fb1a50a12fa7d1c72d0eae1a027c1cc8105f13dfe08182b29ddf3bbc9134dc78276371a72ed12d080539362248de29c8f18342334e0392760acc2a0938897cf43045c783511785253e9b4894f068121fe07780f11f611a86701887f0ac61a82206cff51d523dfc723840d1f4521fe43f8e1908663e0a206c091081927768178d5d1ecd1a86350903a90c34094811860b20290ce619c886092a7122c5f3486193ba415c2208e4c8e53158c2c38860884b10944a98e5d0e51433649e9394a19715b485650c78bee17d45554865a5722192860cb9d15b940ee81d90baa06b45dc70284451e713e76a25874b127939762228e5c9eb707d47ce4d8f890e2e2a68fc7251b1d040e0818f5a99af1b7c8544cbf8e92347a2e9ccbf19ae10d42238ea88833174c20c4e498ba6107a432cf1510ca38122ebc6512895174e2e985d68e5339242199034898303fc260453d88d2119c0f881fd0e51096e29e825aa0ef399483b8433211140ee021903a9ecb3d947b484331c21426638d846ea0f31c3c8d44bff97be2a045ff8ba4876311741d892b2a0eb1d1437e506383e211ba761d0171cce06d476150439cda06d4763433d867a303660682b2a07b2dbc8a18b66a07700f401f8df0a06f3214a248c02a06711b47f0c7250e4218dc30640f7807e03da7edc353170908be117810b250a09c40174fc58c1a11b27decfbd1f8a0f547dd4fd78e3e1c842cf4f578e7a) (ReplayFast.packedGroup 6 0x208c0938283059e116c2f78f190b9a0f2c18a90e90b5d0f2e1898127012a15e4141817310460e9400c82cf08b651742f785cd050a09f49c4825b1e32180c8b98261002a0c0422c8327237a062c0fa81f7081a11c4363846b079510362bc85ef0b7e208c20685348cef271450f89d9230a27da29ace3d1efa31ac55f440da8ba15e41d2927f1046177c486849d0cee10348b593130d4201d429a8d5f15f91a8678489e113b20dbc4fb440d881a1a843e380751bbe35bc2198dca8d43169c059860f0e22199c43991950fd2283481e440d9e121a842d387111cde42745d0840c921b135c33086770d4224348b593131eca14d65c18733142a2b7429a8b2a942b4f5467b85f71569243605987c700ea331c6ec47c7953e28cc1a98a748d433c240598d8f138919de5ff87c71d1e1cc455e8dff0cee0d4c29a8b1e8cef2b443508aa88c070c4c167801911624d522d7cfe308b1116e00987470dfa3eac8f686bf225612fc24b897b1a190a6650b8ec082e70c7c14c8471012a16bc093827d050615e42f78173237a07b42924173862616bc130829908e2097c202809528ba0f44093827d05060a14009830102e6116c7d882ce82e715e478c85ef0b9a096c9c4847128ba148c292872f03da07c4278846b079e014c01082b309620b3c0878e05159a2334562848b13f21ebc0b94131959a2334989848b02610a6618f829888b30064027939a85330c8450a825f024e16bc130890d012a004c142827d28ba116c1d085790bde17341418255053228a41de910485330e842bc85df06020a6422c445b874212d422d87191dea2ec426b445b8a4631ec1f5914688b3180c80a83eb02ad0a660098acd119a2e7472e9313232a184414c8ad310e6032c3ba881d01c6116c22c83a70cee02e42058ad6942b02542bc85af0bde09f41418a1519d2079c68682b7097d2afe75190270f663c2a50bd08701e2285a50ac283142a0b3c1898fb0942f3cdc7328cb7211504c64dd8130942b0c4c1908a14941b2edc6fa8ade853327e44dd82991419285604a84b50b5e0adc78c825b024e09f4141828506021a042bc85ef287651742ef800f127a1cbc4ac86cd892a381456688cd173a39749898611232a21b443989f915a605c440e80cb08b2102c5b34603859e3c6418982b28b5f049c3a38283012a1bf48f6871f07ee0fac12a8b9e824f0a140938283272d0de6847901521121b7c50a42ef8af2208c2d74127824e2dbc19080950c060a0c1bc812704fa0a1425f82cf0c6a042c3a5849b0af217bc93f82ef250a22c48de90e9211230ac87e8af5145e2afc3664603812a049c2bc83a50032005c2f5828306f20b3c13e8603097e107c31a83131161180e093849b050a41da1bcc095024e0d1e2bc8822824f0c84301874b012a15e42f78283024e0b3c177825b04c23c649c4945d04fa0d1c7d88379127a1a0425f84cd04be10121a3c5cd07d63afc0fb81fd04020d1c49e92851b51049e3018f19012a15e49c4945d050a013c009812706f7281c7ed863720ed0bbe1bd82ef1279285679b908f1ba623fc843460385062484130825f00260254189860308e218dc20283b7142a285c1674a158af212d4731460386260a0c1a1892104c2095412f85eb002602542bc8603059e28542028a17897e17ac13e82830af24c5c0859285077e44ac1d08a28942b0fac2cf9317097d180e14183431242098412a8285002602542bc84b5056e180c75c83b707d6463483b49e388d611a430083cc8263271c4f18a17026228527fdca5701813afe75f849a9fb722b4306846a912f127444b4e879d0e122c23c8bea9d0f287c23b8a0a976f13f42838bb69c0b38f48078433204137d627d8ad6807737d401d803f1c0937d6743803d1be93eae3a3915a9bff28b453f8cf714d52dbe2408b6e985737fc6154abf957e270278fc3eb22192bbe4e28add15fa070c5774a0780260fac50384989e372bf4863919515b93c264e189f506a6288275fc3eb0f253ae6490859f0c053a960098f192506391c31b439387263fe2504d00920520f547fd432da2b20cb478f855f1e3511ce2418473090a2822080c101090e12245104af7915a11b255fcaf7122e2afa750c271055618f231fc61d0c7e08d265bc563196d3a76456870b08d13a5e37991269a2f12ec68b84b09cc70adc3014515839614525f8c4fd17e114f6601853c9bff06e40dd8df49b5f1ce42904d778dde1bcc49c4d17a6e6131262cc70f229d2e860db81bb1d490a867508e971d3a3ae41508ebe83c7084c0f14b6fa16a122c24389fe8c231ce43084b61843a074c87f8d16943b28742034ac5a2623c2a252c4a51d1526f601c80411aed254e5b08b6f069a2b123d8cf1904b615dca1b938908dd1a5e05e8557817e00ba08fc0bd017e047a1c7c6ef0de619341c74181847a017c2ab411f8436047c0c0469599ba1ec494c463798b2254a301c01d0aa618da206c9bd232a270a1a0c4070c06100a059c5a70c1e4afc34b409584be09841a083e105060a149cb8321016611c4141827d04be09841a093530bbe0c0404a86390572512c0f38b9d159a169c307886d11061a5204ac0b3050609f412f809504c20d049a98285081a2e826cac0b91b1f288c1a989f6881b36545ce8acd0b4e413c222909c8683363c04a80b304be09f4141840d080e47dc4748daf0572)) (q (ReplayFast.packedGroup 6 0xfbc1fc804904c602246a4801d0972197432782c903aa1094a2e944b052a173451481a500be0acc6cd81571f8238bc09880d706290696a2e804907f20fbc2bc801310da1842010c0e9002625dc00e84b9059218ac01085eb045a23ec1324021850a03a413e8977003a12e40c2945d074216c401082651e5e264402fc1d5016a1de4513848b0a3d008613e828501d216c44bb801d09720b24315944b096617341d0825b28ba07542ef8013047a0964129805f121a008423881a5127a1cbc4c88185016a1de43018c6919ce261a2d8c977003a0e84a25945d09720b242bc80131f3e06a42d883ed04b23cbc17e87190a46184675290768b634e2412d85df04ca08f42d8872f0c2226464e38fe68c2307547028185173a2b3418a88cd09160c243088ce691a7096412b840681d3234c32e80e8931f3f9c71784451f9903a646982850aee4a0c074497f8ac62ef42d648d3803a16ec35446c7a0ce375479c945b21210c5e4698316881b1b1c4bf438f8a061032116c22d071d0cf6053833c87630fcc1d8498581a247aa300c6011c8925862ed911a9053146c56446f58e924482265c6c91fc50e0e11889988297052c265430786e60e0a0b8c30702e11bc637a86f0862f19d418b462f846226422d8c2310c5d12a624885b086c320a41b042af9c8e11a415788ac877712a41dd490d84ca4a6420248fb8ae221d62da84de8e4f0fc403646c786122b0a350cb0b165516be38d92528b3f07d40fe916c826f04dc092802e8a3f30ac76141b3843a06ca17dc1a905f502a6037823d04c9029605480a5119d139e0a29140803b05cc00e42a191de122405a401d85a204e400e411b9dce0a8401f925d0f4a1dfc08d80f101de3eb222cc47123ed0fd638c8726876f12641bdc3f108dd0d0664084df0c1a16d412783b70b3d0bd610b930c824f3eec77c40f5817246ca00ec3f5024e0b4416580ff0026007478c828501ea15e4027945d27120dea0d2c2b30d02255451483bd12c103d61fa801d0e960a1413e81271e32320c16882cb01fe004c22c819d044204ec07a808304ae18f497484bb1a1a069421283410e3e0bd405284f086830bf40d484e70681109612d928318bd0d06209933f0e5903d6165813b1e32320c3a5825b00260d0497482650b72433494182f50976343462f80f5093210921a0c13b1e3203fc0098259225e0bcc28f8dc7127a069c1a0451f8026100c8b4840688b30fd400e874b050a09f40938f191906096c16882cb01fe043c2ef8013056633a422c813b09761a84686851f0b5e020c51482371a4916be12d82650b72433469284cd2209147e12c912f04a5116678c825b011243948de93950b5e099200ec3f5024e0b4416580ff002617ac2f686c7009e12d4490834302660a1428f93670d220bc400e85b508b20fbc2cf451f86861b3c2ef912b0dfa1cbc28f8f011c5e3fb47f2803d24cd147e693839b11de02d451384890c06140c733851f0812281a363c5ed0bd60fd409382cb07a2004c363936719021a44178801d0b6a11641a1859f076e0fcc31b89848d8f0fd409382d1027609f42f685eb059603fc009912b09764a1498b9101145207d40fb8083077e094403646a187a2004c47780b5144e1de430184890a061cfc79e90d31a9e06fc2d0806f0932062c4c784028cef3204348461198d2116e05c8aa688330be417b871927250fd60b983f505a10f3e2018407092a0f3a1fac173033a116c78c825b07a2177c009841900de021c04182cb01fe371c1fa827d050a095c35082b325d221b425d8d0d0c22301c6fe86770d8d184618a8b9d119a2b34989861090db0fe4a2e852303524752308c4bb093a343430886c78a461f8c20992048c2311c424a8e5d0c2221b4439887510561dd43fa923b1de64d045d446a1a17233a463d852303e212546808d4487eb020c043825b0b720ff41fd83f52506317c25d86c71a1919de23884950cee02e457745bf83520bda20cc173033a116c2ef80130596106439787190b7e099413e8285047a1a84152929511f6149420381ed03e251740568dc691f711c424a88fb173a2bbc33b80b91c7923ee6038315159a233472e8c690c2221d43fa93411f191a8611e872f02e6067422d8f190bbe31cc94c90b919d210144678471092a1a846038aef19de19dc90780b9230e2832350c8fb22d64c4c350920f13c2038c4868773141a1fc41c38a270ef2141c5c149e19b2a180c78d490d9cae39d4704945b1ae123ee47d8a0d121a271e71784331fb1243605a877918d232a247dce6d1fce180e05a80b9144d16fe20c871902e6116c78c825b002616e49ca92830ba216fc94a860307ee14946e381ed03e20a140564603a52a0b2c301852503de23ea301c5b900260fc4886813b0976317c68645bf8e2e004c63991bd03da149412c83f707e243e4882453584b24ba220cc173059603fc22d8f191906096c0098c7b0a4607b40f884950a6a099413e8285120604ec2d7862f05e610741cf80ad0806106450e45af98e6094c8de8b87225d14d678c825b002616e49ca90cd0bfa0fdc941892f0b9a13c4701867f1a1a12ea22dc17305960b4407f85ed0bd61d1c8dc86fd03de1c7c348912a88b316d41278264881b141c5f843cb904607520b9c17305060a149cb431593f226ec4f5834d138d05ce190809502e615e41d2801924fe) (q (ReplayFast.packedGroup 6 0x396e75b81b71cb53afe29481569d4f22b42344e779cee3a9c6fc81bb1d9d394e2248e5281330ca404c8b869cef3afc0dc81b51ced3afe72181b720553ae681490ab0dba42a2752d021204a3a76218900e9d1b082c4484e759dbe1f0c30e8c28924b0e3449242938bee0a4a731c3690511395e2b8882304c24fa2722c82305a138e619086a89ac739bc2208449198e42441589070998f41fc218909c95f705ec57d4077a4d6003403b4afb87f204e44514a298db623fa4a7c35d145123ee0118d62901310e457d44ab803212aa0bdc00f02f5200e00788088cf70124663433d8cf613620d1c1a31e690bfe401851b05fd083610688fa820f041c19e46698396003c33442f584320bd20a5c14b24790c1e1988306855f0d744a7423184620aba17dd32505f538d60228e9c8a2b012c28a47b18aa21ec2497c023125d28a60118a288c7f15b431f43cb8eaa0f2a710d1630e0138260d586cb270d2f262458479179137fe21a917e9acf1d243558cbf1acd37f60f088929beb0c4c46b471586ea1cc43338714889f04b42274dad887210dc211908290eb16e443a4da78e721ccc5f14207840e082410589a687b30f647ea83db1b590f661ec83e51b4d311606e8e6e95e331145ed87431749256e10b919b12b5279605c8af0902743bc68285dc895b12b438145d187ba1742344c05707ba204c42545d180ae00dc2e890bb1002516c48f820f0f3a1ce4344941e80430a0c01089e499230f942b1803700aa4c8411c879f091632426c7c17305060b4266bc61d1b1e1b7466b4dd98b1a43d42de4dcb82b20bda6aac5011aa936a61e8917686af1ccc3a083569aef15dc6bb411f8026047a6cac12d1b29366e10d812d064a060c6cac21b00260d8c78e9119017e15126c7c56b0c8535d61648d6989720b2a6b1c9512201357e15d82f89aaf141c82246338e820dc418286670c66091251cc72b1471353e0578267051134968a684d28fb70d3c3ed4d1583e207f40c14cef8ad244a20d4c1a91a3e0bf2674c33719b9331e03083ef0115318e1ed8c628f531ea448944c985020b3a047c82d03d6023c2644cb785020b2a48fc563183a0f7448f4c838ac6247c8d34c818ac60f7402b85d090bf037442f478d8f1a0012635cde520a60f8c85245378a6e32ba38ec71d048930fe201845d080d30ae8af90da9133008c44c8f5a98434fbc5ffc28506da4e5a177d3ef04020bba1bdc37b08d5256e071895b10052fe634c84ab1d1900a638c802885df440c17740df842a037a5f8c569187d2e862fa8ba0973f17d42fb8b3e826b04d402848d5973e23525e0c491175113a627489ec977b125c292499193220912205c40b1f350c5e6f98316908f211c0f29156976308443328309184112a606485f70951235624a83b5248a23542364ba9841e01d439e8309242a48b25d0c0cb041e11dc184934127aa1fcc3ba881d259a038a5cfc495076a1c6c39292e681af035c2034b878b8a09ba5c1ce530dba38d21ccc39922f12d9e9d4834896171e8c433864124d2186c7d643338cba0cca388c71121612bee22193628f5b10e421690608dff1c6c37f47118e224c2c8284711888a110c73845ef894e1eb463d871f25ed174601b92508b17162c9a1906a81670a1405944d987821362059c173012a08042bb82b9058618e432c83cb0cba02ca0f3caef15d902ce10084710602177c2f792830ba2079c7028acd11d22e74059871125f502ce56688e901662e72086c1f702191cee1ba837116c5078e39d81e295f30e840284af5809e2b4a579c579080a208a577c50709f62b9256fca2d06a629aa56bcad72462410a56bcea31c7a06dc8104ad38aea0e92564c5f71ae517a62f483a48b2b15e404a44658b2a1192562cba315d22f543e58be090bf182c42f4ac3a49e36022c5c5850b163dd255fc58704952af66b188531b492ae613a82888df71c6c39086fa94e705348754a559e8a182c7a34a538d821d1c37d4757a06e0a221e6c7570799285e9e38f1489ab35a426a44eba37e13aa50ac6c1157128365f18ba7060a2dda0c4ce2103111b160f386c493f338e495b49f393e6393c73d84431ce927ce4f9905b088a42a24f9c449088e41524f5c5450242060a4f0c8ab0306053497e49c7938e3d3c2b28f50938f158c2af855d1ea51d4e7c790211f66427c7a1909b0b8a1d4a4ccc449086642024c8c5a71aad1b1636284de930f42ec65e90ca8207080c081833c884b181497742ff85fe1092401c2ff1006083c4f9410d83fa0434456493d9782286a47dc207222121b643b8ee890070bfc2128a728ef7199452a46f9887235d2366c20f0ca91a067728dbe8c2321ac3bd459f8b3e3ff22d8c1392311167e82e8fa71f0a21dc82d44d59b7e36dc21a8d64895700942558ef4884b085c68a438f8c5a3e8a14cd279145508b65298a6c84030a0c01041a58df234a20abc38f15ea2bec27d8af282632be4580850317f1046e401812081af241c200405f85324052010c021012a05cc180828504fa0c84189831f0572197425c945d2896079c259939700be035c70280e9959a122c18a40d78a3e046a02fc4b3002651741d083eb01ae017c70240d78b3e135202fcf19272e2b345ce873908e212cc009857928ba096c4c685df0d021b342bc938928ba3e741008ebe804303a42bc828504fa004c01082570106) (ReplayFast.packedGroup 6 0xa6c62581d518e20eac68c84350506354a1d5c09f0af6356c60f82b11a1612cc0e5429b813e15ec6258d5b07560fac1fb84b307aa30146098c1718660a6a1eacc6f1a0e072e0e58807104a34b21d5c09f0af60e94259801b075631bc0db8d3a8757027c2bd85110a1a143c2858ae115ce2b8c572898b07820ac44c642a3813e0a8c625809f097233d41ea8509013e15dc1d584b919ea10cc672845d25064cbc74b43d598960eac1ea809f09720fcc607880f07e10f5604f84b90f3a20641ea8ce519ea127c284c44919f9127e22e809f0aee32cc9418d01096e14b21d8c201119e33f21d5c09f075612e467043ab813e0eac151c4b905450eae04f83b1075615cc28b880b0f4e127c67e850919ca4a0c37786f70de6008c4998c6d286e463422f87848a2f0ecc0e58ca104ba303a24fc3b111510eae1d883ab047708ec67e43ab876233e41d588071072142424f8ce48a13201440883d4893f027c2bb850d0a164a0c36786f719ea334c0dd85088857126c24b8cfb08be145c571423b99f20eac40587a70aba08ea1eac5c9086a32ac13e8cfc876312e404f429b8756072c611428f8c4603e463a41c987aa0a6c62640e78b9a1a6a04fc87b1896039c1478d4d0a1a142c1d88c6f1a8e34ec21886db1a26027c60d94250392324a04fc22b013e0ac46838511195e50f440543b18456027c89b8d40839306bc21587b281cf08ac04f8afb226e0a3c6a680e7183607246ac8c9b093e209c3d390468393027c1158afb01ce306c6a6861b0a1a143c0e48b991a0d072604f822b051e0ac46898d3b0862351a073c09f01ce1d8425a81c8839714442878e84839308ac04f8afb226e0a3c2878c171a6a34cc9388d030562343c2188d2e81cf027c1158afb226e1e740738c171a66307464740e7896a027e04f828f18a234ea04fc87b187a35341478cfd19ea10c467286db0a1a142c04f8509035e3234262409f9a9a0a3c67e809f107a1e9c621409f802621ec1478d4d0a1a142c1d88c3d19fa33d460786db08623394a1281af013e1424630883d0f4e30e204fc50d0a1606bc0e481cb0a1224b441b8819103e027c24f80e719d5158602e805b0cd10ec63fd8013051e31546a98c1f076231c42168d19014232340e481cb024a15821d8c28f1aa608ac6a68041085a346405083b11a161ab46a8825d194e0ecc40587a70f66325a62ac28f18a3110c6a34c43a08e31fa3fdc87b051e31542218c50813f028404f87fa98731ecc63f4039807201046024c318892346243dc87b089234ea616c5750b2616f24c5d22b0e3217ba467c44919e922a689d8c7e8767144428783b290f70a3c6a3483f8866347241dc4451aa508ee11d8c7e901f307463f43f187d60fc467c47fb99561724672456b8ad6262c43d87fb0a663bb2356c3d50d590a6e73f83aa851f0a0c13e8201050a3534147829b0af20e94018883b186250d44078c42907720ec64b8433190d20ee6a68cb51a9a1434285843319aa20fc36f81bb08571e9441d8508853709f414d8c7f187a00f47a8429b8506233c14d88a9037610ac62148cf98a210bc68c428f850608041428d4d051e34ec141829b115206ec625429b853622a6669844518710a6e286850b0dbe142441e87a7053630b42228c7e853750bc62d8c3c851f0a146a694270a1a142c2bc83a5104600c446788a90a3e0a6c36f8509051e20fc3d3883c919f15e41d28017119e126ca19945c996b34644078cb49ea332ac672880f901e20fa77fc74911c9387e1ea83aa901f203c2e443ad8a22143c02b83d707592ef6a2a849a95ff080413982888ca740b495e8f968207194c4908afe80cf019c1268102942f3bfc6fd84411e0927ae77d84471e0926766958a168bd30854a00415380260214040899c8257047c12f8152823f04aca27814f21d2086c1b3811f0399054e009821b23ee44e4096815311b21c5c38d8185030601140a7814d13d61c2c8ba91ff07f22ef42f48e1e8e0f0da4383910b06c235fa7a7c73323013ce6657805722e1396e5b38a24930f396c83942398472261a0baca01143e26cc508817513e90cd60c883349d87095c667808a801f003c7614f35801e3dfa6bbc00f1aed13be00784ee9a4b003c69243cd801e0f321c7c00f071d040e00781028237003c08d40a5801e0292797c00f220d145600785149d2f003c74b4e03801e380a724c00f1c91041600781048a2f003c28b40fb801e03ea378c00f0de11e1600787849277003c49d4939801e24e249ac00f126918b6007862c9267003c499469d801e1a722b0c00f0ac124b6007892c8d37003c34d472d801e1cb2101c00f04053c7610082889917124c9d643d987b2322a78dc20f23491b1e7ef90950d8e1a2c8484557843a44648e9855703a92676007821b13393c560078185010a03ea2acc21f0ab13c261b393968fc337d49b4812084df0c841ae864880070ca42b486e10b8a0d643f087e51dbe1e8c137800321751f2601f87c89013202493b907a9de31e743b084791ab933b672b945c911f19649d94649804619d41a292872672093c32b864919d905fe040817e8447497c111888f021e1f6477882cc9987330c7804727810202144a843fd87fa1c9a77accc720b53b9e3458ecc95832b04946422d881a08b4544477182e21dc214cc20726260a62772c081010a00ba761c9330d55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c2ac83350e1e1c141ae834b053219541bf838505f21fc414a886f02ea184c3cb465588e20e9400d80170ab20cd4387870506ba0a6493f88230dda195434882f9027a0af43368ecd1fda05a46f246558caa19b467386030a5d19b614c8a2b134e1e5453a46558ff6184c439878f100a28ac53c89a711a2297a19ac35d06960a6493f83a50036006441183350c720af47c1866d06fe1bb434e87fb0bee1954402c145100a2b5232ac65514f21ccc1d9480599ce051405c89f08ff74b5c53a437f82ea0a642f7837f0fe61e3c4448b5913b22ad44688b1a866b0a6416692fd052a1a4409e869d02ea1e5c8b287eb0fe21f64437860f066a179c55b4335866a272c67b8b1c8f2f2d5c5598399163105d614c8b6702ea032439e940523161fcc3ba80b915d23c6c519473d8e7a1cdc5fd469d85321bb434e817515b62e3405c819107e11a761bb82990bee1e5c4fb89f126f61a723cbc79515ba2b442548a2a8f2b02e490f83f103222e42376cb2b139a2ca45968aa7161e1ce405c93468d3b19941d9423b8b7a151c11d86ed083e07dc6ec462d87ee15d4073862d0d3a1e161418e448c5b0fdc316477b888239ba3adc4850906288238ac473179227ec23b81748e27166450f469b81363fea0f3c69b09fa079a34dcaef17ad189e6c081b91bd1188e11392008463189c311401da54e067414092a707f644dc2dd801d04621a6c36bc4b50aa1103684b91bd10e908c614092a70b7608c41f6804d226e18dc37991ed23ee0bac060826104b2149429181ef0e3242e417e80e91f821b5c20646f3932e2a1c23c89b28ddf347c17c4231850215d489b92a707da098402682d1059608c436dc0a10b611b3605a877909222dd2356d01b0d431b6c80b469b84c249f2336c37506e20dcc5ad46558ef6296c3368a8e8c970324072914923910a5e1a982968c673c1477e84351bf5039e073864b1e3118b61418e5682ef141c0bb91788c4f29341848d3e8c4725145c7461f8e86447230dd0930dba42522fec24d1b9517be3508ca92511175e6f990ee8b9307b430f4599938628844fa8a01136633cc508414d829a1a5a20dcf250835159e965803f263d113e22785388ac312ec3168d1689570d7c9cb43c58b320f14255802e88df016c2374551a11a3cdc8448dd3210e28a4847452f9fd63f9c2248e2e80cf00dc9db4051817e0142031c06300cd14b610f890e8a2f3ab475884491be1144666390a28a1f397c738850d886239b2285cfeb1c5e10d47ec450982a64dfa261c0e121a25042250d2a116e9127e064895a8867295c0a9403980721c52217c0390c65023e01c808e885700e43664425807210921f8c0390ca90c1e01c830687ab00e485743c18072475a1d9c03910c50ec601c9262875b00e48ec43ab807221521cec0390f2d07ae01c81ea86d700e43ad433d80721e52147c03911350a1e01c8856845700e4428419b86d6066a0e7c3831e1d027e02e9210807300e469d81cf08860a146a34039813e33c42bd8039039e341c1158cf104bb0fac3aa41cb8ae6164426141c9802604820bdc80302f614e42b09210807300e40e5809f1a5a12dc637403984ba00e40e48d4084bb097467840e781ce1bdc14380230bf9039e2a8825b01cd0a1e6bb86ef0d3500e604f828f0c52073c19e8039050e008c2fe80e70a8e163c12d944d0dde1cb2073c5fd0ae6313c07384de807300e46a3433d807208046a3428f8072072c147403984c60974678856708860cf40e583ab00720e743fc8761075a307a1d5c09f096e34ba19ec25d19e20f5c60d428f839e0a1469a425d813e072c2598d2c8397073c04f849d04ba15ec11584b90eaa31bc6ad83d10396306a12eccf104ba1284147809f18de0afc662425d904221ac1d683b31c3e306c652825d1a81073e19e81cf189610bc2228d18867b0eac19e42a38bde1c6415143ab813e173ca25865d013d0cf60e78c4b088e20ea0e7c33d19e2073c625822b013e15ec1e8927f183634ec6a0843307ba344c1588d06867b073c1e88cf118960cf404f83ab1a7611246a343ab8b9e51742eb8d76867b0cf404f8cf10972312c28684b3075610cc6338cd5190e14bc68743ab8a1a325c6388cdb0a5e34ba19ecc4b067a10d4618433d850620fc6a942a38e2e4f8214dcd390d55073e625829b07620a8c625850d0a1e142c0e78bcb179a27f405c8ae30477068437641cf85460a6c630822b1896027c288850d0a1e073c67a81b715c22b9447e84330892339467e84110aee4a0c37986bf0855073e14d822b189614442858cf50476073c19e8bc6839f0a6c67a822b0546312c288850d043a073c0d08bc5067b11742198ce484770a6c67a82a31896027c288850d047633ec10e81cf03ee06845e287b10a1108ee14d8ce105464a7c625809f0a2214342858bd3178e25e431381a1067a15dc2b9823a867b0cf4381429b84560a8c04f85110a1a143c285857b05360eac1f8849f07aa2f4c5e38bcd12f2189c0d087030c1a073c1e0906287ab4a7c04f83eb07a9127e14d929f0a221434287821d039e068424f83eb092a44e492b8be4893f027c286850f179612cc658913887e30a6c94f809f0a1a143c15883f1043a073c79281a1092a23745e543f185360ac494f809f07ab23740ea834b1896509c389850f0a1611245f68a0f280e2eca1d5c2a30456) (ReplayFast.packedGroup 6 0x3212344c8b50d111a76356901c8d230cbc5f046899ae2447c6f4467984f20b4230fccbb0065127e2f7812111de02d430f849e8b5b16b46bf4509863e1422336c4932419056e0ad90e282ff36b4404414f829e05fa007c671001d198e11389248cab12145e440678e821cf2021c04300cd190e503849a884b182421242af854a0aba316c491132118a601186c48c331d6c8a9460f854a0bda302c60505020a1481646059c820a0c73d45c191da136c43480af1e2246b41444361a0f235ca173ccd105ce19f433c83608b5b19f438345938a0244f22c1c73521e5160605b85e51cf914be24a91f683b3337c0ec894c8a434a049a6450b8bce3d3a275c25f0065134e0648d1b28221684269884089bb032410a8741280a2d9c3f585a109a73c4449b8264872b17dc3b787751e2221cc1498613047a0e52267c377091617dc1a48215041e297c53c8a7714de1adc39885e70cca0f021a4c5f70916032426d80e30eea21cc1a486130e722f0a240c2670dc911ee1448f1d189d02960528c85051111be1c291650e7911a657e83091465117e398896c884302d42f78779144e1384477441f8bce1ccc63443fb970a29841818b5c87a712b48ff437f8642352219fc7e706b105e612f8982813f05e404f42fb8402126a092ce890d510486477822d08f61de208dc737288e0f4a07bc25f004203dc1fc9025204210f480a40f7824203dc010811b2421048607b817b024a03dc25a801f00420a24090924d180613aa090c28908423a9208dc0230102048408d8803051103de02480f703d30e942bd82d0824b07a409280f79d460fbc1fc83fb0042405481190251e1603dc803412583d20fe41f780230092049425c839f096a22b48198fc505f604e415694250a7a3c72092c023009207a41fc83ef073e12e425a82fb024a03fc64c90371e390bee2338ea701fe3f820f4c1e9026649fc2bd82fa83d349fc29f837f067e117c57d851911464ad40f48bbd083d117e93f857b06fe008417d84b524fe14fc024808b256a07a420f924d239d0dfe19f8d5b067e117c2bd82fb0af615d4351871b0e4a00840248afb04be126c887913901164a5471e86031f8e3f0c2188fbe867f0cfc1bf817b05f50dfe92d833e868f07c4666433f80420cfc1a3902b088238fa1a3c43d087e390a19fd01b202e112471d42fb84be0b42176cd1f05f508de72384690c5218ac08642298f86436416a8d09001a2afa0f4c06108dd04de2fb80c92192466414840d58f461e7c433885b0ebe14ac2d686d90da6035206dc68b25e503562c085830781033e30787772289023e17a8c2715b100ce04780331b5608dc0678fcd1ab649fc7ee91f704023fac22084271c5e0bac7ec40cf87361d747f58285131d023e0198dab046e023c6ad84cf0935023e7ee848116de18dc10081e9011e08047f58fe91fba004c0198dab00920fbc7e980d5026e26142348ea7019e036c64c4137806636ac1f78fd3011e08047f58fe91fba0bac050808301b7004c30581371d3e320c78040d5806636ac1f78fd3011e3fa47ee82011fd638bc9568f00811f2464019c08f00663fa406a92a71f9a023c142877c81ab133c06a8feb00663fa4780856907a200dc1fb83ed04b23f747e98f6f217620047788f5c81ab0a14047c08f0402023c14180331fd238bc06a8fdd1f3210ec6768fcc81ab00cc7f48019131d023e71780331fd23fac76980190eb100ce66482ed1fd60cfc1a3837f0c12181426983eb1fa608a47178f010066161402b838d0aba089460e92eb28b632043ce80d501b61d849388665028a023c4438287207217049764229867e0d1c26983eb1fa6015c1c682ed08e23fac66480af04f63c047bd8037183a4bac64085c50f3a083c3b08229195e49c406581450759134e19f84cf87a22da21bfc33f07a22da41a3833f07d63f4c48f8f00868f0bb43a78fea867f0bb47f58237067e3f742208e2f08721d547e6433f85da3fac19f8f5d1e0230741bf8fcd181210b41a3437f85da08dc3aa852e868f3f4c5638fd885db3a4410082ed1fba08dc06e827d05063c047bd8fc10ac610ec048876b1e950bb619f8f5d046e3c042b1837f040230743aa83470f3a38bc74f87610506125c7e08455036a32bc9828fd31fca4a6425982ec86ff3f34780833f1eba080460e879d0ec2133c7ec8ac70d123f4a19fc23d09b90cd6019855d07ca217a13bc6630d6218ec398822b1bdd035e24c80d684770a0c76941cd842a032c45f9186838b3c9410e94551e5207320bac04313790106020803f1b0900c610b935a8037032c1b5401987ee00c42d98175092e00c443e874907ee15d41d282611046239400d895d0a9e00648ce84bf03da1c0c25841758cb200c61fb849b07ee15d41d2801b04c2005c2ac803104ce09841fb85750b7a164c121862d074a005c41191370b4209dc13c81c5068a0b24259833f249a24e420f872f0a1617bc3bc8521016900c61fb849704c215d42de85910b1e302c1d28019104600c44bd84d309664bf2018c26107ee15d493f85bd0b26125c316913705120d741a58e63074a006c00b8559104608ec14c858f1816090c018801908e2168419a87050e1e0dfc31c8619059a4bf414a8691027a05d4376866d127e08cc2b687a310ce190c36886d316e23fba0bac299070a05d43f891550f2d0dfe23883a50036)) (q (ReplayFast.packedGroup 6 0x9a017c1eb0f7e0a4a013c1a5005e0af4013825904c20b1c1408af91e5a19640178851107e0d740a381210b42133a0a3c02f10a20694163883f0cb2098412c92e9028e0af401385a1050207440fa81f7034e1e1c1d3881a83a32be42898bf9034e0ef42668d28834f237420041a5805e196416385730b7a1644130854d04b20af41218f83069620fc31c885116ea1de436680b50bde4a849a684dd096629dc69288e714dd04861b3802e80db004c0d2402f805e01b413182590242009c32c883f04c215cc0d381d1077250b409c8a56877347dc01183d108020ee428a934d0d2e2da41d4c2410541074603691f7107e07441d48a9b1362039c24585e721190ea60e8825901ce20fc1d489b7090e17921d4c659107e16841d4820515410ea631c9414840b179c2808f3c83a300bc0d3806d23ee196441f86390b422a5c4d98217040a12240e842058cb220fc54e86390b4214d452c86671c9650a453f41d1952e2a7454686651f95069e03691f7005e04840578659107e18e42d08263034e11d40e88401074e081454b8a9f150e26cc0658217042508161028a8513623bbc3404205840a26dc4d585f5113a07743c8420588fa505454441d18cb220fc2b985a10b7a16449508a7f14f629f423e89a8834f01b413191f704c2069c85981392699069e017806d04c647dc0908023004e098420085150c6e4d32036c851005e048401180270cb220fc130857301ce098c12c864f00da21d426f859125422dd47d086b1009605ce474817280db20fc090802f00da0a6432c8851015e168412181a71f3e07444668315173a2b3418481d586921bb20e8c3d117ed069e14c8779016a0d242f7406d84f60482017c121004e19642b984b3104a008c0268851034e4a9c25c919f14ae47dc13180af107e098412c81d500da07b401784af1f8a090424f41a7809a009c0604121907612cc07382890d461e22018cce7269a11045b840278062009c090864f10e904860908811107e098c0188401096612e4428865904c215cc2d082e5034e081432e81d0840b14845678be883a311d40e88d552111074654d8a851526139454b41a78a8e009c20b898c824320fc428865904c216848f691f704b2215c413403190a220fc1318811004e009400b865904c215cc2d082590b1a2bdc01891ed23ee128409092a1097214942918857040a1c5c40d8797045a1de41d4934d12aa2a44466884714dd048632c803104b2214441f826110ae2dd2018c6590cba1d2c32c865d1022009401380170ae6163457b80e7181609641218851107e098c13085a11272069c01883c91f060a940f782bd057e0484950817303a223a20b9cdb10eee3c2c3e98f628243005c1d24031845a048447787790bea00c49ad81730bca086475544a190a220fc1318811004e196488684a10ae6090c2598d24902315cc2c88811004e0b9432784de902319642c8801f120e14d407385730b7a20941d3883f04c2168440d8811014229a240dc22d0f2e02d43bc85f50196489c44e881b11de21a4309872f0a45215e29185250e324daa42ac3670511214613080328bcb374c7b8908d1e6e17949df48478e6e0e143f8886f16ce38042fa8a409003122c4d444c78192131c2f488010fd50dee2ff837a907f098441ec26327b120ee07387a08f5300dc3d447d39cd633bc3e98ffe8d032a143408a9883ab07548cf8a57097a0fb40368023009a24c241cc351069a2de2340c5f50d0101060208e80821b04347e244cf816a1de430184cf0bdd20de47389f0904f02d45138779100617ba3e8ce870de611dc245830913dd1a0639c8612837b36e40de86808e370d948d745f988e246ca2dbc5b71e61157e3c1882b110602ce407917b00ae02ca29dc49d228505be10b848f259e211c0b742138e6a14043e8417384264d6a059c73706e245f497a8bb10cca157c62985850c76216442d8761109e14ec42585f9051d02561008173012a12cc25c910301ce1c6c05982c316de017a38dc0b309351656535839914c102ce2ca8283040202540598173096634f4a1f85230a4a47b413e87190e3607bc0f8928309ae11ac15c871512b120962ba83ed27f51af6412865102e6194400986bb06da41d235dc6bd0d7628e2412c6511dad039e10080e6904300cc0b4893f22ee36ea408c2011c51203e10891511121022e64a92b50026022c20e88ad00c2510a404c395236519b61ca866c900f0324104917906a620163f984dd0eea481a401c20901720d22400cf111a9e0a423fdcba506a62baa348ca0517ba2e9c184869082cb0594072439d81ca1dcc1ce47e79216316c92e8eae8f2f02d43bc847f04591e560c886b707a91df62b493ce88d311a456d477796d63f023b5c57109591d7e2c88c4e8ebb008c74b475b97be0c245d146f98ac649aa1afcd650df235aa18bc35f068a0a94994824f216e1b2418b47598a0e23223a7d3a3228914d613085348e7b1974a18414ba41222e407c814a8e0f082405c850a88473fdc7fa901308463ffa382c48517511c0e09c836728a91b96087834b28a91b66100929c8a5b4394878852c83b745e40ed916e8da722348fe82908da31cd46fe921a889f047c00993f1008a02f412f844e8d8b04b42e144818bee1ef443790db09024ed2358c35d054a37d49b485fd0096254445d85888d5b151c76e46a392ce) (ReplayFast.packedGroup 6 0x80404a85df0bee31a43dd89ed13520774564836f27aa277c55d86491e66279c1a78a048207080404a87410e661ce45d38103174906960d28a2c88d70b4c94c41c5892a071221bd019095e40b42358ffd086e40a2257d019087a40a207dc085043e020407d43d987b21a72054c64b0152033211fc2830eb9037e0d780df17b22dbc6d08503069a3a3c4508b930b5a030a06fd2dd140202e40d780df047e0d347478b930b5a030c2f480c9166508fe06f92dd140202e48c58b3281bf2f7c50080b9041608fc44887f316661dd406480df00de4b92240c215019220141c2426996de08fe9eb823f061229fc9eb823f0612200211fca0327ae2a04245875a842723a40e5c345049a004c3f0419b815e1202061c26916ea030c0cd903b0a1225bc0e58b7312c6138410941cb96ea030c0cd81cb04d240ec4b78b7325ba2d942578213047e1c6a284c0c304d22dd4284819b207514260618b750a06149c4b1414d80de0612061ca0d01862dd40a6854c818725bc13482130192030c81d91790fe61dd41a982150602039403784dd16e5084e7078b34829b09a4061903b12de464c5b940c396ea15445ba8301043604b40a780130186053428440c396ea04ac4b180c3042515369eb896284d32c7c1348ba2842725bc10b80af042509a65ba844f16ea25bc568854d170a0d74134921f1419153639d8b7512de2d8c5d286670e7217dc2a68ad103220b6c35b8ba706024f7a16dc0c9051e0f543e082db111909a65d2801317461ce44b7830103a21b0c5688269163d0746009872703a244222a8c30111b11536104821515a1151e4758521a67a0f8c81841b7836e1e343d9451d98b608cc485803d1c9d11ae238846b23da144a235c20128ba11c42bc80950a2614740278049030a4e24a1f8d8f0966149429181ef03e21c6423584d70e2914762bc82010749145604a8ccb0ebe0992289c20116dd133e19b912c824b025414182c8800f0c9409285c3024a16ec0034125824a013c0248184824b2b4c09244cd8ada1df225ec19103d512be5c28b95060a2d72252cc59116512861b28a14893f17b432d422d86a608b223ec32112ed10061818b0c87fb32fc33a802324910de68608f4482df01d40b742d5800203dc100870081fb157407e8bf081f303dc0009041040203e425c83d90d42407207cd01b09720f6207bc001208212e407c837905aa2bd4411857907b203dc13242d5809e32b480a84b9211e12e41bc908d07fa098c25a82d487fb159425c938d0c8a3cda1bcc25f097212d41bc43d992d6186a07cc25501f10b568479089210e374c79b86df11fd03e625c826b01f204e4616813304ae12d434a86c714322bcc380896b173a2f8c5e18b01249a07d41ec4001a082000416a84b904aa12d413583fd2206095c2a843fd9cca423c79b803d05760ff2135c68304d50b56000825501ab000412b800120820964690908b07a2374c16a85df21123cdc2b184b9211e4e3406a8f4c85ab410425c86d684d730b49c640f9897203e2114c5750b7903e612c86a8800f12e43544001a082000425c908e8003000404a82811a21000615d828120823cdc07c8229000200f47168e131c4639a416a800704d62afa114cfaf0ada42ec3ce80f921163dc4114803281f3168416082c7057600741318f710066374c8478faf1e6e382c16a8c5701f212d484343fd8ada2c2c85d43d38b8a39d21e4c6e10f910ee612d8c4e876f02448fd92aa868f148c1a3852486c32f9c1b08441087e3fba1b0ce33087a38c211dc5230a4a1c64999422d8a0e0d820fac50709fa437c54a41d58ac63b6448e41d185561b044aa8ee4839b122c05a41cb92de02e481d8ad0834f0edc24d41738e820324404412193d637ea013c4431e05008e013817307ee08040908023204a3fe42219020834317dc3a840238cba0984013817307ee0804090883f08e215cc32c82590c72168401182bf0b6a06840d382f90832198409c8b9d1a4e3f2c5c541a78ae6098441f8659004e04840b9820107ee008c01985b5034208c441c8139144d068615f862904f61c42011c83f004e098c130865904b200cc090802302e60fdc1e881a10c9e0d1443a81a7144e12940dc88211bbe3d0c3d48f72834f1b2413991f8834315cc130883f0242008c12c802702e60fdc1e88263059212f4085928525d234340d3919f28aa295c0d083c907fa151c1e980d6834f233441084a482e7009c00c81a704c200cc32c80e7024220fc0138263039612f40b98b75263e252c96581c726ae0b242b481b90dc24a1419387c882e7069c130865901ce15cc2de857f0242009c13181cb04b225cc8cf82d30cba0d140b985672596071c65e879d21b24d5c2218dbb242e3d9a0d3c65d04c200cc32c857304860484011883f04b2168415f81391f06209a0d2c5951505048632c802708e215cc12c883f04c218e415e8121034a153412185bd0b1a1bc47c1858f0e961cb4357834b006623bc9d68b790a3a0d9c51341a5804e0fdc100814785021c42090c36705020a0c130865904b20484974834b004e11c441f85a1028e0fdc24a8299047604243bc80b5045a180c204836906ba07340ea414785020a0c00985730cb2048401381cb0486349425987108243009c00c82bd04b2098420c836906ba0d9c32c883f0b42133c14082610475009e32e82630026))) (q (q (ReplayFast.packedGroup 6 0x7ce2ff85dc831b16cc33886aa827f03240c8818d0da504a60658128819f169c03a80ce81631414862884310f21e2c42087d9109a124c39a83732396490c0c881f30d6e2df405886e70c3a04fc19e836b018e0eda289c369079b0f3432880950e010f3632887450c921bf20bac74102e90e4e1e6839300c24d4a1e6c3d1079a0e4a27ecd150a25132e1ae84ca83b713f40ed4135817e04d2322c309101d0c5e18d83168c63025414445e58626191a2c9d1ed00bd088e1a882228ae30d444944513829e1792284c4870b2505de1a9817687bb0f7479c44c782d249aa23bd1f705d511ce02b8c6285f7179c53a402f86ee0b7416f802e811f309c17a84c7011d08fe23984770165061e10f8509030d077625c812483af124c471941080bf077402f809503ae1aa42b8863083af07742898285047e080424d828304fa096c02f809508f64e346c7864505f61c840eb42fb83ba017c289820109360a0c04a825b050a09f423d8d8f047e4e343228047013e095c3a582cb01fe0bec392890305fa380c7048955129e39244ca4645812a177c13283e1047a1a4405942fb83ba0804289849b04b60a14141827d08f6017c6c7823f03af075c099921083af02549c6805b00c202041c4846d05fe02cc0eb8bdb173e1e420eec2fb03b917ae3528e2e888b3f9c99a909c83bb017c04a85eb0bda07743a2864483bb0a141008b6f047e41040ee82630ebe4a8481a41dd84022dbc11f805f012a177c9c6844504ca0f8411e81dd0d23280c5788c691669111610085ed012a017c14182d10bd6095c04f81331f162ffc2108032847f15e402f809504021e1202fc577004608045b7849b0d221bdc142823f104612cc02f423f8d22080424d8b6f00463994820823f07121112348c5770c634a0c142820109362dbc83b4445888a18c223acbe9061211d20dfc1bf03c2459a0ddc1bb023906b611081ad04051a0601182648997425c26584ae8cef3b9c74f433d86ee032419e443b804613121afc43b06be11046df443b86be10ec6b54655983a470c07e44c7842a27020bac5f7098d010e27084af0dfe1772020c1750086010223bc65508ee27ea337c47116de506c31b410d892e11cc82040138026043207dc01301f5192e0098ee48c93004c35d431780260c5a323c0130d610bb600982ec846f004c11b45d78026175a322c0130dc5186e00986ee881b004c20643c580260f12306c0130d2d155e00985568bcb004c78a4559802615622dfc0130e4d16f600988748b5b004c4a844ad802612b20d4c013035116560098d248683004c1a043bb80260eea2c8c0131f05163e00985be8b1b004c33b44ed802613b22b9c01315ed15b60098e348acf004c45643f580260fd22b2c0131b8d13ce00984f28abf004c72342af80260aba2aac0131f89154e00989568aa3004c68f454d8026317a2a5c0130e55151600986468a77004c3854527802650da284c0130d3d13de0098698883b004c20e44f580261832270c0130aa5137e009854a897b004c2a244af8026137a255d377165110a61b984bc81bf037c77f436f9ade11046f141d797c61a44541416d8d821cf206fc0230de902ce0b68ba301662f6406f8bd517c213dc0eb81db15d1075e5d18be103ae28040598bd9069623d20ebc0b317b2037c5ea84f714022e8c1b781d7091222821b7c0b317b2280447a8ba283af0c045d18013069e2e4c0cf8f0921c21ac4971416d974602cc5b78bd901be2f5427a915d0696126c5008c2115d202e4733828527d5046e32884a0816702cc5f087470a46075c5d1816d15d22f7c0598be10a4e4d7474687f30eea11c450080b923662cca059cba302da2ba410580df17aa13fc059835322f229fc08d87f30c721fa49ce8133198105b650081d717be2e8c0958a7f04224d7444887f30fd21dd43f7878319f62f8406f8bd512fa26041998bcf227247dc38c847106de155407081e103ca02bc0b6810f253e13ec29d84d686df04ac53f807103ae33ec5f0935d01be2f5401984fb04c209547a1909d0e523dca199c21106de22420edc20b0f96076c1a9843519bd075e923829d14fe2e8c0eb80b317c1075e328874914022e8ca1f8471053a491c57480df17aa13f405c81d706020254380834b1dd61fcc4cd41d78ca23ccc92588e5003219bc68b40df8026075c2148be10d7e1d1c06f8ebd233a19448f6809503da1aa424b800f0ed5037e0eb842917c21d1c06f935d06660254019442981be075c1518bcf140212ac9238ba314fe2f7c3988145061210a43728ac08957037c53f80b31745037e0eb829d0256037c5d1442997be1cc453f820f12fa26045d1935d280a0dbe3f787f50abd075e5d18a0117b212243a1836f0696075c5f08e8f069e229c5c986cb09564ca459980af25c6444a0ebc36f069628045ec84890d7e075c5ef88af14fe229c06f436f94022f6424493ac81672ba405982110e6e1b3c74783850fe61d6450040b384221cdc3678e8f070a1fcc4248ae901663b8c5ec40b386de1b3c562847104221cdc74783850fde220c41587830fea25f44c082a3179e50fc5ef875b01650dbe10887370d9e3a3c1c287f30fd22ba41b78bd5085245ba1b7cb6f08e2280406e836f287e2f7a1b7c6cf1d1e3d5c1518bce83bb08045d18285012a095c0ee912301bf037c57441dd812a4d7401941038206) (ReplayFast.packedGroup 6 0x7860e089af03a6267c0ed89a683bf07044d781d3133e13e427f89b1031626da0e0c1d9136e074c4cf89a722f21fb443c87eb1e221fcc3c787ef0f9e0d4c14c89b30e6626842fb81df134a38241ae88c72892099c4d18295052207840f285e70a0e1bac0e086e90c72043c38682d106020ba20efc1d9136e074c4cf89a722f21fb443c83531aae26ca0ecc18b027d074e0e98c21136d074e0ec89b10a0226cc24389a703a604e432c88a1060231da0ecc18b136e491c0e9c9b30bce26d4399813903b226c40e981eb090e3b520ecc367027226cc2f389a70e660874a2a81df118626bc4d689a509f619941a783811e1a3a8c0ec889501e21be444288830d1d07ae4d985e7134e26c417f81d3090e1404284884d11660d3c3fa8639134a348c15280b51911077e44c821d0aae49648fb83bd0786125a0ecc9b30e6607644d341d3936626c417f88c080e308541c387ef110620ac3c1814522f645f4322923b1326015c03885a3075e18443e241118e8223c4a0240b1816204440ef4113a1de008c2f840b1a18a210c3c582170162044c45e41ab8d6e06441b981ab05be0b640f587dc83571adc1b9828f03561f7c16b9242835708243ca418b8cba062a0d1cc1526321124651418f931212fa0c5d1ed253a1d1c1b48201092e062ca198e2112420d0c63d856103de13620c5c5ed040202541b48e4482cb24d429c413f80be4fb205bc9f7177e02dc5c7870315ba1c1c5e186bf06d21cf2072c201092a424a05bcbbf016e2f0c0d586cb13ee2cac2fb80c9243e23b456e88691e220a44133939e816f1b2c3a383650cba1bf2017c7790bee02d40648377005e02dc0b980e50ede1dd478888730526184c11582dd0d0e2db2072c0b5041e03243bc8f1b018608040cf85c0805f083c2fb80c906ee00bc5b680e50d0e184c439877502ca07aa072c20f050e0f543ba8164805f17dc0648377005e0b6a05bcc21144e0a643bc80b50192062c0c882312482099c86d87bf0eea180c0714039944e0a643bc85f7016a03241bb8301100e29dc52788df11b6068c3338039031e0f043b987bd0bc2038c07280b7027d068e3bc85f7016a0ddc53b8a4f0cce0b6a0cfc5ef016a0da40b9877906ce487c513417396f229749a8416d8ef217bc2fb80b501920ddc06186cd02da33ec10e819f052205cc133820f042a50345bc8a77149e0bec35787310cce0f020cfc5f701921efc788877510d23c6c5af88ed154105ce0cf86cd06ba1de42f785f7016a0324180829104ce068c0e980af02e6136c5bc4173815e1834496817282db289c14c86cd06ba1de42f785f7016a0324301921f01c61dbc3ba8f1110e60a4413385250512177c9da816d16f1149605a85ef01921de436682990c06038c3b78f11052608f4513921f06ba0c0445181730d020a145298b788a3f47dc51380b5060247b41cf83a1039a180c73280c1013a17bc401921f019216845bc926102e620e41f78257046225547eb84ca88f313141f783f9007e330c3548f3724460d1c743403f806600fc23c83d10a3e49f401983d10402187c1f783f927161dec345860b190641ba28fcf130d1645dc829403f806608041e8803f1e264d9461793c5047214cc12b87a310e23de201fc03305a208041e883f907de00fc292851f2145149612b858b12fd00fe847908b20ca3b0401f80da8a3f0a043bd4515895e12ee20a84990fc511e633b8ec888eb04c430f8459889217aa21bc6f31d0e0c243e88bad08f227d20e6c1cd0ef110a61008429123510be94284ba8853025402f828307360a142c9945d004203dc9a6818505a2008ca1f91f70a4a147c28a935f14590c1e63292eb041e4bcc657927118a6032c33290dd2806038a109c6e10dbe429a0ebceb9086e1b7c37090ac833711d45d5414da48622f414a937c822f175c4aa40f583362a0c0eb8bdd053a075c5ee819b15062e9c0a6811701ea02cc3a0812b140a030c59b84810696084a08bc471022e09a20a6c1d717ba066c54193d7174e281405982450fe61dd407a81d717ba066c541812b15da04cc0a6914481eb2cdc5d38a0501660c0412287f30eea075c5ee819b150604ac576861901e9066e0cd816103ae2f747b089652229066e0cd8321140a02cc5d382450fde1f3c1078be308522ddc0a1876324662cdc50280b3048a1fac3a083710bee0324910842f06d6099c18386af03164e1c5cb44298626066e0eb8bdd140a02cc5d382450fe61fc43ba84290d3e2cdc22c819b23651a7e5768a0501662e9c12287f30eea02e430c91b3166d10a650280b3174e09143f58f110fe6083c1b3835d15da2e5c59b80c9052610a411e8143028a2ddc9748bd08b5f0c4c97441d7940a02cc2d7830103ae01bc2698b3683af02cc50281d701922cda2f4c65905a116be59b80b30e7e281424982170bee03245d388a10bd211249ea41a18bea06821efcf171e8a29541ef80b28b0b0a24a1286808abb08942c2855d183a247c620879c8a4b14942d785228d3b0bbca1546998372000a2eed34509e9138627085dd095d1a5e10e920a85f70bec53c44df89be0bda136c0c9018a09b207ec60b07ca03f2348c191171119c6281874e8c93222c03d4647947a113c55345ff880642f405944f7811e468c17f43f587ea13da287cf0308623bf2286c15128ad0ede28789991f0e427a19ec50d1cbd)) (q (ReplayFast.packedGroup 6 0x225c5a441518d9e06a4584831902a2031c5a7852d03522c243678151018e2d3c3918081010a443c38c8ec282a306a458486cf13ae0c740bb8b4f156605440be80b2835306740d48b55060a0c7c01941a981660a7436781771566275c5a7817d891e0a5a0bbcd9b025602c45a7415193ae170c362810f156602e40bb40b1818e00240588b2d02a22adc0d480b1165a2d5c8b087f3109205f20a8cb5713b6124c1a68da08163031c00481510162275c5598489232102c617a80090d6e06b424981bf122224545538351016214148d88a3d1082210c19287d90f1621e40a6c14d0c7243b20dfc6b7037d06b617a80090d6e26ec284415180121adc0d689d7139a05440dfc34f0a1106b60638009035a2ca41a784890fee0c040c741ad842e002435b80c70a1206a61a581538642223a063c0c702a505f6a0889da8013002458d81d9018e2c5c0be8aa5025628ec58c873913962c3c1848bc116222e8458988d500e22c520bec9cb1632076458e8cf7161d002600485131639002658c817d162e272c1908009154a063e1b3888e82fb062c58e817d248e2a920becb0f163233dc4e54153818a2d620a7c18b00be479a00bc017003e09c447d412d825a031c18f93dc825b1974063c14f018a2cb45ab8493115e292c1978c8b06020c145868153156e04b468a80c682a70d2c1a681cb1639053e06289db0a3604fa062c0c5029e054610c89cc829f03144eb88c1109a1fd40a789b9018a45e44e6414f818a27644eb88c1109a1fd442188790bce140439a8367139a0e044e58151281e070410d812d27e236540a782c9017e18ba0a8c9cd06020e1a062c0c5089e05445958b55018a0cbc64583010bde0d3c4b48b1a82a305440a98a47165212244574153892605440a980c5042e0d9c0f186cf027231dc255863905cd054e24982170a02179c10288f70d1612920a8c44f0189031e096821b02a2054c9ff40c5818a2ad45598493154e22bc51280c7155247042d3830519165054551834b0c7204cc95240c795662a9c24988af033a2892062c489052e2ca4004c4890e6a0b7490d8009018e031405c921d0a0a06fc10b85831086205c422882b0bce08142a184a508a611440ef870f0be6250c3fc87ff0ad61d8440c881f0ed218ec425840f00f64bd4251817c81f32ab446a8aaa8073292c67b8a24803b092c59a401984c220f42ba80190b76096400e828104f20d2c13083f704c616841b3803901f24d3473281c101720a645158e5b14650566608908c81f3098401182630aea00641fb83ed003a16ec13c828104b20d9c01c82cd06d20804019819f055216f40698857033600c42af8411145e2fd2069c0310381029e53b8a3515420e645334039840200e4051c19f006500e615d839b0002013c0e981a909be164438c84150a4618da00ec0190b76098400c820107ee0f442ba82630b42007401182590b6a0a2416882cb009e03fc01c81f703e2028c2b380d300a6132c05390151e1636c43d780dd1c79029e16882cb01fe013c1008c0d1806154c35c8719005214a427b81391d7e2b340fc8b8b1cba34c201cc2630aea00641f6801d04b216d4100828904c2008c16882cb02b202ac1fb82750b7a4c5c05384f3258609d42ca827105960aa460c853d05960b44100839b02721c040d6803901f205cc1b0415981fe013c2cb866b00b3041c2658c0c803b008c00e40399a7a215c3cb80328033008c02c8039003250fa01ccaf504c6098400e8d6105a20d7402c8039031e1a9c57a82630d060964169892b25d207f40ac926f00323ad423690b3269a1284119424b8a2603d201cc0b300b22bd413180390a2603d413082d10506179c6f1403980b22bd41318261030a0b4416682950072144c63b835d034900e601982d1016605a41418ecb0a2600e202ccaf504c609840c282d1059a0a0c14a8c7706ba0da402c80b301ea069401982298bce2dc202ccaf504c20b441318281050600cc02c8e7116e2429c7a38ecb036e427a02cc263104a0f6c02c80191d690166130803315ea31dc13182d1050235840c282290afe209412c82330f3a43642398dc31b1a35bc02c824b05a6180a239c56904c200cc57a82d104c60a040c2882502d2070426c80dd08e6395226cc261006605a41318af505a20a046b082330f4a1dfc0c281c10032217473243db84c62bd46be8eb307b6006476044c3816600e62f380f4805f00bc01c41c983920612250c7a30fae0c3c019448792e2019c4148bba88b7062c07a440b88ba04221e1c34109310ef602f849b0f410ec68059003086a38da1b9c9e514250b6e16d82d08687287c4e28a1b127a0472174ca7114ea102c53642e78a0212920aac15502b218347ad42df88b6273216ec2170ce10b6e9fa82c885b3125c67f838885af27b407a8ad10bce43da148c5f51c0102c60c8873309261414058428f8852375a0f1c493165628f40f1822b86262c0a106cc2b282106860d083b083d7062c24d41e580e22b8a0f0c8130a89077e1f184c283a70b046af41c1934e07844db81d3133e079410681df136626c4a2f884d0fea121c0f58e5909c60704180842105ce26920f5c9b303ca26c424381d3133e08340ef895f134107060f089b703a6267c0f2820d03be26cc4d8945f10861e2c420882f00be07044d783cd0ca212841a589a51bfe34da0f2c18b136e) (q (ReplayFast.packedGroup 6 0x3b3a004c47d00362c7c00e8749139a2ca42458071053a28f40048b2300ea05143c080b116420c848ce865906fe16dc015818d03da00642568d168013006c4e6801d0e92062c5948b2d0ce650fc9238c7b092e2a9c0f7870700fe0024230872d0642175a03ac20f00ea4c0a058c0cb0d2501c600d8b29003a062c5968733007228f40388b2b016202540628b1f018e036459182a311aa2c9459086b50bea12ac3db81fb0d0a350c14340d9803602c41898b0306ea00e451e807116562ca406385a30b4a0c040628b1f012a00740c58b2d0e66245448889cd09563d1c245917724ba4234828879d0f4e12541fc90d91642378c12485f504ee0654359879a818f006c01c8a3d00e22cac05880c5018e2c8c180801b165200740c58b2d0e6645f444087cd110e20b465c866506262c0c2e381a10295031e00d8039147a01c459580b1018a2c7c00e818b165a2ca415188d5164a139459040c5803627345948917045502c600d89cd1652122c00e818b095602c40388b2b021e00e451e80c5163e169c03a90a31bc2096c78c82850042036429384c4818b043c1e8820100662dc47a3908d07f23f22058c019021e10ea038c10f003a0c844b286591a9200ac166801909824bf201cc01b003a00e414e8b2a8073006c594819d163e169c34181610c8e006c00e818b165a12ac283909f0772427200ec01b003a00e41a589cd16521cfc03880c706da0d945538141001101c600e80390a260d740584039803a00e4062832100e21cd400d80f9021e273451e816f12ee2c7a07cc01d0072031419085e880e3007401c80c5064a1964961403980360764596401d964e006e00e803900e20c7c00d93df0239006e01c801d02a201c409689d5003603e467b8ab081f3113c038c03900e2007408d8a44807301c400d818b01f2070452582150072289410e81390e06230c521800914c6179c27d834f235100e603880f90382062c00d81af007103e607c818b00360674095821f026622ac0c7813f13b603d40be8b0c831f006c4dc8aa9154605f6182862c827f03e410f81331156067400d820b06a604fc4e789c90b4e4b6209fccf7003503e6038801d149204ac0be407180e203e40c5813f156e276c00d801d16b24d043f987750fde220c5e08b3706121d042458ba1228a2d0424a88d5168e19148be85371e6d04fe07c818b00e2006c4ed801d16b22f0459b852f17422d0207cc01d00e204fc08e4071803a046c07c89d5003605449a087ef17822cc418482110e8233dc5d08ab1167601c41b38b4324da05c458340f98036063c67b81910036063c108801d01f22f0455a813906ce1a5c2f3913f001103e600d818f0422007407c8ab5166a3c2429780af02522cfa07cc1910036063c9a087ed10f203e409c83670d2e06a207cc30900361d045548ba100e203e20c8c18f035a06440df82a300362f0418487410e062ab45d08070837f006c5e08aaf165e14bc5d08b38835b006c67b818e8323007455a87031695063e00e89d90612006c3a08371120a1fbc3f587ed1056220c43c81ad13720d4c0c881bf031e19946798f5725ea45f44e7806f074e168421282011cc106fe0d681db137106b600d821d0e0604e44e988c3035313ec2f383810011064600e89d9061220c43f688790fde220c00d8741072e40e40c7417d8316007400d89d9156a33dc5ac415d8e8250143f8886f0fe620743ba821508fe070c89a92271de61604148415182362d4208ec0c716a5046e0ec80c6803b05740a8851b00be05f408d801d023a140455b411d82a2140c00ec1510a36017c0be811b00360074246811d13b60a5c4dc411d8322054410c801b003a123408e884d0fea05f48c78245069609bc0d68aa3155e0c0c3659449035228920d6c17d04de006c0a8851b00be046c8c98b0d169a0c0c3659449149606a64aa82ab0c960c8a0c8c1510432006c00e848d023a210c3c5817d0a36017c08d835d064200740a8801b0e82196496182d1021e06440b78a4b232628920c8c9db0c0e26e20bec1510a2602c200ec15108fa1a0c00d89cf02fa2aa48c9801c82fb11f40a886bd01ea140423e81510d7a02c46cd8a3f0036273c24988a106060c5c582414d8d6e05320a9c3210e9206342db84cb03da46720a8c15102a605f44ea418f93a20a8c4e9417d803611f44e7848302ee491c4dc41778bce082c116415382a2006c67b815315620576190818e82a7006c0a88cf7091608542f38513248e0a7401c837f12ca1684551830311c1054623e8513003605444ed8b5301ea08548b2829d09221fcc525877500ea45149238ab682a30d2c1e68b5306960f3414e8a4b248e11f41a583cd01ea276c03a801b09222adc05c834d0e3a0024137840082830644449401b803607645ab401b80362acc1b3801b1566050410e870302722d2446184fb00120d3c8104141969e006c55986cf01620d8c0a980c48037054452389d702ba2c24181801b169e122461a401b82ee0544523815d16120c0c41887ef0f061fac0a189d7042a249c491837106422d540a080b300360ccc5a2401b93ae0a8c46a8b49167a064c00d417782a2291c0ae8b09060600ca0aec35313ae05743688b4e82bb45e43f9835313ae05745aa831b0cea250405984850eb105760a88a4713ae1c140a88a470612249c4918333168a0a8c0ae867f09ae) (ReplayFast.packedGroup 6 0x84908817b256a027c93f81390a7e00ec23880251b96183c15d91ce807703dc1a3823e801f003c02d83f302f2098c1008cd9046a1e7c42d879d21b2097c01983d10026062c12b91770075016e0bc800f0402097c019808307a2004c0c58007008e1e8413d828123ee1d348bb8423208203a415781cc801f001c908806100b6027c0bd801304ae097c131851d0f3a1d844c1800f08e2125c22a808b006602048bb89dc81170d9c10e91e518f6029484c40818012062c0128dcb252a4ba430782bb0e321c7c0638392801f001c12f8983242201841318047071245dc019800f01ed004e009800707360194041826304be12e40198047027212d436c81ff0102055c3a684ec810312e4354805f08ea07fa032c49b16de03da009c25f002600cc04183d104c6017c66c82350f3a1d8412b80070aca04e44bb90c322ee108403283f3093211544ee4065a5d20ffc82086ad0c6e164415483408027098c003921109362dbc030838922ee03da007c2690186022c274400784be098c003800f0026352401fc3f91a7a00cc12b88570a3e1de2009c00701e6098c3f387a50ffa001c1008cd9001e062c01983d104ae260c00983f3244a1f9c3cf885b0f3a436466c803ba09e40bc8288f6718a6179c22b82d302e5004e003826307fe260c12b8201006600fc1e892f10c9e45dc82081cd25d2090431e86ad068210da007c0070112098c003803f010e003c3278d4907de0fe40198013033600fc25983ef07f208041e89065211a422c7609089210e34442b48c83260a0a040dc8860802712cc2bd82370026155435182bd0d363c72007c00f0932115400383f304c61f9c3d287fd0f3a1d841008cd907a2095c91289dc801f001c1318983007e095c1ff820100660f44978864f22ee410431b81cd07520ed41a086ad0c79001e0078049000e00ec10f927f1d1215044f0403b800e01bc007839b00660124010818b04c6325495a80091a9249fc744855b0a820b4463b927d046a4bf41a5835d05321e8c3cf82d3083a1f5c42d8661007211c4032803b088a116465d406586ee02cc07a8da70bee179c56483c10d6e2e1201dc30d08de1fbc3f9880d0eea0f9c1f488330b52288c0bb89c48073095c42b40258012062c061816d018a0072007c0070076032c131800f0a1a0b441648949043e04ac0b087e70f461f943eb87a50efe062c0378085001201942388497004a0a1413d874d09d632640b288b701860b6c09e8d0d064e3c9c067851101020c441aa85a713ea2ed410480388103020400283591d321f6c75d40cf99b21f9c3ce8edf019e49ac0789048819f3aa48738e9481030df41a98081060a169c5c0408194462fcc01cc1930071009612b808505920b44095818b004a16fc15591f50c96159ca258d4504e21612012c02505b5019601d8081010a001c0658263001e14344a4812b00ca13ac29c874d0136030c4f182d880cb001c0c5803b1292032c16880650f41032e003803b050209e414180cb004b00942ac40cb8076021400387a1092e159c3258949043e17240568413020901fe14c860302e6289c118850b0ef101160598da7159231a44f6403b800e011401d8697000e011401d8257192a0b6c038c1551fa20bf201dc263000e352403f88a300e2125c02282d10012095c13180070fce352464a87a30fae062c03782db05a64ba4058944b0aee4a0c12d85cd25161ec40fb84f10076031e47480c5973a0c5456684a9119900ee01d8fbd024d00ee238818b007603140f39132818b408c2d38a0908d207d45db40b18512300c0844071808a095c0038c9500e202c434b82da816308740aa82fd0e3214a2038c04505a2098c0038d49031601c403fcdf500eb05b401940719146095c95a8c9505b64ba40328289239e176c6e440658852512c12d823f0b96173c03240458012095c13180070fce35243d187d700de0a0c1ae836705021e84238834b031601142d7801d00650116861849708e20a641a5818b006627cc084802f05a6131431c82bd05ee164417c813d0822198401d80450d1a11a42cc80b90072462c348403b85320c3401d806703ea11a424089c4808b0a64022830b00e220dc4f640718bee1ce41bb84a9019203d456887951709011639c83090902070201dc30d00ce0e143f987eb0fda1e3c3ba87d910f220cc50f8a2313d205344e2402f839a0072007c21f05a21d2418e86570b9229cc0898d0505b6003c497401d8ef205cc11880b50e661adc240802e800f01140248e8924fa2dbc24d803b008a49fc2ad82350f3a43640248e8918ee0b44047836906ba0d2c166854100662dbc24d826304ae00240388161000e0072038cc950cf60acc169906508ae3dc2022c05f04c601c41b4849f18420ef4022825704f6228c64c874d03a20b6c2a88cce80e301c41de8045050201d405e84bd086501d6022849b16de410402f874d02fd01c624d826305fe00241de80af0a3201841c480b301ea17dc26d879113fd00e61bb80c907390076243938d00de1f541c287f310921dd4419834280373dac7af8f591eda21dc7aa40098036002401c8a3c8013006c0048b1f139a2ca400e818b165a01c4553850705be083c24584ab01ca04a4590400980362734594801d031601c455380091656122c25580ce80e3006c00e818b095601c459681390e063c2459284fb050a))))) (q (q (q (ReplayFast.packedGroup 6 0x62c3bc80b5053217040b94063800e02bc00492e5019d007e002801100ea01dc15f80c7003e013c00c800704ca0a2419d82710706094403184cb0272007c06c821f073e05b200fc019000e099463985490a9e094c00f91cf03024622063c0050032004403a8077057e133411a87a310ce013c003826500120a9412682f305e2073c065818b0a5a031c0578181053212d40458c07204e3cfc80f40c7800e14b40c5801904ca00241448c0304ea13bc2c6821d096a0e7c34a80c71b62408c603945b0761032e0278019000e099412681cf01ca0604065893481cb013c00c800704ca09340e7828909de04e406cc00701974b941104077800a0064003826500ee08f40048007030a02d43bc85f7111a3c4443482d10cba23b40b94077800a0b442bd8007030a00641328009054a093417982f10b1a01dc0c585570532032c057804d1d12022c1e88db1204646d475140cb800e06140048289180609d42c483a1013f031c7024077800a0064003826505e20b442bd858d05e60934153818500ee0134306809f00b501de16882890baa1764396865d0e9501d6002801d80323522008c283000a006415a800704ca0af415d834b06ba0da41b380090d52061401980112532007486b804480230a040028019056a001c132836706d20d7403a8011049e0bc412682a9054e0ad415d818500320af43548295073e0e84065858d00b601dc78f84b1082e153203bc185269a0b9421b4075856a001c15d818506ce0da41ae829500ea0694059822901e901d614082b5000e0aec0c2836706d20d740028019057a0a5403a807701971aa4053861f011f17ac224844480ef00640038b7119ce01dc040c449263101de1588435089241f203ac00500320ad400382650576061415e836706d20d7414a80d3090a061400c86a904d64d34053405185420072022c6cd003900a67578e93193e35e2002c005056e0ae42624005805204e400282d10046001c340802900a201dc02282a7049a01d430681b300bd01160039299008901de00285e880eb001c002802900a20b4434082f30cbe0bc420e858d017a2ae2014c077057e0014961808f0b4200a400482990102032c03a80af0066062c05a83490ef101d60658081011e01dc014800501b20ab407282730b7a01d2072c18b08f6096c14440d983160afc0028c730a92302c23d8201180601fc71540cb810200a400480cb015e00cc067c007054202d4477877901921cfc33640cb80be02040148009000a0a241338033016a23bc1068778810301dc01482bf01fe1a9c040874902a624ea040c07700520afc00480cb0102045c2d8408180be062411a87a310ce00141e6868318e6020430b8641204d032e014805f011e16cc00283cd0b6e002414481071e0e132c04089f8811f001c132807700520afc94c86a9008b42f420180c3006500a60228077000a0aa401192870b4200a40c583fd011e08041dc408f800e14b414c818b0012023c5ce80cb015e022a065c18b159a0c54004828904ce36ba047c08f00961d34793402980464b0c02f8023250e096400482210052012c06587010101032e02f8f2f0e9a07f421181a7093612642dc84f48053017c94380090512300c4fc808100521bec17e81fd00be069c6e4408f8512300c4fc404580ee0afc03b8009011e001c296829903161aa413282f1000a4a1c02280af01164d4c5fb4045a50e001c296829903161aa4132823d0196177c10080c71b624d4c6038e3d008a037450140cb849a15f4144858d014b09d42b2408f8012017c04780a502c215f4354800704ca0bc4126824f05a6001494382a90b1a072413a8289015e0284065808b0df61382065c32d046a1e8c3eb8c07061e4e42052c22100be15f4003826505e2093403b80050b1a159449a8ab880ef00141688023014a001c3409299217a100c003818505a21974065917701ea01dc56f4081800e0202052c00505a2008c32e800505a2001c34082f305e20a9c1528009014a32fc003818501960314466917700ed032e0038db11d46408c9a991b5024d02960038185052a08840528403080e126423183b508c2080c6a491ff0e96516439640a5830a126c5b783e1269a069204fc2211269022e0038acd173a0c54074803a81032b3418a84d31715001615d82bd000901de9dc8dba80b70bcc20e40058502001201dc0c901c61ce41ca401387c627ca007c0070d11001615a800f1b520012007c005040200141e880070082062485d87a50efe1d9c00793b9122601ec01d8259002500ee4458e928027001c9dc8189008242ec3d2876707a201ec3d188670efe413c4458012804b0d7c6b5400f800e36ea002c283000a45dc1418005004a145c059800f0f42179c22d849a800b001c01d80050ba61a243d083d7092e117464e84431d6d001601d80070082062485d87a30fae1e943bf879d1dbe00cc344810906721e841eb8169098e19e424b827f00ee001407680eb08ba082405c83ad130e09b470d403b8a2e009400780070082062485d87a30fae1e943bf879d1dbe1e84238803302d219e413f84c700ee001407680eb041202e41d6826d1c31003e82f8fcf001e3942012c0071aca36fc2248dbc80273b3433b81d4801f05a40db9056800f001c0998263000e003c12f84b90d52004c12b802104be00fa010c26309721aa41cd80330cf6) (ReplayFast.packedGroup 6 0x2542218447071600dc2b48005044a27cc7138e171cf20f8c2c3861d18821ca200dc261005211c401b8cbd0f3e216c3ce90d900060b14160856900220c7c04a8005005a02bc09c8299191a3bd412a827b0036002464f80410e5230dc79d8cef0c1203243b880e2808300140038c0118d64d4c43b8fa4805b001c04a801100520104002819700060b0401b8cbd0f3a436416285690602089412a89f3217e1c0401683d30dba187432a863f0bc6168c031884f04923cec910897480830f44086840b17f900a61308003058a00140148011208200dc65e879f10b61e743e18edf0582025412a827b0082167a014c26100060b040089041006e32f43cf885b058a025422088f9170603f2001c0110052000c130844300ea45dc21680071b9a0f4424b845d0a8d01d60018029088610e40038dd48007001c00880291b7a00440038075005202646bc82c31b6200146ce8431037236dc00190371b21026600284c880530044014809d04c2110c04c8cc722ee0f4430a8520813b09840148443013210e48484099921200a60028099005201d40088ff91f4a09ec7c08699209901060028c79192214c42998f5f1eb209ec6148f548053004404c8ea3000a09847578c5d1d3601d40038041197a1e8c3f2879d0f86436476f831f04aa00a474982e105c6092413d8e951d5a000c2e2832918520a3414586e1040e06c45f883570c420f5204cc28100e901de00880950d1101d600880950e21018e7b484491c2100b672990588023006404a800704aa00b403a80111b62018c162827b0272133417582350f3a3b7c03b8093800a001c6d28dcf1d06366203bc2eb000e36c4002806d096a10c46d9406d800a001c6e88d9f07a6364a031c0071b62006400282cf00da01dc6f68de70ad2018a03bc005000e158c03b8da50c4e2b0a03bc563000a001c465879d1dbe018c6d18dcd013209ec6cb4063800a001c2188d7b0126367a008c005005a01d400c8095006e018c03b82c504f604e411c82eb0f3a3b7c6638f970ca6004203bc019005a018c811809500ee428a036c57b009a001400382eb01421d5434d919f096601b49b7841a80ef15a400c80051f6a3b24049909c80c7018c60e879d1dbe01d40168095000a027413d8139204a0bac03b8fb6813b02540168063204a00142b18fb71d96024c84f40779f263a0c840406380ea018c162800502720bac60e87a30fca0134057802d06260c7c04a83010e0201dca159291096a1ed42768acd062a233407480090bce05d44a9835b02861a44215407780ea018c09c82eb005a3a748104063800a00b41678075096609ec031857b0c72158c04a83010ea610f403b887f0f55024e0dc924e80ef158c76085d104ba3aca031c005005a0b3c03a857b0c7230743cf885b0f4a1d9c3ce87610ac600dc057802d04aa006404a830124b60f448108063087a0974183900680eb025403a8e71005a001484f8757133101d603a843508920014016907d206e18c203ac02d000a18c481b833c805b0a0404a802d000e01dc03a808d8892377a03bc0071bc501d60038d6e805b0b0c00c80950582001c6b082390f4a1dfc3ce87c321b213341cd802d21460b040038d610586095418f8095000a429c7658f771ce23edc6a18055193e092407792b105c249d413c83671922024c7c98299011a112a016c2c30032025416080071ac208e42668255000a00b47378d6310a642943ce8f750c3a198c2e282791f2100b61618019012a0b040038d6104721e7c42d87a310ce1e743e190d9073600b422490a1000a214c30e8077086a1104224906902b20ac483e402d858639cc1608075000e358412a831f0c3a37dc95792b1114a311c70a82e10b0e092463c827906ce00b470e8299089a0236145833106d6205203bc38d0ab901d60028e24803f4a6420180c2802f0fac674401588923b1a008d0e721090016002801f04f6013400a831304aa0ae415b8011000e005c03a80bd097e1a6c08586350b2e22c40ad8d0c80eb00141cf801905d650ac04e84bf250a20d44aa91f50e420eea031d02310c2312200bc011000a1d542a0806305de1a7464c80170565018e0088005012a006415c84cd046a1e8c3f282b7000e018c0d784bf250a0c9c34b849b16de0f6407a83591dc1018e002827b0eaa150404a80190572133411a879d1dbe0baca158c99011a0acc19380631f263e242188f8e80c72e1c873908080b335741d780571b19014e0338386803f004400a8631012a001400c82b9099a08d43ce876106260c7c1908255056e001c00f84bf250a20d4138827300a6016457c839f07ea0f1498b4059892e1e22029c019201a180411783a31f29007e04a800500320ae426682b70022001c60180ab064e0aac00f83d115f20e7c2cb824700b2014c1df84550afe0ebc56b906d20d23acc1e49006803f3c2414c82b9056e12fc04a929d12c20c0400480050032001c6428247094e007c0d180b301ea17dc03184710bce17049ea89ec80c70d1c5b783d8803f091c22a809506021194947838f0e5e007c05980f503ae0f643058e7715a22bac51681e5137d007e6888483090a1c4a00ac0090022001400c800704ca007c02f818b050a51742bc8201195a005412d83cb27b2359c12982a5013d007e01980050032001c1328009002201d403b80c7003e060403192e50197)) (q (ReplayFast.packedGroup 6 0x14140827b04a6002419b82c91b6217944a383cf21f606040f084f70062022a00ac013001e008c003800d0805004e0018007001e1a040028ce90006001c00786810016001400982c9009600540c0874c802b002c009827b0002001c6d8800f0046003485e8cd9046a1e7476f81bd0022024a009c2810015003e014800a801b000c009800b801e003400280030015003600780190019003e00a82010006001c132800519d2000c0038015002e017c0c58001000a096c141827d05920b2c6d8813b0aee4e2431490bd0bfe003c4748471047e048c2b94017800a0a0c6b48124802b000c00382650002001400d8015002e133c003845d09a9005e00380150002009200ac003000e099400a84b9000a0b2c00d839b000233a400b836f01a9005600d8003000e0994002801700020dbc0008007002a0a3a00dc0070002006c85e8403005a0044012401b8006001c00d84b90d52133411a879d0f860014165836706ba0da4004804107a20d2c0008033007a4b940178abd05a60a7c25a80371ad900f60018007000200cc6b88deb1bce371401e80da8083001400184b905960d2c0038001006604cc25a8045157a0b4c14f8d6d1bb600de2248ddc8037006c2388015005b001c0008de2802b000c00282cd0c72001c0c282c9000200540468ce68037006c001800700120014164836906ce0d2c0c280010066101406980b301ea044416b401b800e000460a8e4d2631003600386890003000c0028001001a002e073800a801b00041428003000e09940008005040233a40008005040200340ee857700be062c00390bd0bfe003c23893892506119c11f400f80be062c9418003000e09f4132823d00be001414182c9001e040c004400f825e061a006c00100060014005c28305950006020802300020104007801b22ee000401b800d0082003c01684b7001501060018001000a051c165402d801e001c00081c71f91002e66c90bb0f3a1f0c001800704ca00147d4904b08d60a7a000c00f001a00dc0018005000e0e6c00c84b904ca0b2c11c802d0f4a1d9c3b6861f0d52010402b806319d20fac0009223031639c421f80dd00f201f450f8a23001605ac1ae87330176088c4f440638082003c001800d0972006430f803704721e8c4338ff103aa3fca02bc00f0006003425c80190c3e00dc11c879f10b613348518c7d20d901060018019001e001c132800507a233a4651402d801a12e4014c003000a32da009c005050235d2008c1eb0985003e0078037197a00340018005000e00a41658681002602bc0258181002203043a6827b00461ed46638009005a234c201859d066e133c2308a1d09ee00c432c808b202100c6326849f09c100b62618ce90316019424d8c090f5900460018007000a0b2c3408259002100a61408013801e1c42008c3d100060014003826519d242f2007c011001e000c00680051aea000c00380190012099411e839b006e32f43d287670f3a1d841a582c706ce0da414086a91cde11040008d63086a004c02b8c65019a4eec0b083af017217ec234929315b50046001800d001e00146b48003003200440048037197a1e7c42d834b058e0da41408013011e14aa009c01900061aa423885e7011e000c0038a2309ba2f0a008c0030736001400880011ad100460018019006e32f43cf885b000a110486a84b905960a042f5400f800600640028d7507a2000c0038265000a0a0467480811829003601b8003000a001c16482cd06961a0411987a50efe1d9c0c2800f16fe07040098011003601ec0068029022a02e412c860480530014001800f000e0b34340801104b23b4200dc0070046360a008c0130006001c0078b7f006e0014166868104661e943b3877f059216846408d8300f60a04008888b1d6e174c22e84ce8027000c0078b7f006e001411987a50efe00640098fb902323b42009c003000e003c5bf8005059a1a041648c810502004400b906c8023000c0038185001e2dfc0e0803704661e943b3877f219e01ec4458ec501ba37e2007c003000e061400282cd0c720b2400780130022006c0018007030a004c01b8005059a08cc3d287670efe0b240148649000e008c1f04029838200640148281188900a600c908a8023000c0078013000e061400282cd0c720b24008801b88e200560e0834b0006001c1b3835d06d20bec14c800909ba28cc54f8a650172141c39b8570802705a40194011800600141648281001e000c003803704661e943b3877f0022004c0188032802700dc324401187ca3442007c003000a0b2414080151bed000e00380950006006c62d87a310ce004c00782c1058a36c48538005000e36946f482131201003e0098007001e0b0c6d88003012a36040028da5003615bc313924e801f004c04a80110132003a009c2610036316c3d188670006004404a801305820b148bb8005000e0f8c6da8fb919ae42b2009c2610036004c8bb82c3003615bc0018011012a001400383e319c636d47dc924f037242a2009c261003645dc00282cf0502006c00880950025006e04a801120a2000e014802d00060b04003801b1b62232c3ce82c504f610b436d806c805b000c1608007003636c4465879d058a00440028d9d1b820f4c6c8827b0053001c03b801b8006006c01486db04c22424663402984c2095400d8037197a1e7400182c50022) (ReplayFast.packedGroup 6 0x9940138405121a1674016814f0002013c785800b005e2bfc9b4857b033212ba016c90d04f6235c6018788804f009c0a78001004e11c47858267001200b425c802f8002330c9438b9c805b0a643bc80b502e6436c06487330f7e0e5442480cb005a038a013c001127e4fa4013402d85321de451381bb11dd009e0008f0b001223346fa80cb0841005e006800504ca067400383d11e3a005c2038403003e16740138181017e02f402d82c8804f00042f28471015e0014132823d00120a64013893f191a006c014818b0cb64d9c27085dd093100a65ce8acd00760c52013c29903820324071876f1e222234149870908d229d4532834d2315005e00080071e3a00340028265047a00240ce804d002e30840c080bd127e0b240e0805b0ef2073420f8172802f00040038f1d1e1600340028265033a005c202890d0b3a1794013814f001700040058b9c804f00042f282eb1e1624fc168889f119a15ec021401780023c2c0048471004e12e40a782cb1986005c5ce82a50195009e0008299015e24fc0e080c927d2038c466916b0f8e37d4065897107290036002819d000e003413d8f0900020014003819d001a09ec6fd82671df2002401381210002285c0a78001005212e423a8f028053000424a82470c65009e000893f1d3e06d4017400d80023c14132823d00123c74057800d1842060405f80bd127e0b240e0805b05f624340a485f8801b0004782800d1e3a0bac000850e802f00041328f0b07360b2c6618017121a0a945ce922305a9005e020942b25221bec2cd9369173900360138efa801712e4661400784f20a04006800500660d2c1b4885506ba005c003804704ae0aec1638e390012002c2be802900a216bc0e984df0b1e164433e84ba80530aec42a835d06d2106403f400b8002001400682bb04ae0b1c66183d10cf6002a003c00512ee00a4006800508f20af400b835d04f20a0442a836900660d2c0038257010e002402885af09be163c17c86250cfa197c28a4007806601241fc857b04ae002402884df0b220b940034029800a25dc0068005050200fc3884017811200361b4800512ee0032007c337128e3832006c00105020d9c00b82c7000a03cc49f81c10696003c00680371a210036000893f08e20034001400f802e00241408367058e001407982bd069600cc0cf823b0002001413280f3053224fc0e0823d08e212540078029015210247908f46805307040648a8708be2a2a012c0c90355005e1b38001000a330c00b800102623d0a00bc001000a330c140827906ba005c9728001057600246618265047a0d2c978813b01460bb4204823b08e212540668beb175e1374505401781e6000449f82cd052a029a009cb6f1a2100466018e0c800f18dc688400584be000400282c51e920b0478582b71dee3d1c00380011e8e0a2481b80011e41001e13d886c800b00141b3825506420c4c0048013173609ec05e8007002a00046c48e8b02ce3ba476d828d1e8e4ef47a280af00360ddc1e8801108e22954911866f080e01cc5bd8bb902e21a741d586d50201004600083d11b123a2c0b18167006a3ba476d8f450b0e3d1c00d8031093211540088f2307d600f2008c05907ba202c1f887b9012e0cac5c34007800236247a28017000e000410e8f4706ce00c424b8011184a0de43aa925b08c6150416786971e69005e0008f47002e11c4213840708ee3caa00bc0011e8e0d9c01881c5004900565b7849b0061004e0008005023e00241908367060207045cd80af0026005479b8f470936062c00b821505f5005624584850165004e0008005023e0c0412a81c100120d9c0d783d11db63d147a38d891e163a2c9de8055006a01ec2d5876514aa179c0ba9124800f29541f280b2800b001c0028001002600c45b7818b1e8a3d1c6c483e50985004e0008f47002200b461240058002001c12a8005002a00041448f451e8e0edc008928f218100160038255056a0b0c13c8013000a00c2009c0010006271c6b084971db63d1c7458ee91dee3d2404885c501de187421a87991e5611747914007863e0c4c0098221000e4a4464c8029080e00c4026866f02be3cba020cc99009a0bac3214029800212647a38029007b000461f92d2806f12242458a96800f000412a80150002381c00380131e3a006c24c8255000211541e88edb1e8a3d1c74583b70b0e06d461f82b1206e300c79182b9064e01647a4880b0dba0cfa017c1c1145648845194013800e0954009827b005d00c60008f36805f000400d8edb1e8a3d1c7748587277a171401782b91dee0ca41c88f4109663c5c2218f42805f00047a384c5005b0004014c2eb004b3cac2188f428037000478540178382032407187730fe2014c53c85c114e9004e0008013002b381c00080151b1611046c3401580023b6c7a28f47066a3cda009cf1d092a091c1db400f838228d454e8aa114ee0574544400d838202e45158a3711e628c2003c2c30502000c26280010502358413c82c3056a095400380051e6d001e1f58006801700044e38edb1e8a3d1c2c58f231dee3d247748227071a18742e28bee800f00046c48001138e3b6c7a28f471d163c8c77b8f491dd20e3430e80ef0b8a02443114005800611040008f468007381c000c001050a002a000c00d0026000c003800f0d02234c00a859d00d6008c00580af0002))) (q (q (ReplayFast.packedGroup 5 0x37c089802b28a2152c22e81f2806b098c12b803480731d2414d4035804e018490880330696062c6a4804509a20af426240319816008c29a816d18e500a60b682da802b099401b8695096a12cc168401384ca4a6401b400182660002007c26519d200da000c001001b001c00a4001800a000416891971a2a0b24315821f01f622ac79a90b9221d000600280010cb206141318e3880030004003849b05020a0c00380128003001410f8949050209e41418007030a34542e484fd14e6060c4558263010a02b4006800f004e2b2c0008030801f030c769400d800e0e942a0857b25f9001604a82610009001e0068263000d0036020800d000e16ec01d800f004600f41008019059600fc15485bd0b5e4a1c0048039027200a48c48c8d2522035c04d837a80530a64057818b191a006c01a802880830034003803b0046080400c803f250e02c201fc03f04f600e4025800d000e00ec0118019059604e4217840d252216b201fc00d000e00ec0118201003216e42da82cb0512041c7838108807b0964003403b800e0a0400c82010e2100e60038023000e0064262400fa7b20036130800680170b0416386a8800f08040028d49000e003401c8201033a0014005808304ae003c01d803107521832007c00d23ee001e006803b017a00e40048201000a06746108007001601bc12b863d0482003a01dc201000e4e5c006403984020014019400d84020032000c00107bd00de0008378806b0004695402f8002330a016c0011849009e0008c3a803f000449f401780024b7a008c0012595003e2388779016a05cc00780af01c21dd443988ec801f02d43bc84711e3a099c00b90db05fe085410787bf092a479440e82e8801b0004005808304ae0014019819d001a003c12080111e6e14ec4ce84370cf615b2008c001000a001c006801127d2053c43240118002001c0058257000a0674019800d001e0d14018801103f23c2a008c0050071003e00081cd1e6d00360058257000a067400383f3001e004413d8c8d001a090431e92f10136186c15f801f03161bec3c9401f800200bc785400d80660024006818b084100461fc8471053200cc03780091e3a099c008818b0cb6005c12093670c7a09d41e140178ef204dc05a40118002002400683450021003e0058005000e003c00080870e9a0fe49a5400f80020b241fc8f1d1d420042006c779016a289c90f81728017005c005827b1e11002e002801704f60034132819d000e0f440058403003e44bc2ce80270036003c32d9367014a12ba007c001000a0994201840707a2007c003802f057e003a013c00104ca002c1e8801f04f6235c008400b84f6) (ReplayFast.packedGroup 4 0x3d439983fd001649241fd85a10cc21adca2083b280270a0c14080051da6004c1a58007000602cc0048001000a005400f89a914d6005e13484dc802b004c0038003018600340028257098a0af420c401385020d9c1ae82830696001c006818b000603d40048001000a0ff4769829901661ccc2fb83fb02f2007c4d48a2d004a2942008c8e916d60692001c011003200140038003002a00440018007000a0034000825700920084007c00703d1000e003800500120034008801d0032062c000834b05020d741b38003009e0aec0078257256a00cc26f80448007007400c818b000600dc1328013001e007c66e88c5052a00bc0534003869600740c5825725c200cc02e80452622372c15e800303164b8400c8033008a372c14a802f014e017417e866125d200640178c950532062c25f849d096202dc033838506e6139c3f74011801a00240008005000e00d4013802d0022005c019802305a200e412180310ebe49bca2880d100d2117401d866916c2215201dd291021100e601a8005000e0004004800d004e00b401183fd005600a60a98c72804f062c64a826304ae00cc013806100721464908802900360b241528d4b1eb6031201ac00d031600240008005000e0d2c140827905060d741b38035005a004400b80330076011420583c68077)) (q (ReplayFast.packedGroup 3 0x4e12b92b5009200cc26f80c280230d9c1ae800b0032001c006818b000603d400282cd1c7200bc14a80168017001401980110272001c001801301860044005800d0316001401082bf0bfa006c47487b50ac90086061928711d2006a00bcba5172a0e6457540138cb2001400683fd0056002c0144011800a00cc002800b05a20b2414a8003001a062c00080070cb2030c46b82a70026095c12680110c1a04d40d94013800e030c0c5801b00e223a2005c007000600340048001000a0a04141835d00263b4c15d82c7069602cc2fb83770016030c2fe9211002a00bc12c8418802b02cc50180171749002e16380b30316) (q (ReplayFast.packedGroup 2 0x2c00c801d0012006c00784b9005e04e43fd400f8036001c0c580f505a215ec007801f07962b7a007c049001d002600380050012002c00e8019000600041a5801109720aec0178013002a00ca008c34b000e0014004800d0016007400180b3031603d4399800100220af4009801f135229ac01982690901) (ReplayFast.packedGroup 0 0x3800d0316000c07a8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30533 : (runProg 6 (evenMask 217) (s30533,get4 s30533 0) p30533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h82 h84 h86 h88 h90 h106 h108 h110
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7696,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R (R Z4865 u72 72) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1866 u108 108),Z5954,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2849 127),(R Z6908 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z175 84),Z3858,(R (R Z7810 u44 44) u108 108),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5019,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u38 Z2041 38),(R Z6196 u82 82),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3068,(R Z7043 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),(R Z4178 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5192,Z1394,Z1394⟩,⟨(R u38 Z2362 38),Z6570,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3228 u110 110),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4579 u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1628 u24 24),(R Z5651 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2595 49),Z6746,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3432,(R (R Z7448 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3699,(R (R (R Z7723 u44 44) u108 108) u110 110),(R u65 Z25 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4902 u72 72) u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1923,Z6018,Z1923,Z1923⟩,⟨(R u49 Z2930 49),Z6961,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R (R (R Z7845 u44 44) u108 108) u110 110),(R u65 Z227 65)⟩,⟨(R Z1260 u26 26),Z5056,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2105 u42 42),Z6255,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3115,Z7121,Z3115,Z3115⟩⟩,⟨⟨(R u106 Z489 106),(R Z4356 u87 87),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5456 u87 87) u96 96),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R Z2479 u44 44),(R (R Z6633 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7258 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4736 u72 72) u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1753 106),(R Z5713 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2647,(R (R Z6813 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3491,Z7586,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R (R Z7749 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z935,(R Z4958 u87 87),Z935,Z935⟩,⟨(R u38 Z1940 38),Z6070,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6989,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4034 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u90 Z1326 90),(R Z5124 u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6426,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z7153 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4460 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1494,(R Z5487 u87 87),Z1494,Z1494⟩,⟨(R u113 Z2527 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,(R Z4764 u72 72),Z694,Z694⟩,⟨Z1808,(R (R Z5751 u96 96) u120 120),Z1808,Z1808⟩,⟨(R u49 Z2705 49),Z6847,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3543,(R (R Z7638 u44 44) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,Z7769,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4992,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2009,Z6131,Z2009,Z2009⟩,⟨Z3018,(R Z7012 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R Z376 u24 24),(R Z4080 u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1355,Z5149,Z1355,Z1355⟩,⟨Z2314,Z6535,Z2314,Z2314⟩,⟨Z3197,(R Z7191 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z565,(R Z4530 u96 96),Z565,Z565⟩,⟨(R u90 Z1533 90),Z5597,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2544 49),(R Z6714 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3341,Z7344,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z732 15),(R Z4836 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1831,(R Z5787 u120 120),Z1831,Z1831⟩,⟨Z2755,(R (R Z6875 u44 44) u108 108),Z2755,Z2755⟩,⟨Z3598,Z7670,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R Z7701 u110 110),(R u1 Z7 1)⟩,⟨(R u15 Z760 15),(R (R Z4880 u72 72) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5970,Z1871,Z1871⟩,⟨Z2870,(R (R Z6913 u82 82) u110 110),Z2870,Z2870⟩⟩,⟨⟨(R u84 Z187 84),Z3864,(R (R (R Z7823 u44 44) u108 108) u110 110),(R u84 Z187 84)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5034,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u38 Z2045 38),(R Z6206 u82 82),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3082,(R Z7047 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z450 65),Z4186,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R (R Z5440 u87 87) u120 120),Z1413,Z1413⟩,⟨(R Z2371 u42 42),(R Z6586 u110 110),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3234 63),(R Z7241 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4638 u120 120),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1659,(R Z5658 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2609 49),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3451,(R (R Z7463 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7727 u110 110),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4909,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1928 38),Z6030,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2946 113),Z6972,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3915 u87 87),(R Z7849 u110 110),(R u65 Z238 65)⟩,⟨(R u90 Z1265 90),(R Z5092 u87 87),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u106 Z2112 106),Z6310,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3121 u108 108),Z7129,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z496,(R Z4362 u87 87),Z496,Z496⟩,⟨Z1452,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1452,Z1452⟩,⟨(R Z2505 u108 108),(R Z6639 u110 110),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7266 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4741 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R Z5726 u96 96),Z1770,Z1770⟩,⟨(R Z2669 u20 20),Z6822,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3498,Z7595,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R (R Z7754 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z4964 u87 87),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1944 38),(R (R Z6082 u44 44) u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u90 Z2995 90),Z6994,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4040 u72 72) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5128,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2212 u44 44),(R (R Z6473 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),(R (R Z7164 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4474,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1499,(R (R Z5500 u87 87) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z702,(R (R Z4800 u72 72) u87 87),Z702,Z702⟩,⟨Z1813,(R Z5765 u120 120),Z1813,Z1813⟩,⟨(R u49 Z2719 49),Z6856,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,Z7644,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R (R (R Z7787 u44 44) u108 108) u110 110),(R u65 Z129 65)⟩,⟨Z1037,Z5001,Z1037,Z1037⟩,⟨Z2025,Z6142,Z2025,Z2025⟩,⟨(R u63 Z3030 63),Z7019,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z406,(R Z4110 u120 120),Z406,Z406⟩,⟨Z1364,(R Z5154 u120 120),Z1364,Z1364⟩,⟨Z2340,Z6546,Z2340,Z2340⟩,⟨Z3201,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z579,(R Z4540 u96 96),Z579,Z579⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5604 u96 96),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2548 49),Z6723,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,(R Z7358 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z739 15),(R Z4847 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1844 u44 44),Z5833,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2775 u22 22),(R Z6879 u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3613,(R (R Z7679 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R Z7708 u110 110),(R u1 Z16 1)⟩,⟨(R u15 Z764 15),(R (R Z4891 u72 72) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,Z5994,Z1911,Z1911⟩,⟨(R Z2883 u24 24),Z6922,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),Z3874,(R Z7827 u110 110),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),Z5046,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2049,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2049,Z2049⟩,⟨Z3093,(R Z7052 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z460,(R (R Z4325 u87 87) u96 96),Z460,Z460⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5444 u87 87),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6610 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7248 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4710 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5662 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6783,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R (R Z7480 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7737 u110 110),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4917,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1932 38),Z6043,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2955 113),(R Z6978 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z249,(R Z3978 u72 72),Z249,Z249⟩,⟨Z1277,(R Z5098 u87 87),Z1277,Z1277⟩,⟨Z2135,(R (R Z6330 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u63 Z3125 63),Z7135,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4426 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1464,(R Z5469 u87 87),Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z6662,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z7270 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z681,(R Z4747 u72 72),Z681,Z681⟩,⟨Z1789,(R Z5731 u96 96),Z1789,Z1789⟩,⟨(R Z2673 u20 20),(R (R Z6834 u44 44) u108 108),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3519,(R (R Z7618 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3767,(R (R Z7761 u44 44) u108 108),(R Z87 u82 82)⟩,⟨(R u84 Z953 84),Z4981,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u38 Z1948 38),(R Z6087 u110 110),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u106 Z3003 106),Z6999,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4050,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5138 u96 96),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2235,Z6494,Z2235,Z2235⟩,⟨Z3182,Z7170,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z544 79),Z4498,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1510,(R Z5504 u87 87),Z1510,Z1510⟩,⟨(R u113 Z2535 113),(R Z6691 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R Z7291 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4807 u72 72) u87 87),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1818,Z5778,Z1818,Z1818⟩,⟨(R u113 Z2733 113),Z6862,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,Z7653,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z152,Z3830,(R Z7791 u110 110),Z152⟩,⟨(R u86 Z1057 86),(R Z5007 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2030,(R Z6155 u110 110),Z2030,Z2030⟩,⟨(R u127 Z3049 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4130 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,Z5181,Z1381,Z1381⟩,⟨(R Z2345 u110 110),(R (R Z6551 u44 44) u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3210,(R Z7216 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R Z588 u44 44),(R Z4548 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5613,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6727 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3394,(R (R Z7378 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4853 u72 72) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1850,Z5865,Z1850,Z1850⟩,⟨Z2806,Z6891,Z2806,Z2806⟩,⟨Z3617,Z7685,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7715,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R (R Z4898 u72 72) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1918 u102 102),(R (R Z6010 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2917 49),Z6936,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,Z7832,(R u1 Z213 1)⟩,⟨Z1248,Z5052,Z1248,Z1248⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z6222 u82 82),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R Z3097 u44 44),(R (R Z7077 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4330 u87 87),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u84 Z1428 84),(R (R Z5451 u87 87) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6615 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7253 u82 82) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4722 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5704,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6791,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,Z7567,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R Z7744 u110 110),(R u1 Z39 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4953 u87 87),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u38 Z1936 38),Z6059,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2965,Z6984,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4006 u72 72) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1318 90),Z5115,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u106 Z2182 106),Z6346,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3140 63),Z7145,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4438,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1478,(R Z5483 u87 87),Z1478,Z1478⟩,⟨(R u49 Z2522 49),(R (R (R Z6674 u44 44) u108 108) u110 110),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3269 63),(R (R Z7274 u82 82) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z690,(R (R Z4753 u72 72) u87 87),Z690,Z690⟩,⟨Z1798,(R (R Z5747 u96 96) u120 120),Z1798,Z1798⟩,⟨(R u84 Z2689 84),Z6841,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3525,Z7630,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R Z7765 u110 110),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4988 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2001,(R Z6102 u82 82),Z2001,Z2001⟩,⟨(R u106 (R u90 Z3007 90) 106),Z7006,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨Z360,Z4074,Z360,Z360⟩,⟨Z1345,(R Z5144 u96 96),Z1345,Z1345⟩,⟨(R Z2240 u108 108),(R (R Z6514 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3189,(R Z7181 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z555 79),(R Z4514 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5508 u87 87),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),Z6703,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7322,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4811 u72 72) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1824,(R Z5783 u120 120),Z1824,Z1824⟩,⟨(R u113 Z2744 113),(R (R Z6869 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R (R Z7662 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3847,(R Z7799 u110 110),(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5011 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u38 Z2034 38),(R Z6174 u82 82),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3057 127),(R Z7033 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4147 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,Z5188,Z1389,Z1389⟩,⟨Z2352,Z6559,Z2352,Z2352⟩,⟨(R Z3224 u110 110),(R Z7227 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z593,Z4574,Z593,Z593⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5630,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6738,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R (R Z7391 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4858 u72 72) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1857,Z5871,Z1857,Z1857⟩,⟨(R u63 Z2820 63),Z6899,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3632,(R (R Z7692 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7697,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),(R Z4866 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1868 u108 108),Z5958,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6909 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u84 Z177 84),Z3860,(R Z7813 u110 110),(R u84 Z177 84)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5020,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u38 Z2042 38),(R Z6198 u82 82),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z3071,(R Z7044 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),(R Z4179 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R (R Z5432 u87 87) u96 96),Z1400,Z1400⟩,⟨(R u38 Z2363 38),Z6579,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3229 u110 110),(R (R Z7234 u82 82) u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4580 u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1629,Z5652,Z1629,Z1629⟩,⟨(R u49 Z2596 49),(R Z6753 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3434,(R Z7449 u110 110),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3701,(R (R Z7724 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z811,(R Z4903 u72 72),Z811,Z811⟩,⟨(R u38 Z1925 38),Z6019,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2932 49),Z6964,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R (R Z7846 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1261,(R Z5089 u87 87),Z1261,Z1261⟩,⟨(R Z2107 u42 42),(R (R Z6274 u44 44) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3118 u108 108),(R (R Z7123 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4357 u87 87) u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1436 90),(R (R Z5458 u87 87) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6634 u44 44) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u127 Z3256 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4738 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1758 106),(R (R Z5714 u96 96) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2652,(R Z6814 u110 110),Z2652,Z2652⟩,⟨Z3493,Z7589,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7750 u110 110),(R u1 Z45 1)⟩,⟨Z936,(R Z4961 u87 87),Z936,Z936⟩,⟨(R u38 Z1941 38),Z6071,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6990,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z300,(R Z4036 u72 72),Z300,Z300⟩,⟨(R u90 Z1327 90),Z5125,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6430 u44 44) u108 108),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3162 127),(R Z7154 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4462,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1495,(R Z5495 u87 87),Z1495,Z1495⟩,⟨(R u113 Z2528 113),(R (R Z6681 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,(R (R Z4765 u72 72) u120 120),Z695,Z695⟩,⟨Z1809,(R Z5752 u96 96),Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R (R Z6851 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,(R Z7639 u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R (R Z7771 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4997,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2010,Z6134,Z2010,Z2010⟩,⟨(R u63 Z3019 63),Z7014,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4084,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1356,Z5151,Z1356,Z1356⟩,⟨Z2318,Z6538,Z2318,Z2318⟩,⟨Z3198,(R Z7192 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z567,(R Z4534 u96 96),Z567,Z567⟩,⟨(R u86 Z1534 86),(R Z5598 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2545 49),Z6718,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R (R Z7348 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z734 15),(R Z4837 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1834,Z5788,Z1834,Z1834⟩,⟨(R u38 Z2756 38),(R (R Z6876 u44 44) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3601,Z7671,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7703,(R u1 Z8 1)⟩,⟨(R u15 Z761 15),(R Z4881 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1873 38),Z5978,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2871,(R Z6914 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R Z189 u72 72),Z3866,(R (R Z7824 u44 44) u108 108),(R Z189 u72 72)⟩,⟨Z1141,Z5035,Z1141,Z1141⟩,⟨(R u38 Z2046 38),(R Z6207 u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3086,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),Z4187,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5441 u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6587 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5659 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6762 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,Z7467,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7728 u110 110),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1929 38),(R Z6034 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2947 113),Z6974,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3959,(R Z7850 u110 110),(R u65 Z239 65)⟩,⟨(R u90 Z1267 90),(R Z5094 u87 87),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 Z2113 106),Z6311,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3122 u108 108),(R (R Z7132 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4364 u87 87),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1455,(R (R Z5462 u87 87) u96 96),Z1455,Z1455⟩,⟨(R u49 Z2509 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4743 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,(R Z5728 u96 96),Z1786,Z1786⟩,⟨(R Z2670 u20 20),(R (R Z6824 u44 44) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3500,Z7596,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,Z7757,(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z4965 u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z1945 38),(R (R Z6083 u44 44) u108 108),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u106 Z2997 106),(R (R Z6996 u44 44) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4042 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5134,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2214 u44 44),(R (R Z6474 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4482,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z5501 u87 87),Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7287 u82 82) u110 110),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z708,(R (R Z4801 u72 72) u87 87),Z708,Z708⟩,⟨Z1814,Z5774,Z1814,Z1814⟩,⟨(R u113 Z2727 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3561,Z7645,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R (R Z7788 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),(R Z5002 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2027,Z6146,Z2027,Z2027⟩,⟨(R u63 Z3036 63),Z7020,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4112 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1366,Z5155,Z1366,Z1366⟩,⟨(R Z2342 u110 110),Z6547,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3202,(R (R Z7198 u82 82) u110 110),Z3202,Z3202⟩⟩,⟨⟨Z582,(R (R Z4542 u96 96) u120 120),Z582,Z582⟩,⟨(R u90 Z1545 90),(R (R Z5605 u96 96) u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2549 49),Z6724,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,Z7360,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z741 15),(R Z4848 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1845,(R Z5835 u120 120),Z1845,Z1845⟩,⟨(R u86 Z2788 86),(R Z6880 u110 110),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3614,(R (R Z7680 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,Z7710,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4892 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1912,Z5995,Z1912,Z1912⟩,⟨(R Z2884 u24 24),Z6925,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),Z3875,(R Z7828 u110 110),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),Z5047,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2050,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2050,Z2050⟩,⟨(R Z3094 u44 44),Z7058,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z470,(R (R Z4326 u87 87) u96 96),Z470,Z470⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5446 u87 87),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6611 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7249 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4712 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5669 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6785,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R (R Z7481 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,Z7739,(R u1 Z36 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4918 u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1933 38),Z6050,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2956 113),Z6980,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z3992 u72 72) u87 87),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1287,(R (R Z5099 u87 87) u120 120),Z1287,Z1287⟩,⟨(R u106 Z2170 106),(R Z6334 u110 110),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3126 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R Z4428 u96 96),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1465,(R (R Z5470 u87 87) u120 120),Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z6663,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7271 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z682,(R (R Z4748 u72 72) u120 120),Z682,Z682⟩,⟨Z1791,(R Z5739 u96 96),Z1791,Z1791⟩,⟨(R u84 Z2682 84),(R Z6835 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3521,(R (R (R Z7623 u44 44) u108 108) u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3769,(R (R Z7762 u44 44) u108 108),Z88⟩,⟨(R Z969 u87 87),Z4983,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1950 38),Z6090,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u90 Z3004 90),Z7000,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4062 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1341,(R Z5140 u96 96),Z1341,Z1341⟩,⟨(R Z2236 u108 108),Z6495,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3183,(R Z7173 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z545 79),(R Z4502 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1516,(R Z5505 u87 87),Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R Z6695 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R Z7292 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4808 u72 72) u87 87),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1819,Z5779,Z1819,Z1819⟩,⟨(R u113 Z2738 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,(R (R Z7655 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z154,Z3831,(R Z7792 u110 110),Z154⟩,⟨(R u86 Z1058 86),(R Z5008 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z2031 38),Z6158,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z3050 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1382,Z5183,Z1382,Z1382⟩,⟨Z2347,(R Z6554 u110 110),Z2347,Z2347⟩,⟨Z3214,(R Z7217 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z589 u44 44),(R Z4550 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5614 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z6728,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R (R (R Z7388 u44 44) u108 108) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4855 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1851,Z5868,Z1851,Z1851⟩,⟨(R u63 Z2808 63),Z6893,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3618,Z7687,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,Z7716,(R u65 Z22 65)⟩,⟨(R u79 Z785 79),(R Z4899 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1919 u102 102),(R (R Z6011 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),Z6937,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R (R (R Z7833 u44 44) u108 108) u110 110),(R u65 Z221 65)⟩,⟨(R Z1256 u26 26),Z5053,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z6223 u82 82),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z3099,Z7097,Z3099,Z3099⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4332 u87 87),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u84 Z1429 84),(R Z5452 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2454,Z6622,Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R Z7254 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4724 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R Z5706 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6807,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R (R Z7573 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3747,Z7745,(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4954 u87 87),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1937 38),Z6062,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2966,Z6985,Z2966,Z2966⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4007 u72 72) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1320 90),(R Z5116 u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6410,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3151 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4446,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1479,(R Z5484 u87 87),Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R (R (R Z6675 u44 44) u108 108) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R Z7275 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z691,(R Z4756 u72 72),Z691,Z691⟩,⟨Z1799,(R Z5748 u96 96),Z1799,Z1799⟩,⟨(R u84 Z2693 84),(R (R Z6843 u44 44) u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3536,Z7633,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7766,(R u65 Z115 65)⟩,⟨(R u84 Z1004 84),Z4989,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2002,Z6126,Z2002,Z2002⟩,⟨(R u90 Z3009 90),Z7007,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z364,(R Z4077 u96 96),Z364,Z364⟩,⟨Z1349,(R (R Z5145 u96 96) u120 120),Z1349,Z1349⟩,⟨Z2295,(R Z6519 u110 110),Z2295,Z2295⟩,⟨Z3194,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),(R Z4516 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5587 u96 96),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2541,Z6706,Z2541,Z2541⟩,⟨Z3325,Z7332,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4812 u72 72) u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1825,Z5784,Z1825,Z1825⟩,⟨(R u113 Z2745 113),(R Z6870 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,Z7665,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3848,Z7801,(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5013,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2038,(R Z6176 u82 82),Z2038,Z2038⟩,⟨(R u127 Z3061 127),Z7034,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4148 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z5189,Z1390,Z1390⟩,⟨(R u38 Z2356 38),Z6562,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3225,(R Z7228 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z602,Z4576,Z602,Z602⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5640 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6740,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3413,(R (R Z7429 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z750 79),(R Z4860 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1860,(R Z5872 u120 120),Z1860,Z1860⟩,⟨(R u63 Z2824 63),(R Z6905 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3633,(R Z7693 u110 110),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7698,(R u1 Z5 1)⟩,⟨Z758,(R Z4867 u72 72),Z758,Z758⟩,⟨(R Z1869 u108 108),Z5959,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2860,(R Z6910 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u84 Z181 84),Z3861,Z7815,(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5032,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u38 Z2043 38),(R Z6202 u82 82),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3073,(R Z7045 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z447 65),(R Z4180 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5433 u87 87),Z1401,Z1401⟩,⟨Z2364,(R (R Z6582 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R Z7236 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4584,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1630 u24 24),(R Z5653 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6754 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,Z7450,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,(R (R Z7725 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4906 u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1926 38),Z6022,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2940 113),(R (R Z6966 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R (R Z7847 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u90 Z1262 90),(R Z5090 u87 87),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2108 u42 42),(R (R Z6275 u44 44) u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3119,Z7125,Z3119,Z3119⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4358 u87 87) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u84 Z1440 84),(R (R Z5459 u87 87) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z6635 u44 44) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u127 Z3257 127),(R Z7262 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4739 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1761 u102 102),(R Z5715 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2658,Z6816,Z2658,Z2658⟩,⟨Z3495,(R (R Z7592 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7751,(R u65 Z62 65)⟩,⟨Z937,(R Z4962 u87 87),Z937,Z937⟩,⟨(R u38 Z1942 38),Z6078,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6992,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4038 u72 72) u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1330 90),Z5126,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R Z6431 u44 44) u108 108),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3163 127),Z7156,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4464,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1496,(R (R Z5496 u87 87) u120 120),Z1496,Z1496⟩,⟨(R u113 Z2529 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z696,(R Z4766 u72 72),Z696,Z696⟩,⟨Z1811,Z5763,Z1811,Z1811⟩,⟨(R u49 Z2707 49),(R Z6852 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3555,Z7640,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R (R Z7777 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4999 u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2015,Z6138,Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R (R Z7017 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4106,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1357,Z5152,Z1357,Z1357⟩,⟨Z2319,Z6539,Z2319,Z2319⟩,⟨Z3199,(R Z7194 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z573,(R Z4536 u96 96),Z573,Z573⟩,⟨(R u86 Z1535 86),(R Z5600 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2546 49),Z6721,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,Z7354,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4838 u72 72) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1837,Z5823,Z1837,Z1837⟩,⟨Z2764,(R (R Z6877 u44 44) u108 108),Z2764,Z2764⟩,⟨Z3602,(R (R Z7673 u44 44) u108 108),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,Z7705,(R u1 Z9 1)⟩,⟨(R u15 Z762 15),(R Z4882 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1879 38),Z5990,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2880,(R Z6915 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z194,Z3868,(R (R Z7825 u44 44) u108 108),Z194⟩,⟨Z1142,(R Z5044 u120 120),Z1142,Z1142⟩,⟨Z2047,(R Z6208 u82 82),Z2047,Z2047⟩,⟨Z3089,(R (R Z7049 u82 82) u110 110),Z3089,Z3089⟩⟩,⟨⟨Z455,(R Z4318 u87 87),Z455,Z455⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5442 u87 87),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6590,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7244 u82 82) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4682 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5660 u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,(R (R Z7469 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7730,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4911,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1930 38),(R Z6035 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),Z6975,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,(R Z3963 u120 120),Z7852,Z244⟩,⟨(R u90 Z1268 90),(R Z5096 u87 87),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 Z2115 106),Z6318,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3123 u108 108),(R Z7133 u110 110),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4366 u87 87),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1456,(R (R Z5463 u87 87) u96 96),Z1456,Z1456⟩,⟨(R u49 Z2510 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),(R (R Z7268 u82 82) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,(R Z4745 u72 72),Z669,Z669⟩,⟨Z1787,(R (R Z5729 u96 96) u120 120),Z1787,Z1787⟩,⟨(R Z2671 u20 20),Z6826,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3505,Z7612,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R (R (R Z7759 u44 44) u108 108) u110 110),(R u65 Z68 65)⟩,⟨(R u84 Z951 84),Z4979,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u38 Z1946 38),(R (R Z6084 u44 44) u108 108),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u90 Z2998 90),(R Z6997 u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4046 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5135 u120 120),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2229,(R (R Z6476 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3175,(R (R Z7166 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z539 79),Z4490,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1503,(R Z5502 u87 87),Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R (R Z7289 u82 82) u110 110),Z3317,Z3317⟩⟩,⟨⟨Z718,(R (R (R Z4802 u72 72) u87 87) u96 96),Z718,Z718⟩,⟨Z1815,Z5775,Z1815,Z1815⟩,⟨(R u113 Z2731 113),(R Z6859 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,(R (R Z7647 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3828,(R (R Z7789 u44 44) u108 108),Z139⟩,⟨(R Z1046 u22 22),(R Z5004 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2028,(R (R Z6150 u44 44) u108 108),Z2028,Z2028⟩,⟨(R u63 Z3037 63),(R (R (R Z7027 u44 44) u108 108) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4114,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1369,Z5156,Z1369,Z1369⟩,⟨(R Z2343 u110 110),(R (R Z6549 u44 44) u108 108),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3203,(R Z7199 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z586,(R (R Z4544 u96 96) u120 120),Z586,Z586⟩,⟨(R u86 Z1546 86),(R Z5606 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2550 49),Z6725,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,Z7361,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4849 u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1847,(R Z5857 u120 120),Z1847,Z1847⟩,⟨(R u86 Z2797 86),Z6881,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3615,(R (R Z7681 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R (R Z7713 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4893 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1913,Z5998,Z1913,Z1913⟩,⟨(R Z2885 u24 24),(R (R Z6927 u44 44) u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z207 1),Z3876,(R Z7829 u110 110),(R u1 Z207 1)⟩,⟨Z1235,Z5050,Z1235,Z1235⟩,⟨Z2061,(R (R Z6218 u82 82) u110 110),Z2061,Z2061⟩,⟨(R Z3095 u44 44),Z7072,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4327 u87 87) u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1423 90),(R Z5448 u87 87),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6612 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7250 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4714,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5670,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,(R Z7485 u110 110),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,Z7741,(R u1 Z37 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4919,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1934 38),Z6054,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2958 113),Z6982,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z256 38),(R Z3998 u72 72),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1315 90),(R Z5100 u87 87),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u106 Z2171 106),(R Z6335 u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3127 63),(R Z7141 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4430,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1470,(R Z5471 u87 87),Z1470,Z1470⟩,⟨(R u49 Z2516 49),Z6667,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3267 63),(R Z7272 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z688,(R Z4749 u72 72),Z688,Z688⟩,⟨Z1796,(R (R Z5744 u96 96) u120 120),Z1796,Z1796⟩,⟨(R u84 Z2683 84),Z6837,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3522,(R (R Z7624 u44 44) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7763 u110 110),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4985,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1977,Z6095,Z1977,Z1977⟩,⟨(R u106 Z3005 106),(R (R Z7004 u44 44) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z354,Z4070,Z354,Z354⟩,⟨Z1343,(R Z5142 u96 96),Z1343,Z1343⟩,⟨(R Z2237 u108 108),Z6503,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3186,(R Z7178 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z550 79),(R Z4504 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5506 u87 87) u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R Z6698 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,Z7297,Z3322,Z3322⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4809 u72 72) u87 87),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1821,(R Z5780 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2739 113),(R Z6865 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3582,Z7657,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z159,Z3832,Z7794,Z159⟩,⟨(R u86 Z1059 86),(R (R Z5009 u96 96) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u38 Z2032 38),Z6162,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3051 127),(R Z7031 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4142,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1383,Z5186,Z1383,Z1383⟩,⟨(R u38 Z2350 38),(R Z6555 u110 110),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3216,(R Z7220 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R Z590 u44 44),(R Z4551 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5615,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z6729,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R (R Z7389 u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1854,(R Z5869 u120 120),Z1854,Z1854⟩,⟨(R u63 Z2814 63),Z6894,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,Z7689,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,Z7717,(R u65 Z23 65)⟩,⟨(R u79 Z788 79),(R Z4900 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1920 u102 102),(R Z6014 u110 110),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R (R Z6941 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R (R (R Z7843 u44 44) u108 108) u110 110),(R u65 Z225 65)⟩,⟨(R Z1257 u26 26),(R Z5054 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2083,(R Z6224 u82 82),Z2083,Z2083⟩,⟨Z3106,Z7100,Z3106,Z3106⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4350 u87 87),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1430,(R Z5453 u87 87),Z1430,Z1430⟩,⟨(R Z2477 u44 44),Z6623,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),(R Z7255 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4726 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1736 u42 42),Z5707,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2636 113),Z6808,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,Z7579,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,Z7746,(R u1 Z41 1)⟩,⟨Z917,(R (R Z4955 u87 87) u96 96),Z917,Z917⟩,⟨(R u38 Z1938 38),Z6063,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2986 u42 42),(R (R Z6987 u44 44) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4008 u72 72) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1321 90),Z5117,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6414,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3152 127),Z7150,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,Z4454,Z512,Z512⟩,⟨Z1490,(R (R Z5485 u87 87) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R (R (R Z6676 u44 44) u108 108) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R Z7276 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z692,(R (R Z4757 u72 72) u96 96),Z692,Z692⟩,⟨Z1800,(R Z5749 u96 96),Z1800,Z1800⟩,⟨(R Z2694 u120 120),(R Z6844 u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3540,Z7634,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3797,Z7767,(R u65 Z116 65)⟩,⟨(R u84 Z1006 84),Z4990,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2004,Z6129,Z2004,Z2004⟩,⟨(R u106 (R u90 Z3010 90) 106),Z7009,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z366,(R Z4078 u96 96),Z366,Z366⟩,⟨Z1350,(R Z5146 u96 96),Z1350,Z1350⟩,⟨Z2300,Z6522,Z2300,Z2300⟩,⟨Z3195,(R Z7185 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z557 79),(R Z4522 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5588,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2542 49),Z6710,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R (R Z7338 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4827 u72 72) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,Z5785,Z1828,Z1828⟩,⟨Z2750,Z6872,Z2750,Z2750⟩,⟨Z3595,(R (R Z7668 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3849,(R (R (R Z7808 u44 44) u108 108) u110 110),(R Z166 u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5017,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2039,(R Z6194 u82 82),Z2039,Z2039⟩,⟨(R u127 Z3062 127),(R Z7037 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4150,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R Z5190 u120 120),Z1392,Z1392⟩,⟨(R u38 Z2357 38),Z6563,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3226 u110 110),(R Z7230 u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z605,(R Z4577 u120 120),Z605,Z605⟩,⟨Z1618,Z5648,Z1618,Z1618⟩,⟨(R Z2593 u82 82),(R (R Z6743 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3417,(R (R Z7439 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R Z4862 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1863,(R (R Z5935 u44 44) u108 108),Z1863,Z1863⟩,⟨(R u63 Z2826 63),(R Z6906 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3639,Z7694,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R (R Z7700 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z759 15),(R Z4879 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1870 u108 108),(R Z5962 u82 82),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2865,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R u84 Z183 84),Z3863,(R (R Z7818 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u86 Z1122 86),(R Z5033 u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u38 Z2044 38),(R Z6203 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3080,(R Z7046 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z449 65),Z4182,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z5439 u87 87),Z1404,Z1404⟩,⟨(R u38 Z2368 38),(R (R Z6583 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3233 63),(R Z7238 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4634,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1631 u24 24),(R Z5655 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),(R Z6757 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3439,Z7452,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,(R (R Z7726 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4908,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1927 38),Z6026,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2943 113),(R Z6967 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3895 u72 72),(R (R Z7848 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R u90 Z1264 90),(R (R Z5091 u87 87) u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u106 Z2110 106),(R Z6279 u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3120 u108 108),Z7126,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R Z4359 u87 87) u120 120),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1447,(R (R Z5460 u87 87) u96 96),Z1447,Z1447⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6636 u44 44) u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3259 127),(R Z7265 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4740 u72 72) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z5716 u96 96),Z1765,Z1765⟩,⟨Z2664,Z6820,Z2664,Z2664⟩,⟨Z3496,Z7594,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,Z7752,(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R Z4963 u87 87) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1943 38),(R (R Z6081 u44 44) u108 108),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u106 Z2994 106),Z6993,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4039 u72 72) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1333 90),(R Z5127 u96 96),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2189,Z6454,Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R (R (R Z7163 u44 44) u108 108) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4470 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1497,(R Z5498 u87 87),Z1497,Z1497⟩,⟨(R u113 Z2530 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z697,(R Z4767 u72 72),Z697,Z697⟩,⟨Z1812,Z5764,Z1812,Z1812⟩,⟨(R u49 Z2713 49),Z6854,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3557,Z7641,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R Z7778 u110 110),(R u65 Z128 65)⟩,⟨Z1023,Z5000,Z1023,Z1023⟩,⟨Z2024,Z6139,Z2024,Z2024⟩,⟨(R u63 Z3025 63),(R Z7018 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4108,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1361,Z5153,Z1361,Z1361⟩,⟨Z2338,Z6543,Z2338,Z2338⟩,⟨Z3200,(R Z7195 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z576,(R Z4538 u96 96),Z576,Z576⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5603 u96 96),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2547 49),Z6722,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R (R Z7357 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z738 15),(R Z4839 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1840 u44 44),(R Z5832 u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u38 Z2767 38),(R Z6878 u110 110),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3604,(R (R (R Z7678 u44 44) u108 108) u110 110),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R (R Z7707 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R Z4890 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,Z5991,Z1897,Z1897⟩,⟨(R Z2882 u24 24),Z6921,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z199 1),Z3873,(R (R Z7826 u44 44) u108 108),(R u1 Z199 1)⟩,⟨Z1145,Z5045,Z1145,Z1145⟩,⟨Z2048,(R Z6211 u82 82),Z2048,Z2048⟩,⟨(R Z3092 u44 44),(R Z7050 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z459,(R Z4322 u87 87),Z459,Z459⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5443 u87 87) u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6607,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7245 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4698 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5661 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6782,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R (R (R Z7479 u44 44) u108 108) u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R (R Z7736 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4916,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1931 38),Z6042,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2953 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,(R Z3974 u72 72),Z247,Z247⟩,⟨(R u90 Z1271 90),(R Z5097 u87 87),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u106 Z2119 106),Z6326,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3124,Z7134,Z3124,Z3124⟩⟩,⟨⟨(R u90 Z499 90),Z4422,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1457,(R Z5468 u87 87),Z1457,Z1457⟩,⟨(R u49 Z2511 49),(R Z6659 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R Z7269 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z671,(R Z4746 u72 72),Z671,Z671⟩,⟨Z1788,(R Z5730 u96 96),Z1788,Z1788⟩,⟨(R Z2672 u20 20),Z6832,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3517,(R (R Z7613 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R Z7760 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),(R Z4980 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u38 Z1947 38),(R Z6086 u110 110),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6998,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4047 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5136,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2230,Z6482,Z2230,Z2230⟩,⟨Z3177,(R Z7168 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z543 79),Z4494,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1504,(R (R Z5503 u87 87) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z6690 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z7290 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4803 u72 72) u87 87),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1817,(R Z5776 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6861,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,Z7650,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R (R Z7790 u44 44) u108 108),Z141⟩,⟨(R Z1048 u22 22),(R Z5006 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,(R (R Z6151 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u127 Z3045 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4116,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,Z5170,Z1371,Z1371⟩,⟨(R Z2344 u110 110),(R (R Z6550 u44 44) u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3208,(R Z7200 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z587 u44 44),(R Z4546 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1553,(R Z5607 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2551 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R (R Z7365 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4851 u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1848,Z5864,Z1848,Z1848⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6884 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3616,(R Z7683 u110 110),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7714 u110 110),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4897 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1917,Z6007,Z1917,Z1917⟩,⟨Z2912,(R Z6928 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z211 1),Z3878,Z7830,(R u1 Z211 1)⟩,⟨Z1247,(R Z5051 u120 120),Z1247,Z1247⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R Z6219 u82 82) u110 110),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R Z3096 u44 44),Z7075,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4328 u87 87) u96 96),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1424 90),(R Z5450 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6614 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4716,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5671,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6789 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,Z7486,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,(R (R Z7743 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4920,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1935 38),Z6058,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2961,Z6983,Z2961,Z2961⟩⟩,⟨⟨Z258,(R Z4002 u72 72),Z258,Z258⟩,⟨(R u90 Z1317 90),(R Z5101 u87 87),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u106 Z2172 106),Z6342,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3128 63),Z7143,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4432,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1471,(R Z5472 u87 87),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6670,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,(R Z4750 u72 72),Z689,Z689⟩,⟨Z1797,(R Z5746 u96 96),Z1797,Z1797⟩,⟨(R u84 Z2688 84),Z6840,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3524,(R (R Z7625 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7764 u110 110),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4987,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1978,Z6098,Z1978,Z1978⟩,⟨(R u90 Z3006 90),(R Z7005 u110 110),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z357,Z4072,Z357,Z357⟩,⟨Z1344,(R Z5143 u96 96),Z1344,Z1344⟩,⟨(R Z2238 u108 108),Z6507,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3188,(R Z7179 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z551 79),Z4506,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5507 u87 87) u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),Z6702,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,Z7321,Z3323,Z3323⟩⟩,⟨⟨(R Z723 u110 110),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1822,Z5782,Z1822,Z1822⟩,⟨(R u113 Z2743 113),Z6867,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3585,Z7660,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3842,(R (R Z7798 u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R Z1075 u87 87),(R Z5010 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u38 Z2033 38),Z6166,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3056 127),(R Z7032 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4146 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1388,(R Z5187 u120 120),Z1388,Z1388⟩,⟨Z2351,Z6558,Z2351,Z2351⟩,⟨Z3221,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R Z591 u44 44),(R Z4552 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5616,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6731 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R (R Z7390 u44 44) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4857 u72 72) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1856,(R Z5870 u120 120),Z1856,Z1856⟩,⟨(R u63 Z2815 63),(R (R Z6896 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,Z7690,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R (R Z7718 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),(R (R Z4901 u72 72) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1922 u102 102),(R Z6015 u110 110),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2929 49),Z6960,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R (R (R Z7844 u44 44) u108 108) u110 110),(R u65 Z226 65)⟩,⟨(R Z1259 u26 26),(R Z5055 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2104 u42 42),(R Z6226 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3108,(R (R Z7113 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨Z486,(R Z4354 u87 87),Z486,Z486⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5454 u87 87) u96 96),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2478,Z6626,Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R Z7256 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4733 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 Z1752 106),(R Z5709 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2645,Z6810,Z2645,Z2645⟩,⟨Z3489,Z7585,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7747,(R u1 Z43 1)⟩,⟨Z934,(R Z4956 u87 87),Z934,Z934⟩,⟨(R u38 Z1939 38),Z6066,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2987 u26 26),(R Z6988 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4026 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1324 90),Z5123,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6418,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3153 127),Z7152,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4458 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1491,(R Z5486 u87 87),Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R Z7277 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z693,(R Z4758 u72 72),Z693,Z693⟩,⟨Z1801,(R (R Z5750 u96 96) u120 120),Z1801,Z1801⟩,⟨Z2700,Z6846,Z2700,Z2700⟩,⟨Z3542,Z7635,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7768,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4991 u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2006,Z6130,Z2006,Z2006⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7011 u44 44) u108 108),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4079 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1351,(R Z5147 u96 96),Z1351,Z1351⟩,⟨Z2301,Z6534,Z2301,Z2301⟩,⟨Z3196,(R Z7190 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z562,(R Z4524 u96 96),Z562,Z562⟩,⟨(R u90 Z1532 90),Z5596,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2543 49),Z6713,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3331,Z7343,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z731 15),(R Z4828 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1830,(R Z5786 u120 120),Z1830,Z1830⟩,⟨Z2753,(R (R (R Z6874 u44 44) u108 108) u110 110),Z2753,Z2753⟩,⟨Z3596,(R Z7669 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3854,(R (R Z7809 u44 44) u108 108),(R Z167 u20 20)⟩,⟨(R u86 Z1112 86),(R Z5018 u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2040,(R Z6195 u82 82),Z2040,Z2040⟩,⟨(R u127 Z3063 127),(R Z7038 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4174,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5191 u120 120),Z1393,Z1393⟩,⟨Z2358,Z6566,Z2358,Z2358⟩,⟨(R Z3227 u110 110),(R Z7231 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z612,(R Z4578 u120 120),Z612,Z612⟩,⟨(R Z1627 u24 24),(R Z5650 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,(R Z6744 u110 110),Z2594,Z2594⟩,⟨Z3418,Z7445,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),(R Z4864 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1865 u108 108),Z5943,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2846 127),(R Z6907 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,Z7695,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30533 ok30533)
